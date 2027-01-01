#!/usr/bin/env python3
"""Compare each operation with the fastest measured external implementation."""

import json
from collections import Counter, defaultdict
from pathlib import Path

PACKED = "solmath-fields"
WIDE = "solmath-fields (wide)"
REFERENCE = "reference kernel"


def compare(rows, setting, include_wide):
    """Use the CU values reported by the runner, rounded to two decimal places."""
    groups = defaultdict(dict)
    for row in rows:
        if row["library"] == REFERENCE:
            continue
        key, lib = row["key"], row["library"]
        if lib in groups[key]:
            raise ValueError(f"Duplicate result for {key}, {lib}")
        groups[key][lib] = row["cu_overflow_checks_" + setting]

    for key, values in sorted(groups.items()):
        external = values.keys() - {PACKED, WIDE}
        if PACKED not in values or not external:
            continue
        ours = values[PACKED]
        if include_wide and WIDE in values:
            ours = min(ours, values[WIDE])
        best = min(values[name] for name in external)
        names = sorted(name for name in external if values[name] == best)
        rank = "ahead" if ours < best else "behind" if ours > best else "tied"
        yield key, rank, ours, best, ", ".join(names)


def summary(rows):
    lines = [
        "| SolMath representation | Overflow checks | Ahead | Tied | Behind |",
        "|:--|:--|--:|--:|--:|",
    ]
    losses = [
        "| Operation | Checks | Packed CU | Best including wide CU | Comparator CU | Fastest comparator |",
        "|:--|:--|--:|--:|--:|:--|",
    ]
    for wide in (False, True):
        label = "Best of packed and wide" if wide else "Packed"
        for setting in ("off", "on"):
            counts = Counter()
            for key, rank, ours, best, names in compare(rows, setting, wide):
                counts[rank] += 1
                if rank == "behind" and not wide:
                    alternatives = [r["cu_overflow_checks_" + setting] for r in rows
                                    if r["key"] == key and r["library"] == WIDE]
                    fastest = min([ours] + alternatives)
                    losses.append(f"| `{key}` | {setting} | {ours:,.2f} | {fastest:,.2f} | "
                                  f"{best:,.2f} | {names} |")
            lines.append(f"| {label} | {setting} | {counts['ahead']} | "
                         f"{counts['tied']} | {counts['behind']} |")
    return "\n".join(lines + ["", "### Operations with a faster comparator", ""] + losses)


if __name__ == "__main__":
    print(summary(json.loads(Path(__file__).with_name("results.json").read_text())["cu"]))
