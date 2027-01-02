#![no_std]
#![forbid(unsafe_code)]

pub mod field;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Field,
    Encoding,
    Shape,
    ZeroDenominator,
}
