//! Specifications for the ASCII methods of `u8` and `[u8]`, matching those of `char` in
//! [`super::char`].
use super::super::prelude::*;

verus! {

pub open spec fn is_ascii(b: u8) -> bool {
    b <= 0x7f
}

#[verifier::allow_in_spec]
pub assume_specification[ u8::is_ascii ](b: &u8) -> bool
    returns
        is_ascii(*b),
;

pub open spec fn is_ascii_uppercase(b: u8) -> bool {
    b'A' <= b <= b'Z'
}

#[verifier::allow_in_spec]
pub assume_specification[ u8::is_ascii_uppercase ](b: &u8) -> bool
    returns
        is_ascii_uppercase(*b),
;

pub open spec fn is_ascii_lowercase(b: u8) -> bool {
    b'a' <= b <= b'z'
}

#[verifier::allow_in_spec]
pub assume_specification[ u8::is_ascii_lowercase ](b: &u8) -> bool
    returns
        is_ascii_lowercase(*b),
;

pub open spec fn is_ascii_alphabetic(b: u8) -> bool {
    is_ascii_uppercase(b) || is_ascii_lowercase(b)
}

#[verifier::allow_in_spec]
pub assume_specification[ u8::is_ascii_alphabetic ](b: &u8) -> bool
    returns
        is_ascii_alphabetic(*b),
;

pub open spec fn is_ascii_digit(b: u8) -> bool {
    b'0' <= b <= b'9'
}

#[verifier::allow_in_spec]
pub assume_specification[ u8::is_ascii_digit ](b: &u8) -> bool
    returns
        is_ascii_digit(*b),
;

pub open spec fn is_ascii_alphanumeric(b: u8) -> bool {
    is_ascii_alphabetic(b) || is_ascii_digit(b)
}

#[verifier::allow_in_spec]
pub assume_specification[ u8::is_ascii_alphanumeric ](b: &u8) -> bool
    returns
        is_ascii_alphanumeric(*b),
;

pub open spec fn is_ascii_hexdigit(b: u8) -> bool {
    is_ascii_digit(b) || (b'A' <= b <= b'F') || (b'a' <= b <= b'f')
}

#[verifier::allow_in_spec]
pub assume_specification[ u8::is_ascii_hexdigit ](b: &u8) -> bool
    returns
        is_ascii_hexdigit(*b),
;

/// U+0020 SPACE, U+0009 HORIZONTAL TAB, U+000A LINE FEED, U+000C FORM FEED and
/// U+000D CARRIAGE RETURN, but not U+000B VERTICAL TAB.
pub open spec fn is_ascii_whitespace(b: u8) -> bool {
    b == 0x20 || b == 0x09 || b == 0x0a || b == 0x0c || b == 0x0d
}

#[verifier::allow_in_spec]
pub assume_specification[ u8::is_ascii_whitespace ](b: &u8) -> bool
    returns
        is_ascii_whitespace(*b),
;

pub open spec fn to_ascii_uppercase(b: u8) -> u8 {
    if is_ascii_lowercase(b) {
        (b - 32) as u8
    } else {
        b
    }
}

#[verifier::allow_in_spec]
pub assume_specification[ u8::to_ascii_uppercase ](b: &u8) -> u8
    returns
        to_ascii_uppercase(*b),
;

pub open spec fn to_ascii_lowercase(b: u8) -> u8 {
    if is_ascii_uppercase(b) {
        (b + 32) as u8
    } else {
        b
    }
}

#[verifier::allow_in_spec]
pub assume_specification[ u8::to_ascii_lowercase ](b: &u8) -> u8
    returns
        to_ascii_lowercase(*b),
;

pub open spec fn eq_ignore_ascii_case(a: u8, b: u8) -> bool {
    to_ascii_lowercase(a) == to_ascii_lowercase(b)
}

#[verifier::allow_in_spec]
pub assume_specification[ u8::eq_ignore_ascii_case ](a: &u8, b: &u8) -> bool
    returns
        eq_ignore_ascii_case(*a, *b),
;

pub assume_specification[ u8::make_ascii_uppercase ](b: &mut u8)
    ensures
        *final(b) == to_ascii_uppercase(*old(b)),
;

pub assume_specification[ u8::make_ascii_lowercase ](b: &mut u8)
    ensures
        *final(b) == to_ascii_lowercase(*old(b)),
;

pub open spec fn slice_is_ascii(s: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> is_ascii(#[trigger] s[i])
}

pub assume_specification[ <[u8]>::is_ascii ](s: &[u8]) -> bool
    returns
        slice_is_ascii(s@),
;

pub open spec fn slice_eq_ignore_ascii_case(a: Seq<u8>, b: Seq<u8>) -> bool {
    &&& a.len() == b.len()
    &&& forall|i: int| 0 <= i < a.len() ==> eq_ignore_ascii_case(#[trigger] a[i], b[i])
}

pub assume_specification[ <[u8]>::eq_ignore_ascii_case ](a: &[u8], b: &[u8]) -> bool
    returns
        slice_eq_ignore_ascii_case(a@, b@),
;

pub assume_specification[ <[u8]>::make_ascii_uppercase ](s: &mut [u8])
    ensures
        final(s)@ == old(s)@.map_values(|b: u8| to_ascii_uppercase(b)),
;

pub assume_specification[ <[u8]>::make_ascii_lowercase ](s: &mut [u8])
    ensures
        final(s)@ == old(s)@.map_values(|b: u8| to_ascii_lowercase(b)),
;

} // verus!
