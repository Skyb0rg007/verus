#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

test_verify_one_file! {
    #[test] byte_char_literals verus_code! {
        const ZERO: u8 = b'\x00';
        const SPACE: u8 = b' ';
        const GREATER_THAN: u8 = b'>';
        const MAX: u8 = b'\xff';

        proof fn values() {
            assert(b'\x00' == 0u8);
            assert(b' ' == 0x20u8);
            assert(b'>' == 0x3eu8);
            assert(b'\xff' == 255u8);

            assert(ZERO == 0u8);
            assert(SPACE == 0x20u8);
            assert(GREATER_THAN == 0x3eu8);
            assert(MAX == 255u8);
        }

        fn is_separator(d: u8) -> (result: bool)
            ensures
                result == (d == 0x20u8 || d == 0x3eu8),
        {
            d == b' ' || d == b'>'
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] byte_char_set_literal_0 verus_code! {
        use vstd::set::*;

        proof fn empty() {
            let s1: Set<u8> = set![];
            let s2: Set<u8> = set![];
            assert(s1 =~= s2);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] byte_char_set_literal_1 verus_code! {
        use vstd::set::*;

        proof fn singleton() {
            let s1: Set<u8> = set![b' '];
            let s2: Set<u8> = set![0x20u8];
            assert(s1 =~= s2);
        }

        proof fn escaped_singleton() {
            let s1: Set<u8> = set![b'\xff'];
            let s2: Set<u8> = set![255u8];
            assert(s1 =~= s2);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] byte_char_set_literal_2 verus_code! {
        use vstd::set::*;

        proof fn two_elements() {
            let s1: Set<u8> = set![b' ', b'>'];
            let s2: Set<u8> = set![b'>', b' '];

            assert(s1 =~= s2);
            assert(s1.contains(0x20u8));
            assert(s1.contains(0x3eu8));
        }

        proof fn comma_at_end() {
            let s1: Set<u8> = set![b' ', b'>',];
            let s2: Set<u8> = set![b'>', b' ',];
            assert(s1 =~= s2);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] byte_char_seq_literals verus_code! {
        use vstd::seq::*;

        proof fn ascii() {
            let s: Seq<u8> = seq![b'R', b'I', b'F', b'F'];

            assert(s.len() == 4);
            assert(s.index(0) == 0x52u8);
            assert(s.index(1) == 0x49u8);
            assert(s.index(2) == 0x46u8);
            assert(s.index(3) == 0x46u8);
        }

        proof fn escaped() {
            let s: Seq<u8> = seq![b'\x00', b' ', b'>', b'\xff'];

            assert(s.index(0) == 0u8);
            assert(s.index(1) == 0x20u8);
            assert(s.index(2) == 0x3eu8);
            assert(s.index(3) == 255u8);
        }

        proof fn comma_at_end() {
            let s: Seq<u8> = seq![b'R', b'I', b'F', b'F',];
            assert(s.len() == 4);
            assert(s.index(2) == 0x46u8);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] u8_ascii verus_code! {
        use vstd::prelude::*;

        proof fn predicates() {
            assert(b'A'.is_ascii_uppercase());
            assert(!b'a'.is_ascii_uppercase());
            assert(b'z'.is_ascii_lowercase());
            assert(b'q'.is_ascii_alphabetic());
            assert(!b'@'.is_ascii_alphabetic());
            assert(b'7'.is_ascii_digit());
            assert(!b'a'.is_ascii_digit());
            assert(b'a'.is_ascii_hexdigit() && b'F'.is_ascii_hexdigit());
            assert(!b'g'.is_ascii_hexdigit());
            assert(b'0'.is_ascii_alphanumeric());
            assert(b'\t'.is_ascii_whitespace());
            assert(!0x0bu8.is_ascii_whitespace());
            assert(0x7fu8.is_ascii() && !0x80u8.is_ascii());
            assert(b'A'.to_ascii_lowercase() == b'a');
            assert(b'a'.to_ascii_lowercase() == b'a');
            assert(b'['.to_ascii_lowercase() == b'[');
            assert(b'z'.to_ascii_uppercase() == b'Z');
            assert(0xc1u8.to_ascii_lowercase() == 0xc1u8);
            assert(b'K'.eq_ignore_ascii_case(&b'k'));
            assert(!b'@'.eq_ignore_ascii_case(&b'`'));
        }

        fn lower(b: u8) -> (r: u8)
            ensures
                b'A' <= b <= b'Z' ==> r == b + 32,
                !(b'A' <= b <= b'Z') ==> r == b,
        {
            b.to_ascii_lowercase()
        }

        fn make_lower(b: &mut u8)
            ensures *final(b) == old(b).to_ascii_lowercase(),
        {
            b.make_ascii_lowercase();
        }

        fn eqi(a: &[u8], b: &[u8]) -> (r: bool)
            ensures r == (a@.len() == b@.len()
                && forall|i: int| 0 <= i < a@.len() ==> a@[i].to_ascii_lowercase() == b@[i].to_ascii_lowercase()),
        {
            a.eq_ignore_ascii_case(b)
        }

        fn eqi_use() {
            let s = [b'x', b'Y'];
            let t = [b'X', b'y'];
            let r = s.as_slice().eq_ignore_ascii_case(t.as_slice());
            assert(r);
            let u = [b'x'];
            let r = s.as_slice().eq_ignore_ascii_case(u.as_slice());
            assert(!r);
        }

        fn slice_ascii(s: &[u8]) -> (r: bool)
            ensures r == forall|i: int| 0 <= i < s@.len() ==> s@[i] < 128,
        {
            s.is_ascii()
        }

        fn slice_make_upper(s: &mut [u8])
            requires old(s)@.len() == 2, old(s)@[0] == b'a', old(s)@[1] == b'1',
            ensures final(s)@ == seq![b'A', b'1'],
        {
            s.make_ascii_uppercase();
            assert(final(s)@ =~= seq![b'A', b'1']);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] u8_ascii_fails verus_code! {
        use vstd::prelude::*;

        proof fn wrong_lower() {
            assert(b'['.to_ascii_lowercase() == b'{'); // FAILS
        }

        proof fn wrong_eq() {
            assert(b'@'.eq_ignore_ascii_case(&b'`')); // FAILS
        }

        proof fn wrong_whitespace() {
            assert(0x0bu8.is_ascii_whitespace()); // FAILS
        }

        fn wrong_slice_len() {
            let s = [b'x', b'Y'];
            let u = [b'X'];
            let r = s.as_slice().eq_ignore_ascii_case(u.as_slice());
            assert(r); // FAILS
        }

        fn wrong_slice_byte() {
            let s = [b'x', b'Y'];
            let u = [b'X', b'Z'];
            let r = s.as_slice().eq_ignore_ascii_case(u.as_slice());
            assert(r); // FAILS
        }
    } => Err(err) => assert_fails(err, 5)
}
