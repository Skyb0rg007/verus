#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

test_verify_one_file_with_options! {
    #[test] if_let_chain_else_verifies ["--edition 2024"] => verus_code! {
        use vstd::prelude::*;

        fn f(a: Option<u8>, b: bool) -> (r: u8)
            ensures
                b && a is Some && a->0 > 3 ==> r == a->0,
                !(b && a is Some && a->0 > 3) ==> r == 0,
        {
            if b && let Some(x) = a && x > 3 { x } else { 0 }
        }

        fn test() {
            let r = f(Some(5), true);
            assert(r == 5);
            let r = f(Some(5), false);
            assert(r == 0);
            let r = f(Some(2), true);
            assert(r == 0);
            let r = f(None, true);
            assert(r == 0);
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] if_let_chain_wrong_then_fails ["--edition 2024"] => verus_code! {
        use vstd::prelude::*;

        fn f(a: Option<u8>, b: bool) -> (r: u8)
            ensures
                b && a is Some && a->0 > 3 ==> r == a->0 + 1, // FAILS
        {
            if b && let Some(x) = a && x > 3 { x } else { 0 }
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file_with_options! {
    #[test] if_let_chain_wrong_else_fails ["--edition 2024"] => verus_code! {
        use vstd::prelude::*;

        fn f(a: Option<u8>, b: bool) -> (r: u8)
            ensures
                !b ==> r == 0,
                a is None ==> r == 0,
                a is Some && a->0 <= 3 ==> r == 1, // FAILS
        {
            if b && let Some(x) = a && x > 3 { x } else { 0 }
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file_with_options! {
    #[test] if_let_chain_no_else ["--edition 2024"] => verus_code! {
        use vstd::prelude::*;

        fn f(a: Option<u8>, b: Option<u8>) -> (r: u16)
            ensures
                r == (match (a, b) {
                    (Some(x), Some(y)) if x < y => (y - x) as u16,
                    _ => 7u16,
                }),
        {
            let mut r: u16 = 7;
            if let Some(x) = a && let Some(y) = b && x < y {
                r = (y - x) as u16;
            }
            r
        }

        fn g(a: Option<u8>, b: Option<u8>) -> (r: u16)
            ensures
                a is None ==> r == 7,
        {
            let mut r: u16 = 7;
            if let Some(x) = a && let Some(y) = b && x < y {
                r = (y - x) as u16;
            }
            assert(r == 7); // FAILS
            r
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file_with_options! {
    #[test] if_let_chain_dependent_lets ["--edition 2024"] => verus_code! {
        use vstd::prelude::*;

        fn half(x: u8) -> (r: Option<u8>)
            ensures
                x % 2 == 0 ==> r == Some((x / 2) as u8),
                x % 2 != 0 ==> r is None,
        {
            if x % 2 == 0 { Some(x / 2) } else { None }
        }

        fn g(a: Option<u8>) -> (r: u8)
            ensures
                a is None ==> r == 1,
                a is Some && a->0 % 2 != 0 ==> r == 1,
                a is Some && a->0 % 2 == 0 && a->0 / 2 > 10 ==> r == a->0 / 2,
                a is Some && a->0 % 2 == 0 && a->0 / 2 <= 10 ==> r == 1,
        {
            if let Some(x) = a && let Some(h) = half(x) && h > 10 { h } else { 1 }
        }

        fn g_fails(a: Option<u8>) -> (r: u8)
            ensures
                a is Some && a->0 % 2 == 0 ==> r == a->0 / 2, // FAILS
        {
            if let Some(x) = a && let Some(h) = half(x) && h > 10 { h } else { 1 }
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file_with_options! {
    #[test] if_let_chain_short_circuit ["--edition 2024"] => verus_code! {
        use vstd::prelude::*;

        fn tick(c: &mut u64, v: bool) -> (r: bool)
            requires
                *old(c) < 100,
            ensures
                *final(c) == *old(c) + 1,
                r == v,
        {
            *c = *c + 1;
            v
        }

        fn test(a: Option<u8>) {
            let mut c: u64 = 0;
            if tick(&mut c, false) && let Some(x) = a && tick(&mut c, true) {
                assert(false);
            }
            assert(c == 1);
            if tick(&mut c, true) && let Some(x) = a && tick(&mut c, x > 3) {
                assert(a is Some && a->0 > 3);
                assert(c == 3);
            } else {
                assert(a is None ==> c == 2);
                assert(a is Some ==> c == 3 && a->0 <= 3);
            }
            let mut d: u64 = 0;
            if let Some(x) = a && tick(&mut d, true) && let Some(y) = a && tick(&mut d, x == y) {
                assert(d == 2);
            } else {
                assert(a is None);
                assert(d == 0);
            }
        }

        fn test_fails(a: Option<u8>) {
            let mut c: u64 = 0;
            if tick(&mut c, false) && let Some(x) = a && tick(&mut c, true) {
            } else {
                assert(c == 2); // FAILS
            }
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file_with_options! {
    #[test] if_let_chain_nested_patterns ["--edition 2024"] => verus_code! {
        use vstd::prelude::*;

        enum E {
            A(u8, Option<u8>),
            B { x: u8 },
        }

        spec fn case_a(e: E, arr: [u8; 2]) -> bool {
            match e {
                E::A(x, Some(y)) => x < y && arr[0] == 0,
                _ => false,
            }
        }

        spec fn case_b(e: E) -> bool {
            match e {
                E::B { x } => x > 0,
                _ => false,
            }
        }

        fn f(e: E, arr: [u8; 2]) -> (r: u8)
            ensures
                case_a(e, arr) ==> r == arr[1],
                !case_a(e, arr) && case_b(e) ==> r == 100,
                !case_a(e, arr) && !case_b(e) ==> r == 0,
        {
            if let E::A(x, Some(y)) = e && x < y && let [0, b] = arr {
                b
            } else if let E::B { x: z @ 1..=255 } = e {
                100
            } else {
                0
            }
        }

        fn f_fails(e: E, arr: [u8; 2]) -> (r: u8)
            ensures
                !case_b(e) ==> r == 0, // FAILS
        {
            if let E::A(x, Some(y)) = e && x < y && let [0, b] = arr {
                b
            } else if let E::B { x: z @ 1..=255 } = e {
                100
            } else {
                0
            }
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file_with_options! {
    #[test] if_let_chain_refs ["--edition 2024"] => verus_code! {
        use vstd::prelude::*;

        struct S {
            v: Option<u8>,
            w: Option<u8>,
        }

        spec fn both(s: S) -> bool {
            s.v is Some && s.v->0 > 3 && s.w == s.v
        }

        fn f(s: &S) -> (r: u8)
            ensures
                both(*s) ==> r == s.v->0,
                !both(*s) ==> r == 0,
        {
            if let Some(x) = &s.v && *x > 3 && let Some(y) = s.w && y == *x { *x } else { 0 }
        }

        fn g(s: &mut S)
            ensures
                old(s).v is Some && old(s).v->0 < 255 ==> final(s).v == Some((old(s).v->0 + 1) as u8),
                !(old(s).v is Some && old(s).v->0 < 255) ==> final(s).v == old(s).v,
                final(s).w == old(s).w,
        {
            if let Some(x) = &mut s.v && *x < 255 {
                *x = *x + 1;
            }
        }

        fn g_fails(s: &mut S)
            ensures
                final(s).v == old(s).v, // FAILS
        {
            if let Some(x) = &mut s.v && *x < 255 {
                *x = *x + 1;
            }
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file_with_options! {
    #[test] if_let_chain_control_flow ["--edition 2024"] => verus_code! {
        use vstd::prelude::*;

        fn f(v: &[Option<u8>]) -> (r: u8)
            ensures
                r <= 10,
        {
            let mut i = 0;
            let mut found: u8 = 0;
            while i < v.len()
                invariant
                    i <= v.len(),
                    found <= 10,
                decreases v.len() - i,
            {
                let k = i;
                i = i + 1;
                if let Some(x) = v[k] && x == 0 {
                    continue;
                } else if let Some(x) = v[k] && x > 10 && k > 3 {
                    break;
                } else {
                    if found < 10 {
                        found = found + 1;
                    }
                }
            }
            found
        }

        fn g(a: Option<u8>, b: bool) -> (r: u8)
            ensures
                b && a is Some && a->0 > 3 ==> r == 1,
                !(b && a is Some && a->0 > 3) ==> r == 2,
        {
            if b && let Some(x) = a && x > 3 {
                return 1;
            } else {
                return 2;
            }
        }

        fn h(a: Option<u8>, b: bool) -> (r: u8)
            ensures
                r == 2,
        {
            if b && let Some(x) = a && x > 3 {
                return 1; // FAILS
            } else {
                return 2;
            }
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file_with_options! {
    #[test] while_let_chain ["--edition 2024"] => verus_code! {
        use vstd::prelude::*;

        fn f(start: u8) -> (r: u8)
            requires
                start < 10,
            ensures
                r == 10,
        {
            let mut o = Some(start);
            let mut r: u8 = start;
            while let Some(x) = o && x < 10
                invariant
                    o is Some ==> o->0 == r && r <= 10,
                    o is None ==> r == 10,
                    r >= start,
                ensures
                    r == 10,
                decreases 11 - r,
            {
                if x < 9 {
                    o = Some(x + 1);
                    r = x + 1;
                } else {
                    o = None;
                    r = 10;
                }
            }
            r
        }

        fn count(v: &[u8]) -> (r: usize)
            ensures
                r <= v.len(),
                forall|j: int| 0 <= j < r ==> v[j] != 0,
                r < v.len() ==> v[r as int] == 0,
        {
            let mut i: usize = 0;
            while i < v.len() && let 1..=255 = v[i]
                invariant
                    i <= v.len(),
                    forall|j: int| 0 <= j < i ==> v[j] != 0,
                ensures
                    i <= v.len(),
                    forall|j: int| 0 <= j < i ==> v[j] != 0,
                    i < v.len() ==> v[i as int] == 0,
                decreases v.len() - i,
            {
                i = i + 1;
            }
            i
        }

        fn count_fails(v: &[u8]) -> (r: usize)
            ensures
                r <= v.len(),
        {
            let mut i: usize = 0;
            while i < v.len() && let 1..=255 = v[i] // FAILS
                invariant
                    i <= v.len(),
                ensures
                    i < v.len(),
                decreases v.len() - i,
            {
                i = i + 1;
            }
            i
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file_with_options! {
    #[test] if_let_chain_spec_fn ["--edition 2024"] => verus_code! {
        use vstd::prelude::*;

        spec fn g(a: Option<int>, b: Option<int>) -> int {
            if let Some(x) = a && let Some(y) = b && x < y { y - x } else { 0 }
        }

        spec fn h(a: Option<int>, b: bool) -> int {
            if b && let Some(x) = a { x } else { -1 }
        }

        proof fn t() {
            assert(g(Some(1), Some(3)) == 2);
            assert(g(None, Some(3)) == 0);
            assert(g(Some(1), None) == 0);
            assert(g(Some(5), Some(3)) == 0);
            assert(h(Some(5), true) == 5);
            assert(h(Some(5), false) == -1);
            assert(h(None, true) == -1);
        }

        proof fn t_fails() {
            assert(g(Some(5), Some(3)) == -2); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file_with_options! {
    #[test] if_let_chain_ghost_code ["--edition 2024"] => verus_code! {
        use vstd::prelude::*;

        uninterp spec fn p(x: int) -> bool;

        proof fn lemma(x: int)
            requires
                x > 3,
            ensures
                p(x),
        {
            admit();
        }

        proof fn by_chain(a: Option<int>, b: bool) -> (r: int)
            ensures
                b && a is Some && a->0 > 3 ==> p(r) && r == a->0,
                !(b && a is Some && a->0 > 3) ==> r == 0,
        {
            if b && let Some(x) = a && x > 3 {
                lemma(x);
                x
            } else {
                0
            }
        }

        fn exec_with_proof(a: Option<u8>, b: bool) {
            proof {
                if b && let Some(x) = a && x > 3 {
                    lemma(x as int);
                    assert(p(a->0 as int));
                } else {
                    assert(!b || a is None || a->0 <= 3);
                }
            }
            assert(if let Some(x) = a && x > 3 && b { p(x as int) } else { true });
            assert(if let Some(x) = a && x > 3 && b { p(x as int + 1) } else { true }); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file_with_options! {
    #[test] if_let_chain_verus_spec_attr ["--edition 2024"] => code! {
        use vstd::prelude::*;

        #[verus_spec(r =>
            ensures
                b && a is Some && a->0 > 3 ==> r == a->0,
                !(b && a is Some && a->0 > 3) ==> r == 0,
        )]
        fn f(a: Option<u8>, b: bool) -> u8 {
            if b && let Some(x) = a && x > 3 { x } else { 0 }
        }

        #[verus_spec(r =>
            ensures
                r <= v.len(),
        )]
        fn count(v: &[u8]) -> usize {
            let mut i: usize = 0;
            #[verus_spec(
                invariant
                    i <= v.len(),
                decreases v.len() - i,
            )]
            while i < v.len() && let 1..=255 = v[i] {
                i = i + 1;
            }
            i
        }

        #[verus_spec(r =>
            ensures
                r == 0, // FAILS
        )]
        fn g(a: Option<u8>, b: bool) -> u8 {
            if b && let Some(x) = a && x > 3 { x } else { 0 }
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file_with_options! {
    #[test] if_let_guard ["--edition 2024"] => verus_code! {
        use vstd::prelude::*;

        fn f(a: Option<u8>, b: Option<u8>) -> (r: u8)
            ensures
                a is Some && b is Some && b->0 > a->0 ==> r == b->0,
                a is Some && !(b is Some && b->0 > a->0) ==> r == 1,
                a is None ==> r == 0,
        {
            match a {
                Some(x) if let Some(y) = b && y > x => y,
                Some(_) => 1,
                None => 0,
            }
        }

        spec fn second(a: Option<u8>, b: Option<u8>, c: bool) -> bool {
            c && b is Some && b->0 > a->0
        }

        fn g(a: Option<u8>, b: Option<u8>, c: bool) -> (r: u8)
            ensures
                a is Some && a->0 > 200 ==> r == 200,
                a is Some && a->0 <= 200 && second(a, b, c) ==> r == b->0,
                a is Some && a->0 <= 200 && !second(a, b, c) && a->0 == 7 ==> r == 7,
                a is Some && a->0 <= 200 && !second(a, b, c) && a->0 != 7 && b is Some ==> r == 3,
                a is Some && a->0 <= 200 && !second(a, b, c) && a->0 != 7 && b is None ==> r == 1,
                a is None ==> r == 0,
        {
            match a {
                Some(x) if x > 200 => 200,
                Some(x) if c && let Some(y) = b && y > x => y,
                Some(7) => 7,
                Some(x) if let Some(_) = b => 3,
                Some(_) => 1,
                None => 0,
            }
        }

        fn g_fails(a: Option<u8>, b: Option<u8>, c: bool) -> (r: u8)
            ensures
                a is Some && a->0 <= 200 && b is None ==> r == 3, // FAILS
        {
            match a {
                Some(x) if x > 200 => 200,
                Some(x) if c && let Some(y) = b && y > x => y,
                Some(x) if let Some(_) = b => 3,
                Some(_) => 1,
                None => 0,
            }
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file_with_options! {
    #[test] if_let_guard_short_circuit ["--edition 2024"] => verus_code! {
        use vstd::prelude::*;

        fn tick(c: &mut u64, v: Option<u8>) -> (r: Option<u8>)
            requires
                *old(c) < 100,
            ensures
                *final(c) == *old(c) + 1,
                r == v,
        {
            *c = *c + 1;
            v
        }

        fn test(a: Option<u8>, b: Option<u8>) {
            let mut c: u64 = 0;
            let r = match a {
                Some(x) if let Some(y) = tick(&mut c, b) && y > x => 1u8,
                Some(x) if x == 0 => 2,
                _ => 3,
            };
            assert(a is None ==> c == 0 && r == 3);
            assert(a is Some ==> c == 1);
            assert(a is Some && b is Some && b->0 > a->0 ==> r == 1);
            assert(a is Some && !(b is Some && b->0 > a->0) && a->0 == 0 ==> r == 2);
            assert(r == 3 ==> a is None || a->0 != 0);
        }

        fn test_fails(a: Option<u8>, b: Option<u8>) {
            let mut c: u64 = 0;
            let r = match a {
                Some(x) if let Some(y) = tick(&mut c, b) && y > x => 1u8,
                _ => 3,
            };
            assert(c == 1); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file_with_options! {
    #[test] if_let_guard_spec ["--edition 2024"] => verus_code! {
        use vstd::prelude::*;

        spec fn f(a: Option<int>, b: Option<int>) -> int {
            match a {
                Some(x) if let Some(y) = b && y > x => y,
                Some(x) if x == 0 => -1,
                Some(_) => 1,
                None => 0,
            }
        }

        proof fn t() {
            assert(f(Some(1), Some(3)) == 3);
            assert(f(Some(1), Some(0)) == 1);
            assert(f(Some(0), Some(0)) == -1);
            assert(f(Some(0), None) == -1);
            assert(f(None, Some(3)) == 0);
        }

        proof fn t_fails() {
            assert(f(Some(1), None) == 3); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file_with_options! {
    #[test] if_let_guard_moves ["--edition 2024"] => verus_code! {
        use vstd::prelude::*;

        fn first(v: &Vec<u8>) -> (r: Option<u8>)
            ensures
                v.len() > 0 ==> r == Some(v[0]),
                v.len() == 0 ==> r is None,
        {
            if v.len() > 0 { Some(v[0]) } else { None }
        }

        fn f(o: Option<Vec<u8>>) -> (r: Vec<u8>)
            ensures
                o is Some && o->0.len() > 0 && o->0[0] == 0 ==> r@ == o->0@.drop_first(),
                o is Some && !(o->0.len() > 0 && o->0[0] == 0) ==> r@ == o->0@,
                o is None ==> r@.len() == 0,
        {
            match o {
                Some(mut v) if let Some(0) = first(&v) => {
                    v.remove(0);
                    v
                }
                Some(v) => v,
                None => Vec::new(),
            }
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] if_let_guard_temporary_unsupported ["--edition 2024"] => verus_code! {
        use vstd::prelude::*;

        fn g() -> Option<u8> { None }

        fn f(b: Option<u8>) -> u8 {
            match g() {
                Some(x) if let Some(y) = b && y > x => y,
                _ => 0,
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "`if let` guards in a match on a value that is not a variable")
}

test_verify_one_file_with_options! {
    #[test] if_let_chain_or_conjunct ["--edition 2024"] => verus_code! {
        use vstd::prelude::*;

        fn f(a: Option<u8>, b: bool, c: bool) -> (r: u8)
            ensures
                (b || c) && a is Some && (a->0 > 3 || !b) ==> r == a->0,
                !((b || c) && a is Some && (a->0 > 3 || !b)) ==> r == 0,
        {
            if (b || c) && let Some(x) = a && (x > 3 || !b) { x } else { 0 }
        }

        fn g(a: Option<u8>, b: bool, c: bool) -> (r: u8)
            ensures
                c && a is Some ==> r == a->0, // FAILS
        {
            if (b || c) && let Some(x) = a && (x > 3 || !b) { x } else { 0 }
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file_with_options! {
    #[test] if_let_chain_spec_closure_else ["--edition 2024"] => verus_code! {
        use vstd::prelude::*;

        spec fn s(a: Option<int>, b: bool) -> Seq<int> {
            if b && let Some(x) = a && x > 0 { seq![x] } else { Seq::new(2, |i: int| i + 10) }
        }

        proof fn t() {
            assert(s(Some(5), true) =~= seq![5]);
            assert(s(Some(5), false)[1] == 11);
            assert(s(Some(-5), true).len() == 2);
            assert(s(None, true)[0] == 10);
        }

        proof fn t_fails() {
            assert(s(None, true)[0] == 11); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file_with_options! {
    #[test] if_let_chain_value_in_loop ["--edition 2024"] => verus_code! {
        use vstd::prelude::*;

        fn sum_small(v: &[Option<u8>]) -> (r: u64)
            requires
                v.len() < 1000,
            ensures
                r <= 10 * v.len(),
        {
            let mut i: usize = 0;
            let mut r: u64 = 0;
            while i < v.len()
                invariant
                    i <= v.len() < 1000,
                    r <= 10 * i,
                decreases v.len() - i,
            {
                let add: u64 = if let Some(x) = v[i] && x <= 10 { x as u64 } else { 0 };
                r = r + add;
                i = i + 1;
            }
            r
        }

        fn sum_small_fails(v: &[Option<u8>]) -> (r: u64)
            requires
                v.len() < 1000,
            ensures
                r <= 9 * v.len(),
        {
            let mut i: usize = 0;
            let mut r: u64 = 0;
            while i < v.len()
                invariant
                    i <= v.len() < 1000,
                    r <= 9 * i, // FAILS
                decreases v.len() - i,
            {
                let add: u64 = if let Some(x) = v[i] && x <= 10 { x as u64 } else { 0 };
                r = r + add;
                i = i + 1;
            }
            r
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file_with_options! {
    #[test] if_let_chain_proof_else_with_loop ["--edition 2024"] => verus_code! {
        use vstd::prelude::*;

        proof fn f(a: Option<int>, b: bool) -> (r: int)
            ensures
                b && a is Some && a->0 > 0 ==> r == a->0,
                !(b && a is Some && a->0 > 0) ==> r == 3,
        {
            if b && let Some(x) = a && x > 0 {
                x
            } else {
                let mut i: int = 0;
                while i < 3
                    invariant
                        i <= 3,
                    decreases 3 - i,
                {
                    i = i + 1;
                }
                i
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "`let` chains in ghost code whose `else` branch contains loops")
}

test_verify_one_file_with_options! {
    #[test] let_chain_exec_closure_and_field_scrutinee ["--edition 2024"] => verus_code! {
        use vstd::prelude::*;

        struct S {
            v: Option<u8>,
            w: Option<u8>,
        }

        fn f(s: &S) -> (r: u8)
            ensures
                s.v is Some && s.w is Some && s.w->0 > s.v->0 ==> r == s.w->0,
                s.v is Some && !(s.w is Some && s.w->0 > s.v->0) ==> r == 1,
                s.v is None ==> r == 0,
        {
            match s.v {
                Some(x) if let Some(y) = s.w && y > x => y,
                Some(_) => 1,
                None => 0,
            }
        }

        fn g(a: Option<u8>) -> (r: u8)
            ensures
                a is Some && a->0 > 3 ==> r == a->0,
                !(a is Some && a->0 > 3) ==> r == 0,
        {
            let c = |b: bool| -> (r: u8)
                ensures
                    b && a is Some && a->0 > 3 ==> r == a->0,
                    !(b && a is Some && a->0 > 3) ==> r == 0,
                { if b && let Some(x) = a && x > 3 { x } else { 0 } };
            c(true)
        }

        fn g_fails(a: Option<u8>) -> (r: u8)
            ensures
                r == 0, // FAILS
        {
            let c = |b: bool| -> (r: u8)
                ensures
                    b && a is Some && a->0 > 3 ==> r == a->0,
                    !(b && a is Some && a->0 > 3) ==> r == 0,
                { if b && let Some(x) = a && x > 3 { x } else { 0 } };
            c(true)
        }
    } => Err(err) => assert_one_fails(err)
}
