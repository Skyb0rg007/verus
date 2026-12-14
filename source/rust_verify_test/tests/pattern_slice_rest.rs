#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

test_verify_one_file! {
    #[test] slice_rest_shr_ref verus_code! {
        use vstd::prelude::*;

        fn test(a: &[u64]) {
            match a {
                [] => {
                    assert(a.len() == 0);
                }
                [x] => {
                    assert(a.len() == 1 && a[0] == x);
                }
                [0, ..] => {
                    assert(a.len() >= 2 && a[0] == 0);
                }
                [x, .., 7] => {
                    assert(a.len() >= 2 && a[0] == x && x != 0 && a[a.len() - 1] == 7);
                }
                [.., y, z] => {
                    assert(a.len() >= 2 && a[a.len() - 2] == y && a[a.len() - 1] == z);
                    assert(a[0] != 0 && z != 7);
                }
            }
        }

        fn test_fails1(a: &[u64]) {
            match a {
                [0, ..] => {
                    assert(a.len() >= 2); // FAILS
                }
                _ => {}
            }
        }

        fn test_fails2(a: &[u64]) {
            match a {
                [x, .., 7] => {
                    assert(a.len() >= 3); // FAILS
                }
                _ => {}
            }
        }

        fn test_fails3(a: &[u64]) {
            match a {
                [.., y, z] => {
                    assert(a[0] == y); // FAILS
                }
                _ => {}
            }
        }
    } => Err(err) => assert_fails(err, 3)
}

test_verify_one_file! {
    #[test] slice_rest_bindings verus_code! {
        use vstd::prelude::*;

        fn test(a: &[u64]) {
            match a {
                [first, rest @ .., last] => {
                    assert(a.len() >= 2);
                    assert(first == a[0]);
                    assert(last == a[a.len() - 1]);
                    assert(rest@ == a@.subrange(1, a.len() - 1));
                    assert(rest.len() == a.len() - 2);
                }
                [name @ ..] => {
                    assert(a.len() <= 1);
                    assert(name@ == a@);
                }
            }
        }

        fn test2(a: &[u8]) -> (r: usize)
            ensures
                a.len() > 0 && a[a.len() - 1] == 0 ==> r == a.len() - 1,
                !(a.len() > 0 && a[a.len() - 1] == 0) ==> r == a.len(),
        {
            match a {
                [name @ .., 0] => {
                    assert(name@ =~= a@.drop_last());
                    name.len()
                }
                _ => a.len(),
            }
        }

        fn test3(a: &[u8]) {
            if let [x, y, tail @ ..] = a {
                assert(tail@ == a@.subrange(2, a.len() as int));
                assert(tail.len() + 2 == a.len());
                assert(*x == a[0] && *y == a[1]);
            } else {
                assert(a.len() < 2);
            }
        }

        fn test_fails(a: &[u64]) {
            match a {
                [first, rest @ .., last] => {
                    assert(rest@ == a@.subrange(1, a.len() as int)); // FAILS
                }
                _ => {}
            }
        }

        fn test2_fails(a: &[u8]) -> (r: usize)
            ensures
                r < a.len(), // FAILS
        {
            match a {
                [name @ .., 0] => name.len(),
                _ => a.len(),
            }
        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file! {
    #[test] slice_rest_recursive verus_code! {
        use vstd::prelude::*;

        spec fn sum(s: Seq<u8>) -> int
            decreases s.len(),
        {
            if s.len() == 0 { 0 } else { s[0] + sum(s.drop_first()) }
        }

        fn count_zeros(a: &[u8]) -> (r: usize)
            ensures
                r <= a.len(),
            decreases a.len(),
        {
            match a {
                [] => 0,
                [0, rest @ ..] => {
                    assert(rest.len() == a.len() - 1);
                    1 + count_zeros(rest)
                }
                [_, rest @ ..] => count_zeros(rest),
            }
        }

        fn count_zeros_fails(a: &[u8]) -> (r: usize)
            ensures
                r < a.len(), // FAILS
            decreases a.len(),
        {
            match a {
                [] => 0,
                [0, rest @ ..] => 1 + count_zeros_fails(rest),
                [_, rest @ ..] => count_zeros_fails(rest),
            }
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] array_rest verus_code! {
        use vstd::prelude::*;

        fn test(a: [u64; 5]) {
            let [x, .., y] = a;
            assert(x == a[0] && y == a[4]);
            let [first, rest @ ..] = a;
            assert(first == a[0]);
            assert(rest@ == a@.subrange(1, 5));
            let [p @ .., q, r] = a;
            assert(p@ == a@.subrange(0, 3));
            assert(q == a[3] && r == a[4]);
            match a {
                [0, mid @ .., 0] => {
                    assert(mid@.len() == 3);
                    assert(mid[0] == a[1]);
                }
                _ => {}
            }
        }

        fn test_ref(a: &[u64; 4]) {
            let [x, rest @ ..] = a;
            assert(*x == a[0]);
            assert(rest@ == a@.subrange(1, 4));
        }

        fn test_fails(a: [u64; 5]) {
            let [x, .., y] = a;
            assert(x == y); // FAILS
        }

        fn test_fails2(a: [u64; 5]) {
            let [first, rest @ ..] = a;
            assert(rest[0] == a[0]); // FAILS
        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file! {
    #[test] slice_rest_mut_elements verus_code! {
        use vstd::prelude::*;

        fn test(a: &mut [u64])
            requires
                old(a).len() >= 2,
            ensures
                final(a).len() == old(a).len(),
                final(a)[0] == 10,
                final(a)[final(a).len() - 1] == 20,
                forall|i: int| 1 <= i < final(a).len() - 1 ==> final(a)[i] == old(a)[i],
        {
            match a {
                [x, .., z] => {
                    *x = 10;
                    *z = 20;
                }
                _ => {}
            }
        }

        fn test_fails(a: &mut [u64])
            requires
                old(a).len() >= 2,
            ensures
                final(a)[0] == 20, // FAILS
        {
            match a {
                [x, .., z] => {
                    *x = 10;
                    *z = 20;
                }
                _ => {}
            }
        }

        fn test_array(a: &mut [u64; 3])
            ensures
                final(a)@ == seq![1u64, old(a)[1], 3],
        {
            let [x, .., z] = a;
            *x = 1;
            *z = 3;
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] slice_rest_mut_rest_unsupported verus_code! {
        use vstd::prelude::*;

        fn test(a: &mut [u64]) {
            match a {
                [x, rest @ ..] => {
                    *x = 1;
                }
                _ => {}
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "a mutable reference to the rest of a slice pattern")
}

test_verify_one_file! {
    #[test] slice_rest_spec verus_code! {
        use vstd::prelude::*;

        spec fn last_or(a: &[u64], d: u64) -> u64 {
            match a {
                [.., z] => *z,
                [] => d,
            }
        }

        spec fn tail_len(a: &[u64]) -> int {
            match a {
                [_, rest @ ..] => rest@.len() as int,
                [] => -1,
            }
        }

        proof fn t(a: &[u64]) {
            assert(a.len() > 0 ==> last_or(a, 5) == a[a.len() - 1]);
            assert(a.len() == 0 ==> last_or(a, 5) == 5);
            assert(a.len() > 0 ==> tail_len(a) == a.len() - 1);
        }

        proof fn t_fails(a: &[u64]) {
            assert(last_or(a, 5) == 5); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] array_rest_move verus_code! {
        use vstd::prelude::*;

        struct X { v: u64 }

        fn test(a: [X; 3]) -> (r: X)
            ensures
                r.v == a[0].v,
        {
            let [x, ..] = a;
            x
        }

        fn test2(a: [X; 3]) -> (r: [X; 2])
            ensures
                r@ == a@.subrange(1, 3),
        {
            let [_, rest @ ..] = a;
            rest
        }

        fn test2_fails(a: [X; 3]) -> (r: [X; 2])
            ensures
                r@ == a@.subrange(0, 2), // FAILS
        {
            let [_, rest @ ..] = a;
            rest
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] slice_rest_nested verus_code! {
        use vstd::prelude::*;

        fn first_last(a: &[u64]) -> (r: Option<(u64, u64)>)
            ensures
                a.len() >= 2 ==> r == Some((a[0], a[a.len() - 1])),
                a.len() < 2 ==> r is None,
        {
            let [first, .., last] = a else {
                return None;
            };
            Some((*first, *last))
        }

        fn test(o: Option<&[u64]>) -> (r: u64)
            ensures
                o is Some && o->0.len() > 0 && o->0[0] == 3 ==> r == 3,
        {
            match o {
                Some([3, rest @ ..]) => {
                    assert(rest@ == o->0@.drop_first());
                    3
                }
                Some([.., z]) => *z,
                _ => 0,
            }
        }

        fn test_fails(o: Option<&[u64]>) {
            match o {
                Some([3, rest @ ..]) => {
                    assert(rest.len() > 0); // FAILS
                }
                _ => {}
            }
        }
    } => Err(err) => assert_one_fails(err)
}
