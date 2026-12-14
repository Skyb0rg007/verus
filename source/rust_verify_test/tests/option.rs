#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

test_verify_one_file! {
    #[test] test_unwrap_expect verus_code! {
        use vstd::prelude::*;

        struct Err {
            error_code: int,
        }

        proof fn test_option() {
            let ok_option = Option::<i8>::Some(1);
            assert(ok_option is Some);
            assert(ok_option.unwrap() == 1);
            let ok_option2 = Option::<i8>::Some(1);
            assert(ok_option2 is Some);
            assert(ok_option2.expect("option was built with Some") == 1);
            let none_option = Option::<i8>::None;
            assert(none_option is None);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_ok_or_else verus_code! {
        use vstd::prelude::*;

        fn test_ok_or_else_some() {
            let opt= Some(42);
            let res: Result<u32, u32> = opt.ok_or_else(|| 0);
            assert(res == Ok::<u32, u32>(42));
        }

        fn test_ok_or_else_none() {
            let opt: Option<u32> = None;
            let res: Result<u32, u32> = opt.ok_or_else(|| -> (r: u32)
                ensures r == 99
            { 99 });
            assert(res == Err::<u32, u32>(99));
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_unwrap_or_default verus_code! {
        use vstd::prelude::*;

        fn test_unwrap_or_default_some() {
            let opt: Option<u32> = Some(42);
            let val: u32 = opt.unwrap_or_default();
            assert(val == 42);
        }

        fn test_unwrap_or_default_none() {
            let opt: Option<u32> = None;
            let val: u32 = opt.unwrap_or_default();
            assert(val == 0);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_and_then verus_code! {
        use vstd::prelude::*;

        fn test_and_then_some() {
            let opt: Option<u32> = Some(2);
            let res: Option<u32> = opt.and_then(|x: u32| -> (r: Option<u32>)
                requires x < 1000
                ensures r.is_some() && r.unwrap() == x + 1
            { Some(x + 1) });
            assert(res.is_some());
        }

        fn test_and_then_none() {
            let opt: Option<u32> = None;
            let res: Option<u32> = opt.and_then(|x: u32| -> (r: Option<u32>)
                requires x < 1000
                ensures r.is_some() && r.unwrap() == x + 1
            { Some(x + 1) });
            assert(res.is_none());
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_cloned verus_code! {
        use vstd::prelude::*;

        fn test_cloned() {
            let val: u32 = 42;
            let opt: Option<&u32> = Some(&val);
            let res: Option<u32> = opt.cloned();
            assert(res == Some(42u32));
        }

        fn test_cloned_none() {
            let opt: Option<&u32> = None;
            let res: Option<u32> = opt.cloned();
            assert(res.is_none());
        }

        fn clone_from_transitions() {
            let mut dest: Option<u64> = None;
            dest.clone_from(&None);
            assert(dest == None::<u64>);
            dest.clone_from(&Some(7));
            assert(dest == Some(7u64));
            dest.clone_from(&Some(9));
            assert(dest == Some(9u64));
            dest.clone_from(&None);
            assert(dest == None::<u64>);
        }

        fn clone_from_nested_vec_box() {
            let source: Option<Vec<Box<u64>>> = Some(vec![Box::new(7)]);
            let mut dest: Option<Vec<Box<u64>>> = Some(vec![Box::new(1), Box::new(2)]);
            dest.clone_from(&source);
            let v = dest.unwrap();
            assert(v@.len() == 1);
            assert(*v@[0] == 7);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] clone_from_uses_previous_destination verus_code! {
        use vstd::prelude::*;

        pub struct Toggle { pub bit: bool }
        impl Clone for Toggle {
            fn clone(&self) -> (result: Self)
                ensures result.bit == self.bit,
            {
                Toggle { bit: self.bit }
            }

            fn clone_from(&mut self, source: &Self)
                ensures final(self).bit == (old(self).bit != source.bit),
            {
                self.bit = self.bit != source.bit;
            }
        }

        // When the override would flip the bit, only the copy branch allows the source.
        proof fn cloned_from_allows_copy(source: Toggle, previous: Toggle)
            requires previous.bit,
            ensures
                cloned_from(source, previous, source),
                !strictly_cloned_from(source, previous, source),
        {}

        fn option() {
            let source = Some(Toggle { bit: true });
            let mut dest = Some(Toggle { bit: true });
            dest.clone_from(&source);
            assert(!dest.unwrap().bit);
            dest.clone_from(&source);
            assert(dest.unwrap().bit);

            let mut fresh: Option<Toggle> = None;
            fresh.clone_from(&source);
            assert(fresh.unwrap().bit);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_copied verus_code! {
        use vstd::prelude::*;

        fn test() {
            let val: u32 = 42;
            let some = Some(&val).copied();
            assert(some == Some(42u32));
            let none: Option<&u32> = None;
            let none = none.copied();
            assert(none.is_none());
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_unwrap_or_else verus_code! {
        use vstd::prelude::*;

        fn test_unwrap_or_else_some() {
            let opt: Option<u32> = Some(42);
            let val: u32 = opt.unwrap_or_else(|| 0);
            assert(val == 42);
        }

        fn test_unwrap_or_else_none() {
            let opt: Option<u32> = None;
            let val: u32 = opt.unwrap_or_else(|| -> (r: u32)
                ensures r == 99
            { 99 });
            assert(val == 99);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_bool_then verus_code! {
        use vstd::prelude::*;

        fn test_then_true() {
            let res: Option<u32> = true.then(|| -> (r: u32) ensures r == 7 { 7 });
            assert(res is Some);
            assert(res->Some_0 == 7);
        }

        fn test_then_false(x: u32) {
            let res: Option<u32> = false.then(|| -> (r: u32)
                requires x < 10
                ensures r == x
            { x });
            assert(res is None);
        }

        fn test_then_conditional(b: bool, x: u32)
            requires b ==> x < 10,
        {
            let res: Option<u32> = b.then(|| -> (r: u32)
                requires x < 10
                ensures r == x
            { x });
            assert(b ==> res is Some);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_bool_then_requires_not_satisfied verus_code! {
        use vstd::prelude::*;

        fn test(x: u32) {
            let res: Option<u32> = true.then(|| -> (r: u32)
                requires x < 10
                ensures r == x
            { x }); // FAILS
        }
    } => Err(e) => assert_one_fails(e)
}

test_verify_one_file! {
    #[test] test_bool_then_vacuous_closure verus_code! {
        use vstd::prelude::*;

        fn exploit() {
            let f = || -> (z: u8)
                requires false,
                ensures false,
            { 0u8 };
            let o: Option<u8> = true.then(f); // FAILS
            assert(false);
        }
    } => Err(e) => assert_one_fails(e)
}

test_verify_one_file! {
    #[test] test_map_or_is_some_and_is_none_or verus_code! {
        use vstd::prelude::*;

        fn map_or(a: Option<u8>) -> (r: u8)
            ensures
                a is None ==> r == 0,
                a is Some ==> r == a->0,
        {
            a.map_or(0, |x: u8| -> (y: u8) ensures y == x { x })
        }

        fn map_or_plain(a: Option<u8>) -> u8 {
            a.map_or(0, |x: u8| x)
        }

        fn map_or_else(a: Option<u8>) -> (r: u16)
            ensures
                a is None ==> r == 7,
                a is Some ==> r == a->0 as u16 + 1,
        {
            a.map_or_else(|| -> (y: u16) ensures y == 7 { 7 }, |x: u8| -> (y: u16)
                ensures y == x as u16 + 1
            { x as u16 + 1 })
        }

        fn is_none_or(a: Option<u8>) -> (r: bool)
            ensures r == (a is None || a->0 == 0),
        {
            a.is_none_or(|x: u8| -> (b: bool) ensures b == (x == 0) { x == 0 })
        }

        fn is_some_and(a: Option<u8>) -> (r: bool)
            ensures r == (a is Some && a->0 == 0),
        {
            a.is_some_and(|x: u8| -> (b: bool) ensures b == (x == 0) { x == 0 })
        }

        fn requires_passed(a: Option<u8>)
            requires a is Some ==> a->0 < 10,
        {
            let r = a.map_or(0, |x: u8| -> (y: u8)
                requires x < 10
                ensures y == x + 1
            { x + 1 });
            assert(a is Some ==> r == a->0 + 1);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_map_or_is_some_and_is_none_or_fails verus_code! {
        use vstd::prelude::*;

        fn map_or_default(a: Option<u8>) {
            let r = a.map_or(0, |x: u8| -> (y: u8) ensures y == x { x });
            assert(r == 0); // FAILS
        }

        fn is_none_or_none_false() {
            let a: Option<u8> = None;
            let r = a.is_none_or(|x: u8| -> (b: bool) ensures b == (x == 0) { x == 0 });
            assert(!r); // FAILS
        }

        fn is_some_and_none_true() {
            let a: Option<u8> = None;
            let r = a.is_some_and(|x: u8| -> (b: bool) ensures b == (x == 0) { x == 0 });
            assert(r); // FAILS
        }

        fn map_or_requires(a: Option<u8>) {
            let r = a.map_or(0, |x: u8| -> (y: u8) requires x < 10 { x + 1 }); // FAILS
        }

        fn map_or_else_default(a: Option<u8>)
            requires a is None,
        {
            let r = a.map_or_else(|| -> (y: u8) ensures y == 7 { 7 }, |x: u8| x);
            assert(r == 0); // FAILS
        }
    } => Err(err) => assert_fails(err, 5)
}

test_verify_one_file! {
    #[test] test_bool_then_some verus_code! {
        use vstd::prelude::*;

        fn then_some(b: bool) -> (r: Option<u8>)
            ensures r == (if b { Some(1u8) } else { None }),
        {
            b.then_some(1)
        }

        fn then_some_in_spec(b: bool) {
            let r = b.then_some(3u8);
            assert(r == b.then_some(3u8));
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_bool_then_some_fails verus_code! {
        use vstd::prelude::*;

        fn then_some_false() {
            let r = false.then_some(1u8);
            assert(r is Some); // FAILS
        }

        fn then_some_true() {
            let r = true.then_some(1u8);
            assert(r == Some(2u8)); // FAILS
        }
    } => Err(err) => assert_fails(err, 2)
}
