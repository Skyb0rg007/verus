#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

test_verify_one_file_with_options! {
    #[test] basic_coerce_and_call ["vstd"] => verus_code! {
        fn llama(x: u8) -> (b: bool)
            requires x == 4 || x == 7,
            ensures b == (x == 4)
        {
            x == 4
        }

        fn test() {
            let p: fn(u8) -> bool = llama;
            let b = p(4);
            assert(b);
            let b = p(7);
            assert(!b);

            assert(forall |x| (x == 4 || x == 7) ==> call_requires(p, (x,)));
            assert(forall |x, y| call_ensures(p, (x,), y) ==> x == 4 ==> y);
            assert(forall |x, y| call_ensures(p, (x,), y) ==> x == 7 ==> !y);
        }

        fn test_as() {
            let p = llama as fn(u8) -> bool;
            let b = p(4);
            assert(b);
        }

        fn call_it(p: fn(u8) -> bool) -> (b: bool)
            requires
                call_requires(p, (4,)),
                forall |y| call_ensures(p, (4,), y) ==> y,
            ensures b
        {
            p(4)
        }

        fn test_pass() {
            let b = call_it(llama);
            assert(b);
        }

        fn call_opt(p: Option<fn(u8) -> bool>) -> (b: bool)
            requires
                p matches Some(f) ==> call_requires(f, (7,)),
        {
            match p {
                Some(f) => f(7),
                None => false,
            }
        }

        fn test_opt() {
            call_opt(None);
            call_opt(Some(llama as fn(u8) -> bool));
        }

        struct Callbacks {
            cmp: fn(u8, u8) -> bool,
        }

        fn lt(a: u8, b: u8) -> (r: bool)
            ensures r == (a < b)
        {
            a < b
        }

        fn use_struct(c: &Callbacks) -> (r: bool)
            requires forall |a, b| call_requires(c.cmp, (a, b)),
        {
            (c.cmp)(1, 2)
        }

        fn test_struct() {
            let c = Callbacks { cmp: lt };
            let r = use_struct(&c);
            let s = (c.cmp)(1, 2);
            assert(s);
        }

        fn no_spec(x: u8) -> u8 {
            x
        }

        fn test_no_spec() {
            let p: fn(u8) -> u8 = no_spec;
            let y = p(3);
            assert(call_requires(p, (5,)));
        }

        fn test_generic_bound<F: Fn(u8) -> bool>(f: F) -> (b: bool)
            requires call_requires(f, (4,)), forall |y| call_ensures(f, (4,), y) ==> y,
            ensures b
        {
            f(4)
        }

        fn test_ptr_as_fn() {
            let p: fn(u8) -> bool = llama;
            let b = test_generic_bound(p);
            assert(b);
        }

        fn test_spec_eq() {
            let p: fn(u8) -> bool = llama;
            let q = p;
            assert(p == q);
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] call_without_requires ["vstd"] => verus_code! {
        fn llama(x: u8) -> (b: bool)
            requires x == 4 || x == 7,
            ensures b == (x == 4)
        {
            x == 4
        }

        fn test1() {
            let p: fn(u8) -> bool = llama;
            p(5); // FAILS
        }

        fn test2(p: fn(u8) -> bool) {
            p(4); // FAILS
        }

        fn call_it(p: fn(u8) -> bool)
            requires call_requires(p, (4,)),
        {
            p(5); // FAILS
        }
    } => Err(err) => assert_fails(err, 3)
}

test_verify_one_file_with_options! {
    #[test] assume_more_than_ensures ["vstd"] => verus_code! {
        fn llama(x: u8) -> (b: bool)
            requires x == 4 || x == 7,
            ensures b == (x == 4)
        {
            x == 4
        }

        fn weak(x: u8) -> (b: bool)
            ensures x == 4 ==> b
        {
            true
        }

        fn test1() {
            let p: fn(u8) -> bool = llama;
            let b = p(7);
            assert(b); // FAILS
        }

        fn test2(p: fn(u8) -> bool)
            requires forall |x| call_requires(p, (x,)),
        {
            let b = p(4);
            assert(b); // FAILS
        }

        fn test3() {
            let p: fn(u8) -> bool = weak;
            let b = p(5);
            assert(!b); // FAILS
        }

        fn call_it(p: fn(u8) -> bool)
            requires
                forall |x| call_requires(p, (x,)),
                forall |x, y| call_ensures(p, (x,), y) ==> y,
        {
        }

        fn test4() {
            call_it(weak); // FAILS
        }

        fn test5() {
            let p: fn(u8) -> bool = weak;
            assert(forall |x, y| call_ensures(p, (x,), y) ==> y); // FAILS
        }
    } => Err(err) => assert_fails(err, 5)
}

test_verify_one_file_with_options! {
    #[test] stronger_requires_weaker_args ["vstd"] => verus_code! {
        fn strict(x: u8) -> u8
            requires x < 10,
        {
            x
        }

        fn call_any(p: fn(u8) -> u8)
            requires forall |x: u8| x < 100 ==> call_requires(p, (x,)),
        {
            p(50);
        }

        fn test1() {
            call_any(strict); // FAILS
        }

        fn test2() {
            let p: fn(u8) -> u8 = strict;
            p(50); // FAILS
        }

        fn test3() {
            let p: fn(u8) -> u8 = strict;
            assert(call_requires(p, (50,))); // FAILS
        }
    } => Err(err) => assert_fails(err, 3)
}

test_verify_one_file_with_options! {
    #[test] exec_eq_rejected ["vstd"] => verus_code! {
        fn f(x: u8) -> u8 { x }
        fn g(x: u8) -> u8 { x }

        fn test() {
            let p: fn(u8) -> u8 = f;
            let q: fn(u8) -> u8 = g;
            let b = p == q;
        }
    } => Err(err) => assert_vir_error_msg(err, "Verus does not currently support applying binary operator Eq")
}

test_verify_one_file_with_options! {
    #[test] cast_to_usize_rejected ["vstd"] => verus_code! {
        fn f(x: u8) -> u8 { x }

        fn test() {
            let p: fn(u8) -> u8 = f;
            let a = p as usize;
        }
    } => Err(err) => assert_vir_error_msg(err, "Verus does not currently support this cast")
}

test_verify_one_file_with_options! {
    #[test] knot_rejected ["vstd"] => verus_code! {
        struct S {
            p: fn(S) -> bool,
        }

        fn f(s: S) -> bool
            requires !call_requires(s.p, (s,)),
        {
            true
        }

        fn test() {
            let s = S { p: f };
        }
    } => Err(err) => assert_vir_error_msg(err, "a function coerced to a function pointer must not depend")
}

test_verify_one_file_with_options! {
    #[test] knot_through_spec_fn_rejected ["vstd"] => verus_code! {
        #[verifier::prophetic]
        spec fn sp(p: fn(u8) -> bool, x: u8) -> bool {
            !call_requires(p, (x,))
        }

        spec fn get() -> fn(u8) -> bool {
            f
        }

        fn f(x: u8) -> bool
            requires sp(get(), x),
        {
            true
        }
    } => Err(err) => assert_vir_error_msg(err, "cyclic dependency in the requires/ensures of function")
}

test_verify_one_file_with_options! {
    #[test] knot_through_spec_fn_value_rejected ["vstd"] => verus_code! {
        spec fn get() -> fn(u8) -> bool {
            f
        }

        fn f(x: u8) -> bool
            requires !call_requires(get(), (x,)),
        {
            true
        }
    } => Err(err) => assert_vir_error_msg(err, "a function coerced to a function pointer must not depend")
}

test_verify_one_file_with_options! {
    #[test] knot_through_generic_rejected ["vstd"] => verus_code! {
        #[verifier::prophetic]
        spec fn gsp<F: Fn(u8) -> bool>(f: F) -> bool {
            call_requires(f, (0,))
        }

        fn f(p: fn(u8) -> bool, x: u8) -> bool
            requires gsp(p),
        {
            true
        }

        fn test() {
            let q: fn(fn(u8) -> bool, u8) -> bool = f;
        }
    } => Err(err) => assert_vir_error_msg(err, "a function coerced to a function pointer must not depend")
}

test_verify_one_file_with_options! {
    #[test] reify_caller_of_pointer_rejected ["vstd"] => verus_code! {
        fn g(p: fn(u8) -> u8) -> u8
            requires forall |x| call_requires(p, (x,)),
        {
            p(0)
        }

        fn h(x: u8) -> u8 {
            x
        }

        fn f(x: u8) -> u8 {
            g(h)
        }

        fn test() {
            let q: fn(u8) -> u8 = f;
        }
    } => Err(err) => assert_vir_error_msg(err, "a function coerced to a function pointer must not depend")
}

test_verify_one_file_with_options! {
    #[test] recursion_through_pointer_rejected ["vstd"] => verus_code! {
        fn f(x: u8) -> u8 {
            let p: fn(u8) -> u8 = f;
            p(x)
        }
    } => Err(err) => assert_vir_error_msg(err, "a function coerced to a function pointer must not depend")
}

test_verify_one_file_with_options! {
    #[test] reify_generic_rejected ["vstd"] => verus_code! {
        fn id<T>(x: T) -> T { x }

        fn test() {
            let p: fn(u8) -> u8 = id;
        }
    } => Err(err) => assert_vir_error_msg(err, "Verus does not yet support coercing a generic function")
}

test_verify_one_file_with_options! {
    #[test] reify_trait_method_rejected ["vstd"] => verus_code! {
        trait T {
            fn m(x: u8) -> u8;
        }
        struct S;
        impl T for S {
            fn m(x: u8) -> u8 { x }
        }

        fn test() {
            let p: fn(u8) -> u8 = <S as T>::m;
        }
    } => Err(err) => assert_vir_error_msg(err, "Verus does not yet support coercing a trait method")
}

test_verify_one_file_with_options! {
    #[test] reify_proof_fn_rejected ["vstd"] => verus_code! {
        proof fn pf(x: u8) -> u8 { x }

        fn test() {
            let p: fn(u8) -> u8 = pf;
        }
    } => Err(err) => assert_vir_error_msg(err, "only an `exec` function can be coerced to a function pointer")
}

test_verify_one_file_with_options! {
    #[test] closure_to_pointer_rejected ["vstd"] => verus_code! {
        fn test() {
            let p: fn(u8) -> u8 = |x: u8| x;
        }
    } => Err(err) => assert_vir_error_msg(err, "coercing a closure to a function pointer")
}

test_verify_one_file_with_options! {
    #[test] unsafe_pointers ["vstd"] => verus_code! {
        fn f(x: u8) -> (r: u8)
            requires x < 10,
            ensures r == x,
        {
            x
        }

        unsafe extern "C" fn g(x: u8) -> (r: u8)
            requires x < 20,
            ensures r == x,
        {
            x
        }

        fn test1() {
            let p: unsafe fn(u8) -> u8 = f;
            let r = unsafe { p(9) };
            assert(r == 9);
            let q: unsafe extern "C" fn(u8) -> u8 = g;
            let r = unsafe { q(19) };
            assert(r == 19);
        }

        fn test2() {
            let p: unsafe fn(u8) -> u8 = f;
            unsafe { p(10) }; // FAILS
        }

        fn test3() {
            let q: unsafe extern "C" fn(u8) -> u8 = g;
            let r = unsafe { q(1) };
            assert(r == 2); // FAILS
        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file_with_options! {
    #[test] pointer_to_unsafe_pointer_rejected ["vstd"] => verus_code! {
        fn f(x: u8) -> u8 { x }

        fn test() {
            let p: fn(u8) -> u8 = f;
            let q: unsafe fn(u8) -> u8 = p;
        }
    } => Err(err) => assert_vir_error_msg(err, "coercing a function pointer to an `unsafe fn` pointer")
}

test_verify_one_file_with_options! {
    #[test] mut_ref_params ["vstd"] => verus_code! {
        fn inc(x: &mut u8)
            requires *old(x) < 10,
            ensures *final(x) == *old(x) + 1,
        {
            *x = *x + 1;
        }

        fn test1() {
            let p: fn(&mut u8) = inc;
            let mut a: u8 = 1;
            p(&mut a);
            assert(a == 2);
        }

        fn test2() {
            let p: fn(&mut u8) = inc;
            let mut a: u8 = 1;
            p(&mut a);
            assert(a == 1); // FAILS
        }

        fn test3() {
            let p: fn(&mut u8) = inc;
            let mut a: u8 = 10;
            p(&mut a); // FAILS
        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file_with_options! {
    #[test] call_in_proof_rejected ["vstd"] => verus_code! {
        proof fn test(p: fn(u8) -> u8) {
            p(1);
        }
    } => Err(err) => assert_vir_error_msg(err, "to call a non-static function in ghost code, it must be a `spec_fn`")
}

test_verify_one_file_with_options! {
    #[test] ghost_in_pointer_type_rejected ["vstd"] => verus_code! {
        fn test(p: fn(Ghost<int>) -> u8) {
        }
    } => Err(err) => assert_vir_error_msg(err, "Ghost or Tracked in function pointer types")
}

test_verify_one_file_with_options! {
    #[test] option_eq_rejected ["vstd"] => verus_code! {
        fn f(x: u8) -> u8 { x }

        fn test() {
            let p: Option<fn(u8) -> u8> = Some(f);
            let b = p == None;
        }
    } => Err(err) => assert_vir_error_msg(err, "Verus does not recognize this trait bound")
}

test_verify_one_file_with_options! {
    #[test] extern_c_pointers ["vstd"] => verus_code! {
        extern "C" fn cb(x: u8) -> u8
            requires x < 10,
        {
            x
        }

        #[verifier::external_body]
        fn register(p: Option<extern "C" fn(u8) -> u8>) {
        }

        #[verifier::external_body]
        fn register_unsafe(p: Option<unsafe extern "C" fn(u8) -> u8>) {
        }

        fn test() {
            register(Some(cb));
            register(None);
            register_unsafe(None);
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] call_extern_c_pointer ["vstd"] => verus_code! {
        extern "C" fn cb(x: u8) -> (r: u8)
            requires x < 10,
            ensures r == x,
        {
            x
        }

        fn test1() {
            let p: extern "C" fn(u8) -> u8 = cb;
            let r = p(1);
            assert(r == 1);
        }

        fn test2() {
            let p: extern "C" fn(u8) -> u8 = cb;
            p(10); // FAILS
        }

        fn test3(p: extern "C" fn(u8) -> u8) {
            p(1); // FAILS
        }

        fn test4(p: unsafe extern "C" fn(u8) -> u8) {
            unsafe { p(1); } // FAILS
        }
    } => Err(err) => assert_fails(err, 3)
}

test_verify_one_file_with_options! {
    #[test] recursion_through_extern_c_pointer_rejected ["vstd"] => verus_code! {
        extern "C" fn f(x: u8) -> u8 {
            let p: extern "C" fn(u8) -> u8 = f;
            p(x)
        }
    } => Err(err) => assert_vir_error_msg(err, "a function coerced to a function pointer must not depend")
}

test_verify_one_file_with_options! {
    #[test] method_syntax ["vstd"] => verus_code! {
        use vstd::pervasive::FnWithRequiresEnsures;

        fn llama(x: u8) -> (b: bool)
            requires x == 4 || x == 7,
            ensures b == (x == 4)
        {
            x == 4
        }

        fn call_it(p: fn(u8) -> bool) -> (b: bool)
            requires
                p.requires((4,)),
                forall |y| p.ensures((4,), y) ==> y,
            ensures b
        {
            p(4)
        }

        fn test() {
            let b = call_it(llama);
            assert(b);
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] fn_ptr_requires_ensures ["vstd"] => verus_code! {
        unsafe extern "C" fn cb(x: u8) -> (r: u8)
            requires x < 20,
            ensures r == x,
        {
            x
        }

        fn call_cb(p: unsafe extern "C" fn(u8) -> u8) -> (r: u8)
            requires
                fn_ptr_requires(p, (5u8,)),
                forall |r: u8| fn_ptr_ensures(p, (5u8,), r) ==> r < 10,
            ensures r < 10
        {
            unsafe { p(5) }
        }

        fn call_opt(p: Option<unsafe extern "C" fn(u8) -> u8>)
            requires p matches Some(f) ==> forall |x: u8| x < 20 ==> fn_ptr_requires(f, (x,)),
        {
            if let Some(f) = p {
                unsafe { f(19); }
            }
        }

        fn test() {
            let r = call_cb(cb);
            assert(r < 10);
            call_opt(Some(cb));
            call_opt(None);
        }

        fn safe_too(p: fn(u8) -> u8)
            requires fn_ptr_requires(p, (1u8,)),
        {
            assert(call_requires(p, (1u8,)));
            p(1);
        }

        fn fails1(p: unsafe extern "C" fn(u8) -> u8) {
            unsafe { p(5); } // FAILS
        }

        fn fails2(p: unsafe extern "C" fn(u8) -> u8) -> (r: u8)
            requires fn_ptr_requires(p, (5u8,)),
            ensures r < 10 // FAILS
        {
            unsafe { p(5) }
        }

        fn fails3() {
            let p: unsafe extern "C" fn(u8) -> u8 = cb;
            assert(fn_ptr_requires(p, (20u8,))); // FAILS
        }

        fn call_any(p: unsafe extern "C" fn(u8) -> u8)
            requires forall |x: u8| fn_ptr_requires(p, (x,)),
        {
        }

        fn fails4() {
            call_any(cb); // FAILS
        }
    } => Err(err) => assert_fails(err, 4)
}

test_verify_one_file_with_options! {
    #[test] fn_ptr_requires_wrong_args ["vstd"] => verus_code! {
        fn test(p: unsafe extern "C" fn(u8) -> u8) {
            assert(fn_ptr_requires(p, (5u16,)));
        }
    } => Err(err) => assert_vir_error_msg(err, "must be a tuple of the function pointer's parameter types")
}

test_verify_one_file_with_options! {
    #[test] fn_ptr_requires_not_pointer ["vstd"] => verus_code! {
        fn f(x: u8) -> u8 { x }
        fn test() {
            assert(fn_ptr_requires(f, (5u8,)));
        }
    } => Err(err) => assert_vir_error_msg(err, "must be a function pointer")
}

test_verify_one_file_with_options! {
    #[test] knot_unsafe_rejected ["vstd"] => verus_code! {
        struct S {
            p: unsafe extern "C" fn(*mut S) -> bool,
        }

        unsafe extern "C" fn f(s: *mut S) -> bool
            requires forall |t: S| !fn_ptr_requires(t.p, (s,)),
        {
            true
        }

        fn test() {
            let s = S { p: f };
        }
    } => Err(err) => assert_vir_error_msg(err, "a function coerced to a function pointer must not depend")
}

test_verify_one_file_with_options! {
    #[test] self_reify_rejected ["vstd"] => verus_code! {
        fn f(x: u8) -> u8 {
            let p: fn(u8) -> u8 = f;
            x
        }
    } => Err(err) => assert_vir_error_msg(err, "cyclic dependency in the requires/ensures of function")
}

test_verify_one_file_with_options! {
    #[test] self_reify_in_requires_rejected ["vstd"] => verus_code! {
        fn f(x: u8) -> u8
            requires ({ let p: fn(u8) -> u8 = f; !call_requires(p, (x,)) }),
        {
            x
        }
    } => Err(err) => assert_vir_error_msg(err, "a function coerced to a function pointer must not depend")
}

test_verify_one_file_with_options! {
    #[test] trait_impls_for_pointer_types ["vstd"] => verus_code! {
        trait T {
            spec fn v(&self) -> int;
        }

        impl T for fn(u8) -> u8 {
            spec fn v(&self) -> int { 1 }
        }

        impl T for extern "C" fn(u8) -> u8 {
            spec fn v(&self) -> int { 2 }
        }

        impl T for unsafe fn(u8) -> u8 {
            spec fn v(&self) -> int { 3 }
        }

        fn f(x: u8) -> u8 { x }
        extern "C" fn g(x: u8) -> u8 { x }

        fn test() {
            let p: fn(u8) -> u8 = f;
            let q: extern "C" fn(u8) -> u8 = g;
            let r: unsafe fn(u8) -> u8 = f;
            assert(p.v() == 1);
            assert(q.v() == 2);
            assert(r.v() == 3);
        }

        fn test_fail() {
            let q: extern "C" fn(u8) -> u8 = g;
            assert(q.v() == 1); // FAILS
        }
    } => Err(err) => assert_fails(err, 1)
}

test_verify_one_file_with_options! {
    #[test] trait_impls_differing_in_lifetimes_rejected ["vstd"] => verus_code! {
        trait T {
            spec fn v(&self) -> int;
        }

        impl T for fn(&u8) -> u8 {
            spec fn v(&self) -> int { 1 }
        }

        impl T for fn(&'static u8) -> u8 {
            spec fn v(&self) -> int { 2 }
        }
    } => Err(err) => assert_any_vir_error_msg(err, "conflicting implementations")
}

test_verify_one_file_with_options! {
    #[test] derive_copy_clone ["vstd"] => verus_code! {
        #[derive(Clone, Copy)]
        struct S {
            p: fn(u8) -> u8,
        }

        fn f(x: u8) -> u8 { x }

        fn test() {
            let s = S { p: f };
            let t = s;
            let u = s.p;
        }
    } => Ok(())
}
