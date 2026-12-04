#![allow(unused_imports)]

use super::super::prelude::*;
use core::cell::UnsafeCell;

verus! {

/// `UnsafeCell<T>` as an opaque type: Verus knows nothing of what's in one,
/// and only `new` is specified, so verified code can't read or write its
/// contents, but a datatype with an `UnsafeCell` field (a lock and the data
/// it guards, say) can still be verified, with unverified code reaching
/// inside. [`PCell`](crate::cell::PCell) is the verified way to use one.
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub struct ExUnsafeCell<T: ?Sized>(UnsafeCell<T>);

pub assume_specification<T>[ UnsafeCell::<T>::new ](value: T) -> UnsafeCell<T>
;

} // verus!
