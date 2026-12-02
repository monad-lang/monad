/// A three-way comparison result.
///
/// The kernel needs a total order on `Name` (environment lookup, and the
/// canonical ordering a later hash map will key on) and a three-way answer
/// from conversion checking, which is NOT a `Bool`: see
/// `kernel/conv.mo`'s header for why "I could not decide" must stay
/// distinguishable from "these are not equal".

pub type Ordering {
    ordering_lt,
    ordering_eq,
    ordering_gt,
}

/// `Ordering` is three nullary constructors, so a duplicate is the same value.
pub instance Copy Ordering {
    def copy (o : Ordering) : Pair Ordering Ordering := Pair.pair o o
}

pub def Ordering.to_i64 (o : Ordering) : I64 :=
    match o {
        ordering_lt => -1i64,
        ordering_eq => 0i64,
        ordering_gt => 1i64,
    }

/// Flip the direction: `lt` <-> `gt`, `eq` unchanged. Used by the
/// descending walks (a name comparison that recurses into the prefix has to
/// un-flip on the way back out).
pub def Ordering.flip (o : Ordering) : Ordering :=
    match o {
        ordering_lt => ordering_gt,
        ordering_gt => ordering_lt,
        ordering_eq => ordering_eq,
    }

pub def Ordering.is_eq (o : Ordering) : Bool :=
    match o {
        ordering_eq => true,
        _ => false,
    }
