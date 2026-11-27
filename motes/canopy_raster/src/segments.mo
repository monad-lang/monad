/// List joining, as a handful of arities.
///
/// `init`'s `List` offers `append` (two lists) and no variadic join, so a shape that
/// is naturally "these ten pieces in this order" would otherwise be a nest of ten
/// `List.append`s -- which is both unreadable and, in the first version written here,
/// a paren-counting exercise that produced a genuine parse error. One def per arity
/// keeps the shape code legible.
pub def join2 (a : List A) (b : List A) : List A := List.append a b

pub def join3 (a : List A) (b : List A) (c : List A) : List A :=
    List.append a (List.append b c)

pub def join8 (a : List A) (b : List A) (c : List A) (d : List A) (e : List A) (f : List A)
    (g : List A) (h : List A) (i : List A) (j : List A) : List A :=
    List.append a (List.append b (List.append c (List.append d (List.append e
        (List.append f (List.append g (List.append h (List.append i j))))))))
