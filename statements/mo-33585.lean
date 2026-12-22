import Mathlib

/-! # dg objects: Z-graded vs. Z/2Z-graded
https://mathoverflow.net/questions/33585

Unrolling a parity-graded dg category (in particular a one-object dg algebra).
The homogeneous Hom spaces are submodules of the original total Hom space;
in the unrolling they are separate copies indexed by the integer degree, not
an internal direct sum inside that original space.
-/
namespace OMA.S_mo_33585

structure Ops (k : Type*) [Field k] (O : Type*) (H : O → O → Type*)
    [∀ a b, AddCommGroup (H a b)] [∀ a b, Module k (H a b)] where
  comp : ∀ {a b c}, H b c →ₗ[k] H a b →ₗ[k] H a c
  id : ∀ a, H a a
  d : ∀ {a b}, H a b →ₗ[k] H a b
  assoc : ∀ {a b c e} (z : H c e) (y : H b c) (x : H a b), comp (comp z y) x = comp z (comp y x)
  left_id : ∀ {a b} (x : H a b), comp (id b) x = x
  right_id : ∀ {a b} (x : H a b), comp x (id a) = x
  sq : ∀ {a b} (x : H a b), d (d x) = 0

structure Graded {k : Type*} [Field k] {O : Type*} {H : O → O → Type*}
    [∀ a b, AddCommGroup (H a b)] [∀ a b, Module k (H a b)] (T : Ops k O H)
    (I : Type*) [Add I] [Zero I] [One I] (par : I → ZMod 2) where
  piece : ∀ a b, I → Submodule k (H a b)
  unit_mem : ∀ a, T.id a ∈ piece a a 0
  mul_mem : ∀ {a b c i j} {y : H b c} {x : H a b}, y ∈ piece b c i → x ∈ piece a b j → T.comp y x ∈ piece a c (i+j)
  d_mem : ∀ {a b i} {x : H a b}, x ∈ piece a b i → T.d x ∈ piece a b (i+1)
  leib : ∀ {a b c i} {y : H b c} (x : H a b), y ∈ piece b c i → T.d (T.comp y x) = T.comp (T.d y) x + (if par i = 0 then (1:k) else -1) • T.comp y (T.d x)

theorem main : ∀ {k : Type*} [Field k] {O : Type*} {H : O → O → Type*}
    [∀ a b, AddCommGroup (H a b)] [∀ a b, Module k (H a b)] (T : Ops k O H)
    (A : Graded T (ZMod 2) id), ∃ B : Graded T ℤ (fun n => (n : ZMod 2)),
    ∀ a b n, B.piece a b n = A.piece a b (n : ZMod 2) := by sorry
end OMA.S_mo_33585
