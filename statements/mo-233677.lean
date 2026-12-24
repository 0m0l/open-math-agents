import Mathlib.Init

/-!
Over F₂ the group H^{1,2}(Spec F₂,ℤ) is nonzero. We use three
standard general inputs and the weight-one calculation, rather than
an off-diagonal computation.

* Quillen's finite field calculation identifies K₃(F₂) with ℤ/3.
* The integral motivic spectral sequence has term H^{2p-m,p} in
  weight p on the K_m line. For m=3 its convergent decreasing
  filtration starts at p=0 and ends at p=4 (the cycle dimension
  bound excludes p>3). For each graded piece, the permanent cycles
  in that E₂ term map onto it. 'Filtration' records precisely these
  data on the underlying pointed sets. No degeneration is required.
* The weight-three diagonal is Milnor K₃. Its symbols are products
  of three units and vanish when the first is 1. The only unit of
  F₂ is 1, so generation by symbols gives zero.
* Weights zero and one are ℤ and G_m[-1] respectively, hence have
  no negative cohomology. This leaves only weight two. In fact we
  obtain at least three different classes there.

The comparison theorems are inputs, not formal developments of
motivic cohomology in Lean. Here H n p means integral H^{n,p}.
-/
namespace OMA.S_mo_233677

structure Filtration (H : Int → Nat → Type) where
  mem : Nat → Fin 3 → Prop
  top : ∀ x, mem 0 x
  bottom : ∀ x, mem 4 x → x = 0
  zero : ∀ p, mem p 0
  cls : Nat → Fin 3 → Fin 3
  kernel : ∀ p x, mem p x → cls p x = cls p 0 → mem (p + 1) x
  separated : ∀ p x y, mem p x → mem p y →
    (∀ z, mem (p + 1) z → z = 0) → cls p x = cls p y → x = y
  permanent : ∀ p : Nat, H (2 * (p : Int) - 3) p → Prop
  code : ∀ p : Nat, H (2 * (p : Int) - 3) p → Fin 3
  onto : ∀ p : Nat, p < 4 → ∀ x, mem p x →
    ∃ a, permanent p a ∧ code p a = cls p x

/-- The units of F₂ are the nonzero Boolean values. -/
abbrev U := {b : Bool // b ≠ false}

theorem main :
    ∀ (H : Int → Nat → Type) (_F : Filtration H)
      (z : H 3 3) (sum : H 3 3 → H 3 3 → H 3 3)
      (sym : U → U → U → H 3 3),
      sum z z = z →
      (∀ a b c : U, a.val = true → sym a b c = z) →
      (∀ P : H 3 3 → Prop, P z → (∀ a b c, P (sym a b c)) →
        (∀ x y, P x → P y → P (sum x y)) → ∀ x, P x) →
      (∀ x y : H (-3) 0, x = y) → (∀ x y : H (-1) 1, x = y) →
      ∃ f : Fin 3 → H 1 2, ∀ x y, f x = f y → x = y := by
  sorry

end OMA.S_mo_233677
