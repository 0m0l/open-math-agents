import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Rat.Defs

/-!
Source: https://mathoverflow.net/questions/126393
Credit: @Kay0k1

Rational complex K-theory of a Morse filtration, given its connecting
maps. At a single handle the relative group is one copy of the rationals
in the index parity and zero in the opposite parity by Bott periodicity.
Step encodes the remaining five terms of the exact sequence, in order:
new opposite, old opposite, relative, new matching, old matching.
Run records the number of even and odd critical points, the sum of
connecting ranks, and the two resulting K-ranks, starting at the empty set.

Each nonzero boundary costs one generator of EACH parity relative to
the critical counts. In particular all-even Morse data determine both
ranks without computing maps. This proves the algebraic algorithm for
arbitrary such exact sequences; constructing them geometrically, torsion,
products and the Chern character are not formalized.
-/

namespace OMA.S_mo_126393

open Module LinearMap

inductive Step : ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | attach {A B C D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
      [AddCommGroup D] [Module ℚ A] [Module ℚ B] [Module ℚ C] [Module ℚ D]
      [FiniteDimensional ℚ A] [FiniteDimensional ℚ B] [FiniteDimensional ℚ C]
      [FiniteDimensional ℚ D]
      (i : A →ₗ[ℚ] B) (δ : B →ₗ[ℚ] ℚ) (j : ℚ →ₗ[ℚ] C) (q : C →ₗ[ℚ] D)
      (hi : Function.Injective i) (h₁ : range i = ker δ) (h₂ : range δ = ker j)
      (h₃ : range j = ker q) (hq : Function.Surjective q) :
      Step (finrank ℚ D) (finrank ℚ B) (finrank ℚ C) (finrank ℚ A) (finrank ℚ (range δ))

inductive Run : ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | empty : Run 0 0 0 0 0
  | even {e o t x y u v r} : Run e o t x y → Step x y u v r → Run (e+1) o (t+r) u v
  | odd {e o t x y u v r} : Run e o t x y → Step y x v u r → Run e (o+1) (t+r) u v

theorem main :
    (∀ x y u v r, Step x y u v r →
      (r = 0 ∧ u = x + 1 ∧ v = y) ∨ (r = 1 ∧ u = x ∧ v + 1 = y)) ∧
    (∀ e o t x y, Run e o t x y →
      x + t = e ∧ y + t = o ∧ (o = 0 → x = e ∧ y = 0 ∧ t = 0)) := by
  sorry

end OMA.S_mo_126393
