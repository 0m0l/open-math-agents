import Mathlib

/-!
# Bimodules over a noncommutative ring with central generators for two-sided ideals

Source: https://mathoverflow.net/questions/40544

Even the stronger hypothesis in the question allows simultaneous similarity of
arbitrary matrix pairs to occur as an isomorphism problem for finitely generated
bimodules. The ring is the central polynomial ring over the real quaternions.
The bimodules in the construction are finite dimensional over the common real
scalars and are consequently finitely generated over the ring on either side.
-/

namespace OMA.S_mo_40544

open scoped Quaternion
open MulOpposite

abbrev H := Quaternion ℝ
abbrev R := Polynomial H
abbrev V (n : ℕ) := Fin n → ℝ
abbrev Q (n : ℕ) := Fin n → H
abbrev Four (M : Type) := M × M × M × M
abbrev W (n : ℕ) := Four (Q n)

structure Bimodule (n : ℕ) where
  left : R →+* Module.End ℝ (W n)
  right : R →+* (Module.End ℝ (W n))ᵐᵒᵖ
  commute : ∀ p q, Commute (left p) (unop (right q))
  leftReal : ∀ (t : ℝ) (w : W n), left (Polynomial.C (t : H)) w = t • w
  rightReal : ∀ (t : ℝ) (w : W n), unop (right (Polynomial.C (t : H))) w = t • w

def Isomorphic {n : ℕ} (M N : Bimodule n) : Prop :=
  ∃ e : W n ≃ₗ[ℝ] W n,
    (∀ p w, e (M.left p w) = N.left p (e w)) ∧
    (∀ p w, e (unop (M.right p) w) = unop (N.right p) (e w))

def SimultaneouslySimilar {n : ℕ} (A B A' B' : Module.End ℝ (V n)) : Prop :=
  ∃ e : V n ≃ₗ[ℝ] V n, (∀ v, e (A v) = A' (e v)) ∧ (∀ v, e (B v) = B' (e v))

/-- The central-generator condition and the matrix-pair obstruction hold together. -/
theorem main :
    NoZeroDivisors R ∧ (∃ a b : R, a * b ≠ b * a) ∧
    (∀ I : TwoSidedIdeal R, ∃ g : R, (∀ p : R, Commute g p) ∧
      ∀ p : R, p ∈ I ↔ ∃ q : R, p = g * q) ∧
    ∀ n : ℕ, FiniteDimensional ℝ (W n) ∧ ∃ M : Module.End ℝ (V n) → Module.End ℝ (V n) → Bimodule n,
      ∀ A B A' B', Isomorphic (M A B) (M A' B') ↔ SimultaneouslySimilar A B A' B' := by
  sorry

end OMA.S_mo_40544
