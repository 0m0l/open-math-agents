import OMAStatements.S_mo_114530
import Mathlib

open OMA.S_mo_114530

/-!
The set `{x | ∑ |xᵢ| = 1}` contains `e₀` and `-e₀` but not their midpoint `0`, while the feasible set of a
linear system is convex: if `(e₀, y₁)` and `(-e₀, y₂)` satisfy the constraints, so does `(0, (y₁ + y₂)/2)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_114530.main := by
  intro n hn m S h
  have t : ∑ i, |Pi.single (⟨0, hn⟩ : Fin n) (1 : ℝ) i| = 1 := by
    simp [Pi.single_apply, apply_ite abs]
  have hm : ∀ v, ∑ i, |v i| = 1 → v ∈ S.feasibleX := fun v hv => h ▸ hv
  obtain ⟨u, p, r⟩ := hm _ t
  obtain ⟨v, q, s⟩ := hm (-Pi.single ⟨0, hn⟩ 1) (by simpa using t)
  have z : 0 ∈ S.feasibleX := ⟨(2 : ℝ)⁻¹ • (u + v), by
    simp only [LinearSystem.Sat, Matrix.mulVec_zero, Matrix.mulVec_smul, Matrix.mulVec_add,
      Matrix.mulVec_neg, Pi.zero_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
      at q s ⊢
    constructor <;> intro i
    · linarith [p i, q i]
    · linarith [r i, s i]⟩
  simp [h, AbsSumOne] at z
