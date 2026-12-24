import OMAStatements.S_mo_429107
import Mathlib

namespace OMA.MO429107

open OMA.S_mo_429107

open OMA.S_mo_429107

theorem main' : 
    ∀ (G B : Type) [Group G] [CommRing B] [MulSemiringAction G B] (n : Ideal B),
      ∃ (D : Subgroup G) (S : Subring B),
        (∀ σ : G, σ ∈ D ↔ ∀ b : B, σ • b ∈ n ↔ b ∈ n) ∧
        (∀ b : B, b ∈ S ↔ ∀ σ ∈ D, σ • b = b)
    := by
  intro G B _ _ _ n
  let D : Subgroup G :=
    { carrier := {σ | ∀ b : B, σ • b ∈ n ↔ b ∈ n}
      one_mem' := by
        show ∀ b : B, (1 : G) • b ∈ n ↔ b ∈ n
        intro b
        rw [one_smul]
      mul_mem' := by
        intro σ τ hσ hτ
        show ∀ b : B, (σ * τ) • b ∈ n ↔ b ∈ n
        intro b
        rw [mul_smul]
        exact (hσ (τ • b)).trans (hτ b)
      inv_mem' := by
        intro σ hσ
        show ∀ b : B, σ⁻¹ • b ∈ n ↔ b ∈ n
        intro b
        have h := hσ (σ⁻¹ • b)
        rw [smul_inv_smul] at h
        exact h.symm }
  let S : Subring B :=
    { carrier := {b | ∀ σ ∈ D, σ • b = b}
      mul_mem' := by
        intro a b ha hb
        show ∀ σ ∈ D, σ • (a * b) = a * b
        intro σ hσ
        rw [smul_mul', ha σ hσ, hb σ hσ]
      one_mem' := by
        show ∀ σ ∈ D, σ • (1 : B) = 1
        intro σ _
        exact smul_one σ
      add_mem' := by
        intro a b ha hb
        show ∀ σ ∈ D, σ • (a + b) = a + b
        intro σ hσ
        rw [smul_add, ha σ hσ, hb σ hσ]
      zero_mem' := by
        show ∀ σ ∈ D, σ • (0 : B) = 0
        intro σ _
        exact smul_zero σ
      neg_mem' := by
        intro a ha
        show ∀ σ ∈ D, σ • (-a) = -a
        intro σ hσ
        rw [smul_neg, ha σ hσ] }
  exact ⟨D, S, fun σ => Iff.rfl, fun b => Iff.rfl⟩

end OMA.MO429107

theorem OMA.solution : type_of% @OMA.S_mo_429107.main := by
  exact OMA.MO429107.main'
