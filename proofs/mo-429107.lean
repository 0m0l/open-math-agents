import OMAStatements.S_mo_429107
import Mathlib

/-- The stabiliser condition is closed under products and inverses, and the fixed points of ring automorphisms form a subring. -/
theorem OMA.solution : type_of% @OMA.S_mo_429107.main := by
  intro G B _ _ _ n
  let D : Subgroup G :=
    { carrier := {σ | ∀ b : B, σ • b ∈ n ↔ b ∈ n}
      mul_mem' := by
        intro σ τ hσ hτ b
        rw [mul_smul]
        exact (hσ _).trans (hτ b)
      one_mem' := by intro b; rw [one_smul]
      inv_mem' := by
        intro σ hσ b
        have := hσ (σ⁻¹ • b)
        rw [smul_inv_smul] at this
        exact this.symm }
  let S : Subring B :=
    { carrier := {b | ∀ σ ∈ D, σ • b = b}
      mul_mem' := by
        intro a b ha hb σ hσ
        rw [smul_mul', ha σ hσ, hb σ hσ]
      one_mem' := by intro σ _; exact smul_one σ
      add_mem' := by
        intro a b ha hb σ hσ
        rw [smul_add, ha σ hσ, hb σ hσ]
      zero_mem' := by intro σ _; exact smul_zero σ
      neg_mem' := by
        intro a ha σ hσ
        rw [smul_neg, ha σ hσ] }
  exact ⟨D, S, fun σ => Iff.rfl, fun b => Iff.rfl⟩
