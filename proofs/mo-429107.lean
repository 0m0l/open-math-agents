import OMAStatements.S_mo_429107

open OMA.S_mo_429107

theorem OMA.solution : type_of% @OMA.S_mo_429107.main := by
  intro G B _ _ _ n
  let D : Subgroup G :=
    { carrier := {σ | ∀ b : B, σ • b ∈ n ↔ b ∈ n}
      one_mem' := by
        change ∀ b : B, (1 : G) • b ∈ n ↔ b ∈ n
        intro b
        rw [one_smul]
      mul_mem' := by
        intro σ τ hσ hτ
        change (∀ b : B, σ • b ∈ n ↔ b ∈ n) at hσ
        change (∀ b : B, τ • b ∈ n ↔ b ∈ n) at hτ
        change ∀ b : B, (σ * τ) • b ∈ n ↔ b ∈ n
        intro b
        rw [mul_smul, hσ, hτ]
      inv_mem' := by
        intro σ hσ
        change (∀ b : B, σ • b ∈ n ↔ b ∈ n) at hσ
        change ∀ b : B, σ⁻¹ • b ∈ n ↔ b ∈ n
        intro b
        have h := hσ (σ⁻¹ • b)
        rw [← mul_smul, mul_inv_cancel, one_smul] at h
        exact h.symm }
  let fixed : Set B := {b | ∀ σ ∈ D, σ • b = b}
  let S : Subring B :=
    { carrier := fixed
      one_mem' := by
        intro σ _
        exact smul_one σ
      zero_mem' := by
        intro σ _
        exact smul_zero σ
      mul_mem' := by
        intro a b ha hb σ hσ
        rw [smul_mul', ha σ hσ, hb σ hσ]
      add_mem' := by
        intro a b ha hb σ hσ
        rw [smul_add, ha σ hσ, hb σ hσ]
      neg_mem' := by
        intro a ha σ hσ
        rw [smul_neg, ha σ hσ] }
  exact ⟨D, S, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
