import OMAStatements.S_mo_395670
import Mathlib

open Polynomial IntermediateField in
theorem OMA.solution : type_of% @OMA.S_mo_395670.main := by
  have h3 : ∀ b : ℚ_[3], b ^ 3 ≠ 3 := by
    intro b hb
    have h := congrArg Padic.valuation hb
    rw [Padic.valuation_pow] at h
    have h1 : Padic.valuation (3 : ℚ_[3]) = 1 := by
      exact_mod_cast (Padic.valuation_p (p := 3))
    rw [h1] at h
    omega
  have h2 : ∀ b : ℚ_[3], b ^ 2 ≠ -3 := by
    intro b hb
    have hb' : b ^ 2 * (-1) = 3 := by rw [hb]; ring
    have hb0 : b ^ 2 ≠ 0 := by rw [hb]; norm_num
    have h := congrArg Padic.valuation hb'
    rw [Padic.valuation_mul hb0 (by norm_num), Padic.valuation_pow] at h
    have h1 : Padic.valuation (3 : ℚ_[3]) = 1 := by
      exact_mod_cast (Padic.valuation_p (p := 3))
    have h4 : Padic.valuation (-1 : ℚ_[3]) = 0 := by
      have h5 := Padic.valuation_intCast (p := 3) (-1)
      rw [show ((-1 : ℤ) : ℚ_[3]) = -1 by norm_num] at h5
      rw [h5]
      simp
    rw [h1, h4] at h
    omega
  have i3 : Irreducible (X ^ 3 - C (3 : ℚ_[3])) :=
    X_pow_sub_C_irreducible_of_prime Nat.prime_three h3
  have i2 : Irreducible (X ^ 2 - C (-3 : ℚ_[3])) :=
    X_pow_sub_C_irreducible_of_prime Nat.prime_two h2
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (3 : AlgebraicClosure ℚ_[3]) (n := 3) (by norm_num)
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : AlgebraicClosure ℚ_[3]) (n := 2) (by norm_num)
  have hα0 : α ≠ 0 := by
    rintro rfl
    norm_num at hα
  set γ : AlgebraicClosure ℚ_[3] := α * (β - 1) / 2 with hγdef
  have hγ : γ ^ 3 = 3 := by
    rw [hγdef]
    have : (α * (β - 1) / 2) ^ 3 = α ^ 3 * ((β ^ 2) * β - 3 * β ^ 2 + 3 * β - 1) / 8 := by ring
    rw [this, hα, hβ]
    ring
  have c3 : algebraMap ℚ_[3] (AlgebraicClosure ℚ_[3]) 3 = 3 := map_ofNat _ 3
  have m3 : ∀ x : AlgebraicClosure ℚ_[3], x ^ 3 = 3 →
      minpoly ℚ_[3] x = X ^ 3 - C (3 : ℚ_[3]) := by
    intro x hx
    refine (minpoly.eq_of_irreducible_of_monic i3 ?_ (monic_X_pow_sub_C _ (by norm_num))).symm
    simp [hx, c3]
  have m2 : minpoly ℚ_[3] β = X ^ 2 - C (-3 : ℚ_[3]) := by
    refine (minpoly.eq_of_irreducible_of_monic i2 ?_ (monic_X_pow_sub_C _ (by norm_num))).symm
    simp [hβ, c3]
  have int : ∀ x : AlgebraicClosure ℚ_[3], IsIntegral ℚ_[3] x := fun x =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have d3 : ∀ x : AlgebraicClosure ℚ_[3], x ^ 3 = 3 → Module.finrank ℚ_[3] ℚ_[3]⟮x⟯ = 3 := by
    intro x hx
    rw [IntermediateField.adjoin.finrank (int x), m3 x hx]
    exact natDegree_X_pow_sub_C
  have d2 : Module.finrank ℚ_[3] ℚ_[3]⟮β⟯ = 2 := by
    rw [IntermediateField.adjoin.finrank (int β), m2]
    exact natDegree_X_pow_sub_C
  have disj : ∀ x : AlgebraicClosure ℚ_[3], x ^ 3 = 3 → ℚ_[3]⟮x⟯ ⊓ ℚ_[3]⟮β⟯ = ⊥ := by
    intro x hx
    have := IntermediateField.adjoin.finiteDimensional (int x)
    have := IntermediateField.adjoin.finiteDimensional (int β)
    rw [← IntermediateField.finrank_eq_one_iff]
    have a1 := IntermediateField.finrank_dvd_of_le_right
      (inf_le_left : ℚ_[3]⟮x⟯ ⊓ ℚ_[3]⟮β⟯ ≤ ℚ_[3]⟮x⟯)
    have a2 := IntermediateField.finrank_dvd_of_le_right
      (inf_le_right : ℚ_[3]⟮x⟯ ⊓ ℚ_[3]⟮β⟯ ≤ ℚ_[3]⟮β⟯)
    rw [d3 x hx] at a1
    rw [d2] at a2
    have := Nat.dvd_sub a1 a2
    simpa using this
  refine ⟨ℚ_[3]⟮β⟯, ℚ_[3]⟮α⟯, ℚ_[3]⟮γ⟯, d2,
    IntermediateField.adjoin.finiteDimensional (int α),
    IntermediateField.adjoin.finiteDimensional (int γ),
    disj α hα, disj γ hγ, ?_, ?_, ?_⟩
  · rw [IntermediateField.adjoin_simple_le_iff]
    have ha : α ∈ ℚ_[3]⟮α⟯ ⊔ ℚ_[3]⟮γ⟯ :=
      (le_sup_left : ℚ_[3]⟮α⟯ ≤ _) (IntermediateField.mem_adjoin_simple_self _ α)
    have hg : γ ∈ ℚ_[3]⟮α⟯ ⊔ ℚ_[3]⟮γ⟯ :=
      (le_sup_right : ℚ_[3]⟮γ⟯ ≤ _) (IntermediateField.mem_adjoin_simple_self _ γ)
    have e : β = γ / α + γ / α + 1 := by
      rw [hγdef]
      field_simp
      ring
    rw [e]
    exact add_mem (add_mem (div_mem hg ha) (div_mem hg ha)) (one_mem _)
  · rw [d3 α hα]; norm_num
  · rw [d3 γ hγ]; norm_num
