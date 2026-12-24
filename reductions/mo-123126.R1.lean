import OMAStatements.S_mo_123126

namespace OMA.R_mo_123126_R1

open Filter
open scoped Classical

def H1 : Prop :=
  ∃ d : ℚ, d ≠ 0 ∧ (OMA.S_mo_123126.E d).IsElliptic ∧
    Module.finrank ℤ (((OMA.S_mo_123126.E d).toAffine.baseChange ℚ).Point) = 1

def H2 : Prop :=
  ∀ k : ℕ, ∃ B0 : ℕ, ∀ B : ℕ, B0 ≤ B →
    (k + 1) * {d ∈ OMA.S_mo_123126.rankOneFamily B |
      ¬ OMA.S_mo_123126.surjectiveModTorsion d}.ncard ≤
      (OMA.S_mo_123126.rankOneFamily B).ncard

section Helpers

private theorem rankOneFamily_finite (B : ℕ) :
    (OMA.S_mo_123126.rankOneFamily B).Finite := by
  let S : Set (ℤ × ℕ) :=
    ((Finset.Icc (-(B : ℤ)) (B : ℤ)) ×ˢ (Finset.Icc 1 B) : Finset (ℤ × ℕ))
  let f : ℚ → ℤ × ℕ := fun d => (d.num, d.den)
  have hf_inj : Function.Injective f := by
    intro d1 d2 h
    simp only [f, Prod.mk.injEq] at h
    exact Rat.ext h.1 h.2
  have hS_fin : S.Finite := Finset.finite_toSet _
  have hpre : (f ⁻¹' S).Finite := hS_fin.preimage hf_inj.injOn
  apply hpre.subset
  intro d hd
  rcases hd with ⟨_, hnum, hden, _, _⟩
  simp only [Set.mem_preimage, f, S, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
  have hnum_le : -(B : ℤ) ≤ d.num ∧ d.num ≤ (B : ℤ) := by
    omega
  exact ⟨hnum_le, ⟨d.pos, hden⟩⟩

private theorem good_add_bad_eq_total (B : ℕ) :
    {d ∈ OMA.S_mo_123126.rankOneFamily B | OMA.S_mo_123126.surjectiveModTorsion d}.ncard +
      {d ∈ OMA.S_mo_123126.rankOneFamily B | ¬ OMA.S_mo_123126.surjectiveModTorsion d}.ncard =
    (OMA.S_mo_123126.rankOneFamily B).ncard := by
  have hfin := rankOneFamily_finite B
  have hdisj :
      Disjoint
        {d ∈ OMA.S_mo_123126.rankOneFamily B | OMA.S_mo_123126.surjectiveModTorsion d}
        {d ∈ OMA.S_mo_123126.rankOneFamily B | ¬ OMA.S_mo_123126.surjectiveModTorsion d} := by
    rw [Set.disjoint_left]
    intro d h1 h2
    exact h2.2 h1.2
  have hunion :
      {d ∈ OMA.S_mo_123126.rankOneFamily B | OMA.S_mo_123126.surjectiveModTorsion d} ∪
        {d ∈ OMA.S_mo_123126.rankOneFamily B | ¬ OMA.S_mo_123126.surjectiveModTorsion d} =
      OMA.S_mo_123126.rankOneFamily B := by
    ext d
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_cases h : OMA.S_mo_123126.surjectiveModTorsion d <;> tauto
  rw [← Set.ncard_union_eq hdisj (hfin.subset (fun _ h => h.1)) (hfin.subset (fun _ h => h.1)),
      hunion]

private theorem rankOneFamily_ncard_pos_of_mem {B : ℕ} {d : ℚ}
    (hd : d ∈ OMA.S_mo_123126.rankOneFamily B) :
    0 < (OMA.S_mo_123126.rankOneFamily B).ncard :=
  (Set.ncard_pos (rankOneFamily_finite B)).mpr ⟨d, hd⟩

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_mo_123126.main := by
  intro h1 h2
  rcases h1 with ⟨d0, hd0_ne, hd0_ell, hd0_rk⟩
  let B1 : ℕ := max d0.num.natAbs d0.den
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk_lt : 1 / ((k + 1 : ℕ) : ℝ) < ε := by
    have hk1 : 1 / ε < ((k + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_iff₀ hpos]
    have := (div_lt_iff₀ hε).mp hk1
    linarith
  rcases h2 k with ⟨B2, hB2⟩
  refine ⟨max B1 B2, fun B hB => ?_⟩
  have hB1 : B1 ≤ B := le_trans (le_max_left B1 B2) hB
  have hB2' : B2 ≤ B := le_trans (le_max_right B1 B2) hB
  have hd0_mem : d0 ∈ OMA.S_mo_123126.rankOneFamily B :=
    ⟨hd0_ne, le_trans (le_max_left _ _) hB1, le_trans (le_max_right _ _) hB1, hd0_ell, hd0_rk⟩
  let G : ℕ := {d ∈ OMA.S_mo_123126.rankOneFamily B | OMA.S_mo_123126.surjectiveModTorsion d}.ncard
  let F : ℕ := {d ∈ OMA.S_mo_123126.rankOneFamily B | ¬ OMA.S_mo_123126.surjectiveModTorsion d}.ncard
  let T : ℕ := (OMA.S_mo_123126.rankOneFamily B).ncard
  have hT_pos : 0 < T := rankOneFamily_ncard_pos_of_mem hd0_mem
  have hsum : G + F = T := good_add_bad_eq_total B
  have hbad : (k + 1) * F ≤ T := hB2 B hB2'
  have hTR_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hsumR : (G : ℝ) + (F : ℝ) = (T : ℝ) := by exact_mod_cast hsum
  have hbadR : ((k + 1 : ℕ) : ℝ) * (F : ℝ) ≤ (T : ℝ) := by exact_mod_cast hbad
  have hdiff : (G : ℝ) / (T : ℝ) - 1 = -((F : ℝ) / (T : ℝ)) := by
    field_simp [hTR_pos.ne']
    linarith
  have hFT_le : (F : ℝ) / (T : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hTR_pos hk_pos]
    linarith
  rw [Real.dist_eq]
  change |(G : ℝ) / (T : ℝ) - 1| < ε
  rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]
  exact lt_of_le_of_lt hFT_le hk_lt

end OMA.R_mo_123126_R1
