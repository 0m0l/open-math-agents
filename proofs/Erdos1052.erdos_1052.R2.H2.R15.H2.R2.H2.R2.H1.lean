import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R2_H2_R2

/-! Proof of `Erdos1052.erdos_1052.R2.H2.R15.H2.R2.H2.R2.H1` by rational gap induction. -/

-- Credit: @longvvy

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R2_H2_R2_H1_Proof

open scoped BigOperators

private lemma one_add_pow_le {δ : ℚ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    ∀ n : ℕ, (1 + δ) ^ n ≤ 1 + ((2 ^ n : ℚ) - 1) * δ
  | 0 => by simp
  | n + 1 => by
      have ih := one_add_pow_le h0 h1 n
      have h2n : (1 : ℚ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have hd2 : δ * δ ≤ δ := mul_le_of_le_one_left h0 h1
      calc
        (1 + δ) ^ (n + 1) = (1 + δ) * (1 + δ) ^ n := by ring
        _ ≤ (1 + δ) * (1 + ((2 ^ n : ℚ) - 1) * δ) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
        _ = 1 + (2 ^ n : ℚ) * δ + ((2 ^ n : ℚ) - 1) * (δ * δ) := by ring
        _ ≤ 1 + (2 ^ n : ℚ) * δ + ((2 ^ n : ℚ) - 1) * δ := by
            have : ((2 ^ n : ℚ) - 1) * (δ * δ) ≤ ((2 ^ n : ℚ) - 1) * δ :=
              mul_le_mul_of_nonneg_left hd2 (sub_nonneg.mpr h2n)
            linarith
        _ = 1 + ((2 ^ (n + 1) : ℚ) - 1) * δ := by
            push_cast [pow_succ]
            ring

private def ratioProd (S : Finset ℕ) : ℚ :=
  ∏ p ∈ S, ((1 + p : ℕ) : ℚ) / (p : ℚ)

private lemma one_le_ratioProd {S : Finset ℕ} (hS : ∀ p ∈ S, 0 < p) :
    1 ≤ ratioProd S := by
  refine Finset.one_le_prod fun p hp => ?_
  have hp0 : (0 : ℚ) < p := Nat.cast_pos.mpr (hS p hp)
  rw [one_le_div hp0]
  exact_mod_cast Nat.le_add_left p 1

private lemma ratioProd_mul_eq {A B x : ℕ} {S : Finset ℕ}
    (hA : 0 < A) (hx : 0 < x) (hS : ∀ p ∈ S, 0 < p)
    (heq : (x + 1) * A * (∏ p ∈ S, (1 + p)) = B * x * ∏ p ∈ S, p) :
    ratioProd S * (1 + (x : ℚ)⁻¹) = (B : ℚ) / (A : ℚ) := by
  have hx0 : (0 : ℚ) < x := Nat.cast_pos.mpr hx
  have hA0 : (0 : ℚ) < A := Nat.cast_pos.mpr hA
  have hprod_pos : ∏ p ∈ S, (p : ℚ) ≠ 0 :=
    (Finset.prod_pos fun p hp => Nat.cast_pos.mpr (hS p hp)).ne'
  have heqQ : ((x : ℚ) + 1) * (A : ℚ) * (∏ p ∈ S, (1 + (p : ℚ))) =
      (B : ℚ) * (x : ℚ) * (∏ p ∈ S, (p : ℚ)) := by
    have h := congrArg (Nat.cast (R := ℚ)) heq
    push_cast at h
    exact h
  have hrat : ratioProd S = (∏ p ∈ S, (1 + (p : ℚ))) / (∏ p ∈ S, (p : ℚ)) := by
    simp [ratioProd, Finset.prod_div_distrib, Nat.cast_add, Nat.cast_one]
  rw [hrat]
  field_simp [hx0.ne', hA0.ne', hprod_pos]
  linarith

private lemma gap_below :
    ∀ (k : ℕ) (q : ℚ),
      ∃ M : ℚ, M < q ∧ ∀ S : Finset ℕ, (∀ p ∈ S, 0 < p) → S.card ≤ k →
        ratioProd S < q → ratioProd S ≤ M
  | 0, q => by
      by_cases hq : 1 < q
      · refine ⟨1, hq, fun S _ hcard _ => ?_⟩
        rw [Nat.le_zero, Finset.card_eq_zero] at hcard
        subst hcard
        simp [ratioProd]
      · refine ⟨q - 1, by linarith, fun S hS _ hlt => ?_⟩
        exact False.elim ((not_lt_of_ge (le_trans (le_of_not_gt hq) (one_le_ratioProd hS))) hlt)
  | k + 1, q => by
      classical
      by_cases hq : 1 < q
      · obtain ⟨m₀, hm₀⟩ := exists_nat_gt (max (1 : ℚ) ((2 ^ (k + 1) : ℚ) / (q - 1)))
        have hm₀_gt1 : (1 : ℚ) < m₀ := (le_max_left _ _).trans_lt hm₀
        have hm₀_pos : 0 < m₀ := by exact_mod_cast lt_trans zero_lt_one hm₀_gt1
        have hm₀_q : (2 ^ (k + 1) : ℚ) / (q - 1) < m₀ := (le_max_right _ _).trans_lt hm₀
        have htail_lt : (1 + (m₀ : ℚ)⁻¹) ^ (k + 1) < q := by
          have h0 : (0 : ℚ) ≤ (m₀ : ℚ)⁻¹ := by positivity
          have h1 : (m₀ : ℚ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm₀_gt1.le
          have hpow := one_add_pow_le h0 h1 (k + 1)
          have hmul : (2 ^ (k + 1) : ℚ) < (q - 1) * (m₀ : ℚ) := by
            simpa [mul_comm] using (div_lt_iff₀ (sub_pos.mpr hq)).mp hm₀_q
          have hinv : ((2 ^ (k + 1) : ℚ) - 1) * (m₀ : ℚ)⁻¹ < q - 1 := by
            have hlt1 : ((2 ^ (k + 1) : ℚ) - 1) * (m₀ : ℚ)⁻¹ < (2 ^ (k + 1) : ℚ) * (m₀ : ℚ)⁻¹ :=
              mul_lt_mul_of_pos_right (sub_one_lt _) (by positivity)
            have hlt2 : (2 ^ (k + 1) : ℚ) * (m₀ : ℚ)⁻¹ < q - 1 := by
              rw [mul_comm, ← div_eq_inv_mul, div_lt_iff₀ (Nat.cast_pos.mpr hm₀_pos)]
              simpa [mul_comm] using hmul
            exact hlt1.trans hlt2
          linarith
        choose M hM_lt hM_le using fun m : ℕ =>
          gap_below k (q / (((1 + m : ℕ) : ℚ) / (m : ℚ)))
        let F : Finset ℚ :=
          insert 1 (insert ((1 + (m₀ : ℚ)⁻¹) ^ (k + 1))
            ((Finset.Ico 1 m₀).image fun m => (((1 + m : ℕ) : ℚ) / (m : ℚ)) * M m))
        have hF_ne : F.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
        refine ⟨F.max' hF_ne, ?_, ?_⟩
        · rw [Finset.max'_lt_iff]
          intro y hy
          simp only [F, Finset.mem_insert, Finset.mem_image, Finset.mem_Ico] at hy
          rcases hy with rfl | rfl | ⟨m, ⟨hm1, hmm₀⟩, rfl⟩
          · exact hq
          · exact htail_lt
          · have hm_pos : (0 : ℚ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm1)
            have hfac_pos : (0 : ℚ) < ((1 + m : ℕ) : ℚ) / (m : ℚ) := by positivity
            exact (lt_div_iff₀' hfac_pos).mp (hM_lt m)
        · intro S hS hcard hlt
          by_cases hSne : S.Nonempty
          · let m := S.min' hSne
            have hm_mem : m ∈ S := Finset.min'_mem S hSne
            have hm_pos : 0 < m := hS m hm_mem
            by_cases hmm₀ : m₀ ≤ m
            · have hle_tail : ratioProd S ≤ (1 + (m₀ : ℚ)⁻¹) ^ (k + 1) := by
                have hterm : ∀ p ∈ S, ((1 + p : ℕ) : ℚ) / (p : ℚ) ≤ 1 + (m₀ : ℚ)⁻¹ := by
                  intro p hp
                  have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr (hS p hp)
                  have hm_le_p : (m₀ : ℚ) ≤ p := by
                    exact_mod_cast hmm₀.trans (Finset.min'_le S p hp)
                  rw [Nat.cast_add, Nat.cast_one, add_comm 1 (p : ℚ), add_div,
                    div_self hp_pos.ne', one_div]
                  linarith [inv_anti₀ (Nat.cast_pos.mpr hm₀_pos) hm_le_p]
                have hprod_le : ratioProd S ≤ ∏ _p ∈ S, (1 + (m₀ : ℚ)⁻¹) :=
                  Finset.prod_le_prod
                    (fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                    hterm
                rw [Finset.prod_const] at hprod_le
                exact hprod_le.trans
                  (pow_le_pow_right₀ (by linarith [inv_nonneg.mpr (Nat.cast_nonneg m₀ : (0 : ℚ) ≤ m₀)]) hcard)
              exact hle_tail.trans (Finset.le_max' F _ (by simp [F]))
            · have hmm₀' : m < m₀ := lt_of_not_ge hmm₀
              let S' := S.erase m
              have hS'_pos : ∀ p ∈ S', 0 < p := fun p hp => hS p (Finset.erase_subset m S hp)
              have hS'_card : S'.card ≤ k := by
                have hc : S'.card = S.card - 1 := Finset.card_erase_of_mem hm_mem
                have hSpos : 0 < S.card := Finset.card_pos.mpr hSne
                omega
              have hsplit : ratioProd S = (((1 + m : ℕ) : ℚ) / (m : ℚ)) * ratioProd S' := by
                simpa [ratioProd, S'] using
                  (Finset.mul_prod_erase S (fun p => ((1 + p : ℕ) : ℚ) / (p : ℚ)) hm_mem).symm
              have hfac_pos : (0 : ℚ) < ((1 + m : ℕ) : ℚ) / (m : ℚ) := by positivity
              have hS'_lt : ratioProd S' < q / (((1 + m : ℕ) : ℚ) / (m : ℚ)) := by
                rw [lt_div_iff₀' hfac_pos, ← hsplit]
                exact hlt
              have hS'_le : ratioProd S' ≤ M m := hM_le m S' hS'_pos hS'_card hS'_lt
              have hle_m : ratioProd S ≤ (((1 + m : ℕ) : ℚ) / (m : ℚ)) * M m := by
                rw [hsplit]
                exact mul_le_mul_of_nonneg_left hS'_le hfac_pos.le
              have hmemF : (((1 + m : ℕ) : ℚ) / (m : ℚ)) * M m ∈ F := by
                simp only [F, Finset.mem_insert, Finset.mem_image, Finset.mem_Ico]
                right; right
                exact ⟨m, ⟨hm_pos, hmm₀'⟩, rfl⟩
              exact hle_m.trans (Finset.le_max' F _ hmemF)
          · rw [Finset.not_nonempty_iff_eq_empty] at hSne
            subst hSne
            simp only [ratioProd, Finset.prod_empty]
            exact Finset.le_max' F 1 (Finset.mem_insert_self _ _)
      · refine ⟨q - 1, by linarith, fun S hS _ hlt => ?_⟩
        exact False.elim ((not_lt_of_ge (le_trans (le_of_not_gt hq) (one_le_ratioProd hS))) hlt)

theorem main : OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R2_H2_R2.H1 := by
  intro A D L hA _
  let q : ℚ := (D : ℚ) / (A : ℚ)
  obtain ⟨M, hM_lt, hM_le⟩ := gap_below L q
  have hx_pos : ∀ (x : ℕ) (S : Finset ℕ),
      (x + 1) * A * (∏ p ∈ S, (1 + p)) = x * D * ∏ p ∈ S, p → 0 < x := by
    intro x S heq
    by_contra hx0
    have hxz : x = 0 := by omega
    subst hxz
    simp only [zero_add, one_mul, zero_mul] at heq
    have hprod_pos : 0 < ∏ p ∈ S, (1 + p) := Finset.prod_pos fun p _ => by omega
    have hmul_pos : 0 < A * ∏ p ∈ S, (1 + p) := Nat.mul_pos hA hprod_pos
    omega
  by_cases hM : 0 < M
  · obtain ⟨N, hN⟩ := exists_nat_ge (M / (q - M))
    refine ⟨N, fun x S hcard hS heq => ?_⟩
    have hx := hx_pos x S heq
    have hx0 : (0 : ℚ) < x := Nat.cast_pos.mpr hx
    have heq' : (x + 1) * A * (∏ p ∈ S, (1 + p)) = D * x * ∏ p ∈ S, p := by
      simpa [Nat.mul_comm x D] using heq
    have hq_eq : ratioProd S * (1 + (x : ℚ)⁻¹) = q := ratioProd_mul_eq hA hx hS heq'
    have hlt_q : ratioProd S < q := by
      have h1x : 1 < 1 + (x : ℚ)⁻¹ := lt_add_of_pos_right 1 (by positivity)
      have hpos : 0 < ratioProd S := lt_of_lt_of_le zero_lt_one (one_le_ratioProd hS)
      calc
        ratioProd S = ratioProd S * 1 := (mul_one _).symm
        _ < ratioProd S * (1 + (x : ℚ)⁻¹) := mul_lt_mul_of_pos_left h1x hpos
        _ = q := hq_eq
    have hle_M : ratioProd S ≤ M := hM_le S hS hcard hlt_q
    have hq_le : q ≤ M * (1 + (x : ℚ)⁻¹) := by
      rw [← hq_eq]
      exact mul_le_mul_of_nonneg_right hle_M (by positivity)
    have hsub : q - M ≤ M / (x : ℚ) := by
      have : M * (1 + (x : ℚ)⁻¹) = M + M / (x : ℚ) := by ring
      linarith
    have hx_le : (x : ℚ) ≤ M / (q - M) := by
      rw [le_div_iff₀ (sub_pos.mpr hM_lt)]
      have h := (le_div_iff₀ hx0).mp hsub
      linarith
    exact_mod_cast hx_le.trans hN
  · refine ⟨0, fun x S hcard hS heq => ?_⟩
    have hx := hx_pos x S heq
    have heq' : (x + 1) * A * (∏ p ∈ S, (1 + p)) = D * x * ∏ p ∈ S, p := by
      simpa [Nat.mul_comm x D] using heq
    have hq_eq : ratioProd S * (1 + (x : ℚ)⁻¹) = q := ratioProd_mul_eq hA hx hS heq'
    have hlt_q : ratioProd S < q := by
      have h1x : 1 < 1 + (x : ℚ)⁻¹ := lt_add_of_pos_right 1 (by positivity)
      have hpos : 0 < ratioProd S := lt_of_lt_of_le zero_lt_one (one_le_ratioProd hS)
      calc
        ratioProd S = ratioProd S * 1 := (mul_one _).symm
        _ < ratioProd S * (1 + (x : ℚ)⁻¹) := mul_lt_mul_of_pos_left h1x hpos
        _ = q := hq_eq
    have hle_M : ratioProd S ≤ M := hM_le S hS hcard hlt_q
    have h1 : 1 ≤ M := (one_le_ratioProd hS).trans hle_M
    exact False.elim (hM (lt_of_lt_of_le zero_lt_one h1))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R2_H2_R2_H1_Proof

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R2_H2_R2.H1 :=
  OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R2_H2_R2_H1_Proof.main
