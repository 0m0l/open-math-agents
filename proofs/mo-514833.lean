import OMAStatements.S_mo_514833
import Mathlib

open Filter Topology Finset
open OMA.S_mo_514833

private lemma prod_one_sub_ge (a : ℕ → ℝ) (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1) :
    ∀ n : ℕ, 1 - ∑ j ∈ range n, a j ≤ ∏ j ∈ range n, (1 - a j)
  | 0 => by simp
  | n + 1 => by
    rw [sum_range_succ, prod_range_succ]
    have ih := prod_one_sub_ge a ha0 ha1 n
    have hsum_nn : 0 ≤ ∑ j ∈ range n, a j := sum_nonneg fun j _ ↦ ha0 j
    have han0 : 0 ≤ a n := ha0 n
    have han1 : 0 ≤ 1 - a n := sub_nonneg.mpr (ha1 n)
    calc 1 - (∑ j ∈ range n, a j + a n)
        ≤ (1 - ∑ j ∈ range n, a j) * (1 - a n) := by nlinarith
      _ ≤ (∏ j ∈ range n, (1 - a j)) * (1 - a n) :=
          mul_le_mul_of_nonneg_right ih han1

private lemma geom_tail_sum {p : ℕ} (hp : 2 ≤ p) :
    HasSum (fun j : ℕ ↦ ((p : ℝ)⁻¹) ^ (j + 5)) (1 / ((p : ℝ) ^ 4 * ((p : ℝ) - 1))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hinv_nn : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp_pos.le
  have hinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
  have hg := (hasSum_geometric_of_lt_one hinv_nn hinv_lt1).mul_left (((p : ℝ)⁻¹) ^ 5)
  refine (hg.congr_fun fun j ↦ ?_).trans_eq ?_
  · rw [pow_add, mul_comm]
  · have hp0 : (p : ℝ) ≠ 0 := hp_pos.ne'
    have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hp0, hpm1]

private lemma clm_term_bounds {p : ℕ} (hp : 2 ≤ p) (j : ℕ) :
    0 ≤ ((p : ℝ)⁻¹) ^ (j + 5) ∧ ((p : ℝ)⁻¹) ^ (j + 5) < 1 := by
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hinv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have hinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
  exact ⟨(pow_pos hinv_pos _).le, pow_lt_one₀ hinv_pos.le hinv_lt1 (by omega)⟩

private lemma clm_multipliable {p : ℕ} (hp : 2 ≤ p) :
    Multipliable (fun j : ℕ ↦ 1 - ((p : ℝ)⁻¹) ^ (j + 5)) ∧
    1 - 1 / ((p : ℝ) ^ 4 * ((p : ℝ) - 1)) ≤ clmEulerProduct p ∧
    0 < clmEulerProduct p ∧
    clmEulerProduct p < 1 := by
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have htail := geom_tail_sum hp
  let a : ℕ → ℝ := fun j ↦ ((p : ℝ)⁻¹) ^ (j + 5)
  let P : ℕ → ℝ := fun n ↦ ∏ j ∈ range n, (1 - a j)
  have ha0 : ∀ j, 0 ≤ a j := fun j ↦ (clm_term_bounds hp j).1
  have ha1 : ∀ j, a j < 1 := fun j ↦ (clm_term_bounds hp j).2
  have hanti : Antitone P := antitone_nat_of_succ_le fun n ↦ by
    show ∏ j ∈ range (n + 1), (1 - a j) ≤ ∏ j ∈ range n, (1 - a j)
    rw [prod_range_succ]
    have hnn : 0 ≤ ∏ j ∈ range n, (1 - a j) := prod_nonneg fun j _ ↦ by linarith [ha1 j]
    nlinarith [ha0 n]
  have hlb_val : 0 < 1 - 1 / ((p : ℝ) ^ 4 * ((p : ℝ) - 1)) := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hd : (16 : ℝ) ≤ (p : ℝ) ^ 4 * ((p : ℝ) - 1) := by have h4 : (2 : ℝ) ^ 4 ≤ (p : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hp2 4; nlinarith
    have h1 : 1 / ((p : ℝ) ^ 4 * ((p : ℝ) - 1)) ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hd
    linarith
  have hlb : ∀ n : ℕ, 1 - 1 / ((p : ℝ) ^ 4 * ((p : ℝ) - 1)) ≤ P n := fun n ↦ by
    have hsum_le : ∑ j ∈ range n, a j ≤ 1 / ((p : ℝ) ^ 4 * ((p : ℝ) - 1)) := by
      have h := htail.summable.sum_le_tsum (range n) fun j _ ↦ ha0 j
      rwa [htail.tsum_eq] at h
    exact le_trans (by linarith) (prod_one_sub_ge a ha0 (fun j ↦ (ha1 j).le) n)
  have hbdd : BddBelow (Set.range P) := ⟨1 - 1 / ((p : ℝ) ^ 4 * ((p : ℝ) - 1)), by
    rintro _ ⟨n, rfl⟩; exact hlb n⟩
  have htend : Tendsto P atTop (𝓝 (⨅ n, P n)) := tendsto_atTop_ciInf hanti hbdd
  have hsub_le : ∀ {s t : Finset ℕ}, s ⊆ t → ∏ j ∈ t, (1 - a j) ≤ ∏ j ∈ s, (1 - a j) := by
    intro s t hst
    rw [← Finset.prod_sdiff hst]
    exact mul_le_of_le_one_left (prod_nonneg fun j _ ↦ by linarith [ha1 j])
      (prod_le_one (fun j _ ↦ by linarith [ha1 j]) (fun j _ ↦ by linarith [ha0 j]))
  have hhasprod : HasProd (fun j : ℕ ↦ 1 - a j) (⨅ n, P n) := by
    refine tendsto_order.mpr ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
    · refine Filter.Eventually.of_forall fun s ↦ lt_of_lt_of_le hl ?_
      calc (⨅ n, P n) ≤ P (s.sup id + 1) := ciInf_le hbdd _
        _ ≤ ∏ j ∈ s, (1 - a j) := hsub_le fun j hj ↦
            mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
    · obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hu)).exists
      refine Filter.eventually_atTop.mpr ⟨range N, fun s hs ↦ lt_of_le_of_lt (hsub_le hs) hN⟩
  have hmult : Multipliable (fun j : ℕ ↦ 1 - a j) := ⟨_, hhasprod⟩
  have heq : clmEulerProduct p = ⨅ n, P n := hhasprod.tprod_eq
  have hge : 1 - 1 / ((p : ℝ) ^ 4 * ((p : ℝ) - 1)) ≤ clmEulerProduct p := by
    rw [heq]; exact le_ciInf hlb
  have hlt1 : clmEulerProduct p < 1 := by
    rw [heq]
    have h1 : (⨅ n, P n) ≤ P 1 := ciInf_le hbdd 1
    have hp1_lt : P 1 < 1 := by
      simp only [P, prod_range_one, a]
      have hpos : (0 : ℝ) < ((p : ℝ)⁻¹) ^ 5 := pow_pos (inv_pos.mpr (by linarith)) 5
      linarith
    linarith
  exact ⟨hmult, hge, lt_of_lt_of_le hlb_val hge, hlt1⟩

theorem OMA.solution : type_of% @OMA.S_mo_514833.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; exact clm_multipliable hp
  · -- strict monotonicity in p
    intro p₁ p₂ hp₁ hlt
    have hp₂ : 2 ≤ p₂ := by omega
    have hm1 := (clm_multipliable hp₁).1
    have hm2 := (clm_multipliable hp₂).1
    have hterm_le : ∀ j : ℕ, 1 - ((p₁ : ℝ)⁻¹) ^ (j + 5) ≤ 1 - ((p₂ : ℝ)⁻¹) ^ (j + 5) := fun j ↦ by
      have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by positivity
      have hle : (p₂ : ℝ)⁻¹ ≤ (p₁ : ℝ)⁻¹ :=
        inv_anti₀ hp1_pos (by exact_mod_cast hlt.le)
      linarith [pow_le_pow_left₀ (by positivity) hle (j + 5)]
    have hterm0_lt : 1 - ((p₁ : ℝ)⁻¹) ^ 5 < 1 - ((p₂ : ℝ)⁻¹) ^ 5 := by
      have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by positivity
      have hlt_inv : (p₂ : ℝ)⁻¹ < (p₁ : ℝ)⁻¹ :=
        inv_strictAnti₀ hp1_pos (by exact_mod_cast hlt)
      linarith [pow_lt_pow_left₀ hlt_inv (by positivity) (by omega : 5 ≠ 0)]
    have htend_of : ∀ (q : ℕ), 2 ≤ q →
        Tendsto (fun n ↦ ∏ j ∈ range n, (1 - ((q : ℝ)⁻¹) ^ (j + 5))) atTop
          (𝓝 (clmEulerProduct q)) := by
      intro q hq
      have hmq := (clm_multipliable hq).1
      have hrange : Tendsto (fun n : ℕ ↦ range n) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup id + 1, fun n hn j hj ↦
          mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)) hn)⟩
      exact hmq.hasProd.comp hrange
    have ht1 := htend_of p₁ hp₁
    have ht2 := htend_of p₂ hp₂
    have hfactor : ∀ n : ℕ,
        (∏ j ∈ range (n + 1), (1 - ((p₁ : ℝ)⁻¹) ^ (j + 5))) ≤
          ((1 - ((p₁ : ℝ)⁻¹) ^ 5) / (1 - ((p₂ : ℝ)⁻¹) ^ 5)) *
            ∏ j ∈ range (n + 1), (1 - ((p₂ : ℝ)⁻¹) ^ (j + 5)) := fun n ↦ by
      rw [prod_range_succ', prod_range_succ']
      have hpos2 : 0 < 1 - ((p₂ : ℝ)⁻¹) ^ 5 := by linarith [(clm_term_bounds hp₂ 0).2]
      have hpos1 : 0 ≤ 1 - ((p₁ : ℝ)⁻¹) ^ 5 := by linarith [(clm_term_bounds hp₁ 0).2]
      have hrest : ∏ j ∈ range n, (1 - ((p₁ : ℝ)⁻¹) ^ (j + 1 + 5)) ≤
          ∏ j ∈ range n, (1 - ((p₂ : ℝ)⁻¹) ^ (j + 1 + 5)) :=
        prod_le_prod (fun j _ ↦ by linarith [(clm_term_bounds hp₁ (j + 1)).2])
          (fun j _ ↦ hterm_le (j + 1))
      calc (∏ j ∈ range n, (1 - ((p₁ : ℝ)⁻¹) ^ (j + 1 + 5))) * (1 - ((p₁ : ℝ)⁻¹) ^ 5)
          ≤ (∏ j ∈ range n, (1 - ((p₂ : ℝ)⁻¹) ^ (j + 1 + 5))) * (1 - ((p₁ : ℝ)⁻¹) ^ 5) :=
            mul_le_mul_of_nonneg_right hrest hpos1
        _ = ((1 - ((p₁ : ℝ)⁻¹) ^ 5) / (1 - ((p₂ : ℝ)⁻¹) ^ 5)) *
            ((∏ j ∈ range n, (1 - ((p₂ : ℝ)⁻¹) ^ (j + 1 + 5))) * (1 - ((p₂ : ℝ)⁻¹) ^ 5)) := by
            rw [mul_comm (∏ j ∈ range n, (1 - ((p₂ : ℝ)⁻¹) ^ (j + 1 + 5))) (1 - ((p₂ : ℝ)⁻¹) ^ 5),
              ← mul_assoc, div_mul_cancel₀ _ hpos2.ne', mul_comm]
    let c : ℝ := (1 - ((p₁ : ℝ)⁻¹) ^ 5) / (1 - ((p₂ : ℝ)⁻¹) ^ 5)
    have hlim : clmEulerProduct p₁ ≤ c * clmEulerProduct p₂ :=
      le_of_tendsto_of_tendsto (ht1.comp (tendsto_add_atTop_nat 1))
        ((ht2.comp (tendsto_add_atTop_nat 1)).const_mul c) (Eventually.of_forall hfactor)
    have hc_lt1 : c < 1 := (div_lt_one (by linarith [(clm_term_bounds hp₂ 0).2])).mpr hterm0_lt
    have hpos_p2 : 0 < clmEulerProduct p₂ := (clm_multipliable hp₂).2.2.1
    nlinarith
  · -- P(5) ≥ 2499/2500
    have h := (clm_multipliable (p := 5) (by norm_num)).2.1
    norm_num at h
    exact h
  · -- P(p) → 1 as p → ∞
    have hlow : Tendsto (fun p : ℕ ↦ 1 - 1 / ((p : ℝ) ^ 4 * ((p : ℝ) - 1))) atTop (𝓝 1) := by
      have hden : Tendsto (fun p : ℕ ↦ (p : ℝ) ^ 4 * ((p : ℝ) - 1)) atTop atTop := by
        refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨max 2 (Nat.ceil (max B 0) + 1), fun p hp ↦ ?_⟩
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (le_of_max_le_left hp)
        have hpB : max B 0 + 1 ≤ (p : ℝ) := by
          have : Nat.ceil (max B 0) + 1 ≤ p := le_of_max_le_right hp
          have h1 : max B 0 ≤ (Nat.ceil (max B 0) : ℝ) := Nat.le_ceil _
          have h2 : ((Nat.ceil (max B 0) + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast this
          push_cast at h2; linarith
        have h4 : (1 : ℝ) ≤ (p : ℝ) ^ 4 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hp2 4; linarith
        nlinarith [le_max_left B 0]
      have hinv : Tendsto (fun p : ℕ ↦ 1 / ((p : ℝ) ^ 4 * ((p : ℝ) - 1))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hden
      simpa using tendsto_const_nhds.sub hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (2 : ℕ)] with p hp
      exact (clm_multipliable hp).2.1
    · filter_upwards [eventually_ge_atTop (2 : ℕ)] with p hp
      exact (clm_multipliable hp).2.2.2.le
  · -- abelian group quotient mechanism
    intro G _ g₁ g₂ g₃ hsum
    have hcl : AddSubgroup.closure ({g₁, g₂, g₃} : Set G) =
        AddSubgroup.closure ({g₁, g₂} : Set G) := by
      apply le_antisymm
      · rw [AddSubgroup.closure_le]
        intro x hx
        rcases hx with rfl | rfl | rfl
        · exact AddSubgroup.subset_closure (by simp)
        · exact AddSubgroup.subset_closure (by simp)
        · have hg3 : x = -(g₁ + g₂) := eq_neg_of_add_eq_zero_right hsum
          rw [hg3]
          exact AddSubgroup.neg_mem _ (AddSubgroup.add_mem _
            (AddSubgroup.subset_closure (by simp)) (AddSubgroup.subset_closure (by simp)))
      · exact AddSubgroup.closure_mono (by intro x hx; rcases hx with rfl | rfl <;> simp)
    refine ⟨hcl, fun x ↦ ?_⟩
    rw [hcl]
    exact QuotientAddGroup.eq_zero_iff x
  · -- polynomial discriminant = 3^2 * 788692
    norm_num
  · -- three distinct real roots via IVT
    have hc : Continuous tayaPoly := by unfold tayaPoly; fun_prop
    have h1 : ∃ r₁ ∈ Set.Icc (-15 : ℝ) (-10), tayaPoly r₁ = 0 :=
      intermediate_value_Icc (by norm_num) hc.continuousOn
        ⟨by unfold tayaPoly; norm_num, by unfold tayaPoly; norm_num⟩
    have h2 : ∃ r₂ ∈ Set.Icc (-10 : ℝ) 0, tayaPoly r₂ = 0 :=
      intermediate_value_Icc' (by norm_num) hc.continuousOn
        ⟨by unfold tayaPoly; norm_num, by unfold tayaPoly; norm_num⟩
    have h3 : ∃ r₃ ∈ Set.Icc (0 : ℝ) 20, tayaPoly r₃ = 0 :=
      intermediate_value_Icc (by norm_num) hc.continuousOn
        ⟨by unfold tayaPoly; norm_num, by unfold tayaPoly; norm_num⟩
    obtain ⟨r₁, ⟨hr1a, hr1b⟩, hz1⟩ := h1
    obtain ⟨r₂, ⟨hr2a, hr2b⟩, hz2⟩ := h2
    obtain ⟨r₃, ⟨hr3a, hr3b⟩, hz3⟩ := h3
    have hne1 : r₁ ≠ -10 := by intro h; rw [h] at hz1; unfold tayaPoly at hz1; norm_num at hz1
    have hne2 : r₂ ≠ 0 := by intro h; rw [h] at hz2; unfold tayaPoly at hz2; norm_num at hz2
    have hne3 : r₃ ≠ 0 := by intro h; rw [h] at hz3; unfold tayaPoly at hz3; norm_num at hz3
    refine ⟨r₁, r₂, r₃, ?_, ?_, hz1, hz2, hz3⟩
    · exact lt_of_lt_of_le (lt_of_le_of_ne hr1b hne1) hr2a
    · exact lt_of_lt_of_le (lt_of_le_of_ne hr2b hne2) hr3a
  · -- no roots mod 7
    intro x
    simp [tayaPolyInt]
    fin_cases x <;> decide
  · -- Hensel witness at x = 1 for f
    simp only [tayaPolyInt, Polynomial.derivative_sub, Polynomial.derivative_pow,
      Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one]
    norm_num
  · -- f(3y) = 9 * g(y)
    intro y
    simp only [tayaPolyInt, tayaScaledInt, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  · -- Hensel witness at y = 1 for g
    simp only [tayaScaledInt, Polynomial.derivative_sub, Polynomial.derivative_pow,
      Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one]
    norm_num
  · -- Hensel witness at y = 2 for g
    simp only [tayaScaledInt, Polynomial.derivative_sub, Polynomial.derivative_pow,
      Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one]
    norm_num
