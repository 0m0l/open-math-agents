import OMAStatements.S_mo_422815

/-!
# Counterexample to normed subspace improvement for the higher-power maximal operator

We refute the existence of a normed subspace strictly inside weak $L^1$ that accepts a bounded
higher-power maximal operator on the unit interval for $n = 1$ and $\alpha = 1$.
For an arbitrarily large integer $K \ge 6$, we place $K$ concentrated unit-$L^1$ spikes along
$[0, 1/4]$ and average their maximal functions in the normed subspace $X$.
By the triangle inequality for the norm on $X$, the average has uniformly bounded $X$-norm,
whereas a pointwise harmonic lower bound on $[0, 1/4]$ forces its weak $L^1$ level at a large
threshold to exceed any fixed constant multiple of the bound.
-/

open MeasureTheory Set Filter
open scoped ENNReal BigOperators

namespace OMA.P_mo_422815

private lemma sum_range_one_div_add_four_unbounded (M : ℝ) :
    ∃ N : ℕ, M < ∑ s ∈ Finset.range N, (1 : ℝ) / ((s : ℝ) + 4) := by
  have ht := Real.tendsto_sum_range_one_div_nat_succ_atTop
  rw [Filter.tendsto_atTop_atTop] at ht
  obtain ⟨N0, hN0⟩ := ht (M + 2)
  refine ⟨N0, ?_⟩
  have hbound := hN0 (N0 + 3) (Nat.le_add_right N0 3)
  rw [Nat.add_comm N0 3, Finset.sum_range_add] at hbound
  have hhead : ∑ i ∈ Finset.range 3, (1 : ℝ) / ((i : ℝ) + 1) ≤ 2 := by
    norm_num [Finset.sum_range_succ]
  have htail :
      (∑ x ∈ Finset.range N0, (1 : ℝ) / (((3 + x : ℕ) : ℝ) + 1)) =
        ∑ s ∈ Finset.range N0, (1 : ℝ) / ((s : ℝ) + 4) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    push_cast
    ring
  linarith

private lemma real_ball_subset_dom_of_mem_Icc {x c ε : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (1 / 4)) (hc : c ∈ Set.Icc (0 : ℝ) (1 / 4))
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 64) :
    Metric.ball x (|x - c| + 2 * ε) ⊆ Metric.ball (0 : ℝ) 1 := by
  intro y hy
  rw [Metric.mem_ball, Real.dist_eq] at hy
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 / 4 := hx.2
  have hc0 : 0 ≤ c := hc.1
  have hc1 : c ≤ 1 / 4 := hc.2
  have hdiff : |x - c| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hy_abs : |y| ≤ |y - x| + |x| := by
    simpa [sub_add_cancel] using abs_add_le (y - x) x
  have hx_abs : |x| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, hx1⟩
  linarith

private lemma ball_le_one_of_subset_unit_ball {x r : ℝ}
    (hsub : Metric.ball x r ⊆ Metric.ball (0 : ℝ) 1) : r ≤ 1 := by
  by_contra! hgt
  let δ : ℝ := (r + 1) / 2
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hδ_lt : δ < r := by dsimp [δ]; linarith
  have hδ_gt : 1 < δ := by dsimp [δ]; linarith
  have hp : x + δ ∈ Metric.ball x r := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ0]
    exact hδ_lt
  have hm : x - δ ∈ Metric.ball x r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ0]
    exact hδ_lt
  have hp1 := hsub hp
  have hm1 := hsub hm
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hp1 hm1
  have h1 := (abs_lt.mp hp1).2
  have h2 := (abs_lt.mp hm1).1
  linarith

private lemma spike_integral_eq_one {c ε : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) (1 / 4))
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 64) :
    let f : ℝ → ℝ := (Metric.ball c ε).indicator (fun _ => (2 * ε)⁻¹)
    Integrable f (OMA.S_mo_422815.μ (E := ℝ)) ∧
      ∫ y, |f y| ∂(OMA.S_mo_422815.μ (E := ℝ)) = 1 := by
  intro f
  have hsub : Metric.ball c ε ⊆ OMA.S_mo_422815.dom (E := ℝ) := by
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    rw [OMA.S_mo_422815.dom, Metric.mem_ball, Real.dist_eq, sub_zero]
    have hc_abs : |c| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hc.1], hc.2⟩
    have hy_abs : |y| ≤ |y - c| + |c| := by
      simpa [sub_add_cancel] using abs_add_le (y - c) c
    linarith
  have hvol_lt : volume (Metric.ball c ε) < ⊤ := by
    rw [Real.volume_ball]
    exact ENNReal.ofReal_lt_top
  have hint_on : IntegrableOn (fun _ : ℝ => (2 * ε)⁻¹) (Metric.ball c ε) volume :=
    integrableOn_const hvol_lt.ne
  have hint_vol : Integrable f volume :=
    (integrable_indicator_iff measurableSet_ball).mpr hint_on
  have hint_μ : Integrable f (OMA.S_mo_422815.μ (E := ℝ)) := hint_vol.restrict
  refine ⟨hint_μ, ?_⟩
  have h_abs : (fun y => |f y|) = f := by
    funext y
    apply abs_of_nonneg
    by_cases hy : y ∈ Metric.ball c ε
    · simp [f, hy, hε0.le]
    · simp [f, hy]
  rw [h_abs, OMA.S_mo_422815.μ, setIntegral_indicator measurableSet_ball]
  rw [Set.inter_eq_self_of_subset_right hsub, setIntegral_const, smul_eq_mul]
  rw [Real.volume_real_ball hε0.le]
  field_simp [hε0.ne']

private lemma maximal_spike_le {c ε x : ℝ} (hε0 : 0 < ε) :
    BddAbove {v | ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ OMA.S_mo_422815.dom (E := ℝ) ∧
      v = (∫ y in Metric.ball x r, |(Metric.ball c ε).indicator (fun _ => (2 * ε)⁻¹) y|) ^
        (1 + (1 : ℝ)) / r ^ (Module.finrank ℝ ℝ)} := by
  refine ⟨ε⁻¹ ^ 2, ?_⟩
  rintro v ⟨r, hr0, hsub, rfl⟩
  let f : ℝ → ℝ := (Metric.ball c ε).indicator (fun _ => (2 * ε)⁻¹)
  have hr1 : r ≤ 1 := ball_le_one_of_subset_unit_ball hsub
  have hf_le : ∀ y, |f y| ≤ (2 * ε)⁻¹ := by
    intro y
    by_cases hy : y ∈ Metric.ball c ε
    · rw [show f y = (2 * ε)⁻¹ by simp [f, hy]]
      rw [abs_of_pos (by positivity)]
    · rw [show f y = 0 by simp [f, hy], abs_zero]
      positivity
  have hvol_lt : volume (Metric.ball x r) < ⊤ := by
    rw [Real.volume_ball]
    exact ENNReal.ofReal_lt_top
  have hconst_int : IntegrableOn (fun _ : ℝ => (2 * ε)⁻¹) (Metric.ball x r) volume :=
    integrableOn_const hvol_lt.ne
  have hf_aesm : AEStronglyMeasurable (fun y => |f y|) (volume.restrict (Metric.ball x r)) :=
    ((aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ => (2 * ε)⁻¹)
      (volume.restrict (Metric.ball x r))).indicator measurableSet_ball).norm
  have hf_int : IntegrableOn (fun y => |f y|) (Metric.ball x r) volume :=
    Integrable.mono' hconst_int hf_aesm
      (ae_of_all _ fun y => by simpa [Real.norm_eq_abs, abs_abs] using hf_le y)
  have hint_le : ∫ y in Metric.ball x r, |f y| ≤ r / ε := by
    calc
      ∫ y in Metric.ball x r, |f y|
          ≤ ∫ _ in Metric.ball x r, (2 * ε)⁻¹ :=
            setIntegral_mono_on hf_int hconst_int measurableSet_ball fun y _ => hf_le y
      _ = volume.real (Metric.ball x r) * (2 * ε)⁻¹ := by
            rw [setIntegral_const, smul_eq_mul]
      _ = (2 * r) * (2 * ε)⁻¹ := by
            rw [Real.volume_real_ball hr0.le]
      _ = r / ε := by field_simp [hε0.ne']
  have hint_nonneg : 0 ≤ ∫ y in Metric.ball x r, |f y| :=
    integral_nonneg fun _ => abs_nonneg _
  rw [Module.finrank_self, pow_one]
  have hpow : (∫ y in Metric.ball x r, |f y|) ^ (1 + (1 : ℝ)) =
      (∫ y in Metric.ball x r, |f y|) ^ (2 : ℕ) := by
    have h2 : (1 + (1 : ℝ)) = ((2 : ℕ) : ℝ) := by norm_num
    rw [h2, Real.rpow_natCast]
  rw [hpow]
  have hsq : (∫ y in Metric.ball x r, |f y|) ^ 2 ≤ (r / ε) ^ 2 :=
    pow_le_pow_left₀ hint_nonneg hint_le 2
  have hdiv : (∫ y in Metric.ball x r, |f y|) ^ 2 / r ≤ (r / ε) ^ 2 / r :=
    div_le_div_of_nonneg_right hsq hr0.le
  have hrew : (r / ε) ^ 2 / r = r * ε⁻¹ ^ 2 := by field_simp [hr0.ne', hε0.ne']
  calc
    (∫ y in Metric.ball x r, |f y|) ^ 2 / r ≤ r * ε⁻¹ ^ 2 := hdiv.trans_eq hrew
    _ ≤ 1 * ε⁻¹ ^ 2 := mul_le_mul_of_nonneg_right hr1 (by positivity)
    _ = ε⁻¹ ^ 2 := one_mul _

private lemma maximal_spike_lower {c ε x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (1 / 4)) (hc : c ∈ Set.Icc (0 : ℝ) (1 / 4))
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 64) :
    (|x - c| + 2 * ε)⁻¹ ≤
      OMA.S_mo_422815.maximal (E := ℝ) 1 ((Metric.ball c ε).indicator (fun _ => (2 * ε)⁻¹)) x := by
  let f : ℝ → ℝ := (Metric.ball c ε).indicator (fun _ => (2 * ε)⁻¹)
  let r : ℝ := |x - c| + 2 * ε
  have hr0 : 0 < r := by positivity
  have hsub_dom : Metric.ball x r ⊆ OMA.S_mo_422815.dom (E := ℝ) :=
    real_ball_subset_dom_of_mem_Icc hx hc hε0 hε
  have hsub_ball : Metric.ball c ε ⊆ Metric.ball x r := by
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    rw [Metric.mem_ball, Real.dist_eq]
    have htri : |y - x| ≤ |y - c| + |c - x| := by
      simpa [sub_add_sub_cancel] using abs_add_le (y - c) (c - x)
    rw [abs_sub_comm c x] at htri
    dsimp [r]
    linarith
  have h_abs : (fun y => |f y|) = f := by
    funext y
    apply abs_of_nonneg
    by_cases hy : y ∈ Metric.ball c ε
    · simp [f, hy, hε0.le]
    · simp [f, hy]
  have hint_eq : ∫ y in Metric.ball x r, |f y| = 1 := by
    rw [h_abs, setIntegral_indicator measurableSet_ball]
    rw [Set.inter_eq_self_of_subset_right hsub_ball, setIntegral_const, smul_eq_mul]
    rw [Real.volume_real_ball hε0.le]
    field_simp [hε0.ne']
  have hmem :
      r⁻¹ ∈ {v | ∃ r' : ℝ, 0 < r' ∧ Metric.ball x r' ⊆ OMA.S_mo_422815.dom (E := ℝ) ∧
        v = (∫ y in Metric.ball x r', |f y|) ^ (1 + (1 : ℝ)) / r' ^ (Module.finrank ℝ ℝ)} := by
    refine ⟨r, hr0, hsub_dom, ?_⟩
    rw [hint_eq, Real.one_rpow, Module.finrank_self, pow_one, one_div]
  exact le_csSup (maximal_spike_le hε0) hmem

private lemma sum_inverse_dist_lower {K : ℕ} (hK : 6 ≤ K) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    let ε : ℝ := 1 / (16 * (K : ℝ) ^ 2)
    4 * (K : ℝ) * ∑ s ∈ Finset.range (K / 3), (1 : ℝ) / ((s : ℝ) + 4) ≤
      ∑ j : Fin K, (|x - (j : ℝ) / (4 * (K : ℝ))| + 2 * ε)⁻¹ := by
  intro ε
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have h2ε : 2 * ε ≤ 1 / (4 * (K : ℝ)) := by
    dsimp [ε]
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  let m : ℕ := Nat.floor (4 * (K : ℝ) * x)
  have hm_nonneg : 0 ≤ 4 * (K : ℝ) * x := mul_nonneg (by positivity) hx.1
  have hm_le_x : (m : ℝ) ≤ 4 * (K : ℝ) * x := Nat.floor_le hm_nonneg
  have hx_lt_m : 4 * (K : ℝ) * x < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm_le_K : m ≤ K := by
    have h4Kx : 4 * (K : ℝ) * x ≤ (K : ℝ) := by nlinarith [hx.2]
    exact Nat.floor_le_of_le h4Kx
  let phi : Fin K → ℝ := fun j => (|x - (j : ℝ) / (4 * (K : ℝ))| + 2 * ε)⁻¹
  by_cases hhalf : m ≤ K / 2
  · let idx : ℕ → Fin K := fun s =>
      if hs : s < K / 3 then ⟨m + s + 1, by omega⟩ else ⟨0, by omega⟩
    have h_inj : Set.InjOn idx (Finset.range (K / 3)) := by
      intro a ha b hb hab
      rw [Finset.coe_range, Set.mem_Iio] at ha hb
      simp only [idx, dif_pos ha, dif_pos hb, Fin.mk.injEq] at hab
      omega
    have h_img_eq :
        ∑ s ∈ Finset.range (K / 3), phi (idx s) =
          ∑ j ∈ (Finset.range (K / 3)).image idx, phi j :=
      (Finset.sum_image (f := phi) (fun a ha b hb => h_inj ha hb)).symm
    have hsub_sum :
        ∑ s ∈ Finset.range (K / 3), phi (idx s) ≤ ∑ j : Fin K, phi j := by
      rw [h_img_eq]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
      intro j _ _
      dsimp [phi]
      positivity
    refine le_trans ?_ hsub_sum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs => ?_
    rw [Finset.mem_range] at hs
    dsimp [phi]
    simp only [idx, dif_pos hs, Fin.val_mk]
    have hdist : |x - ((m + s + 1 : ℕ) : ℝ) / (4 * (K : ℝ))| ≤ ((s : ℝ) + 2) / (4 * (K : ℝ)) := by
      have hcast : ((m + s + 1 : ℕ) : ℝ) = (m : ℝ) + (s : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      refine abs_le.mpr ⟨?_, ?_⟩
      · have hmx : (m : ℝ) / (4 * (K : ℝ)) ≤ x := (div_le_iff₀ (by positivity)).mpr (by linarith [hm_le_x])
        have hdiff : -(((s : ℝ) + 2) / (4 * (K : ℝ))) ≤ x - ((m : ℝ) + (s : ℝ) + 1) / (4 * (K : ℝ)) := by
          have : -(((s : ℝ) + 2) / (4 * (K : ℝ))) ≤ (m : ℝ) / (4 * (K : ℝ)) - ((m : ℝ) + (s : ℝ) + 1) / (4 * (K : ℝ)) := by
            have h1 : (m : ℝ) / (4 * (K : ℝ)) - ((m : ℝ) + (s : ℝ) + 1) / (4 * (K : ℝ)) =
                -(((s : ℝ) + 1) / (4 * (K : ℝ))) := by ring
            rw [h1, neg_le_neg_iff]
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          linarith
        exact hdiff
      · have hxm : x ≤ ((m : ℝ) + 1) / (4 * (K : ℝ)) := (le_div_iff₀ (by positivity)).mpr (by linarith [hx_lt_m])
        have hdiff : x - ((m : ℝ) + (s : ℝ) + 1) / (4 * (K : ℝ)) ≤ ((s : ℝ) + 2) / (4 * (K : ℝ)) := by
          have h1 : ((m : ℝ) + 1) / (4 * (K : ℝ)) - ((m : ℝ) + (s : ℝ) + 1) / (4 * (K : ℝ)) =
              (-(s : ℝ)) / (4 * (K : ℝ)) := by ring
          have h2 : (-(s : ℝ)) / (4 * (K : ℝ)) ≤ ((s : ℝ) + 2) / (4 * (K : ℝ)) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
          linarith
        exact hdiff
    have hdenom : |x - ((m + s + 1 : ℕ) : ℝ) / (4 * (K : ℝ))| + 2 * ε ≤
        ((s : ℝ) + 4) / (4 * (K : ℝ)) := by
      have h1 : ((s : ℝ) + 2) / (4 * (K : ℝ)) + 1 / (4 * (K : ℝ)) = ((s : ℝ) + 3) / (4 * (K : ℝ)) := by ring
      have h2 : ((s : ℝ) + 3) / (4 * (K : ℝ)) ≤ ((s : ℝ) + 4) / (4 * (K : ℝ)) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hpos1 : 0 < |x - ((m + s + 1 : ℕ) : ℝ) / (4 * (K : ℝ))| + 2 * ε := by positivity
    have hinv := inv_anti₀ hpos1 hdenom
    have hrew : 4 * (K : ℝ) * ((1 : ℝ) / ((s : ℝ) + 4)) = (((s : ℝ) + 4) / (4 * (K : ℝ)))⁻¹ := by
      field_simp [hKpos.ne']
    exact hrew ▸ hinv
  · let idx : ℕ → Fin K := fun s =>
      if hs : s < K / 3 then ⟨m - 2 - s, by omega⟩ else ⟨0, by omega⟩
    have h_inj : Set.InjOn idx (Finset.range (K / 3)) := by
      intro a ha b hb hab
      rw [Finset.coe_range, Set.mem_Iio] at ha hb
      simp only [idx, dif_pos ha, dif_pos hb, Fin.mk.injEq] at hab
      omega
    have h_img_eq :
        ∑ s ∈ Finset.range (K / 3), phi (idx s) =
          ∑ j ∈ (Finset.range (K / 3)).image idx, phi j :=
      (Finset.sum_image (f := phi) (fun a ha b hb => h_inj ha hb)).symm
    have hsub_sum :
        ∑ s ∈ Finset.range (K / 3), phi (idx s) ≤ ∑ j : Fin K, phi j := by
      rw [h_img_eq]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
      intro j _ _
      dsimp [phi]
      positivity
    refine le_trans ?_ hsub_sum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs => ?_
    rw [Finset.mem_range] at hs
    dsimp [phi]
    simp only [idx, dif_pos hs, Fin.val_mk]
    have hm_sub : 2 + s ≤ m := by omega
    have hdist : |x - ((m - 2 - s : ℕ) : ℝ) / (4 * (K : ℝ))| ≤ ((s : ℝ) + 3) / (4 * (K : ℝ)) := by
      have hcast : ((m - 2 - s : ℕ) : ℝ) = (m : ℝ) - 2 - (s : ℝ) := by
        rw [Nat.sub_sub, Nat.cast_sub hm_sub]
        push_cast
        ring
      rw [hcast]
      refine abs_le.mpr ⟨?_, ?_⟩
      · have hmx : (m : ℝ) / (4 * (K : ℝ)) ≤ x := (div_le_iff₀ (by positivity)).mpr (by linarith [hm_le_x])
        have h1 : -(((s : ℝ) + 3) / (4 * (K : ℝ))) ≤ (m : ℝ) / (4 * (K : ℝ)) - ((m : ℝ) - 2 - (s : ℝ)) / (4 * (K : ℝ)) := by
          have h2 : (m : ℝ) / (4 * (K : ℝ)) - ((m : ℝ) - 2 - (s : ℝ)) / (4 * (K : ℝ)) =
              ((s : ℝ) + 2) / (4 * (K : ℝ)) := by ring
          rw [h2]
          exact le_trans (by linarith [show (0 : ℝ) ≤ ((s : ℝ) + 3) / (4 * (K : ℝ)) by positivity])
            (by positivity : (0 : ℝ) ≤ ((s : ℝ) + 2) / (4 * (K : ℝ)))
        linarith
      · have hxm : x ≤ ((m : ℝ) + 1) / (4 * (K : ℝ)) := (le_div_iff₀ (by positivity)).mpr (by linarith [hx_lt_m])
        have h1 : ((m : ℝ) + 1) / (4 * (K : ℝ)) - ((m : ℝ) - 2 - (s : ℝ)) / (4 * (K : ℝ)) =
            ((s : ℝ) + 3) / (4 * (K : ℝ)) := by ring
        linarith
    have hdenom : |x - ((m - 2 - s : ℕ) : ℝ) / (4 * (K : ℝ))| + 2 * ε ≤
        ((s : ℝ) + 4) / (4 * (K : ℝ)) := by
      have h1 : ((s : ℝ) + 3) / (4 * (K : ℝ)) + 1 / (4 * (K : ℝ)) = ((s : ℝ) + 4) / (4 * (K : ℝ)) := by ring
      linarith
    have hpos1 : 0 < |x - ((m - 2 - s : ℕ) : ℝ) / (4 * (K : ℝ))| + 2 * ε := by positivity
    have hinv := inv_anti₀ hpos1 hdenom
    have hrew : 4 * (K : ℝ) * ((1 : ℝ) / ((s : ℝ) + 4)) = (((s : ℝ) + 4) / (4 * (K : ℝ)))⁻¹ := by
      field_simp [hKpos.ne']
    exact hrew ▸ hinv

private lemma core_norm_fin_sum_le {X : Type*} [AddCommGroup X] [Module ℝ X] (N : X → ℝ)
    (hCore : letI : Norm X := ⟨N⟩; NormedSpace.Core ℝ X) {K : ℕ} (u : Fin K → X) :
    N (∑ i : Fin K, u i) ≤ ∑ i : Fin K, N (u i) := by
  let _ : Norm X := ⟨N⟩
  have hadd : ∀ x y : X, N (x + y) ≤ N x + N y := hCore.norm_triangle
  have hsmul : ∀ (c : ℝ) (x : X), N (c • x) = ‖c‖ * N x := hCore.norm_smul
  have hzero : N 0 = 0 := by
    have h := hsmul 0 0
    simpa using h
  have hfin : ∀ s : Finset (Fin K), N (∑ i ∈ s, u i) ≤ ∑ i ∈ s, N (u i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [hzero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (hadd _ _).trans (add_le_add (le_refl _) ih)
  exact hfin Finset.univ

private lemma core_norm_smul {X : Type*} [AddCommGroup X] [Module ℝ X] (N : X → ℝ)
    (hCore : letI : Norm X := ⟨N⟩; NormedSpace.Core ℝ X) (c : ℝ) (x : X) :
    N (c • x) = ‖c‖ * N x := by
  let _ : Norm X := ⟨N⟩
  exact hCore.norm_smul c x

end OMA.P_mo_422815

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_422815.main) := by
  intro hmain
  have hR := hmain ℝ (by simp) 1 one_pos
  rcases hR with ⟨X, N, hNorm, _, C, hC_pos, p, _, hbound⟩
  rcases hNorm with ⟨hCore, _, C₀, hC₀_pos, hWL⟩
  have hnorm_smul : ∀ (c : ℝ) (x : X), N (c • x) = ‖c‖ * N x :=
    OMA.P_mo_422815.core_norm_smul N hCore
  obtain ⟨N0, hN0⟩ := OMA.P_mo_422815.sum_range_one_div_add_four_unbounded (2 * C₀ * C + 1)
  let K : ℕ := max 6 (3 * N0)
  have hK6 : 6 ≤ K := le_max_left 6 (3 * N0)
  have hN0_le : N0 ≤ K / 3 := by
    have : 3 * N0 ≤ K := le_max_right 6 (3 * N0)
    omega
  have hsum_big :
      2 * C₀ * C + 1 < ∑ s ∈ Finset.range (K / 3), (1 : ℝ) / ((s : ℝ) + 4) := by
    refine hN0.trans_le ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN0_le) ?_
    intro s _ _
    positivity
  let ε : ℝ := 1 / (16 * (K : ℝ) ^ 2)
  have hε0 : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 64 := by
    dsimp [ε]
    have hK1 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 2 ≤ K)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  let f : Fin K → ℝ → ℝ := fun j =>
    (Metric.ball ((j : ℝ) / (4 * (K : ℝ))) ε).indicator (fun _ => (2 * ε)⁻¹)
  have hf_props :
      ∀ j : Fin K, Integrable (f j) (OMA.S_mo_422815.μ (E := ℝ)) ∧
        ∫ y, |f j y| ∂(OMA.S_mo_422815.μ (E := ℝ)) = 1 := by
    intro j
    have hc : ((j : ℝ) / (4 * (K : ℝ))) ∈ Set.Icc (0 : ℝ) (1 / 4) := by
      refine ⟨by positivity, ?_⟩
      have hj : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast j.isLt.le
      have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact OMA.P_mo_422815.spike_integral_eq_one hc hε0 hε_le
  choose hf_meas hmem_X hN_le using fun j => hbound (f j) (hf_props j).1
  let m : Fin K → X := fun j => ⟨AEEqFun.mk (OMA.S_mo_422815.maximal (E := ℝ) 1 (f j)) (hf_meas j), hmem_X j⟩
  let gSub : X := ((K : ℝ)⁻¹) • ∑ j : Fin K, m j
  have hgSub_norm : N gSub ≤ C := by
    have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
    have hsum_fin : N (∑ j : Fin K, m j) ≤ ∑ j : Fin K, N (m j) :=
      OMA.P_mo_422815.core_norm_fin_sum_le N hCore m
    have h_each : ∀ j : Fin K, N (m j) ≤ C := by
      intro j
      have hb := hN_le j
      rw [(hf_props j).2, Real.one_rpow, mul_one] at hb
      exact hb
    calc
      N gSub = ‖(K : ℝ)⁻¹‖ * N (∑ j : Fin K, m j) := hnorm_smul _ _
      _ = (K : ℝ)⁻¹ * N (∑ j : Fin K, m j) := by
            rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hKpos)]
      _ ≤ (K : ℝ)⁻¹ * ∑ j : Fin K, N (m j) :=
            mul_le_mul_of_nonneg_left hsum_fin (inv_nonneg.mpr hKpos.le)
      _ ≤ (K : ℝ)⁻¹ * ∑ _j : Fin K, C := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => h_each j) ?_
            positivity
      _ = (K : ℝ)⁻¹ * ((K : ℝ) * C) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = C := by field_simp [hKpos.ne']
  let g : OMA.S_mo_422815.Classes (E := ℝ) := (gSub : OMA.S_mo_422815.Classes (E := ℝ))
  have hg_ae :
      g =ᵐ[OMA.S_mo_422815.μ (E := ℝ)] fun x =>
        (K : ℝ)⁻¹ * ∑ j : Fin K, OMA.S_mo_422815.maximal (E := ℝ) 1 (f j) x := by
    have hcoe_sum :
        (↑(∑ j : Fin K, m j) : OMA.S_mo_422815.Classes (E := ℝ)) =ᵐ[OMA.S_mo_422815.μ (E := ℝ)]
          fun x => ∑ j : Fin K, OMA.S_mo_422815.maximal (E := ℝ) 1 (f j) x := by
      have h_coe_sub :
          (↑(∑ j : Fin K, m j) : OMA.S_mo_422815.Classes (E := ℝ)) =
            ∑ j : Fin K, (m j : OMA.S_mo_422815.Classes (E := ℝ)) :=
        AddSubmonoidClass.coe_finsetSum m Finset.univ
      rw [h_coe_sub]
      have h_each_ae :
          ∀ j : Fin K,
            ((m j : OMA.S_mo_422815.Classes (E := ℝ)) : ℝ → ℝ) =ᵐ[OMA.S_mo_422815.μ (E := ℝ)]
              OMA.S_mo_422815.maximal (E := ℝ) 1 (f j) :=
        fun j => AEEqFun.coeFn_mk _ (hf_meas j)
      have h_fin :
          ∀ s : Finset (Fin K),
            (⇑(∑ j ∈ s, (m j : OMA.S_mo_422815.Classes (E := ℝ))) : ℝ → ℝ)
              =ᵐ[OMA.S_mo_422815.μ (E := ℝ)]
              fun x => ∑ j ∈ s, OMA.S_mo_422815.maximal (E := ℝ) 1 (f j) x := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          exact AEEqFun.coeFn_zero
        | @insert j s hj ih =>
          simp only [Finset.sum_insert hj]
          exact (AEEqFun.coeFn_add _ _).trans ((h_each_ae j).add ih)
      exact h_fin Finset.univ
    have hg_def : g = (K : ℝ)⁻¹ • (↑(∑ j : Fin K, m j) : OMA.S_mo_422815.Classes (E := ℝ)) := rfl
    rw [hg_def]
    refine (AEEqFun.coeFn_smul (K : ℝ)⁻¹ _).trans ?_
    filter_upwards [hcoe_sum] with x hx
    rw [Pi.smul_apply, smul_eq_mul, hx]
  let T : ℝ := 2 * ∑ s ∈ Finset.range (K / 3), (1 : ℝ) / ((s : ℝ) + 4)
  have hT_pos : 0 < T := by
    have hKpos : 0 < K / 3 := by omega
    dsimp [T]
    have h0 : 0 ∈ Finset.range (K / 3) := Finset.mem_range.mpr hKpos
    have hsum_pos : 0 < ∑ s ∈ Finset.range (K / 3), (1 : ℝ) / ((s : ℝ) + 4) :=
      Finset.sum_pos (fun s _ => by positivity) ⟨0, h0⟩
    linarith
  have h_lower_ae :
      ∀ᵐ x ∂(OMA.S_mo_422815.μ (E := ℝ)), x ∈ Set.Icc (0 : ℝ) (1 / 4) → T < |g x| := by
    filter_upwards [hg_ae] with x hx_eq hx_icc
    have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
    have hsum_j :
        4 * (K : ℝ) * ∑ s ∈ Finset.range (K / 3), (1 : ℝ) / ((s : ℝ) + 4) ≤
          ∑ j : Fin K, OMA.S_mo_422815.maximal (E := ℝ) 1 (f j) x := by
      refine (OMA.P_mo_422815.sum_inverse_dist_lower hK6 hx_icc).trans ?_
      refine Finset.sum_le_sum fun j _ => ?_
      have hc : ((j : ℝ) / (4 * (K : ℝ))) ∈ Set.Icc (0 : ℝ) (1 / 4) := by
        refine ⟨by positivity, ?_⟩
        have hj : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast j.isLt.le
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      exact OMA.P_mo_422815.maximal_spike_lower hx_icc hc hε0 hε_le
    have hmul :
        2 * T ≤ (K : ℝ)⁻¹ * ∑ j : Fin K, OMA.S_mo_422815.maximal (E := ℝ) 1 (f j) x := by
      have h1 := mul_le_mul_of_nonneg_left hsum_j (inv_nonneg.mpr hKpos.le)
      have h2 : (K : ℝ)⁻¹ * (4 * (K : ℝ) * ∑ s ∈ Finset.range (K / 3), (1 : ℝ) / ((s : ℝ) + 4)) =
          2 * T := by
        dsimp [T]
        field_simp [hKpos.ne']
        ring
      exact h2.symm.trans_le h1
    have hgx : 2 * T ≤ g x := hmul.trans_eq hx_eq.symm
    have hpos_gx : 0 ≤ g x := by linarith
    rw [abs_of_nonneg hpos_gx]
    linarith
  have hIcc_sub_dom : Set.Icc (0 : ℝ) (1 / 4) ⊆ OMA.S_mo_422815.dom (E := ℝ) := by
    intro y hy
    rw [OMA.S_mo_422815.dom, Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hy.1]
    linarith [hy.2]
  have hmeas_Icc :
      OMA.S_mo_422815.μ (E := ℝ) (Set.Icc (0 : ℝ) (1 / 4)) = ENNReal.ofReal (1 / 4) := by
    rw [OMA.S_mo_422815.μ, Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_self_of_subset_left hIcc_sub_dom, Real.volume_Icc]
    norm_num
  have hmeas_le :
      ENNReal.ofReal (1 / 4) ≤ OMA.S_mo_422815.μ (E := ℝ) {x | T < |g x|} := by
    rw [← hmeas_Icc]
    exact measure_mono_ae h_lower_ae
  have htoReal_le :
      1 / 4 ≤ ((OMA.S_mo_422815.μ (E := ℝ) {x | T < |g x|}).toReal) := by
    have hfin : OMA.S_mo_422815.μ (E := ℝ) {x | T < |g x|} ≠ ⊤ := by
      have hμ_univ : OMA.S_mo_422815.μ (E := ℝ) Set.univ < ⊤ := by
        rw [OMA.S_mo_422815.μ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
          OMA.S_mo_422815.dom, Real.volume_ball]
        exact ENNReal.ofReal_lt_top
      exact (measure_mono (Set.subset_univ _)).trans_lt hμ_univ |>.ne
    have h0 : (1 / 4 : ℝ) = (ENNReal.ofReal (1 / 4)).toReal := by norm_num
    rw [h0]
    exact ENNReal.toReal_mono hfin hmeas_le
  have hWL_lower : T / 4 ≤ OMA.S_mo_422815.weakLevel g T := by
    rw [OMA.S_mo_422815.weakLevel]
    nlinarith
  have hWL_upper : OMA.S_mo_422815.weakLevel g T ≤ C₀ * C := by
    exact (hWL gSub T hT_pos).trans (mul_le_mul_of_nonneg_left hgSub_norm hC₀_pos.le)
  have hT_big : 4 * (C₀ * C) < T := by
    dsimp [T]
    linarith
  linarith
