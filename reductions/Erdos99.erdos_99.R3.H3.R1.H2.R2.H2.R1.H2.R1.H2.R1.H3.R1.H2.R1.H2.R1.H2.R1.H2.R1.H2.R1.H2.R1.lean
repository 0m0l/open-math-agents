import OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Problem: Erdős Problem 99 (Step R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1)
-- Credit: @Stratkoss

/-!
# Quantitative rim smoothness `O(D^(-1/4))` and exact rim cardinality `|V| = floor(pi * D)` on `DeepRimStressedCore`

Splits `DeepRimStressedCore` (`B9.H2.R1.H2.R1.H2`) into:
- `H1` (`RimSmoothness`): every closed equilateral rim in the sub-Thue window satisfies
  `(1 - ⟪v - a, b - v⟫_ℝ) ^ 2 * D ≤ 5 * 10 ^ 7` at every rim vertex.
- `H2` (`DeepRimStressedSmooth`): `DeepRimStressedCore` upgraded unconditionally with
  exact rim cardinality `Real.pi * D - 1 < |V| < Real.pi * D` (from the Reinhardt squeeze)
  and quantitative rim smoothness `(1 - ⟪v - a, b - v⟫_ℝ) ^ 2 * D ≤ 5 * 10 ^ 7` at every
  rim vertex (derived from `H1` via the unconditional lemma `rim_deg_ge_two_of_stress`,
  which proves `∀ v ∈ V, 2 ≤ deg_V(v)` directly from the balanced rim stress `(ω, lam)`).
-/

open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal

namespace OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

lemma rim_card_exact {m : ℕ} {D : ℝ} (hD : 10 ≤ D)
    (hlo : 1 / (2 * Real.sin (Real.pi / (2 * (m : ℝ)))) ≤ D)
    (hhi : D ≤ 1 / Real.sin (Real.pi / (m : ℝ))) :
    Real.pi * D - 1 < (m : ℝ) ∧ (m : ℝ) < Real.pi * D := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt4 : Real.pi < 4 := Real.pi_lt_four
  have hm_ne0 : m ≠ 0 := by
    intro h0; subst h0; simp at hhi; linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm_ne0)
  have hsin_lt : Real.sin (Real.pi / (2 * (m : ℝ))) < Real.pi / (2 * (m : ℝ)) :=
    Real.sin_lt (by positivity)
  have hsin_pos1 : 0 < Real.sin (Real.pi / (2 * (m : ℝ))) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm_ne0
    nlinarith only [hpi_pos, hm1]
  have hlt_piD : (m : ℝ) < Real.pi * D := by
    have h1 : 1 ≤ D * (2 * Real.sin (Real.pi / (2 * (m : ℝ)))) :=
      (div_le_iff₀ (by positivity)).mp hlo
    have h2 : D * (2 * Real.sin (Real.pi / (2 * (m : ℝ)))) < D * (2 * (Real.pi / (2 * (m : ℝ)))) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hsin_lt (by norm_num)) (by linarith)
    have h3 : D * (2 * (Real.pi / (2 * (m : ℝ)))) = Real.pi * D / (m : ℝ) := by
      field_simp [hm_pos.ne']
    have h4 : 1 < Real.pi * D / (m : ℝ) := by linarith
    exact (one_lt_div hm_pos).mp h4
  have hm_ge10 : (10 : ℝ) ≤ (m : ℝ) := by
    by_contra! hmlt
    have hm_le9 : m ≤ 9 := by
      have : (m : ℝ) < (10 : ℝ) := hmlt
      exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this : m < 10)
    have hm_ne1 : m ≠ 1 := by
      intro h1; subst h1
      simp only [Nat.cast_one, div_one, Real.sin_pi, div_zero] at hhi
      linarith
    have hm_ge2 : 2 ≤ m := by omega
    have harg_pos : 0 < Real.pi / (m : ℝ) := by positivity
    have harg_le : Real.pi / (m : ℝ) ≤ Real.pi / 2 := by
      apply div_le_div_of_nonneg_left hpi_pos.le (by norm_num)
      exact_mod_cast hm_ge2
    have hsin_lb : 1 / 5 < Real.sin (Real.pi / (m : ℝ)) := by
      have harg_ge : 1 / 3 < Real.pi / (m : ℝ) := by
        rw [lt_div_iff₀ hm_pos]
        have : (m : ℝ) ≤ 9 := by exact_mod_cast hm_le9
        nlinarith only [hpi_gt3, this]
      have hsin_mono : Real.sin (1 / 3) ≤ Real.sin (Real.pi / (m : ℝ)) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hpi_pos]) harg_le harg_ge.le
      have hsin13 := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 3)
      linarith
    have hD_lt5 : D < 5 := by
      have h1 : 1 / Real.sin (Real.pi / (m : ℝ)) < 5 := by
        rw [div_lt_iff₀ (by linarith)]; linarith
      linarith
    linarith
  have harg_pos : 0 < Real.pi / (m : ℝ) := by positivity
  have hsin_gt := Real.sin_gt_sub_cube harg_pos
  have hsin_pos2 : 0 < Real.sin (Real.pi / (m : ℝ)) := by
    have h1 : (Real.pi / (m : ℝ)) ^ 2 < 6 := by
      have : Real.pi / (m : ℝ) < 1 := (div_lt_one hm_pos).mpr (by linarith)
      nlinarith only [this, harg_pos]
    have h2 : (Real.pi / (m : ℝ)) ^ 3 / 6 < Real.pi / (m : ℝ) := by
      have : (Real.pi / (m : ℝ)) ^ 3 = (Real.pi / (m : ℝ)) * (Real.pi / (m : ℝ)) ^ 2 := by ring
      nlinarith only [this, h1, harg_pos]
    linarith
  have hpiD_lt : Real.pi * D - 1 < (m : ℝ) := by
    have h1 : D * Real.sin (Real.pi / (m : ℝ)) ≤ 1 := (le_div_iff₀ hsin_pos2).mp hhi
    have h2 : D * (Real.pi / (m : ℝ) - (Real.pi / (m : ℝ)) ^ 3 / 6) < 1 := by
      have := mul_lt_mul_of_pos_left hsin_gt (by linarith : 0 < D)
      linarith
    have hmul := mul_lt_mul_of_pos_left h2 hm_pos
    have hexp : (m : ℝ) * (D * (Real.pi / (m : ℝ) - (Real.pi / (m : ℝ)) ^ 3 / 6)) =
        Real.pi * D - Real.pi * D * (Real.pi ^ 2 / (6 * (m : ℝ) ^ 2)) := by
      field_simp [hm_pos.ne']
    rw [hexp, mul_one] at hmul
    have hfrac : Real.pi ^ 2 / (6 * (m : ℝ) ^ 2) < 1 / (2 * (m : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hpi2 : Real.pi ^ 2 < 16 := by nlinarith only [hpi_pos, hpi_lt4]
      nlinarith only [hpi2, hm_ge10]
    have hpiD_le : Real.pi * D ≤ 2 * (m : ℝ) := by
      have hfrac2 : Real.pi ^ 2 / (6 * (m : ℝ) ^ 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [hpi_pos, hpi_lt4, hm_ge10]
      nlinarith only [hmul, hfrac2, hpi_pos, hD]
    have hterm : Real.pi * D * (Real.pi ^ 2 / (6 * (m : ℝ) ^ 2)) < 1 := by
      calc Real.pi * D * (Real.pi ^ 2 / (6 * (m : ℝ) ^ 2))
          < Real.pi * D * (1 / (2 * (m : ℝ))) :=
            mul_lt_mul_of_pos_left hfrac (by positivity)
        _ ≤ (2 * (m : ℝ)) * (1 / (2 * (m : ℝ))) :=
            mul_le_mul_of_nonneg_right hpiD_le (by positivity)
        _ = 1 := by field_simp [hm_pos.ne']
    linarith
  exact ⟨hpiD_lt, hlt_piD⟩

lemma rim_deg_ge_two_of_stress (A : Finset ℝ²) (hD2 : 2 ≤ diam (A : Set ℝ²))
    (ω lam : ℝ² → ℝ² → ℝ)
    (hωnn : ∀ p q, 0 ≤ ω p q ∧ ω p q = ω q p)
    (hωiff : ∀ p ∈ A.filter (fun p => ∃ q ∈ A, dist p q = diam (A : Set ℝ²)),
      ∀ q ∈ A.filter (fun p => ∃ q ∈ A, dist p q = diam (A : Set ℝ²)),
        ω p q ≠ 0 ↔ dist p q = 1)
    (hlnn : ∀ p q, 0 ≤ lam p q ∧ lam p q = lam q p)
    (hld : ∀ p ∈ A.filter (fun p => ∃ q ∈ A, dist p q = diam (A : Set ℝ²)),
      ∀ q ∈ A.filter (fun p => ∃ q ∈ A, dist p q = diam (A : Set ℝ²)),
        lam p q ≠ 0 → dist p q = diam (A : Set ℝ²))
    (hlv : ∀ v ∈ A.filter (fun p => ∃ q ∈ A, dist p q = diam (A : Set ℝ²)),
      ∃ q ∈ A.filter (fun p => ∃ q ∈ A, dist p q = diam (A : Set ℝ²)), lam v q ≠ 0)
    (hbal : ∀ p ∈ A.filter (fun p => ∃ q ∈ A, dist p q = diam (A : Set ℝ²)),
      ∑ q ∈ A.filter (fun p => ∃ q ∈ A, dist p q = diam (A : Set ℝ²)), ω p q • (p - q) =
      ∑ q ∈ A.filter (fun p => ∃ q ∈ A, dist p q = diam (A : Set ℝ²)), lam p q • (p - q)) :
    let V := A.filter (fun p => ∃ q ∈ A, dist p q = diam (A : Set ℝ²))
    ∀ v ∈ V, 2 ≤ (V.filter (fun u => dist v u = 1)).card := by
  classical
  set D := diam (A : Set ℝ²)
  set V := A.filter (fun p => ∃ q ∈ A, dist p q = D)
  dsimp only
  intro v hv
  set S := V.filter (fun u => dist v u = 1)
  set R : ℝ² := ∑ q ∈ V, lam v q • (v - q)
  set L : ℝ := ∑ q ∈ V, lam v q
  have hL_pos : 0 < L := by
    obtain ⟨q₀, hq₀V, hq₀ne⟩ := hlv v hv
    have hq₀pos : 0 < lam v q₀ := lt_of_le_of_ne (hlnn v q₀).1 hq₀ne.symm
    exact Finset.sum_pos' (fun q _ => (hlnn v q).1) ⟨q₀, hq₀V, hq₀pos⟩
  have hR_norm : L ^ 2 * D ^ 2 / 2 ≤ ‖R‖ ^ 2 := by
    have hinner_ge : ∀ q₁ ∈ V, ∀ q₂ ∈ V,
        lam v q₁ * lam v q₂ * (D ^ 2 / 2) ≤ lam v q₁ * lam v q₂ * ⟪v - q₁, v - q₂⟫_ℝ := by
      intro q₁ hq₁ q₂ hq₂
      by_cases h1 : lam v q₁ = 0
      · simp [h1]
      · by_cases h2 : lam v q₂ = 0
        · simp [h2]
        · have hd1 : ‖v - q₁‖ = D := by rw [← dist_eq_norm]; exact hld v hv q₁ hq₁ h1
          have hd2 : ‖v - q₂‖ = D := by rw [← dist_eq_norm]; exact hld v hv q₂ hq₂ h2
          have hd12 : ‖(v - q₁) - (v - q₂)‖ ≤ D := by
            rw [show (v - q₁) - (v - q₂) = q₂ - q₁ by abel, ← dist_eq_norm]
            exact dist_le_diam_of_mem A.finite_toSet.isBounded (Finset.mem_filter.mp hq₂).1
              (Finset.mem_filter.mp hq₁).1
          have hsq12 : ‖(v - q₁) - (v - q₂)‖ ^ 2 ≤ D ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hd12 2
          have hsub := norm_sub_sq_real (v - q₁) (v - q₂)
          rw [hd1, hd2] at hsub
          have hge : D ^ 2 / 2 ≤ ⟪v - q₁, v - q₂⟫_ℝ := by linarith
          exact mul_le_mul_of_nonneg_left hge (mul_nonneg (hlnn v q₁).1 (hlnn v q₂).1)
    have hRsq : ‖R‖ ^ 2 = ∑ q₁ ∈ V, ∑ q₂ ∈ V, lam v q₁ * lam v q₂ * ⟪v - q₁, v - q₂⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [R]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun q₂ _ => ?_
      rw [inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      ring
    have hsum_lb : ∑ q₁ ∈ V, ∑ q₂ ∈ V, lam v q₁ * lam v q₂ * (D ^ 2 / 2) = L ^ 2 * D ^ 2 / 2 := by
      have h1 : ∀ q₁ ∈ V, ∑ q₂ ∈ V, lam v q₁ * lam v q₂ * (D ^ 2 / 2) =
          lam v q₁ * (D ^ 2 / 2) * L := fun q₁ _ => by
        rw [show (∑ q₂ ∈ V, lam v q₁ * lam v q₂ * (D ^ 2 / 2)) =
            ∑ q₂ ∈ V, (lam v q₁ * (D ^ 2 / 2)) * lam v q₂ by
          refine Finset.sum_congr rfl fun q₂ _ => by ring]
        rw [← Finset.mul_sum]
      rw [Finset.sum_congr rfl h1]
      rw [show (∑ q₁ ∈ V, lam v q₁ * (D ^ 2 / 2) * L) =
          ∑ q₁ ∈ V, lam v q₁ * ((D ^ 2 / 2) * L) by
        refine Finset.sum_congr rfl fun q₁ _ => by ring]
      rw [← Finset.sum_mul]
      dsimp only [L]; ring
    rw [hRsq, ← hsum_lb]
    exact Finset.sum_le_sum fun q₁ hq₁ => Finset.sum_le_sum fun q₂ hq₂ => hinner_ge q₁ hq₁ q₂ hq₂
  have hsum_S : ∑ u ∈ S, ω v u • (v - u) = R := by
    have hfilt : ∑ u ∈ S, ω v u • (v - u) = ∑ u ∈ V, ω v u • (v - u) := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro u huV huS
      have hne1 : dist v u ≠ 1 := fun h1 => huS (Finset.mem_filter.mpr ⟨huV, h1⟩)
      have h0 : ω v u = 0 := not_not.mp fun hne => hne1 ((hωiff v hv u huV).mp hne)
      simp [h0]
    rw [hfilt]
    exact hbal v hv
  by_contra hlt2
  have hle1 : S.card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · have hSemp : S = ∅ := Finset.card_eq_zero.mp h0
    rw [hSemp, Finset.sum_empty] at hsum_S
    rw [← hsum_S, norm_zero] at hR_norm
    have hLD : 0 < L * D := mul_pos hL_pos (by linarith)
    nlinarith only [hR_norm, hLD]
  · obtain ⟨u, hSu⟩ := Finset.card_eq_one.mp h1
    have huS : u ∈ S := by rw [hSu]; exact Finset.mem_singleton_self u
    have huV : u ∈ V := (Finset.mem_filter.mp huS).1
    have hvu : dist v u = 1 := (Finset.mem_filter.mp huS).2
    rw [hSu, Finset.sum_singleton] at hsum_S
    have hω_gt_L : L < ω v u := by
      have hnsq : ‖ω v u • (v - u)‖ ^ 2 = (ω v u) ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm, hvu, mul_one, sq_abs]
      rw [← hsum_S, hnsq] at hR_norm
      have hωnn_vu : 0 ≤ ω v u := (hωnn v u).1
      have hDsq : 4 ≤ D ^ 2 := by nlinarith only [hD2]
      have hLsq : 0 < L ^ 2 := sq_pos_of_pos hL_pos
      nlinarith only [hR_norm, hDsq, hLsq, hL_pos, hωnn_vu]
    have hω_pos : 0 < ω v u := lt_trans hL_pos hω_gt_L
    let t : ℝ² → ℝ := fun q => lam v q / ω v u
    let T : ℝ := L / ω v u
    have hT_pos : 0 < T := div_pos hL_pos hω_pos
    have hT_lt1 : T < 1 := (div_lt_one hω_pos).mpr hω_gt_L
    have ht_sum : ∑ q ∈ V, t q = T := by
      dsimp only [t, T, L]; rw [← Finset.sum_div]
    have hvu_eq : v - u = ∑ q ∈ V, t q • (v - q) := by
      have h1 : (ω v u)⁻¹ • (ω v u • (v - u)) = (ω v u)⁻¹ • R := congrArg ((ω v u)⁻¹ • ·) hsum_S
      rw [smul_smul, inv_mul_cancel₀ hω_pos.ne', one_smul] at h1
      rw [h1]
      dsimp only [R, t]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [smul_smul, div_eq_inv_mul]
    obtain ⟨p, hpA, hup⟩ := (Finset.mem_filter.mp huV).2
    have hup_norm : ‖u - p‖ = D := by rw [← dist_eq_norm]; exact hup
    have hup_decomp : u - p = (1 - T) • (v - p) + ∑ q ∈ V, t q • (q - p) := by
      have hT_sum : (∑ q ∈ V, t q • (v - q)) = T • (v - p) - ∑ q ∈ V, t q • (q - p) := by
        calc ∑ q ∈ V, t q • (v - q)
            = ∑ q ∈ V, (t q • (v - p) - t q • (q - p)) := by
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [← smul_sub, show (v - p) - (q - p) = v - q by abel]
          _ = (∑ q ∈ V, t q • (v - p)) - ∑ q ∈ V, t q • (q - p) := Finset.sum_sub_distrib _ _
          _ = T • (v - p) - ∑ q ∈ V, t q • (q - p) := by rw [← Finset.sum_smul, ht_sum]
      have hvp : u - p = (v - p) - (v - u) := by abel
      rw [hvp, hvu_eq, hT_sum, sub_smul, one_smul]
      abel
    have hdot_le : ∀ x ∈ A, 2 * ⟪x - p, u - p⟫_ℝ ≤ 2 * D ^ 2 - dist x u ^ 2 := by
      intro x hxA
      have hxp : ‖x - p‖ ≤ D := by
        rw [← dist_eq_norm]
        exact dist_le_diam_of_mem A.finite_toSet.isBounded hxA hpA
      have hxp_sq : ‖x - p‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxp 2
      have hsub := norm_sub_sq_real (x - p) (u - p)
      rw [show (x - p) - (u - p) = x - u by abel, ← dist_eq_norm, hup_norm] at hsub
      linarith
    have hv_dot : 2 * ⟪v - p, u - p⟫_ℝ ≤ 2 * D ^ 2 - 1 := by
      have h := hdot_le v (Finset.mem_filter.mp hv).1
      rw [hvu] at h; linarith
    have hq_dot : ∀ q ∈ V, 2 * ⟪q - p, u - p⟫_ℝ ≤ 2 * D ^ 2 := fun q hqV => by
      have h := hdot_le q (Finset.mem_filter.mp hqV).1
      nlinarith [sq_nonneg (dist q u)]
    have h2D2 : 2 * D ^ 2 = (1 - T) * (2 * ⟪v - p, u - p⟫_ℝ) +
        ∑ q ∈ V, t q * (2 * ⟪q - p, u - p⟫_ℝ) := by
      have hself : ‖u - p‖ ^ 2 = ⟪u - p, u - p⟫_ℝ := (real_inner_self_eq_norm_sq (u - p)).symm
      rw [hup_norm] at hself
      have hlin : ⟪u - p, u - p⟫_ℝ = (1 - T) * ⟪v - p, u - p⟫_ℝ +
          ∑ q ∈ V, t q * ⟪q - p, u - p⟫_ℝ := by
        have hlin0 : ⟪(1 - T) • (v - p) + ∑ q ∈ V, t q • (q - p), u - p⟫_ℝ =
            (1 - T) * ⟪v - p, u - p⟫_ℝ + ∑ q ∈ V, t q * ⟪q - p, u - p⟫_ℝ := by
          rw [inner_add_left, inner_smul_left, sum_inner]
          simp only [conj_trivial]
          congr 1
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [inner_smul_left]; simp only [conj_trivial]
        rwa [← hup_decomp] at hlin0
      rw [hself, hlin, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun q _ => by ring
    have hsum_ub : ∑ q ∈ V, t q * (2 * ⟪q - p, u - p⟫_ℝ) ≤ T * (2 * D ^ 2) := by
      calc ∑ q ∈ V, t q * (2 * ⟪q - p, u - p⟫_ℝ)
          ≤ ∑ q ∈ V, t q * (2 * D ^ 2) :=
            Finset.sum_le_sum fun q hqV =>
              mul_le_mul_of_nonneg_left (hq_dot q hqV) (div_nonneg (hlnn v q).1 hω_pos.le)
        _ = (∑ q ∈ V, t q) * (2 * D ^ 2) := (Finset.sum_mul _ _ _).symm
        _ = T * (2 * D ^ 2) := by rw [ht_sum]
    have hv_ub : (1 - T) * (2 * ⟪v - p, u - p⟫_ℝ) ≤ (1 - T) * (2 * D ^ 2 - 1) :=
      mul_le_mul_of_nonneg_left hv_dot (by linarith)
    nlinarith only [h2D2, hsum_ub, hv_ub, hT_lt1]

def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
  let t := Real.sqrt 3; let D0 := Real.sqrt (2 * t / Real.pi * n)
  ∀ A : Finset ℝ², A.card = n → let D := diam (A : Set ℝ²)
  let V := A.filter (fun p => ∃ q ∈ A, dist p q = D)
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) → D < D0 →
  (∀ v ∈ V, 2 ≤ (V.filter (fun u => dist v u = 1)).card) →
  ∀ v ∈ V, ∀ a ∈ V, ∀ b ∈ V, a ≠ b → dist v a = 1 → dist v b = 1 →
    (1 - ⟪v - a, b - v⟫_ℝ) ^ 2 * D ≤ 5 * 10 ^ 7

def H2 : Prop :=
∀ᶠ n : ℕ in atTop,
let s3 := √3; let D0 := √(2*s3/π*n)
let K := (π/s3*D0+π/3)/(π/18-s3/12)
∀ A : Finset ℝ², A.card=n→let D := diam (A : Set ℝ²)
let V := A.filter (∃ q ∈ A, dist · q=D)
let I := A.filter (fun p => p ∉ V ∧ ∃ q ∈ A, dist p q=1)
(∀ p∈A, ∀ q∈A, p≠q→1 ≤ dist p q)→D0-2/s3≤D→D < D0-1/500000→
(n-K≤((A.filter fun p => 6≤((A.erase p).filter (dist p · < 2/s3)).card).card : ℝ))→
π*D-1 < V.card→(V.card : ℝ) < π*D→
1/(2*sin (π/(2*V.card)))≤D→D≤1/sin (π/V.card)→
(∀ p∈I, (V.filter (dist p ·=1)).card≤1)→
(∀ v∈V, 2 ≤ (V.filter (dist v ·=1)).card∧(I.filter (dist v ·=1)).card≤1)→
(∀ v∈V, ∀ a∈V, ∀ b∈V, a≠b→dist v a=1→dist v b=1→(1-⟪v-a,b-v⟫_ℝ)^2*D≤5*10^7∧1-⟪v-a,b-v⟫_ℝ≤1/20000)→
(∀ w : ℝ²→ℝ², (∀ p∈V, w p=0)→
 (∀ p∈A, ∀ q∈A, dist p q=1→⟪p-q,w p-w q⟫_ℝ=0)→
 ∀ p∈A, ∀ q∈A, dist p q=1→w p=w q)→
(∀ v a : ℝ²→ℝ², (∀ p∈A, ∀ q∈A, dist p q=1→0 < ⟪p-q,v p-v q⟫_ℝ∨
 (⟪p-q,v p-v q⟫_ℝ=0∧0 < ‖v p-v q‖^2+⟪p-q,a p-a q⟫_ℝ))→
 ∃ p∈A, ∃ q∈A, (∃ u∈A, dist p u=1)∧(∃ u∈A, dist q u=1)∧dist p q=D∧
 (0 < ⟪p-q,v p-v q⟫_ℝ∨(⟪p-q,v p-v q⟫_ℝ=0∧0≤‖v p-v q‖^2+⟪p-q,a p-a q⟫_ℝ)))→
4*I.card+2 ≤ ((A×ˢ A).filter fun z => dist z.1 z.2=1∧(z.1∉V∨z.2∉V)).card→
(∃ s : ℝ²→ℝ²→ℝ, (∀ p q, 0 ≤ s p q∧s p q=s q p)∧
 (∀ p∈A, ∀ q∈A, s p q≠0 ↔ dist p q=1∧(p∉V∨q∉V))∧
 ∀ p∈I, ∑ q∈A, s p q • (p-q)=0)→
¬(∃ p∈A, ∃ q∈A, ∃ r∈A, dist p q=1∧dist q r=1∧dist p r=1)→
¬(∃ S⊆V, S.Nonempty∧S.card≤8∧∃ T : Finset ℝ², T.card=(A \ V).card+S.card∧
 (∀ s∈T, ∀ t∈T, s≠t→1 ≤ dist s t)∧(∀ t∈T, ∀ v∈V \ S, 1 < dist t v)∧
 ∀ t∈T, ∀ y∈(V \ S)∪T, dist t y < D)→
(∃ p∈I, ∀ v∈V, ∀ u∈V, dist v u=1→2 < |(u-v) 0*(p-v) 1-(u-v) 1*(p-v) 0|)→
(∃ ω l : ℝ²→ℝ²→ℝ, (∀ p q, 0 ≤ ω p q∧ω p q=ω q p)∧
 (∀ p∈V, ∀ q∈V, ω p q≠0 ↔ dist p q=1)∧(∀ p q, 0 ≤ l p q∧l p q=l q p)∧
 (∀ p∈V, ∀ q∈V, l p q≠0→dist p q=D)∧(∀ v∈V, ∃ q∈V, l v q≠0)∧
 ∑ p∈V, ∑ q∈V, l p q=1∧∑ p∈V, ∑ q∈V, ω p q=D^2∧
 ∀ p∈V, ∑ q∈V, ω p q • (p-q)=∑ q∈V, l p q • (p-q))→False

theorem main : H1 → H2 →
    OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2
  filter_upwards [h1, h2, Filter.eventually_ge_atTop 200] with n hn1 hn2 hn200
  dsimp only at hn1 hn2 ⊢
  intro A hcard hsep hDlo hDtight hdeg hsq1 hsq2 hturn hspin hsbar hrig hrig2 hbars hpos htf hnopop hdelem hst
  set D := diam (A : Set ℝ²)
  set V := A.filter (fun p => ∃ q ∈ A, dist p q = D)
  have hDhi : D < Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) := by linarith
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hD10 : 10 ≤ D := by
    have hlb := OMA.R_Erdos99_erdos_99_R3.isodiametric_disk_packing_lower_bound A hAne hsep
    rw [hcard] at hlb
    have hsq : (11 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have : (11 : ℝ) ^ 2 ≤ (n : ℝ) := by
        have : (200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn200
        linarith
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11)]
      exact Real.sqrt_le_sqrt this
    linarith
  obtain ⟨hVlo, hVhi⟩ := rim_card_exact hD10 hsq1 hsq2
  obtain ⟨ω, lam, hωnn, hωiff, hlnn, hld, hlv, hlam1, hωD2, hbal⟩ := hst
  have htwo : ∀ v ∈ V, 2 ≤ (V.filter (fun u => dist v u = 1)).card :=
    rim_deg_ge_two_of_stress A (by linarith) ω lam hωnn hωiff hlnn hld hlv hbal
  have hsmooth : ∀ v ∈ V, ∀ a ∈ V, ∀ b ∈ V, a ≠ b → dist v a = 1 → dist v b = 1 →
      (1 - ⟪v - a, b - v⟫_ℝ) ^ 2 * D ≤ 5 * 10 ^ 7 :=
    hn1 A hcard hsep hDhi htwo
  exact hn2 A hcard hsep hDlo hDtight hdeg hVlo hVhi hsq1 hsq2 hspin
    (fun v hv => ⟨htwo v hv, hsbar v hv⟩)
    (fun v hv a ha b hb hab hva hvb => ⟨hsmooth v hv a ha b hb hab hva hvb, hturn v hv a ha b hb hab hva hvb⟩)
    hrig hrig2 hbars hpos htf hnopop hdelem
    ⟨ω, lam, hωnn, hωiff, hlnn, hld, hlv, hlam1, hωD2, hbal⟩

end OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
