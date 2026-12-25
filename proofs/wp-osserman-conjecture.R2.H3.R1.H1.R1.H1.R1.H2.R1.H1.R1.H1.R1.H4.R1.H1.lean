import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Swap lemma: a small plane field next to a larger one turns into orthonormal vector fields.

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1
open Set Filter Topology
open scoped BigOperators

variable {n : ℕ}

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev S (n : ℕ) : Set (E n) := Metric.sphere (0 : E n) 1

lemma mem_S2_iff {u : E n} : u ∈ S n ↔ ‖u‖ = 1 := by
  simp

lemma isCompact_S2 : IsCompact (S n) := isCompact_sphere (0 : E n) 1

lemma sphere_iff (u : E n) : u ∈ S n ↔ ∑ i, u i * u i = 1 := by
  rw [mem_S2_iff]
  have h := EuclideanSpace.norm_sq_eq u
  have h' : ∑ i, u i * u i = ‖u‖ ^ 2 := by
    rw [h]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]
  rw [h']
  constructor
  · intro h1
    rw [h1, one_pow]
  · intro h1
    nlinarith [norm_nonneg u]

lemma inner_eq (u v : E n) : inner ℝ u v = dotProduct u.ofLp v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp

/-- A projection matrix of nonzero trace fixes a unit vector. -/
lemma unit_fixed {Q : Matrix (Fin n) (Fin n) ℝ} (h2 : Q * Q = Q) (h3 : Q.trace ≠ 0) :
    ∃ e : Fin n → ℝ, ∑ i, e i * e i = 1 ∧ Q.mulVec e = e := by
  obtain ⟨x, hx⟩ : ∃ x, Q.mulVec x ≠ 0 := by
    by_contra h
    push Not at h
    have : Q = 0 := Matrix.ext_of_mulVec_single fun i => by rw [h, Matrix.zero_mulVec]
    rw [this] at h3
    simp at h3
  set y := Q.mulVec x with hy
  have hQy : Q.mulVec y = y := by rw [hy, Matrix.mulVec_mulVec, h2]
  have hp : 0 < dotProduct y y := by
    refine lt_of_le_of_ne ?_ fun h0 => hx (dotProduct_self_eq_zero.1 h0.symm)
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  refine ⟨(Real.sqrt (dotProduct y y))⁻¹ • y, ?_, by rw [Matrix.mulVec_smul, hQy]⟩
  change dotProduct ((Real.sqrt (dotProduct y y))⁻¹ • y) ((Real.sqrt (dotProduct y y))⁻¹ • y) = 1
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hp.le]
  exact inv_mul_cancel₀ hp.ne'

/-- A continuous field of projections defined on a closed hemisphere has a continuous unit section
over that closed hemisphere. -/
lemma hemi_section_on (Q : (E n) → ((E n) →L[ℝ] (E n)))
    (p0 : E n) (hp0 : p0 ∈ (S n))
    (hQ_cont : ContinuousOn Q {u ∈ (S n) | -(1 / 2) ≤ inner ℝ u p0})
    (hQ_idem : ∀ u ∈ (S n), -(1 / 2) ≤ inner ℝ u p0 → ∀ x : (E n), Q u (Q u x) = Q u x)
    (e0 : E n) (he0_norm : ‖e0‖ = 1) (he0_Q : Q p0 e0 = e0) :
    ∃ w : (E n) → (E n),
      ContinuousOn w {u ∈ (S n) | -(1 / 2) ≤ inner ℝ u p0} ∧
      (∀ u ∈ (S n), -(1 / 2) ≤ inner ℝ u p0 → ‖w u‖ = 1) ∧
      (∀ u ∈ (S n), -(1 / 2) ≤ inner ℝ u p0 → Q u (w u) = w u) := by
  let H : Set (E n) := {u ∈ (S n) | -(1 / 2) ≤ inner ℝ u p0}
  have hH_closed : IsClosed H :=
    isCompact_S2.isClosed.inter (isClosed_le continuous_const (continuous_id.inner (𝕜 := ℝ) continuous_const))
  have hH_comp : IsCompact H := isCompact_S2.of_isClosed_subset hH_closed fun _ hu => hu.1
  have hunif : UniformContinuousOn Q H :=
    hH_comp.uniformContinuousOn_of_continuous hQ_cont
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (1 / 2) (by norm_num)
  obtain ⟨M, hM⟩ := exists_nat_gt (8 / δ)
  have hM_pos : 0 < (M : ℝ) := lt_trans (by positivity) hM
  have hM_step : 8 / (M : ℝ) < δ :=
    (div_lt_iff₀ hM_pos).mpr ((div_lt_iff₀ hδ_pos).mp hM |>.trans_eq (mul_comm _ _))
  let raw : ℝ → (E n) → (E n) := fun t u => (1 - t) • p0 + t • u
  let γ : ℝ → (E n) → (E n) := fun t u => ‖raw t u‖⁻¹ • raw t u
  have hp0_inner : inner ℝ p0 p0 = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, mem_S2_iff.mp hp0, one_pow]
  have hraw_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ H, 1 / 2 ≤ ‖raw t u‖ := by
    intro t ht u hu
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖raw t u‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1,
        mem_S2_iff.mp hp0, mem_S2_iff.mp hu.1, mul_one, mul_one]
      have hinner : inner ℝ ((1 - t) • p0) (t • u) = (1 - t) * t * inner ℝ u p0 := by
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm p0 u]
        ring
      rw [hinner]
      have h1 : 0 ≤ (1 - t) * t * (inner ℝ u p0 + 1 / 2) :=
        mul_nonneg (mul_nonneg (by linarith [ht.2]) ht.1) (by linarith [hu.2])
      nlinarith [sq_nonneg (t - 1 / 2)]
    nlinarith [norm_nonneg (raw t u)]
  have hγ_H : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ H, γ t u ∈ H := by
    intro t ht u hu
    have hpos : 0 < ‖raw t u‖ := lt_of_lt_of_le (by norm_num) (hraw_norm t ht u hu)
    refine ⟨?_, ?_⟩
    · rw [mem_S2_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ hpos.ne']
    · have hal : inner ℝ (raw t u) p0 = (1 - t) + t * inner ℝ u p0 := by
        dsimp only [raw]
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hp0_inner, mul_one]
      have hsq : ‖raw t u‖ ^ 2 = (1 - t) ^ 2 + 2 * ((1 - t) * t * inner ℝ u p0) + t ^ 2 := by
        dsimp only [raw]
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1,
          mem_S2_iff.mp hp0, mem_S2_iff.mp hu.1, mul_one, mul_one, real_inner_smul_left,
          real_inner_smul_right, real_inner_comm p0 u]
        ring
      have hx := hu.2
      set x := inner ℝ u p0 with hxdef
      have hkey : 0 ≤ inner ℝ (raw t u) p0 + 1 / 2 * ‖raw t u‖ := by
        rw [hal]
        by_cases h0 : 0 ≤ (1 - t) + t * x
        · linarith
        · push Not at h0
          have hx0 : x < 0 := by
            by_contra hx0
            push Not at hx0
            nlinarith [mul_nonneg ht.1 hx0, ht.2]
          have h1 : (2 * -((1 - t) + t * x)) ^ 2 ≤ ‖raw t u‖ ^ 2 := by
            rw [hsq]
            have h2 : -((1 - t) + t * x) ≤ t * (-x) := by linarith [ht.2]
            have h3 : t * (-x) ≤ t * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith) ht.1
            have h4 : (-((1 - t) + t * x)) ^ 2 ≤ (t * (-x)) ^ 2 :=
              pow_le_pow_left₀ (by linarith) h2 2
            have h5 : (t * (-x)) ^ 2 ≤ (t * (1 / 2)) ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg ht.1 (by linarith)) h3 2
            nlinarith
          have h6 := abs_le_of_sq_le_sq' h1 (norm_nonneg _)
          linarith [h6.2]
      dsimp only [γ]
      rw [real_inner_smul_left]
      have h7 := mul_nonneg (inv_pos.mpr hpos).le hkey
      rw [mul_add] at h7
      have h8 : ‖raw t u‖⁻¹ * (1 / 2 * ‖raw t u‖) = 1 / 2 := by
        field_simp
      rw [h8] at h7
      linarith
  have hγ_cont : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContinuousOn (γ t) H := by
    intro t ht
    have hrc : ContinuousOn (raw t) H :=
      continuousOn_const.add (continuousOn_id.const_smul t)
    exact ((continuous_norm.comp_continuousOn hrc).inv₀ fun u hu =>
      ne_of_gt (lt_of_lt_of_le (by norm_num) (hraw_norm t ht u hu))).smul hrc
  have hγ_step : ∀ j : ℕ, j < M → ∀ u ∈ H,
      dist (γ (((j + 1 : ℕ) : ℝ) / M) u) (γ ((j : ℝ) / M) u) < δ := by
    intro j hj u hu
    set t1 : ℝ := ((j + 1 : ℕ) : ℝ) / M
    set t0 : ℝ := (j : ℝ) / M
    have ht0 : t0 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast hj.le)⟩
    have ht1 : t1 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast hj)⟩
    set a := raw t1 u
    set b := raw t0 u
    have ha : 1 / 2 ≤ ‖a‖ := hraw_norm t1 ht1 u hu
    have hb : 1 / 2 ≤ ‖b‖ := hraw_norm t0 ht0 u hu
    have ha_pos : 0 < ‖a‖ := lt_of_lt_of_le (by norm_num) ha
    have hb_pos : 0 < ‖b‖ := lt_of_lt_of_le (by norm_num) hb
    have hab : ‖a - b‖ ≤ 2 / (M : ℝ) := by
      have hdiff : a - b = (t1 - t0) • (u - p0) := by
        dsimp only [a, b, raw]; module
      have ht_diff : t1 - t0 = 1 / (M : ℝ) := by
        dsimp only [t1, t0]; push_cast; ring
      rw [hdiff, ht_diff, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hM_pos)]
      have hup : ‖u - p0‖ ≤ 2 := (norm_sub_le u p0).trans
        (by rw [mem_S2_iff.mp hu.1, mem_S2_iff.mp hp0]; norm_num)
      calc (1 / (M : ℝ)) * ‖u - p0‖ ≤ (1 / (M : ℝ)) * 2 :=
            mul_le_mul_of_nonneg_left hup (by positivity)
        _ = 2 / (M : ℝ) := by ring
    have hnorm_diff : ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 4 * ‖a - b‖ := by
      have hsplit : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b =
          ‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b := by module
      rw [hsplit]
      have h1 : ‖‖a‖⁻¹ • (a - b)‖ ≤ 2 * ‖a - b‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha_pos)]
        have : ‖a‖⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ ha_pos (by norm_num)]; linarith
        exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
      have h2 : ‖(‖a‖⁻¹ - ‖b‖⁻¹) • b‖ ≤ 2 * ‖a - b‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have hsub : ‖a‖⁻¹ - ‖b‖⁻¹ = (‖b‖ - ‖a‖) / (‖a‖ * ‖b‖) := by
          field_simp [ha_pos.ne', hb_pos.ne']
        rw [hsub, abs_div, abs_of_pos (mul_pos ha_pos hb_pos)]
        have hcancel : |‖b‖ - ‖a‖| / (‖a‖ * ‖b‖) * ‖b‖ = |‖b‖ - ‖a‖| / ‖a‖ := by
          field_simp [ha_pos.ne', hb_pos.ne']
        rw [hcancel]
        have htri : |‖b‖ - ‖a‖| ≤ ‖a - b‖ := by
          rw [abs_sub_comm]; exact abs_norm_sub_norm_le a b
        have hinv : 1 / ‖a‖ ≤ 2 := by
          rw [div_le_iff₀ ha_pos]; linarith
        calc |‖b‖ - ‖a‖| / ‖a‖ = (1 / ‖a‖) * |‖b‖ - ‖a‖| := by ring
          _ ≤ 2 * ‖a - b‖ := mul_le_mul hinv htri (abs_nonneg _) (by norm_num)
      exact (norm_add_le _ _).trans (by linarith)
    rw [dist_eq_norm]
    calc ‖γ t1 u - γ t0 u‖ ≤ 4 * ‖a - b‖ := hnorm_diff
      _ ≤ 4 * (2 / (M : ℝ)) := mul_le_mul_of_nonneg_left hab (by norm_num)
      _ = 8 / (M : ℝ) := by ring
      _ < δ := hM_step
  have hstep : ∀ j : ℕ, j ≤ M →
      ∃ w : (E n) → (E n),
        ContinuousOn w H ∧
        (∀ u ∈ H, ‖w u‖ = 1) ∧
        (∀ u ∈ H, Q (γ ((j : ℝ) / M) u) (w u) = w u) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨fun _ => e0, continuousOn_const, fun _ _ => he0_norm, fun u _ => ?_⟩
      have hγ0 : γ 0 u = p0 := by
        simp [γ, raw, mem_S2_iff.mp hp0]
      rw [Nat.cast_zero, zero_div, hγ0]
      exact he0_Q
    | succ j ih =>
      intro hj
      obtain ⟨wj, hwj_cont, hwj_norm, hwj_fix⟩ := ih (Nat.le_of_succ_le hj)
      set t0 : ℝ := (j : ℝ) / M
      set t1 : ℝ := ((j + 1 : ℕ) : ℝ) / M
      have ht0 : t0 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast (Nat.le_of_succ_le hj))⟩
      have ht1 : t1 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast hj)⟩
      let raw_w : (E n) → (E n) := fun u => Q (γ t1 u) (wj u)
      have hraw_w_ge : ∀ u ∈ H, 1 / 2 < ‖raw_w u‖ := by
        intro u hu
        have hdist_Q : ‖Q (γ t1 u) - Q (γ t0 u)‖ < 1 / 2 := by
          rw [← dist_eq_norm]
          exact hδ _ (hγ_H t1 ht1 u hu) _ (hγ_H t0 ht0 u hu) (hγ_step j hj u hu)
        have hsub : ‖raw_w u - wj u‖ < 1 / 2 := by
          have heq : raw_w u - wj u = (Q (γ t1 u) - Q (γ t0 u)) (wj u) := by
            simp [raw_w, hwj_fix u hu]
          rw [heq]
          calc ‖(Q (γ t1 u) - Q (γ t0 u)) (wj u)‖
              ≤ ‖Q (γ t1 u) - Q (γ t0 u)‖ * ‖wj u‖ := ContinuousLinearMap.le_opNorm _ _
            _ = ‖Q (γ t1 u) - Q (γ t0 u)‖ := by rw [hwj_norm u hu, mul_one]
            _ < 1 / 2 := hdist_Q
        have htri : ‖wj u‖ ≤ ‖raw_w u‖ + ‖raw_w u - wj u‖ := by
          calc ‖wj u‖ = ‖raw_w u - (raw_w u - wj u)‖ := by abel_nf
            _ ≤ ‖raw_w u‖ + ‖raw_w u - wj u‖ := norm_sub_le _ _
        rw [hwj_norm u hu] at htri
        linarith
      let wnext : (E n) → (E n) := fun u => ‖raw_w u‖⁻¹ • raw_w u
      have hraw_w_cont : ContinuousOn raw_w H :=
        (hQ_cont.comp (hγ_cont t1 ht1) (fun u hu => hγ_H t1 ht1 u hu)).clm_apply hwj_cont
      refine ⟨wnext, ?_, ?_, ?_⟩
      · exact ((continuous_norm.comp_continuousOn hraw_w_cont).inv₀ fun u hu =>
          ne_of_gt (lt_trans (by norm_num) (hraw_w_ge u hu))).smul hraw_w_cont
      · intro u hu
        have hpos : 0 < ‖raw_w u‖ := lt_trans (by norm_num) (hraw_w_ge u hu)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
      · intro u hu
        have h1 := hγ_H t1 ht1 u hu
        simp only [wnext, raw_w, map_smul, hQ_idem _ h1.1 h1.2]
  obtain ⟨wM, hwM_cont, hwM_norm, hwM_fix⟩ := hstep M le_rfl
  have hγ1 : ∀ u ∈ H, γ ((M : ℝ) / M) u = u := by
    intro u hu
    rw [div_self hM_pos.ne']
    simp [γ, raw, mem_S2_iff.mp hu.1]
  refine ⟨wM, hwM_cont, fun u hu1 hu2 => hwM_norm u ⟨hu1, hu2⟩, fun u hu1 hu2 => ?_⟩
  simpa [hγ1 u ⟨hu1, hu2⟩] using hwM_fix u ⟨hu1, hu2⟩

/-- Subtracting the outer product of a fixed unit vector from a symmetric idempotent matrix yields
an idempotent matrix of trace reduced by one whose fixed vectors are fixed by the original matrix
and orthogonal to that unit vector. -/
lemma sub_rank1_proj {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    (hAt : A.transpose = A) (hAi : A * A = A)
    (hbb : ∑ i, b i * b i = 1) (hAb : A.mulVec b = b) :
    (A - Matrix.vecMulVec b b) * (A - Matrix.vecMulVec b b) = A - Matrix.vecMulVec b b ∧
    (A - Matrix.vecMulVec b b).trace = A.trace - 1 ∧
    ∀ c : Fin n → ℝ, (A - Matrix.vecMulVec b b).mulVec c = c →
      A.mulVec c = c ∧ dotProduct b c = 0 := by
  have hbb' : dotProduct b b = 1 := hbb
  have hbA : Matrix.vecMul b A = b := by
    rw [← Matrix.mulVec_transpose, hAt, hAb]
  have h1 : A * Matrix.vecMulVec b b = Matrix.vecMulVec b b := by
    rw [Matrix.mul_vecMulVec, hAb]
  have h2 : Matrix.vecMulVec b b * A = Matrix.vecMulVec b b := by
    rw [Matrix.vecMulVec_mul, hbA]
  have h3 : Matrix.vecMulVec b b * Matrix.vecMulVec b b = Matrix.vecMulVec b b := by
    rw [Matrix.vecMulVec_mul_vecMulVec, hbb', one_smul]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.sub_mul, Matrix.mul_sub, hAi, h1, h2, h3]
    abel
  · rw [Matrix.trace_sub]
    have htr : (Matrix.vecMulVec b b).trace = 1 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, hbb]
    rw [htr]
  · intro c hc
    have hvm : (Matrix.vecMulVec b b).mulVec c = (dotProduct b c) • b := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        mul_assoc, ← Finset.mul_sum]
      ring
    rw [Matrix.sub_mulVec, hvm] at hc
    have hAc : A.mulVec c = c + (dotProduct b c) • b := eq_add_of_sub_eq hc
    have hdotA : dotProduct b (A.mulVec c) = dotProduct b c := by
      rw [Matrix.dotProduct_mulVec, hbA]
    have hdot0 : dotProduct b c = 0 := by
      rw [hAc, dotProduct_add, dotProduct_smul, hbb', smul_eq_mul, mul_one] at hdotA
      linarith
    rw [hdot0, zero_smul, add_zero] at hAc
    exact ⟨hAc, hdot0⟩

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1
open Matrix Topology Filter

/-- The cap around p0, in coordinates. -/
def cap {n : ℕ} (p0 : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {u | ∑ i, u i * u i = 1 ∧ -(1 / 2) ≤ u ⬝ᵥ p0}

/-- One continuous unit section of a projection field on the cap. -/
lemma cap_section {n : ℕ} (G : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (p0 : Fin n → ℝ)
    (hp0 : ∑ i, p0 i * p0 i = 1) (hGc : ContinuousOn G (cap p0))
    (hGi : ∀ u ∈ cap p0, G u * G u = G u) (htr : (G p0).trace ≠ 0) :
    ∃ w : (Fin n → ℝ) → (Fin n → ℝ), ContinuousOn w (cap p0) ∧
      (∀ u ∈ cap p0, ∑ i, w u i * w u i = 1) ∧ ∀ u ∈ cap p0, (G u).mulVec (w u) = w u := by
  let T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (E n →L[ℝ] E n) :=
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toAlgEquiv.toLinearMap
  have hTa : ∀ A x, (T A x).ofLp = A.mulVec x.ofLp := fun A x => by simp [T]
  have hTc : Continuous T := T.continuous_of_finiteDimensional
  let P0 : E n := WithLp.toLp 2 p0
  have hP0 : P0 ∈ S n := (sphere_iff P0).2 hp0
  have hC : ∀ u : E n, u ∈ S n → -(1 / 2) ≤ inner ℝ u P0 → u.ofLp ∈ cap p0 := by
    intro u h1 h2
    exact ⟨(sphere_iff u).1 h1, by rw [inner_eq] at h2; exact h2⟩
  have hp0C : p0 ∈ cap p0 := ⟨hp0, by
    have : p0 ⬝ᵥ p0 = 1 := hp0
    rw [this]
    norm_num⟩
  obtain ⟨e, he1, he2⟩ := unit_fixed (hGi _ hp0C) htr
  obtain ⟨w, h1, h2, h3⟩ := hemi_section_on (fun u : E n => T (G u.ofLp)) P0 hP0
    (hTc.comp_continuousOn (hGc.comp (PiLp.continuous_ofLp 2 _).continuousOn
      fun u hu => hC u hu.1 hu.2))
    (fun u hu hu' x => by
      apply WithLp.ofLp_injective
      rw [hTa, hTa, Matrix.mulVec_mulVec, hGi _ (hC u hu hu')])
    (WithLp.toLp 2 e) (by rw [← mem_S2_iff, sphere_iff]; exact he1) (by
      apply WithLp.ofLp_injective
      rw [hTa]
      exact he2)
  have hC' : ∀ u ∈ cap p0, (WithLp.toLp 2 u : E n) ∈ S n ∧
      -(1 / 2) ≤ inner ℝ (WithLp.toLp 2 u : E n) P0 := by
    intro u hu
    exact ⟨(sphere_iff _).2 hu.1, by rw [inner_eq]; exact hu.2⟩
  refine ⟨fun u => (w (WithLp.toLp 2 u)).ofLp, ?_, fun u hu => ?_, fun u hu => ?_⟩
  · exact (PiLp.continuous_ofLp 2 _).comp_continuousOn
      (h1.comp (PiLp.continuous_toLp 2 _).continuousOn fun u hu => hC' u hu)
  · have := h2 _ (hC' u hu).1 (hC' u hu).2
    exact (sphere_iff _).1 (mem_S2_iff.2 this)
  · have := congrArg WithLp.ofLp (h3 _ (hC' u hu).1 (hC' u hu).2)
    rw [hTa] at this
    exact this

/-- Orthonormal frames of a projection field on the cap. -/
lemma cap_frame {n : ℕ} (p0 : Fin n → ℝ) (hp0 : ∑ i, p0 i * p0 i = 1) : ∀ (r k : ℕ), r ≤ k →
    ∀ G : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ, ContinuousOn G (cap p0) →
    (∀ u ∈ cap p0, (G u).transpose = G u) → (∀ u ∈ cap p0, G u * G u = G u) →
    (G p0).trace = k →
    ∃ w : Fin r → (Fin n → ℝ) → (Fin n → ℝ), (∀ a, ContinuousOn (w a) (cap p0)) ∧
      (∀ a, ∀ u ∈ cap p0, (G u).mulVec (w a u) = w a u) ∧
      ∀ a b, ∀ u ∈ cap p0, w a u ⬝ᵥ w b u = if a = b then 1 else 0 := by
  have hp0C : p0 ∈ cap p0 := ⟨hp0, by
    have : p0 ⬝ᵥ p0 = 1 := hp0
    rw [this]
    norm_num⟩
  intro r
  induction r with
  | zero =>
    intro k _ G _ _ _ _
    exact ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
  | succ r ih =>
    intro k hk G hGc hGt hGi htr
    obtain ⟨w0, c1, c2, c3⟩ := cap_section G p0 hp0 hGc hGi (by
      rw [htr]
      exact_mod_cast (by omega : k ≠ 0))
    have hsub := fun u (hu : u ∈ cap p0) => sub_rank1_proj (hGt u hu) (hGi u hu) (c2 u hu) (c3 u hu)
    obtain ⟨w, d1, d2, d3⟩ := ih (k - 1) (by omega)
      (fun u => G u - Matrix.vecMulVec (w0 u) (w0 u)) (by
        refine hGc.sub ?_
        have : Continuous fun v : Fin n → ℝ => Matrix.vecMulVec v v :=
          continuous_id.matrix_vecMulVec continuous_id
        exact this.comp_continuousOn c1) (fun u hu => by
        rw [Matrix.transpose_sub, Matrix.transpose_vecMulVec, hGt u hu])
      (fun u hu => (hsub u hu).1) (by
        rw [(hsub p0 hp0C).2.1, htr, Nat.cast_sub (by omega), Nat.cast_one])
    have hG : ∀ a, ∀ u ∈ cap p0, (G u).mulVec (w a u) = w a u ∧ w0 u ⬝ᵥ w a u = 0 :=
      fun a u hu => (hsub u hu).2.2 _ (d2 a u hu)
    refine ⟨Fin.cons w0 w, ?_, ?_, ?_⟩
    · refine Fin.cases ?_ (fun a => ?_)
      · exact c1
      · exact d1 a
    · refine Fin.cases ?_ (fun a => ?_)
      · exact c3
      · exact fun u hu => (hG a u hu).1
    · intro a b u hu
      refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
      · have h5 : w0 u ⬝ᵥ w0 u = 1 := c2 u hu
        simpa using h5
      · simpa [(Fin.succ_ne_zero b).symm] using (hG b u hu).2
      · rw [dotProduct_comm]
        simpa [Fin.succ_ne_zero a] using (hG a u hu).2
      · simpa using d3 a b u hu

/-- Extension by zero across the boundary of the cap. -/
lemma cut {n : ℕ} (p0 : Fin n → ℝ) (c : ℝ → ℝ) (hc : Continuous c)
    (h0 : ∀ x, x ≤ -(1 / 4) → c x = 0) (e : (Fin n → ℝ) → (Fin n → ℝ))
    (he : ContinuousOn e (cap p0)) :
    ContinuousOn (fun u => c (u ⬝ᵥ p0) • e u) {u | ∑ i, u i * u i = 1} := by
  have hd : Continuous fun u : Fin n → ℝ => u ⬝ᵥ p0 := by
    simp only [dotProduct]
    fun_prop
  intro u hu
  by_cases h : -(1 / 2) < u ⬝ᵥ p0
  · have h1 : ContinuousWithinAt e {u | ∑ i, u i * u i = 1} u := by
      refine (he u ⟨hu, h.le⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (hd.continuousAt.eventually (lt_mem_nhds h))] with v h1 h2
      exact ⟨h1, le_of_lt h2⟩
    exact (hc.comp hd).continuousWithinAt.smul h1
  · push Not at h
    have h2 : u ⬝ᵥ p0 < -(1 / 4) := by linarith
    have h3 : (fun u => c (u ⬝ᵥ p0) • e u) =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [hd.continuousAt.eventually (gt_mem_nhds h2)] with v hv
      rw [h0 _ (le_of_lt hv), zero_smul]
    exact (continuousAt_const.congr h3.symm).continuousWithinAt

variable {n : ℕ}

lemma dot_sym {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = A) (x y : Fin n → ℝ) :
    A.mulVec x ⬝ᵥ y = x ⬝ᵥ A.mulVec y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA]

/-- Two orthogonal plane fields of ranks a and b with a at most b: the sum contains a orthonormal
fields. The first a frame vectors of A on one cap turn into frame vectors of B on the other cap. -/
lemma swap (hn : 0 < n) {a b : ℕ} (hab : a ≤ b) (A B : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hAc : ContinuousOn A {u | ∑ i, u i * u i = 1}) (hBc : ContinuousOn B {u | ∑ i, u i * u i = 1})
    (hAt : ∀ u, ∑ i, u i * u i = 1 → (A u).transpose = A u)
    (hBt : ∀ u, ∑ i, u i * u i = 1 → (B u).transpose = B u)
    (hAi : ∀ u, ∑ i, u i * u i = 1 → A u * A u = A u)
    (hBi : ∀ u, ∑ i, u i * u i = 1 → B u * B u = B u)
    (hAB : ∀ u, ∑ i, u i * u i = 1 → A u * B u = 0)
    (hAr : ∀ u, ∑ i, u i * u i = 1 → (A u).trace = a)
    (hBr : ∀ u, ∑ i, u i * u i = 1 → (B u).trace = b) :
    ∃ w : Fin a → (Fin n → ℝ) → (Fin n → ℝ),
      (∀ i, ContinuousOn (w i) {u | ∑ i, u i * u i = 1}) ∧
      (∀ i u, ∑ i, u i * u i = 1 → (A u + B u).mulVec (w i u) = w i u) ∧
      ∀ i j u, ∑ i, u i * u i = 1 → w i u ⬝ᵥ w j u = if i = j then 1 else 0 := by
  obtain ⟨p0, hp0⟩ : ∃ e : Fin n → ℝ, ∑ i, e i * e i = 1 :=
    ⟨Pi.single ⟨0, hn⟩ 1, by simp [Pi.single_apply]⟩
  have hp1 : ∑ i, (-p0) i * (-p0) i = 1 := by simpa using hp0
  have hsub : ∀ p : Fin n → ℝ, cap p ⊆ {u | ∑ i, u i * u i = 1} := fun p u hu => hu.1
  have hBA : ∀ u, ∑ i, u i * u i = 1 → B u * A u = 0 := by
    intro u hu
    have := congrArg transpose (hAB u hu)
    rwa [transpose_mul, hAt u hu, hBt u hu, transpose_zero] at this
  obtain ⟨e, e1, e2, e3⟩ := cap_frame p0 hp0 a a le_rfl A (hAc.mono (hsub _))
    (fun u hu => hAt u hu.1) (fun u hu => hAi u hu.1) (hAr p0 hp0)
  obtain ⟨f, f1, f2, f3⟩ := cap_frame (-p0) hp1 a b hab B (hBc.mono (hsub _))
    (fun u hu => hBt u hu.1) (fun u hu => hBi u hu.1) (hBr _ hp1)
  -- the angle
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, ∀ x, φ x = Real.pi / 2 * max 0 (min 1 (1 / 2 - 2 * x)) :=
    ⟨_, fun _ => rfl⟩
  have hφc : Continuous φ := by
    have : φ = fun x => Real.pi / 2 * max 0 (min 1 (1 / 2 - 2 * x)) := funext hφ
    rw [this]
    fun_prop
  have φ1 : ∀ x, x ≤ -(1 / 4) → φ x = Real.pi / 2 := by
    intro x hx
    rw [hφ, min_eq_left (by linarith), max_eq_right (by norm_num), mul_one]
  have φ2 : ∀ x, 1 / 4 ≤ x → φ x = 0 := by
    intro x hx
    rw [hφ, max_eq_left, mul_zero]
    exact (min_le_right _ _).trans (by linarith)
  have hcos : ∀ x, x ≤ -(1 / 4) → Real.cos (φ x) = 0 := fun x hx => by
    rw [φ1 x hx, Real.cos_pi_div_two]
  have hsin : ∀ x, x ≤ -(1 / 4) → Real.sin (φ (-x)) = 0 := fun x hx => by
    rw [φ2 (-x) (by linarith), Real.sin_zero]
  have hneg : ∀ u : Fin n → ℝ, u ⬝ᵥ (-p0) = -(u ⬝ᵥ p0) := fun u => dotProduct_neg u p0
  refine ⟨fun a u => Real.cos (φ (u ⬝ᵥ p0)) • e a u + Real.sin (φ (u ⬝ᵥ p0)) • f a u,
    fun a => ?_, fun a u hu => ?_, fun a b u hu => ?_⟩
  · refine (cut p0 (fun x => Real.cos (φ x)) (Real.continuous_cos.comp hφc) hcos (e a)
      (e1 a)).add ?_
    have := cut (-p0) (fun x => Real.sin (φ (-x)))
      (Real.continuous_sin.comp (hφc.comp continuous_neg)) hsin (f a) (f1 a)
    simpa only [hneg, neg_neg] using this
  · have a1 : (A u + B u).mulVec (Real.cos (φ (u ⬝ᵥ p0)) • e a u) =
        Real.cos (φ (u ⬝ᵥ p0)) • e a u := by
      by_cases h : -(1 / 2) ≤ u ⬝ᵥ p0
      · have h5 := e2 a u ⟨hu, h⟩
        have h6 : (B u).mulVec (e a u) = 0 := by
          rw [← h5, mulVec_mulVec, hBA u hu, zero_mulVec]
        rw [mulVec_smul, add_mulVec, h5, h6, add_zero]
      · rw [hcos _ (by linarith [not_le.1 h]), zero_smul, mulVec_zero]
    have a2 : (A u + B u).mulVec (Real.sin (φ (u ⬝ᵥ p0)) • f a u) =
        Real.sin (φ (u ⬝ᵥ p0)) • f a u := by
      by_cases h : -(1 / 2) ≤ u ⬝ᵥ (-p0)
      · have h5 := f2 a u ⟨hu, h⟩
        have h6 : (A u).mulVec (f a u) = 0 := by
          rw [← h5, mulVec_mulVec, hAB u hu, zero_mulVec]
        rw [mulVec_smul, add_mulVec, h5, h6, zero_add]
      · rw [hneg] at h
        rw [φ2 _ (by linarith [not_le.1 h]), Real.sin_zero, zero_smul, mulVec_zero]
    simp only [mulVec_add, a1, a2]
  · change (Real.cos (φ (u ⬝ᵥ p0)) • e a u + Real.sin (φ (u ⬝ᵥ p0)) • f a u) ⬝ᵥ
      (Real.cos (φ (u ⬝ᵥ p0)) • e b u + Real.sin (φ (u ⬝ᵥ p0)) • f b u) = _
    by_cases h1 : -(1 / 2) ≤ u ⬝ᵥ p0
    · by_cases h2 : -(1 / 2) ≤ u ⬝ᵥ (-p0)
      · have hQF : A u * B u = 0 := hAB u hu
        have hx : ∀ a b, e a u ⬝ᵥ f b u = 0 := by
          intro a b
          rw [← e2 a u ⟨hu, h1⟩, ← f2 b u ⟨hu, h2⟩, dot_sym (hAt u hu), mulVec_mulVec, hAB u hu, zero_mulVec,
            dotProduct_zero]
        rw [add_dotProduct, dotProduct_add, dotProduct_add]
        simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, e3 a b u ⟨hu, h1⟩,
          f3 a b u ⟨hu, h2⟩, hx, dotProduct_comm (f a u) (e b u)]
        have := Real.cos_sq_add_sin_sq (φ (u ⬝ᵥ p0))
        split_ifs
        · linear_combination this
        · ring
      · rw [hneg] at h2
        rw [φ2 _ (by linarith [not_le.1 h2])]
        simpa using e3 a b u ⟨hu, h1⟩
    · have h2 : -(1 / 2) ≤ u ⬝ᵥ (-p0) := by
        rw [hneg]
        linarith [not_le.1 h1]
      rw [φ1 _ (by linarith [not_le.1 h1])]
      simpa using f3 a b u ⟨hu, h2⟩

/-- The projection onto the span of an orthonormal family. -/
lemma pi_props {a : ℕ} (w : Fin a → Fin n → ℝ)
    (ho : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0) :
    (∑ i, vecMulVec (w i) (w i)).transpose = ∑ i, vecMulVec (w i) (w i) ∧
    (∀ i, (∑ i, vecMulVec (w i) (w i)).mulVec (w i) = w i) ∧
    (∑ i, vecMulVec (w i) (w i)).trace = a ∧
    (∀ A : Matrix (Fin n) (Fin n) ℝ, (∀ i, A.mulVec (w i) = w i) →
      A * ∑ i, vecMulVec (w i) (w i) = ∑ i, vecMulVec (w i) (w i)) ∧
    ∀ A : Matrix (Fin n) (Fin n) ℝ, (∀ i, A.mulVec (w i) = 0) →
      A * ∑ i, vecMulVec (w i) (w i) = 0 := by
  refine ⟨?_, fun i => ?_, ?_, fun A hA => ?_, fun A hA => ?_⟩
  · rw [transpose_sum]
    exact Finset.sum_congr rfl fun i _ => transpose_vecMulVec _ _
  · rw [sum_mulVec, Finset.sum_eq_single i]
    · rw [vecMulVec_mulVec, ho, if_pos rfl]
      simp
    · intro j _ hj
      rw [vecMulVec_mulVec, ho, if_neg hj]
      simp
    · intro h
      exact absurd (Finset.mem_univ i) h
  · rw [trace_sum]
    simp only [trace_vecMulVec, ho, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_vecMulVec, hA]
  · rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [mul_vecMulVec, hA, zero_vecMulVec]

/-- Repeated swaps: the smaller summands turn into vector fields, the largest summand keeps its rank. -/
lemma join (hn : 0 < n) (b : ℕ) : ∀ (p : ℕ) (m : Fin p → ℕ)
    (Q : Fin p → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (B : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ),
    (∀ s, m s ≤ b) →
    (∀ s, ContinuousOn (Q s) {u | ∑ i, u i * u i = 1}) → ContinuousOn B {u | ∑ i, u i * u i = 1} →
    (∀ s u, ∑ i, u i * u i = 1 → (Q s u).transpose = Q s u) →
    (∀ u, ∑ i, u i * u i = 1 → (B u).transpose = B u) →
    (∀ s u, ∑ i, u i * u i = 1 → Q s u * Q s u = Q s u) →
    (∀ u, ∑ i, u i * u i = 1 → B u * B u = B u) →
    (∀ s t u, s ≠ t → ∑ i, u i * u i = 1 → Q s u * Q t u = 0) →
    (∀ s u, ∑ i, u i * u i = 1 → Q s u * B u = 0) →
    (∀ s u, ∑ i, u i * u i = 1 → (Q s u).trace = m s) →
    (∀ u, ∑ i, u i * u i = 1 → (B u).trace = b) →
    ∃ w : Fin (∑ s, m s) → (Fin n → ℝ) → (Fin n → ℝ),
      (∀ i, ContinuousOn (w i) {u | ∑ i, u i * u i = 1}) ∧
      (∀ i u, ∑ i, u i * u i = 1 → (∑ s, Q s u + B u).mulVec (w i u) = w i u) ∧
      ∀ i j u, ∑ i, u i * u i = 1 → w i u ⬝ᵥ w j u = if i = j then 1 else 0 := by
  intro p
  induction p with
  | zero =>
    intro m Q B _ _ _ _ _ _ _ _ _ _ _
    have h0 : ∑ s, m s = 0 := by simp
    rw [h0]
    exact ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
  | succ p ih =>
    intro m Q B hm hQc hBc hQt hBt hQi hBi hQQ hQB hQr hBr
    obtain ⟨w, w1, w2, w3⟩ := swap hn (hm 0) (Q 0) B (hQc 0) hBc (hQt 0) hBt (hQi 0) hBi (hQB 0)
      (hQr 0) hBr
    obtain ⟨Z, hZ⟩ : ∃ Z : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ, ∀ u, Z u =
        ∑ i, vecMulVec (w i u) (w i u) := ⟨_, fun _ => rfl⟩
    have hZp := fun u (hu : ∑ i, u i * u i = 1) => pi_props (fun i => w i u) (fun i j => w3 i j u hu)
    simp only [← hZ] at hZp
    have hZc : ContinuousOn Z {u | ∑ i, u i * u i = 1} := by
      have h1 : Z = fun u => ∑ i, vecMulVec (w i u) (w i u) := funext hZ
      have h2 : Continuous fun v : Fin n → ℝ => vecMulVec v v :=
        continuous_id.matrix_vecMulVec continuous_id
      rw [h1]
      exact continuousOn_finsetSum _ fun i _ => h2.comp_continuousOn (w1 i)
    have hBQ : ∀ u, ∑ i, u i * u i = 1 → B u * Q 0 u = 0 := by
      intro u hu
      have := congrArg transpose (hQB 0 u hu)
      rwa [transpose_mul, hQt 0 u hu, hBt u hu, transpose_zero] at this
    have hGZ : ∀ u, ∑ i, u i * u i = 1 → (Q 0 u + B u) * Z u = Z u := fun u hu =>
      (hZp u hu).2.2.2.1 _ fun i => w2 i u hu
    have hZG : ∀ u, ∑ i, u i * u i = 1 → Z u * (Q 0 u + B u) = Z u := by
      intro u hu
      have := congrArg transpose (hGZ u hu)
      rwa [transpose_mul, transpose_add, hQt 0 u hu, hBt u hu, (hZp u hu).1] at this
    have hZZ : ∀ u, ∑ i, u i * u i = 1 → Z u * Z u = Z u := fun u hu =>
      (hZp u hu).2.2.2.1 _ (hZp u hu).2.1
    have hGG : ∀ u, ∑ i, u i * u i = 1 → (Q 0 u + B u) * (Q 0 u + B u) = Q 0 u + B u := by
      intro u hu
      rw [add_mul, mul_add, mul_add, hQi 0 u hu, hBi u hu, hQB 0 u hu, hBQ u hu, add_zero, zero_add]
    have hQG : ∀ s : Fin p, ∀ u, ∑ i, u i * u i = 1 → Q s.succ u * (Q 0 u + B u) = 0 := by
      intro s u hu
      rw [mul_add, hQQ _ _ u (Fin.succ_ne_zero s) hu, hQB _ u hu, add_zero]
    have hQZ : ∀ s : Fin p, ∀ u, ∑ i, u i * u i = 1 → Q s.succ u * Z u = 0 := by
      intro s u hu
      rw [← hGZ u hu, ← mul_assoc, hQG s u hu, zero_mul]
    have hZQ : ∀ s : Fin p, ∀ u, ∑ i, u i * u i = 1 → Z u * Q s.succ u = 0 := by
      intro s u hu
      have := congrArg transpose (hQZ s u hu)
      rwa [transpose_mul, hQt _ u hu, (hZp u hu).1, transpose_zero] at this
    obtain ⟨v, v1, v2, v3⟩ := ih (fun s => m s.succ) (fun s => Q s.succ)
      (fun u => Q 0 u + B u - Z u) (fun s => hm _) (fun s => hQc _)
      (((hQc 0).add hBc).sub hZc) (fun s => hQt _)
      (fun u hu => by rw [transpose_sub, transpose_add, hQt 0 u hu, hBt u hu, (hZp u hu).1])
      (fun s => hQi _)
      (fun u hu => by
        rw [sub_mul, mul_sub, mul_sub, hGG u hu, hGZ u hu, hZG u hu, hZZ u hu, sub_self, sub_zero])
      (fun s t u hst hu => hQQ _ _ u (fun h => hst (Fin.succ_injective _ h)) hu)
      (fun s u hu => by rw [mul_sub, hQG s u hu, hQZ s u hu, sub_zero])
      (fun s => hQr _)
      (fun u hu => by
        rw [trace_sub, trace_add, hQr 0 u hu, hBr u hu, (hZp u hu).2.2.1, add_sub_cancel_left])
    have hZv : ∀ j u, ∑ i, u i * u i = 1 → (Z u).mulVec (v j u) = 0 := by
      intro j u hu
      rw [← v2 j u hu, mulVec_mulVec, mul_add, Finset.mul_sum,
        Finset.sum_eq_zero (fun s _ => hZQ s u hu), mul_sub, hZG u hu, hZZ u hu, sub_self, add_zero,
        zero_mulVec]
    have hwv : ∀ i j u, ∑ i, u i * u i = 1 → w i u ⬝ᵥ v j u = 0 := by
      intro i j u hu
      have h5 := (hZp u hu).2.1 i
      rw [← h5, dot_sym (hZp u hu).1, hZv j u hu, dotProduct_zero]
    have hT : ∀ u, ∑ s, Q s u + B u = (∑ s : Fin p, Q s.succ u + (Q 0 u + B u - Z u)) + Z u := by
      intro u
      rw [Fin.sum_univ_succ]
      abel
    have hcard : ∑ s, m s = m 0 + ∑ s : Fin p, m s.succ := Fin.sum_univ_succ m
    rw [hcard]
    refine ⟨Fin.append w v, ?_, ?_, ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_)
      · rw [Fin.append_left]
        exact w1 i
      · rw [Fin.append_right]
        exact v1 i
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) <;> intro u hu
      · rw [Fin.append_left, Fin.sum_univ_succ, add_right_comm, add_mulVec, w2 i u hu]
        have : (∑ s : Fin p, Q s.succ u).mulVec (w i u) = 0 := by
          rw [← w2 i u hu, mulVec_mulVec, Finset.sum_mul, Finset.sum_eq_zero (fun s _ => hQG s u hu),
            zero_mulVec]
        rw [this, add_zero]
      · rw [Fin.append_right, hT, add_mulVec, v2 i u hu, hZv i u hu, add_zero]
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) <;>
        refine Fin.addCases (fun j => ?_) (fun j => ?_) <;> intro u hu
      · rw [Fin.append_left, Fin.append_left, w3 i j u hu]
        simp only [Fin.castAdd_inj]
      · rw [Fin.append_left, Fin.append_right, hwv i j u hu, if_neg]
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        omega
      · rw [Fin.append_left, Fin.append_right, dotProduct_comm, hwv j i u hu, if_neg]
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        omega
      · rw [Fin.append_right, Fin.append_right, v3 i j u hu]
        simp only [Fin.natAdd_inj]

theorem clutch (M p : ℕ) (m : Fin p → ℕ) (Q : Fin p → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hn : 2 ≤ n) (hM : ∀ s, m s ≤ M)
    (q1 : ∀ s, ContinuousOn (Q s) {u | ∑ i, u i * u i = 1})
    (q2 : ∀ s u, ∑ i, u i * u i = 1 → (Q s u).transpose = Q s u)
    (q3 : ∀ s u, ∑ i, u i * u i = 1 → Q s u * Q s u = Q s u)
    (q4 : ∀ s t u, s ≠ t → ∑ i, u i * u i = 1 → Q s u * Q t u = 0)
    (q5 : ∀ u, ∑ i, u i * u i = 1 → ∑ s, Q s u = 1 - vecMulVec u u)
    (q6 : ∀ s u, ∑ i, u i * u i = 1 → (Q s u).trace = m s) :
    ∃ w : Fin (n - 1 - M) → (Fin n → ℝ) → (Fin n → ℝ),
      (∀ a, ContinuousOn (w a) {u | ∑ i, u i * u i = 1}) ∧
      (∀ a u, ∑ i, u i * u i = 1 → u ⬝ᵥ w a u = 0) ∧
      ∀ a b u, ∑ i, u i * u i = 1 → w a u ⬝ᵥ w b u = if a = b then 1 else 0 := by
  obtain ⟨p0, hp0⟩ : ∃ e : Fin n → ℝ, ∑ i, e i * e i = 1 :=
    ⟨Pi.single ⟨0, by omega⟩ 1, by simp [Pi.single_apply]⟩
  have hsum : ∑ s, m s + 1 = n := by
    have h1 := congrArg trace (q5 p0 hp0)
    have h2 : p0 ⬝ᵥ p0 = 1 := hp0
    rw [trace_sum, trace_sub, trace_one, trace_vecMulVec, h2, Fintype.card_fin,
      Finset.sum_congr rfl (fun s _ => q6 s p0 hp0)] at h1
    have h3 : ((∑ s, m s + 1 : ℕ) : ℝ) = n := by
      push_cast
      linarith
    exact_mod_cast h3
  cases p with
  | zero =>
    exfalso
    simp at hsum
    omega
  | succ p =>
    obtain ⟨s0, -, hs0⟩ := Finset.exists_max_image Finset.univ m Finset.univ_nonempty
    obtain ⟨w, w1, w2, w3⟩ := join (by omega) (m s0) p (fun s => m (s0.succAbove s))
      (fun s => Q (s0.succAbove s)) (Q s0) (fun s => hs0 _ (Finset.mem_univ _)) (fun s => q1 _) (q1 s0)
      (fun s => q2 _) (q2 s0) (fun s => q3 _) (q3 s0)
      (fun s t u hst hu => q4 _ _ u (fun h => hst (Fin.succAbove_right_injective h)) hu)
      (fun s u hu => q4 _ _ u (Fin.succAbove_ne s0 s) hu) (fun s => q6 _) (q6 s0)
    have hc : ∑ s, m s = m s0 + ∑ s, m (s0.succAbove s) := Fin.sum_univ_succAbove m s0
    have hle : n - 1 - M ≤ ∑ s, m (s0.succAbove s) := by
      have := hM s0
      omega
    refine ⟨fun a => w (Fin.castLE hle a), fun a => w1 _, fun a u hu => ?_, fun a b u hu => ?_⟩
    · have h1 := w2 (Fin.castLE hle a) u hu
      have h2 : ∑ s, Q (s0.succAbove s) u + Q s0 u = 1 - vecMulVec u u := by
        rw [← q5 u hu, Fin.sum_univ_succAbove _ s0, add_comm]
      have h3 : (1 - vecMulVec u u).transpose = 1 - vecMulVec u u := by
        rw [transpose_sub, transpose_one, transpose_vecMulVec]
      have h4 : (1 - vecMulVec u u).mulVec u = 0 := by
        have h5 : u ⬝ᵥ u = 1 := hu
        rw [sub_mulVec, one_mulVec, vecMulVec_mulVec, h5]
        simp
      rw [h2] at h1
      change u ⬝ᵥ w (Fin.castLE hle a) u = 0
      rw [← h1, ← dot_sym h3, h4, zero_dotProduct]
    · refine (w3 _ _ u hu).trans ?_
      simp only [Fin.castLE_inj]

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro n M p m Q hn hM q1 q2 q3 q4 q5 q6
  exact OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1.clutch M p m Q hn hM q1 q2 q3 q4 q5 q6
