import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2
import Mathlib
/-
Hemisphere trivialization and equator reflection gluing for tangent projection fields of rank at
least two and co-rank at least two on spheres S^{n-1} (n >= 6).

For a continuous orthogonal projection field G on a closed hemisphere H of S^{n-1} whose trace at
the pole p0 is neither 0 nor 1, discrete radial transport along great circles produces a first
continuous unit section w₁ of G on H. Subtracting the rank-one projection onto w₁ yields a
continuous orthogonal projection field G' on H of nonzero trace at p0, and a second radial
transport produces a unit section w₂ of G on H orthogonal to w₁. Applying this construction to Q on
the upper hemisphere and to F = 1 - u u^T - Q on the lower hemisphere, gluing across the equator via
reflection s(u) = u - 2 <u, N> N, and applying two-vector Gram-Schmidt orthonormalization produces
two continuous orthonormal tangent vector fields on S^{n-1}.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H1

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
    (hQ_cont : ContinuousOn Q {u ∈ (S n) | 0 ≤ inner ℝ u p0})
    (hQ_idem : ∀ u ∈ (S n), 0 ≤ inner ℝ u p0 → ∀ x : (E n), Q u (Q u x) = Q u x)
    (e0 : E n) (he0_norm : ‖e0‖ = 1) (he0_Q : Q p0 e0 = e0) :
    ∃ w : (E n) → (E n),
      ContinuousOn w {u ∈ (S n) | 0 ≤ inner ℝ u p0} ∧
      (∀ u ∈ (S n), 0 ≤ inner ℝ u p0 → ‖w u‖ = 1) ∧
      (∀ u ∈ (S n), 0 ≤ inner ℝ u p0 → Q u (w u) = w u) := by
  let H : Set (E n) := {u ∈ (S n) | 0 ≤ inner ℝ u p0}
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
      have h1 : 0 ≤ (1 - t) * t * inner ℝ u p0 := by
        have := hu.2; have := ht.1; have := ht.2; positivity
      nlinarith
    nlinarith [norm_nonneg (raw t u)]
  have hγ_H : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ H, γ t u ∈ H := by
    intro t ht u hu
    have hpos : 0 < ‖raw t u‖ := lt_of_lt_of_le (by norm_num) (hraw_norm t ht u hu)
    refine ⟨?_, ?_⟩
    · rw [mem_S2_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ hpos.ne']
    · dsimp only [γ, raw]
      rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        hp0_inner]
      have := hu.2; have := ht.1; have := ht.2
      positivity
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

/-- A continuous symmetric idempotent matrix field on S^{n-1} whose trace at p0 is neither 0 nor 1
admits two continuous orthonormal fixed sections over the closed hemisphere around p0. -/
lemma hemi_two_sections (G : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hGc : ContinuousOn G {u | ∑ i, u i * u i = 1})
    (hGt : ∀ u, ∑ i, u i * u i = 1 → (G u).transpose = G u)
    (hGi : ∀ u, ∑ i, u i * u i = 1 → G u * G u = G u)
    (p0 : E n) (hp0 : p0 ∈ S n)
    (htr0 : (G p0.ofLp).trace ≠ 0) (htr1 : (G p0.ofLp).trace ≠ 1) :
    ∃ w₁ w₂ : E n → E n,
      ContinuousOn w₁ {u ∈ S n | 0 ≤ inner ℝ u p0} ∧
      ContinuousOn w₂ {u ∈ S n | 0 ≤ inner ℝ u p0} ∧
      (∀ u ∈ S n, 0 ≤ inner ℝ u p0 → ‖w₁ u‖ = 1) ∧
      (∀ u ∈ S n, 0 ≤ inner ℝ u p0 → ‖w₂ u‖ = 1) ∧
      (∀ u ∈ S n, 0 ≤ inner ℝ u p0 → (G u.ofLp).mulVec (w₁ u).ofLp = (w₁ u).ofLp) ∧
      (∀ u ∈ S n, 0 ≤ inner ℝ u p0 → (G u.ofLp).mulVec (w₂ u).ofLp = (w₂ u).ofLp) ∧
      (∀ u ∈ S n, 0 ≤ inner ℝ u p0 → inner ℝ (w₁ u) (w₂ u) = 0) := by
  let T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (E n →L[ℝ] E n) :=
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toAlgEquiv.toLinearMap
  have hTa : ∀ A x, (T A x).ofLp = A.mulVec x.ofLp := fun A x => by simp [T]
  have hTc : Continuous T := T.continuous_of_finiteDimensional
  have hidem : ∀ A B C : Matrix (Fin n) (Fin n) ℝ, A * B = C → ∀ x, T A (T B x) = T C x := by
    intro A B C hABC x
    apply WithLp.ofLp_injective
    rw [hTa, hTa, hTa, Matrix.mulVec_mulVec, hABC]
  let H : Set (E n) := {u ∈ S n | 0 ≤ inner ℝ u p0}
  have hS : ∀ u ∈ S n, ∑ i, u.ofLp i * u.ofLp i = 1 := fun u hu => (sphere_iff u).1 hu
  have hp0S : ∑ i, p0.ofLp i * p0.ofLp i = 1 := hS p0 hp0
  have hp0H : 0 ≤ inner ℝ p0 p0 := by
    rw [real_inner_self_eq_norm_sq, mem_S2_iff.mp hp0]
    norm_num
  obtain ⟨e1_raw, he1_sq, he1_fix⟩ := unit_fixed (hGi _ hp0S) htr0
  let e1 : E n := WithLp.toLp 2 e1_raw
  have he1_norm : ‖e1‖ = 1 := by
    rw [← mem_S2_iff, sphere_iff]
    exact he1_sq
  have he1_T : T (G p0.ofLp) e1 = e1 := by
    apply WithLp.ofLp_injective
    rw [hTa]
    exact he1_fix
  have hTG_cont : ContinuousOn (fun u : E n => T (G u.ofLp)) H :=
    hTc.comp_continuousOn
      (hGc.comp (PiLp.continuous_ofLp 2 _).continuousOn fun u hu => hS u hu.1)
  obtain ⟨w₁, hw₁_c, hw₁_norm, hw₁_T⟩ :=
    hemi_section_on (fun u => T (G u.ofLp)) p0 hp0 hTG_cont
      (fun u hu _ => hidem _ _ _ (hGi _ (hS u hu))) e1 he1_norm he1_T
  have hw₁_fix : ∀ u ∈ S n, 0 ≤ inner ℝ u p0 →
      (G u.ofLp).mulVec (w₁ u).ofLp = (w₁ u).ofLp := by
    intro u hu1 hu2
    rw [← hTa, hw₁_T u hu1 hu2]
  have hw₁_sq : ∀ u ∈ S n, 0 ≤ inner ℝ u p0 → ∑ i, (w₁ u).ofLp i * (w₁ u).ofLp i = 1 := by
    intro u hu1 hu2
    exact (sphere_iff (w₁ u)).1 (mem_S2_iff.2 (hw₁_norm u hu1 hu2))
  let G' : E n → Matrix (Fin n) (Fin n) ℝ :=
    fun u => G u.ofLp - Matrix.vecMulVec (w₁ u).ofLp (w₁ u).ofLp
  have hG'_props : ∀ u ∈ S n, 0 ≤ inner ℝ u p0 →
      G' u * G' u = G' u ∧
      (G' u).trace = (G u.ofLp).trace - 1 ∧
      ∀ c : Fin n → ℝ, (G' u).mulVec c = c →
        (G u.ofLp).mulVec c = c ∧ dotProduct (w₁ u).ofLp c = 0 := by
    intro u hu1 hu2
    exact sub_rank1_proj (hGt _ (hS u hu1)) (hGi _ (hS u hu1))
      (hw₁_sq u hu1 hu2) (hw₁_fix u hu1 hu2)
  have hG'_cont : ContinuousOn (fun u : E n => T (G' u)) H := by
    refine hTc.comp_continuousOn (ContinuousOn.sub ?_ ?_)
    · exact hGc.comp (PiLp.continuous_ofLp 2 _).continuousOn fun u hu => hS u hu.1
    · refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
      change ContinuousOn (fun u : E n => (w₁ u).ofLp i * (w₁ u).ofLp j) H
      have hc_i : ContinuousOn (fun u : E n => (w₁ u).ofLp i) H :=
        ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp_continuousOn hw₁_c
      have hc_j : ContinuousOn (fun u : E n => (w₁ u).ofLp j) H :=
        ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp_continuousOn hw₁_c
      exact hc_i.mul hc_j
  have hG'_tr_p0 : (G' p0).trace ≠ 0 := by
    rw [(hG'_props p0 hp0 hp0H).2.1]
    exact sub_ne_zero.2 htr1
  obtain ⟨e2_raw, he2_sq, he2_fix⟩ := unit_fixed (hG'_props p0 hp0 hp0H).1 hG'_tr_p0
  let e2 : E n := WithLp.toLp 2 e2_raw
  have he2_norm : ‖e2‖ = 1 := by
    rw [← mem_S2_iff, sphere_iff]
    exact he2_sq
  have he2_T : T (G' p0) e2 = e2 := by
    apply WithLp.ofLp_injective
    rw [hTa]
    exact he2_fix
  obtain ⟨w₂, hw₂_c, hw₂_norm, hw₂_T⟩ :=
    hemi_section_on (fun u => T (G' u)) p0 hp0 hG'_cont
      (fun u hu1 hu2 => hidem _ _ _ (hG'_props u hu1 hu2).1) e2 he2_norm he2_T
  refine ⟨w₁, w₂, hw₁_c, hw₂_c, hw₁_norm, hw₂_norm, hw₁_fix, ?_, ?_⟩
  · intro u hu1 hu2
    have hfix' : (G' u).mulVec (w₂ u).ofLp = (w₂ u).ofLp := by
      rw [← hTa, hw₂_T u hu1 hu2]
    exact ((hG'_props u hu1 hu2).2.2 _ hfix').1
  · intro u hu1 hu2
    have hfix' : (G' u).mulVec (w₂ u).ofLp = (w₂ u).ofLp := by
      rw [← hTa, hw₂_T u hu1 hu2]
    rw [inner_eq]
    exact ((hG'_props u hu1 hu2).2.2 _ hfix').2

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H1

open Set OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H1 in
theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2.H1 := by
  intro n hn r hr1 hr2 Q hQc hQt hQi hQu hQtr
  let T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (E n →L[ℝ] E n) :=
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toAlgEquiv.toLinearMap
  have hTa : ∀ A x, (T A x).ofLp = A.mulVec x.ofLp := fun A x => by simp [T]
  have hTc : Continuous T := T.continuous_of_finiteDimensional
  have hidem : ∀ A B C : Matrix (Fin n) (Fin n) ℝ, A * B = C → ∀ x, T A (T B x) = T C x := by
    intro A B C hABC x
    apply WithLp.ofLp_injective
    rw [hTa, hTa, hTa, Matrix.mulVec_mulVec, hABC]
  have horth : ∀ A : Matrix (Fin n) (Fin n) ℝ, ∀ u : E n, A.transpose = A →
      A.mulVec u.ofLp = 0 → ∀ x, inner ℝ u (T A x) = 0 := by
    intro A u hA hu x
    rw [inner_eq, hTa, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, hu,
      zero_dotProduct]
  let F : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun u => 1 - Matrix.vecMulVec u u - Q u
  have hcp := fun u hu =>
    OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1.compl
      (Q := Q u) hu (hQt u hu) (hQi u hu) (hQu u hu)
  have hFc : ContinuousOn F {u | ∑ i, u i * u i = 1} := by
    refine ContinuousOn.sub (Continuous.continuousOn (continuous_const.sub ?_)) hQc
    refine continuous_matrix fun i j => ?_
    simp only [Matrix.vecMulVec_apply]
    fun_prop
  have hFQ : ∀ u, ∑ i, u i * u i = 1 → F u * Q u = 0 := by
    intro u hu
    have a : Matrix.vecMul u (Q u) = 0 := by
      rw [← Matrix.mulVec_transpose, hQt u hu, hQu u hu]
    change (1 - Matrix.vecMulVec u u - Q u) * Q u = 0
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, hQi u hu, Matrix.vecMulVec_mul, a]
    ext i j
    simp
  have hS : ∀ u ∈ S n, ∑ i, u.ofLp i * u.ofLp i = 1 := fun u hu => (sphere_iff u).1 hu
  let N : E n := EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)
  have hN : N ∈ S n := by simp [N]
  have hN' : -N ∈ S n := by simp [N]
  have hNN : inner ℝ N N = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, mem_S2_iff.1 hN, one_pow]
  have hhr1 : (2 : ℝ) ≤ r := by exact_mod_cast hr1
  have hhr2 : (2 : ℝ) * r + 2 ≤ n := by exact_mod_cast hr2
  have hQN0 : (Q N.ofLp).trace ≠ 0 := by rw [hQtr _ (hS N hN)]; linarith
  have hQN1 : (Q N.ofLp).trace ≠ 1 := by rw [hQtr _ (hS N hN)]; linarith
  have hFN0 : (F (-N).ofLp).trace ≠ 0 := by
    rw [(hcp _ (hS (-N) hN')).2.2.2, hQtr _ (hS (-N) hN')]
    linarith
  have hFN1 : (F (-N).ofLp).trace ≠ 1 := by
    rw [(hcp _ (hS (-N) hN')).2.2.2, hQtr _ (hS (-N) hN')]
    linarith
  obtain ⟨w₁, w₂, hw₁c, hw₂c, hw₁n, hw₂n, hw₁f, hw₂f, hw₁₂⟩ :=
    hemi_two_sections Q hQc hQt hQi N hN hQN0 hQN1
  obtain ⟨z₁, z₂, hz₁c, hz₂c, hz₁n, hz₂n, hz₁f, hz₂f, hz₁₂⟩ :=
    hemi_two_sections F hFc (fun u hu => (hcp u hu).1) (fun u hu => (hcp u hu).2.1)
      (-N) hN' hFN0 hFN1
  have hw₁T : ∀ u ∈ S n, 0 ≤ inner ℝ u N → T (Q u.ofLp) (w₁ u) = w₁ u := by
    intro u hu1 hu2
    apply WithLp.ofLp_injective
    rw [hTa, hw₁f u hu1 hu2]
  have hw₂T : ∀ u ∈ S n, 0 ≤ inner ℝ u N → T (Q u.ofLp) (w₂ u) = w₂ u := by
    intro u hu1 hu2
    apply WithLp.ofLp_injective
    rw [hTa, hw₂f u hu1 hu2]
  have hz₁T : ∀ u ∈ S n, 0 ≤ inner ℝ u (-N) → T (F u.ofLp) (z₁ u) = z₁ u := by
    intro u hu1 hu2
    apply WithLp.ofLp_injective
    rw [hTa, hz₁f u hu1 hu2]
  have hz₂T : ∀ u ∈ S n, 0 ≤ inner ℝ u (-N) → T (F u.ofLp) (z₂ u) = z₂ u := by
    intro u hu1 hu2
    apply WithLp.ofLp_injective
    rw [hTa, hz₂f u hu1 hu2]
  let h : E n → ℝ := fun u => inner ℝ u N
  have hh : Continuous h := continuous_id.inner continuous_const
  let s : E n → E n := fun u => u - (2 * h u) • N
  have hs : Continuous s := continuous_id.sub ((continuous_const.mul hh).smul continuous_const)
  have hhs : ∀ u, h (s u) = -h u := by
    intro u
    change inner ℝ (u - (2 * h u) • N) N = -h u
    rw [inner_sub_left, real_inner_smul_left, hNN]
    change h u - _ = _
    ring
  have hsS : ∀ u ∈ S n, s u ∈ S n := by
    intro u hu
    rw [mem_S2_iff] at hu ⊢
    have h1 : ‖s u‖ ^ 2 = 1 := by
      change ‖u - (2 * h u) • N‖ ^ 2 = 1
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, mem_S2_iff.1 hN, hu,
        Real.norm_eq_abs, sq_abs]
      change 1 ^ 2 - 2 * (2 * h u * h u) + _ = _
      ring
    nlinarith [norm_nonneg (s u)]
  let Dp : Set (E n) := {u ∈ S n | 0 ≤ inner ℝ u N}
  let Dm : Set (E n) := {u ∈ S n | 0 ≤ inner ℝ u (-N)}
  have hDm : ∀ u, u ∈ Dm ↔ u ∈ S n ∧ h u ≤ 0 := by
    intro u
    change (u ∈ S n ∧ 0 ≤ inner ℝ u (-N)) ↔ _
    rw [inner_neg_right]
    change (u ∈ S n ∧ 0 ≤ -h u) ↔ _
    rw [neg_nonneg]
  have hDp_closed : IsClosed Dp := isCompact_S2.isClosed.inter (isClosed_le continuous_const hh)
  have hh' : Continuous fun u : E n => (inner ℝ u (-N) : ℝ) := continuous_id.inner continuous_const
  have hDm_closed : IsClosed Dm := isCompact_S2.isClosed.inter (isClosed_le continuous_const hh')
  have hU : Dp ∪ Dm = S n := by
    ext u
    constructor
    · rintro (hu | hu) <;> exact hu.1
    · intro hu
      rcases le_total 0 (h u) with h1 | h1
      · exact Or.inl ⟨hu, h1⟩
      · exact Or.inr ((hDm u).2 ⟨hu, h1⟩)
  have hmaps : MapsTo s Dm Dp := by
    intro u hu
    have hu' := (hDm u).1 hu
    refine ⟨hsS u hu.1, ?_⟩
    change 0 ≤ h (s u)
    rw [hhs]
    linarith [hu'.2]
  have hTQc : ContinuousOn (fun u : E n => T (Q u.ofLp)) (S n) :=
    hTc.comp_continuousOn (hQc.comp (PiLp.continuous_ofLp 2 _).continuousOn hS)
  have hsubDm : Dm ⊆ S n := fun u hu => hu.1
  let y₁ : E n → E n := fun u => T (Q u.ofLp) (w₁ (s u)) + (-h u) • z₁ u
  let y₂ : E n → E n := fun u => T (Q u.ofLp) (w₂ (s u)) + (-h u) • z₂ u
  have hy₁c : ContinuousOn y₁ Dm :=
    ((hTQc.mono hsubDm).clm_apply (hw₁c.comp hs.continuousOn hmaps)).add
      (hh.neg.continuousOn.smul hz₁c)
  have hy₂c : ContinuousOn y₂ Dm :=
    ((hTQc.mono hsubDm).clm_apply (hw₂c.comp hs.continuousOn hmaps)).add
      (hh.neg.continuousOn.smul hz₂c)
  let v₁ : E n → E n := fun u => if 0 ≤ h u then w₁ u else y₁ u
  let v₂ : E n → E n := fun u => if 0 ≤ h u then w₂ u else y₂ u
  have hv₁p : EqOn v₁ w₁ Dp := fun u hu => if_pos hu.2
  have hv₂p : EqOn v₂ w₂ Dp := fun u hu => if_pos hu.2
  have heq₁ : ∀ u ∈ S n, h u = 0 → y₁ u = w₁ u := by
    intro u hu h0
    have h1 : s u = u := by
      change u - (2 * h u) • N = u
      rw [h0, mul_zero, zero_smul, sub_zero]
    change T (Q u.ofLp) (w₁ (s u)) + (-h u) • z₁ u = w₁ u
    rw [h1, h0, neg_zero, zero_smul, add_zero]
    exact hw₁T u hu h0.ge
  have heq₂ : ∀ u ∈ S n, h u = 0 → y₂ u = w₂ u := by
    intro u hu h0
    have h1 : s u = u := by
      change u - (2 * h u) • N = u
      rw [h0, mul_zero, zero_smul, sub_zero]
    change T (Q u.ofLp) (w₂ (s u)) + (-h u) • z₂ u = w₂ u
    rw [h1, h0, neg_zero, zero_smul, add_zero]
    exact hw₂T u hu h0.ge
  have hv₁m : EqOn v₁ y₁ Dm := by
    intro u hu
    have hu' := (hDm u).1 hu
    by_cases h0 : 0 ≤ h u
    · rw [show v₁ u = w₁ u from if_pos h0]
      exact (heq₁ u hu'.1 (le_antisymm hu'.2 h0)).symm
    · exact if_neg h0
  have hv₂m : EqOn v₂ y₂ Dm := by
    intro u hu
    have hu' := (hDm u).1 hu
    by_cases h0 : 0 ≤ h u
    · rw [show v₂ u = w₂ u from if_pos h0]
      exact (heq₂ u hu'.1 (le_antisymm hu'.2 h0)).symm
    · exact if_neg h0
  have hv₁c : ContinuousOn v₁ (S n) := by
    rw [← hU]
    exact ContinuousOn.union_of_isClosed (hw₁c.congr hv₁p) (hy₁c.congr hv₁m) hDp_closed hDm_closed
  have hv₂c : ContinuousOn v₂ (S n) := by
    rw [← hU]
    exact ContinuousOn.union_of_isClosed (hw₂c.congr hv₂p) (hy₂c.congr hv₂m) hDp_closed hDm_closed
  have hv₁o : ∀ u ∈ S n, inner ℝ u (v₁ u) = 0 := by
    intro u hu
    by_cases h1 : 0 ≤ h u
    · rw [hv₁p ⟨hu, h1⟩, ← hw₁T u hu h1]
      exact horth _ u (hQt _ (hS u hu)) (hQu _ (hS u hu)) _
    · have h2 : u ∈ Dm := (hDm u).2 ⟨hu, (not_le.1 h1).le⟩
      rw [hv₁m h2]
      change inner ℝ u (T (Q u.ofLp) (w₁ (s u)) + (-h u) • z₁ u) = 0
      rw [inner_add_right, horth _ u (hQt _ (hS u hu)) (hQu _ (hS u hu)),
        real_inner_smul_right, ← hz₁T u hu h2.2,
        horth _ u (hcp _ (hS u hu)).1 (hcp _ (hS u hu)).2.2.1, mul_zero, add_zero]
  have hv₂o : ∀ u ∈ S n, inner ℝ u (v₂ u) = 0 := by
    intro u hu
    by_cases h1 : 0 ≤ h u
    · rw [hv₂p ⟨hu, h1⟩, ← hw₂T u hu h1]
      exact horth _ u (hQt _ (hS u hu)) (hQu _ (hS u hu)) _
    · have h2 : u ∈ Dm := (hDm u).2 ⟨hu, (not_le.1 h1).le⟩
      rw [hv₂m h2]
      change inner ℝ u (T (Q u.ofLp) (w₂ (s u)) + (-h u) • z₂ u) = 0
      rw [inner_add_right, horth _ u (hQt _ (hS u hu)) (hQu _ (hS u hu)),
        real_inner_smul_right, ← hz₂T u hu h2.2,
        horth _ u (hcp _ (hS u hu)).1 (hcp _ (hS u hu)).2.2.1, mul_zero, add_zero]
  have hlin : ∀ u ∈ S n, ∀ a b : ℝ, a • v₁ u + b • v₂ u = 0 → a = 0 ∧ b = 0 := by
    intro u hu a b hab
    by_cases h1 : 0 ≤ h u
    · rw [hv₁p ⟨hu, h1⟩, hv₂p ⟨hu, h1⟩] at hab
      have ha1 := congrArg (inner ℝ (w₁ u)) hab
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hw₁n u hu h1, hw₁₂ u hu h1, inner_zero_right] at ha1
      have hb1 := congrArg (inner ℝ (w₂ u)) hab
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        ← real_inner_comm (w₂ u) (w₁ u), hw₁₂ u hu h1,
        real_inner_self_eq_norm_sq, hw₂n u hu h1, inner_zero_right] at hb1
      exact ⟨by linarith, by linarith⟩
    · have h2 : u ∈ Dm := (hDm u).2 ⟨hu, (not_le.1 h1).le⟩
      rw [hv₁m h2, hv₂m h2] at hab
      have hTFQ : ∀ x : E n, T (F u.ofLp) (T (Q u.ofLp) x) = 0 := by
        intro x
        rw [hidem _ _ _ (hFQ _ (hS u hu)) x, map_zero]
        rfl
      have hFy₁ : T (F u.ofLp) (y₁ u) = (-h u) • z₁ u := by
        change T (F u.ofLp) (T (Q u.ofLp) (w₁ (s u)) + (-h u) • z₁ u) = _
        rw [map_add, map_smul, hTFQ, zero_add, hz₁T u hu h2.2]
      have hFy₂ : T (F u.ofLp) (y₂ u) = (-h u) • z₂ u := by
        change T (F u.ofLp) (T (Q u.ofLp) (w₂ (s u)) + (-h u) • z₂ u) = _
        rw [map_add, map_smul, hTFQ, zero_add, hz₂T u hu h2.2]
      have hF0 := congrArg (T (F u.ofLp)) hab
      rw [map_add, map_smul, map_smul, map_zero, hFy₁, hFy₂] at hF0
      have hcomb : (-h u) • (a • z₁ u + b • z₂ u) = 0 := by
        calc (-h u) • (a • z₁ u + b • z₂ u)
            = a • ((-h u) • z₁ u) + b • ((-h u) • z₂ u) := by module
          _ = 0 := hF0
      have hnh : -h u ≠ 0 := by linarith [not_le.1 h1]
      have hz0 : a • z₁ u + b • z₂ u = 0 := (smul_eq_zero.1 hcomb).resolve_left hnh
      have ha1 := congrArg (inner ℝ (z₁ u)) hz0
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hz₁n u hu h2.2, hz₁₂ u hu h2.2, inner_zero_right] at ha1
      have hb1 := congrArg (inner ℝ (z₂ u)) hz0
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        ← real_inner_comm (z₂ u) (z₁ u), hz₁₂ u hu h2.2,
        real_inner_self_eq_norm_sq, hz₂n u hu h2.2, inner_zero_right] at hb1
      exact ⟨by linarith, by linarith⟩
  have hv₁_ne : ∀ u ∈ S n, v₁ u ≠ 0 := by
    intro u hu h0
    have := (hlin u hu 1 0 (by simp [h0])).1
    norm_num at this
  let e₁ : E n → E n := fun u => ‖v₁ u‖⁻¹ • v₁ u
  have he₁c : ContinuousOn e₁ (S n) :=
    (hv₁c.norm.inv₀ fun u hu => norm_ne_zero_iff.2 (hv₁_ne u hu)).smul hv₁c
  have he₁n : ∀ u ∈ S n, ‖e₁ u‖ = 1 := by
    intro u hu
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hv₁_ne u hu))]
  have he₁o : ∀ u ∈ S n, inner ℝ u (e₁ u) = 0 := by
    intro u hu
    rw [real_inner_smul_right, hv₁o u hu, mul_zero]
  let q₂ : E n → E n := fun u => v₂ u - inner ℝ (e₁ u) (v₂ u) • e₁ u
  have hq₂c : ContinuousOn q₂ (S n) :=
    hv₂c.sub ((he₁c.inner (𝕜 := ℝ) hv₂c).smul he₁c)
  have hq₂_ne : ∀ u ∈ S n, q₂ u ≠ 0 := by
    intro u hu h0
    have hcomb : (-(inner ℝ (e₁ u) (v₂ u) * ‖v₁ u‖⁻¹)) • v₁ u + (1 : ℝ) • v₂ u = 0 := by
      dsimp only [q₂, e₁] at h0
      calc (-(inner ℝ (‖v₁ u‖⁻¹ • v₁ u) (v₂ u) * ‖v₁ u‖⁻¹)) • v₁ u + (1 : ℝ) • v₂ u
          = v₂ u - inner ℝ (‖v₁ u‖⁻¹ • v₁ u) (v₂ u) • (‖v₁ u‖⁻¹ • v₁ u) := by module
        _ = 0 := h0
    have := (hlin u hu _ 1 hcomb).2
    norm_num at this
  let e₂ : E n → E n := fun u => ‖q₂ u‖⁻¹ • q₂ u
  have he₂c : ContinuousOn e₂ (S n) :=
    (hq₂c.norm.inv₀ fun u hu => norm_ne_zero_iff.2 (hq₂_ne u hu)).smul hq₂c
  have he₂n : ∀ u ∈ S n, ‖e₂ u‖ = 1 := by
    intro u hu
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hq₂_ne u hu))]
  have he₂o : ∀ u ∈ S n, inner ℝ u (e₂ u) = 0 := by
    intro u hu
    dsimp only [e₂, q₂]
    rw [real_inner_smul_right, inner_sub_right, hv₂o u hu, real_inner_smul_right,
      he₁o u hu, mul_zero, sub_zero, mul_zero]
  have he₁₂ : ∀ u ∈ S n, inner ℝ (e₁ u) (e₂ u) = 0 := by
    intro u hu
    dsimp only [e₂, q₂]
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he₁n u hu, one_pow, mul_one, sub_self, mul_zero]
  let u₁ : (Fin n → ℝ) → (Fin n → ℝ) := fun x => (e₁ (WithLp.toLp 2 x)).ofLp
  let u₂ : (Fin n → ℝ) → (Fin n → ℝ) := fun x => (e₂ (WithLp.toLp 2 x)).ofLp
  have htoS : MapsTo (WithLp.toLp 2) {u : Fin n → ℝ | ∑ i, u i * u i = 1} (S n) :=
    fun u hu => (sphere_iff (WithLp.toLp 2 u)).2 hu
  refine ⟨u₁, u₂,
    (PiLp.continuous_ofLp 2 _).comp_continuousOn
      (he₁c.comp (PiLp.continuous_toLp 2 _).continuousOn htoS),
    (PiLp.continuous_ofLp 2 _).comp_continuousOn
      (he₂c.comp (PiLp.continuous_toLp 2 _).continuousOn htoS),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    exact (sphere_iff _).1 (mem_S2_iff.2 (he₁n _ (htoS hu)))
  · intro u hu
    exact (sphere_iff _).1 (mem_S2_iff.2 (he₂n _ (htoS hu)))
  · intro u hu
    have := he₁o (WithLp.toLp 2 u) (htoS hu)
    rwa [inner_eq] at this
  · intro u hu
    have := he₂o (WithLp.toLp 2 u) (htoS hu)
    rwa [inner_eq] at this
  · intro u hu
    have := he₁₂ (WithLp.toLp 2 u) (htoS hu)
    rwa [inner_eq] at this
