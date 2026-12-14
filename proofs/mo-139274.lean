import OMAStatements.S_mo_139274

open OMA.S_mo_139274

namespace OMA.P_mo_139274

/-! ## Part 1: Spherical distance, geodesics, and triangle inequality on `EuclideanSpace ℝ (Fin k)` -/

lemma euclidean_inner_eq {k : ℕ} (x y : EuclideanSpace ℝ (Fin k)) :
    inner ℝ x y = ∑ i, x.ofLp i * y.ofLp i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

lemma euclidean_norm_sq_eq {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    ‖x‖ ^ 2 = ∑ i, (x.ofLp i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.norm_eq_abs, sq_abs]

lemma inner_le_one_of_norm_one {k : ℕ} {u v : EuclideanSpace ℝ (Fin k)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : inner ℝ u v ≤ 1 := by
  have h := real_inner_le_norm u v
  rw [hu, hv, mul_one] at h
  exact h

lemma neg_one_le_inner_of_norm_one {k : ℕ} {u v : EuclideanSpace ℝ (Fin k)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : -1 ≤ inner ℝ u v := by
  have h := real_inner_le_norm (-u) v
  rw [norm_neg, hu, hv, mul_one, inner_neg_left] at h
  linarith

lemma sphereDist_nonneg {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) :
    0 ≤ sphereDist u v :=
  Real.arccos_nonneg _

lemma sphereDist_le_pi {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) :
    sphereDist u v ≤ Real.pi :=
  Real.arccos_le_pi _

lemma sphereDist_comm {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) :
    sphereDist u v = sphereDist v u := by
  simp [sphereDist, real_inner_comm]

lemma sphereDist_self {k : ℕ} {u : EuclideanSpace ℝ (Fin k)} (hu : ‖u‖ = 1) :
    sphereDist u u = 0 := by
  simp [sphereDist, hu]

lemma cos_sphereDist {k : ℕ} {u v : EuclideanSpace ℝ (Fin k)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Real.cos (sphereDist u v) = inner ℝ u v :=
  Real.cos_arccos (neg_one_le_inner_of_norm_one hu hv) (inner_le_one_of_norm_one hu hv)

lemma sin_sphereDist {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) :
    Real.sin (sphereDist u v) = Real.sqrt (1 - (inner ℝ u v) ^ 2) :=
  Real.sin_arccos _

lemma eq_of_inner_eq_one {k : ℕ} {u v : EuclideanSpace ℝ (Fin k)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : inner ℝ u v = 1) : u = v := by
  have hsub : ‖u - v‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hu, hv, h]
    ring
  have h0 : ‖u - v‖ = 0 := by nlinarith [norm_nonneg (u - v)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

lemma eq_of_sphereDist_eq_zero {k : ℕ} {u v : EuclideanSpace ℝ (Fin k)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : sphereDist u v = 0) : u = v := by
  have hc := cos_sphereDist hu hv
  rw [h, Real.cos_zero] at hc
  exact eq_of_inner_eq_one hu hv hc.symm

lemma sphereDist_pos_of_ne {k : ℕ} {u v : EuclideanSpace ℝ (Fin k)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : u ≠ v) : 0 < sphereDist u v := by
  rcases lt_or_eq_of_le (sphereDist_nonneg u v) with hpos | hzero
  · exact hpos
  · exact absurd (eq_of_sphereDist_eq_zero hu hv hzero.symm) hne

lemma eq_neg_of_inner_eq_neg_one {k : ℕ} {u v : EuclideanSpace ℝ (Fin k)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : inner ℝ u v = -1) : u = -v := by
  have hadd : ‖u + v‖ ^ 2 = 0 := by
    rw [norm_add_sq_real, hu, hv, h]
    ring
  have h0 : ‖u + v‖ = 0 := by nlinarith [norm_nonneg (u + v)]
  exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp h0)

lemma sphereDist_lt_pi_of_ne_neg {k : ℕ} {u v : EuclideanSpace ℝ (Fin k)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : u ≠ -v) : sphereDist u v < Real.pi := by
  rcases lt_or_eq_of_le (sphereDist_le_pi u v) with hlt | heq
  · exact hlt
  · have hc := cos_sphereDist hu hv
    rw [heq, Real.cos_pi] at hc
    exact absurd (eq_neg_of_inner_eq_neg_one hu hv hc.symm) hne

/-- Spherical triangle inequality for unit vectors in `EuclideanSpace ℝ (Fin k)`. -/
lemma sphereDist_triangle {k : ℕ} {u v w : EuclideanSpace ℝ (Fin k)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    sphereDist u w ≤ sphereDist u v + sphereDist v w := by
  set α := sphereDist u v
  set β := sphereDist v w
  by_cases hpi : Real.pi ≤ α + β
  · exact le_trans (sphereDist_le_pi u w) hpi
  · push Not at hpi
    have hα0 : 0 ≤ α := sphereDist_nonneg u v
    have hβ0 : 0 ≤ β := sphereDist_nonneg v w
    have hsum0 : 0 ≤ α + β := add_nonneg hα0 hβ0
    set u' : EuclideanSpace ℝ (Fin k) := u - inner ℝ u v • v
    set w' : EuclideanSpace ℝ (Fin k) := w - inner ℝ v w • v
    have hu'_sq : ‖u'‖ ^ 2 = 1 - (inner ℝ u v) ^ 2 := by
      rw [norm_sub_sq_real, hu, norm_smul, hv, Real.norm_eq_abs, mul_one,
          inner_smul_right, sq_abs]
      ring
    have hw'_sq : ‖w'‖ ^ 2 = 1 - (inner ℝ v w) ^ 2 := by
      rw [norm_sub_sq_real, hw, norm_smul, hv, Real.norm_eq_abs, mul_one,
          inner_smul_right, real_inner_comm w v, sq_abs]
      ring
    have hu'_norm : ‖u'‖ = Real.sqrt (1 - (inner ℝ u v) ^ 2) := by
      rw [← hu'_sq, Real.sqrt_sq (norm_nonneg u')]
    have hw'_norm : ‖w'‖ = Real.sqrt (1 - (inner ℝ v w) ^ 2) := by
      rw [← hw'_sq, Real.sqrt_sq (norm_nonneg w')]
    have hinner_decomp : inner ℝ u w = inner ℝ u v * inner ℝ v w + inner ℝ u' w' := by
      have h1 : inner ℝ u' w' =
          inner ℝ u w - inner ℝ v w * inner ℝ u v - inner ℝ u v * inner ℝ v w +
            inner ℝ u v * inner ℝ v w * inner ℝ v v := by
        simp only [u', w', inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real]
        ring
      rw [real_inner_self_eq_norm_sq, hv] at h1
      linarith
    have hcs : -(inner ℝ u' w') ≤ ‖u'‖ * ‖w'‖ := by
      have h := real_inner_le_norm (-u') w'
      rw [inner_neg_left, norm_neg] at h
      exact h
    have hcos_le : Real.cos (α + β) ≤ inner ℝ u w := by
      rw [Real.cos_add, cos_sphereDist hu hv, cos_sphereDist hv hw,
          sin_sphereDist u v, sin_sphereDist v w, ← hu'_norm, ← hw'_norm]
      linarith
    have harccos := Real.arccos_le_arccos hcos_le
    rw [Real.arccos_cos hsum0 (le_of_lt hpi)] at harccos
    exact harccos

/-- Additivity of `sphereDist` along any nonnegative unit combination `q = a • u + b • v`. -/
lemma sphereDist_add_of_nonneg_comb {k : ℕ} {u v q : EuclideanSpace ℝ (Fin k)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hq : ‖q‖ = 1) (hlt : sphereDist u v < Real.pi)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hcomb : q = a • u + b • v) :
    sphereDist u q + sphereDist q v = sphereDist u v := by
  set θ := sphereDist u v
  set α := sphereDist u q
  set β := sphereDist q v
  have hθ0 : 0 ≤ θ := sphereDist_nonneg u v
  by_cases hθz : θ = 0
  · have huv : u = v := eq_of_sphereDist_eq_zero hu hv hθz
    subst huv
    have hq_eq : q = (a + b) • u := by rw [hcomb, add_smul]
    have hab_norm : |a + b| = 1 := by
      have h1 : ‖(a + b) • u‖ = 1 := hq_eq ▸ hq
      rw [norm_smul, hu, mul_one, Real.norm_eq_abs] at h1
      exact h1
    have hab : a + b = 1 := by
      rw [abs_of_nonneg (add_nonneg ha hb)] at hab_norm
      exact hab_norm
    have hqu : q = u := by rw [hq_eq, hab, one_smul]
    dsimp only [α, β, θ]
    rw [hqu, sphereDist_self hu, add_zero]
  · have hθpos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθz)
    have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθpos hlt
    have hcosθ : inner ℝ u v = Real.cos θ := (cos_sphereDist hu hv).symm
    have hnorm_ab : a ^ 2 + 2 * a * b * Real.cos θ + b ^ 2 = 1 := by
      have h1 : ‖a • u + b • v‖ ^ 2 = 1 := by rw [← hcomb, hq, one_pow]
      rw [norm_add_sq_real, norm_smul, norm_smul, hu, hv, mul_one, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
          inner_smul_left, inner_smul_right, RCLike.conj_to_real, hcosθ] at h1
      linarith
    have huq : inner ℝ u q = a + b * Real.cos θ := by
      rw [hcomb, inner_add_right, inner_smul_right, inner_smul_right,
          real_inner_self_eq_norm_sq, hu, hcosθ]
      ring
    have hqv : inner ℝ q v = a * Real.cos θ + b := by
      rw [hcomb, inner_add_left, inner_smul_left, inner_smul_left,
          RCLike.conj_to_real, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq, hv, hcosθ]
      ring
    have hsinα : Real.sin α = b * Real.sin θ := by
      rw [sin_sphereDist u q, huq]
      have hsq : 1 - (a + b * Real.cos θ) ^ 2 = (b * Real.sin θ) ^ 2 := by
        have hsc := Real.sin_sq_add_cos_sq θ
        nlinarith
      rw [hsq, Real.sqrt_sq (mul_nonneg hb (le_of_lt hsinθ))]
    have hsinβ : Real.sin β = a * Real.sin θ := by
      rw [sin_sphereDist q v, hqv]
      have hsq : 1 - (a * Real.cos θ + b) ^ 2 = (a * Real.sin θ) ^ 2 := by
        have hsc := Real.sin_sq_add_cos_sq θ
        nlinarith
      rw [hsq, Real.sqrt_sq (mul_nonneg ha (le_of_lt hsinθ))]
    have hcos_sum : Real.cos (α + β) = Real.cos θ := by
      rw [Real.cos_add, cos_sphereDist hu hq, cos_sphereDist hq hv, huq, hqv, hsinα, hsinβ]
      have hsc := Real.sin_sq_add_cos_sq θ
      calc (a + b * Real.cos θ) * (a * Real.cos θ + b) - b * Real.sin θ * (a * Real.sin θ)
          = (a ^ 2 + 2 * a * b * Real.cos θ + b ^ 2) * Real.cos θ +
              a * b * (1 - (Real.sin θ ^ 2 + Real.cos θ ^ 2)) := by ring
        _ = 1 * Real.cos θ + a * b * (1 - 1) := by rw [hnorm_ab, hsc]
        _ = Real.cos θ := by ring
    have hsin_sum : Real.sin (α + β) = Real.sin θ := by
      rw [Real.sin_add, cos_sphereDist hu hq, cos_sphereDist hq hv, huq, hqv, hsinα, hsinβ]
      calc b * Real.sin θ * (a * Real.cos θ + b) + (a + b * Real.cos θ) * (a * Real.sin θ)
          = (a ^ 2 + 2 * a * b * Real.cos θ + b ^ 2) * Real.sin θ := by ring
        _ = 1 * Real.sin θ := by rw [hnorm_ab]
        _ = Real.sin θ := one_mul _
    have hsum0 : 0 ≤ α + β := add_nonneg (sphereDist_nonneg u q) (sphereDist_nonneg q v)
    have hsum_le_2pi : α + β ≤ 2 * Real.pi := by
      linarith [sphereDist_le_pi u q, sphereDist_le_pi q v]
    have hsum_lt_pi : α + β < Real.pi := by
      by_contra hge
      push Not at hge
      have h1 : 0 ≤ α + β - Real.pi := by linarith
      have h2 : α + β - Real.pi ≤ Real.pi := by linarith
      have h3 : 0 ≤ Real.sin (α + β - Real.pi) := Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
      rw [Real.sin_sub_pi] at h3
      linarith
    have h1 := Real.arccos_cos hsum0 (le_of_lt hsum_lt_pi)
    have h2 := Real.arccos_cos hθ0 (le_of_lt hlt)
    rw [← h1, hcos_sum, h2]

/-- Uniqueness of unit-speed spherical geodesics of length `< π` in `EuclideanSpace ℝ (Fin k)`. -/
lemma sphere_geodesic_eq {k : ℕ} {u v x : EuclideanSpace ℝ (Fin k)} {L t : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hx : ‖x‖ = 1)
    (hL0 : 0 < L) (hLpi : L < Real.pi)
    (huv : sphereDist u v = L) (hux : sphereDist u x = t) (hxv : sphereDist x v = L - t) :
    x = (Real.sin (L - t) / Real.sin L) • u + (Real.sin t / Real.sin L) • v := by
  set α := Real.sin (L - t) / Real.sin L
  set β := Real.sin t / Real.sin L
  have hsinL : Real.sin L ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hL0 hLpi)
  have hc_uv : inner ℝ u v = Real.cos L := by rw [← huv, cos_sphereDist hu hv]
  have hc_ux : inner ℝ u x = Real.cos t := by rw [← hux, cos_sphereDist hu hx]
  have hc_xv : inner ℝ x v = Real.cos (L - t) := by rw [← hxv, cos_sphereDist hx hv]
  have hcomb_sq : ‖α • u + β • v‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, hu, hv, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real, hc_uv]
    have h1 : Real.sin (L - t) = Real.sin L * Real.cos t - Real.cos L * Real.sin t :=
      Real.sin_sub L t
    have h2 := Real.sin_sq_add_cos_sq L
    have h3 := Real.sin_sq_add_cos_sq t
    have htrig : Real.sin (L - t) ^ 2 + 2 * Real.sin (L - t) * Real.sin t * Real.cos L +
        Real.sin t ^ 2 = Real.sin L ^ 2 := by
      rw [h1]
      linear_combination Real.sin L ^ 2 * h3 - Real.sin t ^ 2 * h2
    simp only [α, β]
    field_simp [hsinL]
    linarith
  have hinner_x : inner ℝ x (α • u + β • v) = 1 := by
    rw [inner_add_right, inner_smul_right, inner_smul_right,
        real_inner_comm u x, hc_ux, hc_xv]
    have h1 := Real.sin_add (L - t) t
    rw [sub_add_cancel] at h1
    simp only [α, β]
    field_simp [hsinL]
    linarith
  have hsub_sq : ‖x - (α • u + β • v)‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hx, hcomb_sq, hinner_x]
    ring
  have hsub0 : ‖x - (α • u + β • v)‖ = 0 := by nlinarith [norm_nonneg (x - (α • u + β • v))]
  exact sub_eq_zero.mp (norm_eq_zero.mp hsub0)

/-- The explicit unit-speed spherical geodesic between two unit vectors at distance `L < π`. -/
noncomputable def slerp {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) (L t : ℝ) :
    EuclideanSpace ℝ (Fin k) :=
  if L = 0 then u else (Real.sin (L - t) / Real.sin L) • u + (Real.sin t / Real.sin L) • v

lemma slerp_zero {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) (L : ℝ) (hLpi : L < Real.pi)
    (hL0 : 0 ≤ L) : slerp u v L 0 = u := by
  unfold slerp
  split_ifs with h0
  · rfl
  · have hpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm h0)
    have hsin : Real.sin L ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hLpi)
    simp [hsin]

lemma slerp_end {k : ℕ} {u v : EuclideanSpace ℝ (Fin k)} {L : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : sphereDist u v = L) (hLpi : L < Real.pi) :
    slerp u v L L = v := by
  unfold slerp
  split_ifs with h0
  · exact eq_of_sphereDist_eq_zero hu hv (huv.trans h0)
  · have hpos : 0 < L := lt_of_le_of_ne (huv ▸ sphereDist_nonneg u v) (Ne.symm h0)
    have hsin : Real.sin L ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hLpi)
    simp [hsin]

lemma slerp_norm {k : ℕ} {u v : EuclideanSpace ℝ (Fin k)} {L : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : sphereDist u v = L) (hLpi : L < Real.pi) (t : ℝ) :
    ‖slerp u v L t‖ = 1 := by
  unfold slerp
  split_ifs with hL0
  · exact hu
  · have hLpos : 0 < L := lt_of_le_of_ne (huv ▸ sphereDist_nonneg u v) (Ne.symm hL0)
    have hsinL : Real.sin L ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hLpos hLpi)
    have hc_uv : inner ℝ u v = Real.cos L := by rw [← huv, cos_sphereDist hu hv]
    have hsq : ‖(Real.sin (L - t) / Real.sin L) • u + (Real.sin t / Real.sin L) • v‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, hu, hv, mul_one, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
          inner_smul_left, inner_smul_right, RCLike.conj_to_real, hc_uv]
      have h1 := Real.sin_sub L t
      have h2 := Real.sin_sq_add_cos_sq L
      have h3 := Real.sin_sq_add_cos_sq t
      have htrig : Real.sin (L - t) ^ 2 + 2 * Real.sin (L - t) * Real.sin t * Real.cos L +
          Real.sin t ^ 2 = Real.sin L ^ 2 := by
        rw [h1]
        linear_combination Real.sin L ^ 2 * h3 - Real.sin t ^ 2 * h2
      field_simp [hsinL]
      linarith
    nlinarith [norm_nonneg ((Real.sin (L - t) / Real.sin L) • u + (Real.sin t / Real.sin L) • v)]

lemma slerp_sphereDist {k : ℕ} {u v : EuclideanSpace ℝ (Fin k)} {L s t : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : sphereDist u v = L) (hLpi : L < Real.pi)
    (hs0 : 0 ≤ s) (hsL : s ≤ L) (ht0 : 0 ≤ t) (htL : t ≤ L) :
    sphereDist (slerp u v L s) (slerp u v L t) = |t - s| := by
  unfold slerp
  split_ifs with hL0
  · have hs : s = 0 := by linarith
    have ht : t = 0 := by linarith
    subst hs; subst ht
    simp [sphereDist_self hu]
  · have hLpos : 0 < L := lt_of_le_of_ne (huv ▸ sphereDist_nonneg u v) (Ne.symm hL0)
    have hsinL : Real.sin L ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hLpos hLpi)
    have hc_uv : inner ℝ u v = Real.cos L := by rw [← huv, cos_sphereDist hu hv]
    have hinner : inner ℝ
        ((Real.sin (L - s) / Real.sin L) • u + (Real.sin s / Real.sin L) • v)
        ((Real.sin (L - t) / Real.sin L) • u + (Real.sin t / Real.sin L) • v) =
        Real.cos |t - s| := by
      rw [Real.cos_abs]
      rw [inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
          inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
          RCLike.conj_to_real, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv,
          real_inner_comm u v, hc_uv]
      have h1 := Real.sin_sub L s
      have h2 := Real.sin_sub L t
      have h3 := Real.cos_sub t s
      have h4 := Real.sin_sq_add_cos_sq L
      have htrig : Real.sin (L - s) * Real.sin (L - t) +
          Real.sin (L - s) * Real.sin t * Real.cos L +
          Real.sin s * Real.sin (L - t) * Real.cos L +
          Real.sin s * Real.sin t = Real.sin L ^ 2 * Real.cos (t - s) := by
        rw [h1, h2, h3]
        linear_combination -(Real.sin s * Real.sin t) * h4
      field_simp [hsinL]
      linarith
    rw [sphereDist, hinner]
    have habs_le : |t - s| ≤ Real.pi := by
      rw [abs_le]
      constructor <;> linarith
    exact Real.arccos_cos (abs_nonneg _) habs_le

/-! ## Part 2: General properties of `Chain`, `psEDist`, and `HasInducedSubcomplex` -/

lemma realization_ext {n : ℕ} {K : FinColoredComplex n} {x y : Realization K}
    (h : x.coord = y.coord) : x = y := by
  cases x; cases y; congr

lemma simplexDist_nonneg {n : ℕ} (K : FinColoredComplex n) (x y : Realization K) :
    0 ≤ simplexDist K x y :=
  sphereDist_nonneg _ _

lemma simplexDist_comm {n : ℕ} (K : FinColoredComplex n) (x y : Realization K) :
    simplexDist K x y = simplexDist K y x :=
  sphereDist_comm _ _

lemma chainLength_nil {n : ℕ} {K : FinColoredComplex n} (x : Realization K) :
    (Chain.nil x).length = 0 := rfl

lemma chainLength_cons {n : ℕ} {K : FinColoredComplex n} {x y z : Realization K}
    (h : SameSimplex K x y) (c : Chain K y z) :
    (Chain.cons h c).length = simplexDist K x y + c.length := rfl

lemma chainLength_nonneg {n : ℕ} {K : FinColoredComplex n}
    {x y : Realization K} (c : Chain K x y) : 0 ≤ c.length := by
  induction c with
  | nil _ => exact le_refl 0
  | cons _ _ ih => exact add_nonneg (simplexDist_nonneg _ _ _) ih

def chainAppend {n : ℕ} {K : FinColoredComplex n} :
    {x y z : Realization K} → Chain K x y → Chain K y z → Chain K x z
  | _, _, _, .nil _, c₂ => c₂
  | _, _, _, .cons h c₁, c₂ => .cons h (chainAppend c₁ c₂)

lemma chainLength_append {n : ℕ} {K : FinColoredComplex n}
    {x y z : Realization K} (c₁ : Chain K x y) (c₂ : Chain K y z) :
    (chainAppend c₁ c₂).length = c₁.length + c₂.length := by
  induction c₁ with
  | nil _ => simp [chainAppend, Chain.length]
  | cons _ _ ih => simp [chainAppend, Chain.length, ih, add_assoc]

lemma sameSimplex_symm {n : ℕ} {K : FinColoredComplex n} {x y : Realization K}
    (h : SameSimplex K x y) : SameSimplex K y x := by
  unfold SameSimplex at h ⊢
  rwa [Finset.union_comm]

def chainReverse {n : ℕ} {K : FinColoredComplex n} :
    {x y : Realization K} → Chain K x y → Chain K y x
  | _, _, .nil x => .nil x
  | _, _, .cons (x := x) h c => chainAppend (chainReverse c) (.cons (sameSimplex_symm h) (.nil x))

lemma chainLength_reverse {n : ℕ} {K : FinColoredComplex n}
    {x y : Realization K} (c : Chain K x y) :
    (chainReverse c).length = c.length := by
  induction c with
  | nil _ => rfl
  | cons _ _ ih =>
    simp [chainReverse, chainLength_append, Chain.length, ih, simplexDist_comm, add_comm]

lemma psEDist_le_chain {n : ℕ} {K : FinColoredComplex n} {x y : Realization K}
    (c : Chain K x y) : psEDist K x y ≤ ENNReal.ofReal c.length :=
  iInf_le (fun c : Chain K x y => ENNReal.ofReal c.length) c

lemma psEDist_self {n : ℕ} (K : FinColoredComplex n) (x : Realization K) :
    psEDist K x x = 0 :=
  le_antisymm (by simpa [Chain.length] using psEDist_le_chain (Chain.nil x)) zero_le

lemma psEDist_comm {n : ℕ} (K : FinColoredComplex n) (x y : Realization K) :
    psEDist K x y = psEDist K y x := by
  apply le_antisymm
  · refine le_iInf fun c => ?_
    calc psEDist K x y ≤ ENNReal.ofReal (chainReverse c).length := psEDist_le_chain (chainReverse c)
      _ = ENNReal.ofReal c.length := by rw [chainLength_reverse c]
  · refine le_iInf fun c => ?_
    calc psEDist K y x ≤ ENNReal.ofReal (chainReverse c).length := psEDist_le_chain (chainReverse c)
      _ = ENNReal.ofReal c.length := by rw [chainLength_reverse c]

lemma psEDist_triangle {n : ℕ} (K : FinColoredComplex n) (x y z : Realization K) :
    psEDist K x z ≤ psEDist K x y + psEDist K y z := by
  unfold psEDist
  rw [ENNReal.iInf_add]
  refine le_iInf fun c₁ => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun c₂ => ?_
  calc ⨅ c : Chain K x z, ENNReal.ofReal c.length
      ≤ ENNReal.ofReal (chainAppend c₁ c₂).length := iInf_le _ (chainAppend c₁ c₂)
    _ = ENNReal.ofReal (c₁.length + c₂.length) := by rw [chainLength_append]
    _ = ENNReal.ofReal c₁.length + ENNReal.ofReal c₂.length :=
        ENNReal.ofReal_add (chainLength_nonneg c₁) (chainLength_nonneg c₂)

lemma hasInducedSubcomplex_trans {n : ℕ} {K₁ K₂ K₃ : FinColoredComplex n}
    (h₁₂ : HasInducedSubcomplex K₁ K₂) (h₂₃ : HasInducedSubcomplex K₂ K₃) :
    HasInducedSubcomplex K₁ K₃ := by
  rcases h₁₂ with ⟨f, hf_inj, hf_col, hf_simp⟩
  rcases h₂₃ with ⟨g, hg_inj, hg_col, hg_simp⟩
  refine ⟨f ∘ g, hf_inj.comp hg_inj, fun v => ?_, fun σ => ?_⟩
  · simp [hf_col, hg_col]
  · rw [hg_simp, hf_simp, Finset.image_image]

/-! ## Part 3: Properties of `coxeterVertex` and the Coxeter complex `Sigma n` -/

/-- The type of vertices of `Σ(A_{n+1})`: nonempty proper subsets of `Fin (n + 2)`. -/
abbrev VType (n : ℕ) := {S : Finset (Fin (n + 2)) // S.Nonempty ∧ S ≠ Finset.univ}

lemma VType.card_pos {n : ℕ} (S : VType n) : 0 < S.val.card :=
  Finset.card_pos.mpr S.property.1

lemma VType.card_lt {n : ℕ} (S : VType n) : S.val.card < n + 2 := by
  have hle : S.val.card ≤ Fintype.card (Fin (n + 2)) := Finset.card_le_univ S.val
  rw [Fintype.card_fin] at hle
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    apply S.property.2
    exact Finset.eq_univ_of_card S.val (by rw [Fintype.card_fin]; exact heq)

/-- Coordinate permutation action on `EuclideanSpace ℝ (Fin (n + 2))`:
`(permAction π x) i = x (π.symm i)`. -/
def permAction {n : ℕ} (π : Equiv.Perm (Fin (n + 2))) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    EuclideanSpace ℝ (Fin (n + 2)) :=
  (WithLp.equiv 2 (Fin (n + 2) → ℝ)).symm fun i => x.ofLp (π.symm i)

lemma permAction_apply {n : ℕ} (π : Equiv.Perm (Fin (n + 2)))
    (x : EuclideanSpace ℝ (Fin (n + 2))) (i : Fin (n + 2)) :
    (permAction π x).ofLp i = x.ofLp (π.symm i) := rfl

lemma permAction_zero {n : ℕ} (π : Equiv.Perm (Fin (n + 2))) :
    permAction π 0 = 0 := by
  ext i; rfl

lemma permAction_add {n : ℕ} (π : Equiv.Perm (Fin (n + 2)))
    (x y : EuclideanSpace ℝ (Fin (n + 2))) :
    permAction π (x + y) = permAction π x + permAction π y := by
  ext i; rfl

lemma permAction_smul {n : ℕ} (π : Equiv.Perm (Fin (n + 2))) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 2))) :
    permAction π (r • x) = r • permAction π x := by
  ext i; rfl

lemma permAction_sum {n : ℕ} {ι : Type*} (s : Finset ι) (π : Equiv.Perm (Fin (n + 2)))
    (f : ι → EuclideanSpace ℝ (Fin (n + 2))) :
    permAction π (∑ i ∈ s, f i) = ∑ i ∈ s, permAction π (f i) := by
  ext j
  simp [permAction_apply]

lemma permAction_inner {n : ℕ} (π : Equiv.Perm (Fin (n + 2)))
    (x y : EuclideanSpace ℝ (Fin (n + 2))) :
    inner ℝ (permAction π x) (permAction π y) = inner ℝ x y := by
  rw [euclidean_inner_eq, euclidean_inner_eq]
  exact Fintype.sum_equiv π.symm _ _ fun i => by simp [permAction_apply]

lemma permAction_norm {n : ℕ} (π : Equiv.Perm (Fin (n + 2)))
    (x : EuclideanSpace ℝ (Fin (n + 2))) :
    ‖permAction π x‖ = ‖x‖ := by
  have hsq : ‖permAction π x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, permAction_inner]
  nlinarith [norm_nonneg (permAction π x), norm_nonneg x]

lemma permAction_sum_coords {n : ℕ} (π : Equiv.Perm (Fin (n + 2)))
    (x : EuclideanSpace ℝ (Fin (n + 2))) :
    ∑ i, (permAction π x).ofLp i = ∑ i, x.ofLp i :=
  Fintype.sum_equiv π.symm _ _ fun _ => rfl

/-- Geometric position of a vertex `S : VType n` on `S^n ⊆ EuclideanSpace ℝ (Fin (n + 2))`. -/
noncomputable def vertVec {n : ℕ} (S : VType n) : EuclideanSpace ℝ (Fin (n + 2)) :=
  let k : ℕ := S.val.card
  let m : ℕ := n + 2 - k
  let denom : ℝ := Real.sqrt ((k * m * (n + 2) : ℕ) : ℝ)
  (WithLp.equiv 2 (Fin (n + 2) → ℝ)).symm fun i =>
    if i ∈ S.val then (m : ℝ) / denom else -(k : ℝ) / denom

lemma vertVec_apply {n : ℕ} (S : VType n) (i : Fin (n + 2)) :
    (vertVec S).ofLp i =
      let k : ℕ := S.val.card
      let m : ℕ := n + 2 - k
      let denom : ℝ := Real.sqrt ((k * m * (n + 2) : ℕ) : ℝ)
      if i ∈ S.val then (m : ℝ) / denom else -(k : ℝ) / denom := rfl

lemma coxeterVertex_apply (n : ℕ) (c : Fin (n + 1)) (i : Fin (n + 2)) :
    (coxeterVertex n c).ofLp i =
      let k : ℕ := c.val + 1
      let m : ℕ := n + 1 - c.val
      let denom : ℝ := Real.sqrt ((k * m * (n + 2) : ℕ) : ℝ)
      if i.val ≤ c.val then (m : ℝ) / denom else -(k : ℝ) / denom := rfl

lemma card_filter_le_fin (n : ℕ) (c : Fin (n + 1)) :
    (Finset.univ.filter fun i : Fin (n + 2) => i.val ≤ c.val).card = c.val + 1 := by
  have hbij : Finset.univ.filter (fun i : Fin (n + 2) => i.val ≤ c.val) =
      (Finset.range (c.val + 1)).attach.image fun j => ⟨j.val, by
        have := Finset.mem_range.mp j.property; omega⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
    constructor
    · intro hi; exact ⟨i.val, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩; dsimp; omega
  rw [hbij, Finset.card_image_of_injective]
  · rw [Finset.card_attach, Finset.card_range]
  · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)

lemma card_filter_not_le_fin (n : ℕ) (c : Fin (n + 1)) :
    (Finset.univ.filter fun i : Fin (n + 2) => ¬ i.val ≤ c.val).card = n + 1 - c.val := by
  have hsum := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Fin (n + 2))))
    (p := fun i : Fin (n + 2) => i.val ≤ c.val) (f := fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin,
    card_filter_le_fin] at hsum
  omega

lemma coxeterVertex_sum (n : ℕ) (c : Fin (n + 1)) :
    ∑ i : Fin (n + 2), (coxeterVertex n c).ofLp i = 0 := by
  set k : ℕ := c.val + 1
  set m : ℕ := n + 1 - c.val
  set denom : ℝ := Real.sqrt ((k * m * (n + 2) : ℕ) : ℝ)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (n + 2) => i.val ≤ c.val)]
  have hs1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 2) => i.val ≤ c.val),
      (coxeterVertex n c).ofLp i = (k : ℝ) * ((m : ℝ) / denom) := by
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 2) => i.val ≤ c.val),
            (coxeterVertex n c).ofLp i
        = ∑ _i ∈ Finset.univ.filter (fun i : Fin (n + 2) => i.val ≤ c.val), ((m : ℝ) / denom) :=
          Finset.sum_congr rfl fun i hi => by
            simp only [coxeterVertex_apply, (Finset.mem_filter.mp hi).2, ↓reduceIte]; rfl
      _ = (k : ℝ) * ((m : ℝ) / denom) := by
          rw [Finset.sum_const, card_filter_le_fin, nsmul_eq_mul]
  have hs2 : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 2) => ¬ i.val ≤ c.val),
      (coxeterVertex n c).ofLp i = (m : ℝ) * (-(k : ℝ) / denom) := by
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 2) => ¬ i.val ≤ c.val),
            (coxeterVertex n c).ofLp i
        = ∑ _i ∈ Finset.univ.filter (fun i : Fin (n + 2) => ¬ i.val ≤ c.val), (-(k : ℝ) / denom) :=
          Finset.sum_congr rfl fun i hi => by
            simp only [coxeterVertex_apply, (Finset.mem_filter.mp hi).2, ↓reduceIte]; rfl
      _ = (m : ℝ) * (-(k : ℝ) / denom) := by
          rw [Finset.sum_const, card_filter_not_le_fin, nsmul_eq_mul]
  rw [hs1, hs2]
  ring

lemma coxeterVertex_norm (n : ℕ) (c : Fin (n + 1)) :
    ‖coxeterVertex n c‖ = 1 := by
  set k : ℕ := c.val + 1
  set m : ℕ := n + 1 - c.val
  set denom : ℝ := Real.sqrt ((k * m * (n + 2) : ℕ) : ℝ)
  have hkpos : 0 < k := by omega
  have hmpos : 0 < m := by omega
  have hkm_pos : (0 : ℝ) < ((k * m * (n + 2) : ℕ) : ℝ) := by positivity
  have hdenom_sq : denom ^ 2 = ((k * m * (n + 2) : ℕ) : ℝ) :=
    Real.sq_sqrt (le_of_lt hkm_pos)
  have hsq : ‖coxeterVertex n c‖ ^ 2 = 1 := by
    rw [euclidean_norm_sq_eq,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (n + 2) => i.val ≤ c.val)]
    have hs1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 2) => i.val ≤ c.val),
        ((coxeterVertex n c).ofLp i) ^ 2 = (k : ℝ) * ((m : ℝ) / denom) ^ 2 := by
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 2) => i.val ≤ c.val),
              ((coxeterVertex n c).ofLp i) ^ 2
          = ∑ _i ∈ Finset.univ.filter (fun i : Fin (n + 2) => i.val ≤ c.val),
              ((m : ℝ) / denom) ^ 2 :=
            Finset.sum_congr rfl fun i hi => by
              simp only [coxeterVertex_apply, (Finset.mem_filter.mp hi).2, ↓reduceIte]; rfl
        _ = (k : ℝ) * ((m : ℝ) / denom) ^ 2 := by
            rw [Finset.sum_const, card_filter_le_fin, nsmul_eq_mul]
    have hs2 : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 2) => ¬ i.val ≤ c.val),
        ((coxeterVertex n c).ofLp i) ^ 2 = (m : ℝ) * (-(k : ℝ) / denom) ^ 2 := by
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 2) => ¬ i.val ≤ c.val),
              ((coxeterVertex n c).ofLp i) ^ 2
          = ∑ _i ∈ Finset.univ.filter (fun i : Fin (n + 2) => ¬ i.val ≤ c.val),
              (-(k : ℝ) / denom) ^ 2 :=
            Finset.sum_congr rfl fun i hi => by
              simp only [coxeterVertex_apply, (Finset.mem_filter.mp hi).2, ↓reduceIte]; rfl
        _ = (m : ℝ) * (-(k : ℝ) / denom) ^ 2 := by
            rw [Finset.sum_const, card_filter_not_le_fin, nsmul_eq_mul]
    rw [hs1, hs2, div_pow, div_pow, hdenom_sq]
    have hkm_eq : (k : ℝ) + (m : ℝ) = (n + 2 : ℝ) := by
      have : k + m = n + 2 := by omega
      exact_mod_cast this
    have hden_ne : ((k * m * (n + 2) : ℕ) : ℝ) ≠ 0 := ne_of_gt hkm_pos
    push_cast at hden_ne ⊢
    field_simp [hden_ne]
    nlinarith
  nlinarith [norm_nonneg (coxeterVertex n c)]

lemma coxeterVertex_diff_eq (n : ℕ) (c : Fin (n + 1)) (j : Fin (n + 1)) :
    (coxeterVertex n c).ofLp ⟨j.val, by omega⟩ -
      (coxeterVertex n c).ofLp ⟨j.val + 1, by omega⟩ =
    if j = c then
      ((n + 2 : ℕ) : ℝ) / Real.sqrt (((c.val + 1) * (n + 1 - c.val) * (n + 2) : ℕ) : ℝ)
    else 0 := by
  by_cases hjc : j = c
  · subst hjc
    simp only [coxeterVertex_apply, le_refl, ↓reduceIte,
      show ¬ (j.val + 1 ≤ j.val) by omega]
    have hcast : ((n + 1 - j.val : ℕ) : ℝ) + ((j.val + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (n + 1 - j.val) + (j.val + 1) = n + 2)
    rw [← sub_div, sub_neg_eq_add, hcast]
  · simp only [coxeterVertex_apply, hjc, ↓reduceIte]
    have hjne : j.val ≠ c.val := fun h => hjc (Fin.ext h)
    by_cases hlt : j.val < c.val
    · simp only [show j.val ≤ c.val by omega, show j.val + 1 ≤ c.val by omega, ↓reduceIte,
        sub_self]
    · simp only [show ¬ j.val ≤ c.val by omega, show ¬ j.val + 1 ≤ c.val by omega, ↓reduceIte,
        sub_self]

/-- Initial segment `{π 0, ..., π c}` of a permutation `π : Equiv.Perm (Fin (n + 2))`. -/
def initSeg {n : ℕ} (π : Equiv.Perm (Fin (n + 2))) (c : Fin (n + 1)) : VType n :=
  ⟨Finset.univ.filter fun i => (π.symm i).val ≤ c.val, by
    refine ⟨⟨π ⟨0, by omega⟩, ?_⟩, ?_⟩
    · simp
    · intro huniv
      have hmem : π ⟨n + 1, by omega⟩ ∈ Finset.univ.filter (fun i => (π.symm i).val ≤ c.val) := by
        rw [huniv]; exact Finset.mem_univ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] at hmem
      omega⟩

lemma initSeg_card {n : ℕ} (π : Equiv.Perm (Fin (n + 2))) (c : Fin (n + 1)) :
    (initSeg π c).val.card = c.val + 1 := by
  have hbij : (initSeg π c).val =
      (Finset.range (c.val + 1)).attach.image fun j =>
        π ⟨j.val, by have := Finset.mem_range.mp j.property; omega⟩ := by
    ext i
    simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
    constructor
    · intro hi
      refine ⟨(π.symm i).val, by omega, ?_⟩
      simp
    · rintro ⟨j, hj, rfl⟩
      simp only [Equiv.symm_apply_apply]
      omega
  rw [hbij, Finset.card_image_of_injective]
  · rw [Finset.card_attach, Finset.card_range]
  · intro a b hab
    have h1 := π.injective hab
    exact Subtype.ext (congrArg Fin.val h1)

lemma vertVec_initSeg {n : ℕ} (π : Equiv.Perm (Fin (n + 2))) (c : Fin (n + 1)) :
    vertVec (initSeg π c) = permAction π (coxeterVertex n c) := by
  ext i
  simp only [vertVec_apply, permAction_apply, coxeterVertex_apply, initSeg_card]
  have hmem : i ∈ (initSeg π c).val ↔ (π.symm i).val ≤ c.val := by
    simp [initSeg]
  have hm : n + 2 - (c.val + 1) = n + 1 - c.val := by omega
  simp only [hmem, hm]

/-- Canonical bijection between `VType n` and `Fin (Fintype.card (VType n))`. -/
noncomputable def equivVType (n : ℕ) : VType n ≃ Fin (Fintype.card (VType n)) :=
  Fintype.equivFin (VType n)

/-- The color of a vertex `S : VType n` is `|S| - 1 ∈ Fin (n + 1)`. -/
def vtypeColor {n : ℕ} (S : VType n) : Fin (n + 1) :=
  ⟨S.val.card - 1, by have := S.card_pos; have := S.card_lt; omega⟩

/-- The Coxeter complex `Σ(A_{n+1})`: order complex of nonempty proper subsets of `Fin (n + 2)`. -/
noncomputable def coxeterComplex (n : ℕ) : FinColoredComplex n where
  numVertices := Fintype.card (VType n)
  color v := vtypeColor ((equivVType n).symm v)
  simplices := {σ | σ.Nonempty ∧
    ∀ u ∈ σ, ∀ v ∈ σ,
      ((equivVType n).symm u).val ⊆ ((equivVType n).symm v).val ∨
      ((equivVType n).symm v).val ⊆ ((equivVType n).symm u).val}
  nonempty_of_mem h := h.1
  down_closed hσ hsub hne := ⟨hne, fun u hu v hv => hσ.2 u (hsub hu) v (hsub hv)⟩
  color_injOn {σ} hσ u hu v hv hcol := by
    have hcard : ((equivVType n).symm u).val.card = ((equivVType n).symm v).val.card := by
      have h1 : (((equivVType n).symm u).val.card - 1) = (((equivVType n).symm v).val.card - 1) :=
        congrArg Fin.val hcol
      have hp1 := ((equivVType n).symm u).card_pos
      have hp2 := ((equivVType n).symm v).card_pos
      omega
    have hsub : ((equivVType n).symm u).val = ((equivVType n).symm v).val := by
      rcases hσ.2 u hu v hv with h | h
      · exact Finset.eq_of_subset_of_card_le h (le_of_eq hcard.symm)
      · exact (Finset.eq_of_subset_of_card_le h (le_of_eq hcard)).symm
    exact (equivVType n).symm.injective (Subtype.ext hsub)
  singleton_mem v := ⟨Finset.singleton_nonempty v, fun u hu w hw => by
    simp only [Finset.mem_singleton] at hu hw; subst hu; subst hw; exact Or.inl (Finset.Subset.refl _)⟩

/-- Bijection `VType n ≃ Fin (coxeterComplex n).numVertices` with exact syntactic target type. -/
noncomputable def equivSigma (n : ℕ) : VType n ≃ Fin (coxeterComplex n).numVertices :=
  equivVType n

lemma coxeterComplex_color_eq (n : ℕ) (v : Fin (coxeterComplex n).numVertices) :
    (coxeterComplex n).color v = vtypeColor ((equivSigma n).symm v) := rfl

lemma coxeterComplex_color_initSeg {n : ℕ} (π : Equiv.Perm (Fin (n + 2))) (c : Fin (n + 1)) :
    (coxeterComplex n).color (equivSigma n (initSeg π c)) = c := by
  simp only [coxeterComplex_color_eq, Equiv.symm_apply_apply, vtypeColor, initSeg_card]
  ext; simp

lemma coxeterComplex_mem_iff (n : ℕ) (σ : Finset (Fin (coxeterComplex n).numVertices)) :
    σ ∈ (coxeterComplex n).simplices ↔
      σ.Nonempty ∧ ∀ u ∈ σ, ∀ v ∈ σ,
        ((equivSigma n).symm u).val ⊆ ((equivSigma n).symm v).val ∨
        ((equivSigma n).symm v).val ⊆ ((equivSigma n).symm u).val := Iff.rfl

/-- The chamber (maximal `n`-simplex) of `coxeterComplex n` corresponding to `π`. -/
noncomputable def chamber {n : ℕ} (π : Equiv.Perm (Fin (n + 2))) :
    Finset (Fin (coxeterComplex n).numVertices) :=
  Finset.univ.image fun c : Fin (n + 1) => equivSigma n (initSeg π c)

lemma chamber_card {n : ℕ} (π : Equiv.Perm (Fin (n + 2))) :
    (chamber π).card = n + 1 := by
  unfold chamber
  rw [Finset.card_image_of_injective]
  · simp
  · intro c₁ c₂ h
    have h1 := (equivSigma n).injective h
    have hc : (initSeg π c₁).val.card = (initSeg π c₂).val.card := congrArg (fun S => S.val.card) h1
    rw [initSeg_card, initSeg_card] at hc
    exact Fin.ext (by omega)

lemma chamber_mem {n : ℕ} (π : Equiv.Perm (Fin (n + 2))) :
    chamber π ∈ (coxeterComplex n).simplices := by
  rw [coxeterComplex_mem_iff]
  refine ⟨⟨equivSigma n (initSeg π ⟨0, by omega⟩),
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, ?_⟩
  intro u hu v hv
  rcases Finset.mem_image.mp hu with ⟨c₁, _, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨c₂, _, rfl⟩
  simp only [Equiv.symm_apply_apply]
  rcases le_total c₁.val c₂.val with h | h
  · left
    intro i hi
    simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega
  · right
    intro i hi
    simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega

/-- Every simplex of `coxeterComplex n` is contained in some chamber `chamber π`. -/
lemma exists_chamber_containing {n : ℕ} {σ : Finset (Fin (coxeterComplex n).numVertices)}
    (hσ : σ ∈ (coxeterComplex n).simplices) :
    ∃ π : Equiv.Perm (Fin (n + 2)), σ ⊆ chamber π := by
  rw [coxeterComplex_mem_iff] at hσ
  let rk : Fin (n + 2) → ℤ := fun i =>
    -((σ.filter fun v => i ∈ ((equivSigma n).symm v).val).card : ℤ)
  let π : Equiv.Perm (Fin (n + 2)) := Tuple.sort rk
  have hmono : Monotone (rk ∘ π) := Tuple.monotone_sort rk
  refine ⟨π, ?_⟩
  intro v hv
  set S := (equivSigma n).symm v
  set c : Fin (n + 1) := vtypeColor S
  have hScard : S.val.card = c.val + 1 := by
    have := S.card_pos; simp [c, vtypeColor]; omega
  have hrk_lt : ∀ i ∈ S.val, ∀ j ∉ S.val, rk i < rk j := by
    intro i hi j hj
    have hsub : σ.filter (fun w => j ∈ ((equivSigma n).symm w).val) ⊂
        σ.filter (fun w => i ∈ ((equivSigma n).symm w).val) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro w hw
        simp only [Finset.mem_filter] at hw ⊢
        refine ⟨hw.1, ?_⟩
        rcases hσ.2 v hv w hw.1 with hvw | hwv
        · exact hvw hi
        · exact absurd (hwv hw.2) hj
      · intro heq
        have hv_in : v ∈ σ.filter (fun w => i ∈ ((equivSigma n).symm w).val) :=
          Finset.mem_filter.mpr ⟨hv, hi⟩
        rw [← heq] at hv_in
        exact hj (Finset.mem_filter.mp hv_in).2
    have hcard_lt := Finset.card_lt_card hsub
    simp only [rk]
    omega
  have hseq : S = initSeg π c := by
    apply Subtype.ext
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hgt
      push Not at hgt
      have hsub_in : (initSeg π c).val ⊆ S.val := by
        intro j hj
        by_contra hjnot
        have hlt := hrk_lt i hi j hjnot
        have hjval : (π.symm j).val ≤ c.val := (Finset.mem_filter.mp hj).2
        have hle_idx : π.symm j ≤ π.symm i := Fin.le_iff_val_le_val.mpr (by omega)
        have hle_rk := hmono hle_idx
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at hle_rk
        omega
      have hi_not : i ∉ (initSeg π c).val := by
        simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hcard_big : (initSeg π c).val.card + 1 ≤ S.val.card := by
        have h1 : insert i (initSeg π c).val ⊆ S.val := Finset.insert_subset hi hsub_in
        have h2 := Finset.card_le_card h1
        rw [Finset.card_insert_of_notMem hi_not] at h2
        exact h2
      rw [initSeg_card, hScard] at hcard_big
      omega
    · rw [initSeg_card, hScard]
  unfold chamber
  refine Finset.mem_image.mpr ⟨c, Finset.mem_univ c, ?_⟩
  rw [← hseq, Equiv.apply_symm_apply]

lemma coxeterComplex_isPure (n : ℕ) : (coxeterComplex n).IsPure := by
  refine ⟨⟨chamber (Equiv.refl _), chamber_mem _⟩, ?_⟩
  intro σ hσ
  rcases exists_chamber_containing hσ with ⟨π, hsub⟩
  exact ⟨chamber π, chamber_mem π, hsub, chamber_card π⟩

/-! ## Part 4: Geometric embedding `geomEmbed : Realization (coxeterComplex n) → S^n` -/

noncomputable def geomEmbed {n : ℕ} (x : Realization (coxeterComplex n)) :
    EuclideanSpace ℝ (Fin (n + 2)) :=
  ∑ v : Fin (coxeterComplex n).numVertices, x.coord v • vertVec ((equivSigma n).symm v)

lemma geomEmbed_eq_permAction_modelEmbed {n : ℕ} (x : Realization (coxeterComplex n))
    {π : Equiv.Perm (Fin (n + 2))}
    (hsub : (Finset.univ.filter fun v => x.coord v ≠ 0) ⊆ chamber π) :
    geomEmbed x = permAction π (modelEmbed (coxeterComplex n) x) := by
  unfold geomEmbed modelEmbed
  rw [permAction_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : x.coord v = 0
  · simp [hv, permAction_zero]
  · have hv_mem : v ∈ chamber π := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)
    rcases Finset.mem_image.mp hv_mem with ⟨c, _, rfl⟩
    rw [permAction_smul]
    congr 1
    simp only [Equiv.symm_apply_apply]
    rw [coxeterComplex_color_initSeg, vertVec_initSeg]

lemma geomEmbed_norm {n : ℕ} (x : Realization (coxeterComplex n)) :
    ‖geomEmbed x‖ = 1 := by
  rcases exists_chamber_containing x.support_mem with ⟨π, hsub⟩
  rw [geomEmbed_eq_permAction_modelEmbed x hsub, permAction_norm]
  exact x.norm_eq_one

lemma geomEmbed_sum {n : ℕ} (x : Realization (coxeterComplex n)) :
    ∑ i, (geomEmbed x).ofLp i = 0 := by
  rcases exists_chamber_containing x.support_mem with ⟨π, hsub⟩
  rw [geomEmbed_eq_permAction_modelEmbed x hsub, permAction_sum_coords]
  unfold modelEmbed
  have hsum : ∀ (s : Finset (Fin (coxeterComplex n).numVertices)),
      ∑ i : Fin (n + 2), (∑ v ∈ s, x.coord v • coxeterVertex n ((coxeterComplex n).color v)).ofLp i =
      ∑ v ∈ s, x.coord v * ∑ i : Fin (n + 2), (coxeterVertex n ((coxeterComplex n).color v)).ofLp i := by
    intro s
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => by rw [← Finset.mul_sum]
  rw [hsum]
  simp [coxeterVertex_sum]

lemma simplexDist_eq_sphereDist_geomEmbed {n : ℕ} {x y : Realization (coxeterComplex n)}
    (h : SameSimplex (coxeterComplex n) x y) :
    simplexDist (coxeterComplex n) x y = sphereDist (geomEmbed x) (geomEmbed y) := by
  rcases exists_chamber_containing h with ⟨π, hsub⟩
  have hx : (Finset.univ.filter fun v => x.coord v ≠ 0) ⊆ chamber π :=
    Finset.Subset.trans Finset.subset_union_left hsub
  have hy : (Finset.univ.filter fun v => y.coord v ≠ 0) ⊆ chamber π :=
    Finset.Subset.trans Finset.subset_union_right hsub
  rw [geomEmbed_eq_permAction_modelEmbed x hx, geomEmbed_eq_permAction_modelEmbed y hy]
  simp [simplexDist, sphereDist, permAction_inner]

/-- Any unit vector `u` with zero coordinate sum lies in the image of `geomEmbed`, supported inside
any chamber `π` that sorts `u` in descending order. -/
lemma exists_realization_of_sorted {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 2)))
    (hu_norm : ‖u‖ = 1) (hu_sum : ∑ i, u.ofLp i = 0)
    (π : Equiv.Perm (Fin (n + 2)))
    (hsort : ∀ i j : Fin (n + 2), i ≤ j → u.ofLp (π j) ≤ u.ofLp (π i)) :
    ∃ x : Realization (coxeterComplex n),
      geomEmbed x = u ∧
      (Finset.univ.filter fun v => x.coord v ≠ 0) ⊆ chamber π := by
  set w : EuclideanSpace ℝ (Fin (n + 2)) := permAction π.symm u
  have hw_apply : ∀ i, w.ofLp i = u.ofLp (π i) := fun i => by simp [w, permAction_apply]
  have hw_sum : ∑ i, w.ofLp i = 0 := by rw [permAction_sum_coords]; exact hu_sum
  have hw_norm : ‖w‖ = 1 := by rw [permAction_norm]; exact hu_norm
  let t : Fin (n + 1) → ℝ := fun c =>
    (w.ofLp ⟨c.val, by omega⟩ - w.ofLp ⟨c.val + 1, by omega⟩) *
      Real.sqrt (((c.val + 1) * (n + 1 - c.val) * (n + 2) : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)
  have ht_nonneg : ∀ c, 0 ≤ t c := by
    intro c
    have hdiff : 0 ≤ w.ofLp ⟨c.val, by omega⟩ - w.ofLp ⟨c.val + 1, by omega⟩ := by
      rw [hw_apply, hw_apply]
      have hle := hsort ⟨c.val, by omega⟩ ⟨c.val + 1, by omega⟩ (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
      linarith
    have hsqrt : 0 ≤ Real.sqrt (((c.val + 1) * (n + 1 - c.val) * (n + 2) : ℕ) : ℝ) :=
      Real.sqrt_nonneg _
    have hn2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    exact div_nonneg (mul_nonneg hdiff hsqrt) (le_of_lt hn2)
  set w' : EuclideanSpace ℝ (Fin (n + 2)) := ∑ c : Fin (n + 1), t c • coxeterVertex n c
  have hw'_eq : w' = w := by
    have hdiff_eq : ∀ j : Fin (n + 1),
        w'.ofLp ⟨j.val, by omega⟩ - w'.ofLp ⟨j.val + 1, by omega⟩ =
        w.ofLp ⟨j.val, by omega⟩ - w.ofLp ⟨j.val + 1, by omega⟩ := by
      intro j
      have h1 : w'.ofLp ⟨j.val, by omega⟩ - w'.ofLp ⟨j.val + 1, by omega⟩ =
          ∑ c : Fin (n + 1), t c *
            ((coxeterVertex n c).ofLp ⟨j.val, by omega⟩ -
              (coxeterVertex n c).ofLp ⟨j.val + 1, by omega⟩) := by
        simp only [w', WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, ← Finset.sum_sub_distrib, ← mul_sub]
      rw [h1]
      simp_rw [coxeterVertex_diff_eq]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, t]
        have hpos : (0 : ℝ) < (((j.val + 1) * (n + 1 - j.val) * (n + 2) : ℕ) : ℝ) := by
          have : 0 < (j.val + 1) * (n + 1 - j.val) * (n + 2) := by
            apply Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
          exact_mod_cast this
        have hsqrt_ne : Real.sqrt (((j.val + 1) * (n + 1 - j.val) * (n + 2) : ℕ) : ℝ) ≠ 0 :=
          ne_of_gt (Real.sqrt_pos.mpr hpos)
        have hn2_ne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hsqrt_ne, hn2_ne]
      · intro c _ hcj
        simp [Ne.symm hcj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hconst : ∀ i : Fin (n + 2), w'.ofLp i - w.ofLp i = w'.ofLp ⟨0, by omega⟩ - w.ofLp ⟨0, by omega⟩ := by
      intro i
      induction h : i.val generalizing i with
      | zero =>
        have hi0 : i = ⟨0, by omega⟩ := Fin.ext h
        rw [hi0]
      | succ k ih =>
        have hk : k < n + 1 := by omega
        have hd := hdiff_eq ⟨k, hk⟩
        have hprev := ih ⟨k, by omega⟩ rfl
        have hi : i = ⟨k + 1, by omega⟩ := Fin.ext h
        rw [hi]
        linarith
    have hw'_sum : ∑ i, w'.ofLp i = 0 := by
      simp only [w', WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      have : ∀ c : Fin (n + 1), ∑ i : Fin (n + 2), t c * (coxeterVertex n c).ofLp i = 0 := by
        intro c; rw [← Finset.mul_sum, coxeterVertex_sum, mul_zero]
      simp [this]
    have hsum_diff : ∑ i : Fin (n + 2), (w'.ofLp i - w.ofLp i) = 0 := by
      rw [Finset.sum_sub_distrib, hw'_sum, hw_sum, sub_zero]
    have h0 : ((n + 2 : ℕ) : ℝ) * (w'.ofLp ⟨0, by omega⟩ - w.ofLp ⟨0, by omega⟩) = 0 := by
      have h1 : ∑ i : Fin (n + 2), (w'.ofLp i - w.ofLp i) =
          ((n + 2 : ℕ) : ℝ) * (w'.ofLp ⟨0, by omega⟩ - w.ofLp ⟨0, by omega⟩) := by
        rw [Finset.sum_congr rfl (fun i _ => hconst i), Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      linarith
    have hn2_ne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hC0 : w'.ofLp ⟨0, by omega⟩ - w.ofLp ⟨0, by omega⟩ = 0 :=
      (mul_eq_zero.mp h0).resolve_left hn2_ne
    ext i
    have hi := hconst i
    linarith
  -- Now construct the coordinate function supported on `chamber π`
  let coord : Fin (coxeterComplex n).numVertices → ℝ := fun v =>
    if v ∈ chamber π then t ((coxeterComplex n).color v) else 0
  have hcoord_nonneg : ∀ v, 0 ≤ coord v := fun v => by
    dsimp [coord]; split_ifs; exact ht_nonneg _; exact le_refl 0
  have hsupp_sub : (Finset.univ.filter fun v => coord v ≠ 0) ⊆ chamber π := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, coord] at hv
    by_contra hnot
    simp [hnot] at hv
  have hmodel_eq : ∑ v : Fin (coxeterComplex n).numVertices,
      coord v • coxeterVertex n ((coxeterComplex n).color v) = w := by
    rw [← hw'_eq]
    have hsum1 : ∑ v : Fin (coxeterComplex n).numVertices,
        coord v • coxeterVertex n ((coxeterComplex n).color v) =
        ∑ v ∈ chamber π, t ((coxeterComplex n).color v) •
          coxeterVertex n ((coxeterComplex n).color v) := by
      rw [← Finset.sum_subset (Finset.subset_univ (chamber π))]
      · refine Finset.sum_congr rfl fun v hv => by simp [coord, hv]
      · intro v _ hv; simp [coord, hv]
    rw [hsum1, chamber, Finset.sum_image]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [coxeterComplex_color_initSeg]
    · intro c₁ _ c₂ _ h
      have h1 := (equivSigma n).injective h
      have hc : (initSeg π c₁).val.card = (initSeg π c₂).val.card :=
        congrArg (fun S => S.val.card) h1
      rw [initSeg_card, initSeg_card] at hc
      exact Fin.ext (by omega)
  have hsupp_ne : (Finset.univ.filter fun v => coord v ≠ 0).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ v, coord v = 0 := by
      intro v; by_contra hne
      have : v ∈ Finset.univ.filter (fun v => coord v ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩
      rw [hemp] at this; exact Finset.notMem_empty v this
    have hw0 : w = 0 := by rw [← hmodel_eq]; simp [hall]
    rw [hw0, norm_zero] at hw_norm
    norm_num at hw_norm
  have hsupp_mem : (Finset.univ.filter fun v => coord v ≠ 0) ∈ (coxeterComplex n).simplices :=
    (coxeterComplex n).down_closed (chamber_mem π) hsupp_sub hsupp_ne
  let x : Realization (coxeterComplex n) :=
    ⟨coord, hcoord_nonneg, hsupp_mem, by rw [hmodel_eq]; exact hw_norm⟩
  refine ⟨x, ?_, hsupp_sub⟩
  rw [geomEmbed_eq_permAction_modelEmbed x hsupp_sub]
  change permAction π (∑ v, coord v • coxeterVertex n ((coxeterComplex n).color v)) = u
  rw [hmodel_eq]
  ext i
  simp [w, permAction_apply]

lemma geomEmbed_surjective {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 2)))
    (hu_norm : ‖u‖ = 1) (hu_sum : ∑ i, u.ofLp i = 0) :
    ∃ x : Realization (coxeterComplex n), geomEmbed x = u := by
  let π : Equiv.Perm (Fin (n + 2)) := Tuple.sort fun i => -u.ofLp i
  have hsort : ∀ i j : Fin (n + 2), i ≤ j → u.ofLp (π j) ≤ u.ofLp (π i) := by
    intro i j hij
    have h := Tuple.monotone_sort (fun k => -u.ofLp k) hij
    simp only [Function.comp_apply] at h
    linarith
  rcases exists_realization_of_sorted u hu_norm hu_sum π hsort with ⟨x, hx, _⟩
  exact ⟨x, hx⟩

lemma geomEmbed_injective {n : ℕ} : Function.Injective (@geomEmbed n) := by
  intro x y hxy
  rcases exists_chamber_containing x.support_mem with ⟨πx, hsubx⟩
  rcases exists_chamber_containing y.support_mem with ⟨πy, hsuby⟩
  have hwx : geomEmbed x = permAction πx (modelEmbed (coxeterComplex n) x) :=
    geomEmbed_eq_permAction_modelEmbed x hsubx
  have hwy : geomEmbed y = permAction πy (modelEmbed (coxeterComplex n) y) :=
    geomEmbed_eq_permAction_modelEmbed y hsuby
  -- Helper: for any realization z in chamber π, and any vertex v = initSeg π c,
  -- z.coord v is determined by the gap between coordinates in S and outside S!
  have hgap : ∀ (z : Realization (coxeterComplex n)) (π : Equiv.Perm (Fin (n + 2)))
      (hz : (Finset.univ.filter fun v => z.coord v ≠ 0) ⊆ chamber π) (c : Fin (n + 1)),
      (geomEmbed z).ofLp (π ⟨c.val, by omega⟩) -
        (geomEmbed z).ofLp (π ⟨c.val + 1, by omega⟩) =
      z.coord (equivSigma n (initSeg π c)) *
        (((n + 2 : ℕ) : ℝ) / Real.sqrt (((c.val + 1) * (n + 1 - c.val) * (n + 2) : ℕ) : ℝ)) := by
    intro z π hz c
    rw [geomEmbed_eq_permAction_modelEmbed z hz, permAction_apply, permAction_apply,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    unfold modelEmbed
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ← Finset.sum_sub_distrib, ← mul_sub]
    simp_rw [coxeterVertex_diff_eq]
    rw [Finset.sum_eq_single (equivSigma n (initSeg π c))]
    · rw [coxeterComplex_color_initSeg]; simp
    · intro v _ hvne
      by_cases hv0 : z.coord v = 0
      · simp [hv0]
      · have hv_mem := hz (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv0⟩)
        rcases Finset.mem_image.mp hv_mem with ⟨c', _, rfl⟩
        have hcc' : c' ≠ c := fun h => hvne (by rw [h])
        rw [coxeterComplex_color_initSeg]
        simp [Ne.symm hcc']
    · intro h; exact absurd (Finset.mem_univ _) h
  -- In particular, `geomEmbed z` is weakly decreasing along `π`
  have hdec : ∀ (z : Realization (coxeterComplex n)) (π : Equiv.Perm (Fin (n + 2)))
      (hz : (Finset.univ.filter fun v => z.coord v ≠ 0) ⊆ chamber π)
      (a b : Fin (n + 2)), a ≤ b → (geomEmbed z).ofLp (π b) ≤ (geomEmbed z).ofLp (π a) := by
    intro z π hz a b hab
    have hstep : ∀ k : ℕ, (hk : k < n + 1) →
        (geomEmbed z).ofLp (π ⟨k + 1, by omega⟩) ≤ (geomEmbed z).ofLp (π ⟨k, by omega⟩) := by
      intro k hk
      have hg := hgap z π hz ⟨k, hk⟩
      have hnn : 0 ≤ z.coord (equivSigma n (initSeg π ⟨k, hk⟩)) *
          (((n + 2 : ℕ) : ℝ) / Real.sqrt (((k + 1) * (n + 1 - k) * (n + 2) : ℕ) : ℝ)) :=
        mul_nonneg (z.nonneg _) (div_nonneg (by positivity) (Real.sqrt_nonneg _))
      linarith
    have hnat : ∀ d : ℕ, ∀ k : ℕ, (h : k + d < n + 2) →
        (geomEmbed z).ofLp (π ⟨k + d, h⟩) ≤ (geomEmbed z).ofLp (π ⟨k, by omega⟩) := by
      intro d
      induction d with
      | zero => intro k h; exact le_refl _
      | succ d ih =>
        intro k h
        have h1 := hstep (k + d) (by omega)
        have h2 := ih k (by omega)
        exact le_trans h1 h2
    have hle : a.val ≤ b.val := Fin.le_iff_val_le_val.mp hab
    have h := hnat (b.val - a.val) a.val (by omega)
    have hba : (⟨a.val + (b.val - a.val), by omega⟩ : Fin (n + 2)) = b := Fin.ext (by dsimp; omega)
    rw [hba] at h
    exact h
  -- Every vertex `v` in `supp z` is strictly determined by `geomEmbed z`
  have hcoord_eq : ∀ (v : Fin (coxeterComplex n).numVertices), x.coord v = y.coord v := by
    intro v
    set S := (equivSigma n).symm v
    set c := vtypeColor S
    have hstep_eq : ∀ (z : Realization (coxeterComplex n)) (π : Equiv.Perm (Fin (n + 2)))
        (hz : (Finset.univ.filter fun w => z.coord w ≠ 0) ⊆ chamber π),
        z.coord v ≠ 0 →
        (∀ i ∈ S.val, ∀ j ∉ S.val, (geomEmbed z).ofLp j < (geomEmbed z).ofLp i) ∧
        v = equivSigma n (initSeg π c) := by
      intro z π hz hzne
      have hv_mem := hz (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hzne⟩)
      rcases Finset.mem_image.mp hv_mem with ⟨c', _, hv_eq⟩
      have hS_eq : S = initSeg π c' := by
        simp only [S, ← hv_eq, Equiv.symm_apply_apply]
      have hcc' : c' = c := by
        have h1 : S.val.card = c'.val + 1 := by rw [hS_eq, initSeg_card]
        have h2 : S.val.card = c.val + 1 := by have := S.card_pos; simp [c, vtypeColor]; omega
        exact Fin.ext (by omega)
      subst hcc'
      refine ⟨?_, hv_eq.symm⟩
      intro i hi j hj
      rw [hS_eq] at hi hj
      have hi_le : (π.symm i).val ≤ c.val := (Finset.mem_filter.mp hi).2
      have hj_gt : c.val < (π.symm j).val := by
        simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega
      have h1 := hdec z π hz (π.symm i) ⟨c.val, by omega⟩ (Fin.le_iff_val_le_val.mpr (by dsimp; exact hi_le))
      have h2 := hdec z π hz ⟨c.val + 1, by omega⟩ (π.symm j) (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
      simp only [Equiv.apply_symm_apply] at h1 h2
      have hg := hgap z π hz c
      have hpos : 0 < z.coord (equivSigma n (initSeg π c)) *
          (((n + 2 : ℕ) : ℝ) / Real.sqrt (((c.val + 1) * (n + 1 - c.val) * (n + 2) : ℕ) : ℝ)) := by
        have hcoord_pos : 0 < z.coord (equivSigma n (initSeg π c)) := by
          rw [hv_eq]
          exact lt_of_le_of_ne (z.nonneg v) (Ne.symm hzne)
        have hden_pos : 0 < ((c.val + 1) * (n + 1 - c.val) * (n + 2) : ℕ) :=
          Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
        have hfactor_pos : 0 < ((n + 2 : ℕ) : ℝ) /
            Real.sqrt (((c.val + 1) * (n + 1 - c.val) * (n + 2) : ℕ) : ℝ) :=
          div_pos (by positivity) (Real.sqrt_pos.mpr (by exact_mod_cast hden_pos))
        exact mul_pos hcoord_pos hfactor_pos
      linarith
    -- Now compare `x.coord v` and `y.coord v`
    by_cases hx0 : x.coord v = 0
    · by_cases hy0 : y.coord v = 0
      · rw [hx0, hy0]
      · exfalso
        rcases hstep_eq y πy hsuby hy0 with ⟨hstrict, _⟩
        rw [← hxy] at hstrict
        -- Since `∀ i ∈ S, ∀ j ∉ S, (geomEmbed x) j < (geomEmbed x) i`, `S` must equal `initSeg πx c`
        have hSc : S.val.card = c.val + 1 := by
          have := S.card_pos; dsimp only [c, vtypeColor]; omega
        have hSx : S = initSeg πx c := by
          apply Subtype.ext
          apply Finset.eq_of_subset_of_card_le
          · intro i hi
            simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and]
            by_contra hgt; push Not at hgt
            have hsub_in : (initSeg πx c).val ⊆ S.val := by
              intro j hj; by_contra hjnot
              have hlt := hstrict i hi j hjnot
              have hle := hdec x πx hsubx (πx.symm j) (πx.symm i)
                (Fin.le_iff_val_le_val.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
              simp only [Equiv.apply_symm_apply] at hle
              linarith
            have hi_not : i ∉ (initSeg πx c).val := by
              simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            have h1 := Finset.card_le_card (Finset.insert_subset hi hsub_in)
            rw [Finset.card_insert_of_notMem hi_not, initSeg_card, hSc] at h1
            omega
          · rw [initSeg_card, hSc]
        have hv_eq : v = equivSigma n (initSeg πx c) := by
          rw [← hSx, Equiv.apply_symm_apply]
        have hg := hgap x πx hsubx c
        rw [← hv_eq, hx0, zero_mul] at hg
        have hi_in : πx ⟨c.val, by omega⟩ ∈ S.val := by rw [hSx]; simp [initSeg]
        have hj_out : πx ⟨c.val + 1, by omega⟩ ∉ S.val := by rw [hSx]; simp [initSeg]
        have hlt := hstrict _ hi_in _ hj_out
        linarith
    · rcases hstep_eq x πx hsubx hx0 with ⟨hstrict, hvx⟩
      rw [hxy] at hstrict
      have hSc : S.val.card = c.val + 1 := by
        have := S.card_pos; dsimp only [c, vtypeColor]; omega
      have hSy : S = initSeg πy c := by
        apply Subtype.ext
        apply Finset.eq_of_subset_of_card_le
        · intro i hi
          simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and]
          by_contra hgt; push Not at hgt
          have hsub_in : (initSeg πy c).val ⊆ S.val := by
            intro j hj; by_contra hjnot
            have hlt := hstrict i hi j hjnot
            have hle := hdec y πy hsuby (πy.symm j) (πy.symm i)
              (Fin.le_iff_val_le_val.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
            simp only [Equiv.apply_symm_apply] at hle
            linarith
          have hi_not : i ∉ (initSeg πy c).val := by
            simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          have h1 := Finset.card_le_card (Finset.insert_subset hi hsub_in)
          rw [Finset.card_insert_of_notMem hi_not, initSeg_card, hSc] at h1
          omega
        · rw [initSeg_card, hSc]
      have hvy : v = equivSigma n (initSeg πy c) := by
        rw [← hSy, Equiv.apply_symm_apply]
      -- Both `πx ⟨c.val⟩` and `πy ⟨c.val⟩` achieve the minimum of `u` on `S`,
      -- and `πx ⟨c.val + 1⟩` and `πy ⟨c.val + 1⟩` achieve the maximum of `u` outside `S`!
      have hSx : S = initSeg πx c := by
        have := congrArg (equivSigma n).symm hvx; simpa [S] using this
      have hmin_eq : (geomEmbed x).ofLp (πx ⟨c.val, by omega⟩) =
          (geomEmbed y).ofLp (πy ⟨c.val, by omega⟩) := by
        rw [hxy]
        apply le_antisymm
        · have hmem : πy ⟨c.val, by omega⟩ ∈ (initSeg πx c).val := by
            rw [← hSx, hSy]; simp [initSeg]
          have hle := hdec x πx hsubx (πx.symm (πy ⟨c.val, by omega⟩)) ⟨c.val, by omega⟩
            (Fin.le_iff_val_le_val.mpr (by dsimp; exact (Finset.mem_filter.mp hmem).2))
          simpa only [Equiv.apply_symm_apply, hxy] using hle
        · have hmem : πx ⟨c.val, by omega⟩ ∈ (initSeg πy c).val := by
            rw [← hSy, hSx]; simp [initSeg]
          have hle := hdec y πy hsuby (πy.symm (πx ⟨c.val, by omega⟩)) ⟨c.val, by omega⟩
            (Fin.le_iff_val_le_val.mpr (by dsimp; exact (Finset.mem_filter.mp hmem).2))
          simpa only [Equiv.apply_symm_apply] using hle
      have hmax_eq : (geomEmbed x).ofLp (πx ⟨c.val + 1, by omega⟩) =
          (geomEmbed y).ofLp (πy ⟨c.val + 1, by omega⟩) := by
        rw [hxy]
        apply le_antisymm
        · have hnot : πx ⟨c.val + 1, by omega⟩ ∉ (initSeg πy c).val := by
            rw [← hSy, hSx]; simp [initSeg]
          have hgt : c.val + 1 ≤ (πy.symm (πx ⟨c.val + 1, by omega⟩)).val := by
            simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and] at hnot; omega
          have hle := hdec y πy hsuby ⟨c.val + 1, by omega⟩ (πy.symm (πx ⟨c.val + 1, by omega⟩))
            (Fin.le_iff_val_le_val.mpr (by dsimp; exact hgt))
          simpa only [Equiv.apply_symm_apply] using hle
        · have hnot : πy ⟨c.val + 1, by omega⟩ ∉ (initSeg πx c).val := by
            rw [← hSx, hSy]; simp [initSeg]
          have hgt : c.val + 1 ≤ (πx.symm (πy ⟨c.val + 1, by omega⟩)).val := by
            simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and] at hnot; omega
          have hle := hdec x πx hsubx ⟨c.val + 1, by omega⟩ (πx.symm (πy ⟨c.val + 1, by omega⟩))
            (Fin.le_iff_val_le_val.mpr (by dsimp; exact hgt))
          simpa only [Equiv.apply_symm_apply, hxy] using hle
      have hgx := hgap x πx hsubx c
      have hgy := hgap y πy hsuby c
      rw [← hvx] at hgx
      rw [← hvy] at hgy
      have hfactor_ne : ((n + 2 : ℕ) : ℝ) /
          Real.sqrt (((c.val + 1) * (n + 1 - c.val) * (n + 2) : ℕ) : ℝ) ≠ 0 := by
        have hden_pos : 0 < ((c.val + 1) * (n + 1 - c.val) * (n + 2) : ℕ) :=
          Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
        exact ne_of_gt (div_pos (by positivity) (Real.sqrt_pos.mpr (by exact_mod_cast hden_pos)))
      have heq_mul : x.coord v *
          (((n + 2 : ℕ) : ℝ) / Real.sqrt (((c.val + 1) * (n + 1 - c.val) * (n + 2) : ℕ) : ℝ)) =
          y.coord v *
          (((n + 2 : ℕ) : ℝ) / Real.sqrt (((c.val + 1) * (n + 1 - c.val) * (n + 2) : ℕ) : ℝ)) := by
        rw [← hgx, ← hgy, hmin_eq, hmax_eq]
      exact mul_right_cancel₀ hfactor_ne heq_mul
  cases x; cases y; congr; exact funext hcoord_eq

/-! ## Part 5: `psEDist (coxeterComplex n) x y = ENNReal.ofReal (sphereDist (geomEmbed x) (geomEmbed y))` -/

lemma sphereDist_le_chain_length_coxeter {n : ℕ} {x y : Realization (coxeterComplex n)}
    (c : Chain (coxeterComplex n) x y) :
    sphereDist (geomEmbed x) (geomEmbed y) ≤ c.length := by
  induction c with
  | nil x =>
    rw [chainLength_nil, sphereDist_self (geomEmbed_norm x)]
  | cons h c ih =>
    rename_i a b z
    rw [chainLength_cons, simplexDist_eq_sphereDist_geomEmbed h]
    exact le_trans (sphereDist_triangle (geomEmbed_norm a) (geomEmbed_norm b) (geomEmbed_norm z))
      (add_le_add (le_refl _) ih)

lemma pairwise_lt_of_le_nodup :
    ∀ {l : List ℝ}, l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·)
  | [], _, _ => List.Pairwise.nil
  | _ :: _, hle, hnd => by
    rw [List.pairwise_cons] at hle ⊢
    rw [List.nodup_cons] at hnd
    refine ⟨fun b hb => lt_of_le_of_ne (hle.1 b hb) (fun heq => hnd.1 (heq ▸ hb)),
      pairwise_lt_of_le_nodup hle.2 hnd.2⟩

lemma le_getLast_of_pairwise_lt {l : List ℝ} (hl : l ≠ []) (hp : l.Pairwise (· < ·))
    {s : ℝ} (hs : s ∈ l) : s ≤ l.getLast hl := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.mem_singleton] at hs; subst hs; simp
    | cons b r =>
      have ht_ne : b :: r ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast_cons ht_ne]
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact le_of_lt (List.rel_of_pairwise_cons hp (List.getLast_mem ht_ne))
      · exact ih ht_ne (List.pairwise_cons.mp hp).2 hs'

/-- Construct a chain along the spherical geodesic between non-antipodal points of `coxeterComplex n`
by subdividing the linear chord at all hyperplane crossings `u_i - u_j = 0`. -/
lemma exists_chain_non_antipodal {n : ℕ} {x y : Realization (coxeterComplex n)}
    (hne_neg : geomEmbed x ≠ -(geomEmbed y)) :
    ∃ c : Chain (coxeterComplex n) x y, c.length = sphereDist (geomEmbed x) (geomEmbed y) := by
  set u := geomEmbed x
  set v := geomEmbed y
  have hu : ‖u‖ = 1 := geomEmbed_norm x
  have hv : ‖v‖ = 1 := geomEmbed_norm y
  have hu_sum : ∑ i, u.ofLp i = 0 := geomEmbed_sum x
  have hv_sum : ∑ i, v.ofLp i = 0 := geomEmbed_sum y
  have hlt : sphereDist u v < Real.pi := sphereDist_lt_pi_of_ne_neg hu hv hne_neg
  -- Linear chord `L(s) = (1 - s) • u + s • v` is nonzero for `s ∈ [0, 1]`
  let L : ℝ → EuclideanSpace ℝ (Fin (n + 2)) := fun s => (1 - s) • u + s • v
  have hL_ne : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → L s ≠ 0 := by
    intro s hs0 hs1 hzero
    have hnorm : ‖L s‖ ^ 2 = 0 := by rw [hzero, norm_zero, sq, mul_zero]
    have hinner_gt : -1 < inner ℝ u v := by
      rcases lt_or_eq_of_le (neg_one_le_inner_of_norm_one hu hv) with h | h
      · exact h
      · exact absurd (eq_neg_of_inner_eq_neg_one hu hv h.symm) hne_neg
    have hsq : ‖L s‖ ^ 2 = (1 - s) ^ 2 + 2 * (1 - s) * s * inner ℝ u v + s ^ 2 := by
      dsimp [L]
      rw [norm_add_sq_real, norm_smul, norm_smul, hu, hv, mul_one, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
          inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring
    have hpos : 0 < (1 - s) ^ 2 + 2 * (1 - s) * s * inner ℝ u v + s ^ 2 := by
      by_cases hs : s = 0 ∨ s = 1
      · rcases hs with rfl | rfl <;> norm_num
      · push Not at hs
        have h1 : 0 < (1 - s) * s := mul_pos (sub_pos.mpr (lt_of_le_of_ne hs1 hs.2))
          (lt_of_le_of_ne hs0 hs.1.symm)
        have h2 : (1 - s) ^ 2 + 2 * (1 - s) * s * (-1) + s ^ 2 = (1 - 2 * s) ^ 2 := by ring
        nlinarith [sq_nonneg (1 - 2 * s)]
    linarith
  let chord : ℝ → EuclideanSpace ℝ (Fin (n + 2)) := fun s => (‖L s‖)⁻¹ • L s
  have hchord_norm : ∀ s, 0 ≤ s → s ≤ 1 → ‖chord s‖ = 1 := by
    intro s hs0 hs1
    dsimp [chord]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hL_ne s hs0 hs1))),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hL_ne s hs0 hs1))]
  have hchord_sum : ∀ s, ∑ i, (chord s).ofLp i = 0 := by
    intro s
    simp only [chord, L, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hu_sum, hv_sum]
    ring
  have hchord0 : chord 0 = u := by simp [chord, L, hu]
  have hchord1 : chord 1 = v := by simp [chord, L, hv]
  -- Additivity of `sphereDist` along `chord`: for `0 ≤ s₁ ≤ s₂ ≤ 1`,
  -- `sphereDist u (chord s₁) + sphereDist (chord s₁) (chord s₂) = sphereDist u (chord s₂)`
  have hchord_add : ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ 1 →
      sphereDist u (chord s₁) + sphereDist (chord s₁) (chord s₂) = sphereDist u (chord s₂) := by
    intro s₁ s₂ hs1 hs12 hs2
    by_cases hs2z : s₂ = 0
    · have hs1z : s₁ = 0 := by linarith
      subst hs1z; subst hs2z
      simp [hchord0, sphereDist_self hu]
    · have hs2pos : 0 < s₂ := lt_of_le_of_ne (le_trans hs1 hs12) (Ne.symm hs2z)
      have hn1 : 0 < ‖L s₁‖ := norm_pos_iff.mpr (hL_ne s₁ hs1 (le_trans hs12 hs2))
      have hn2 : 0 < ‖L s₂‖ := norm_pos_iff.mpr (hL_ne s₂ (le_of_lt hs2pos) hs2)
      -- First show `sphereDist u (chord s₂) < π`
      have hlt2 : sphereDist u (chord s₂) < Real.pi := by
        have hadd := sphereDist_add_of_nonneg_comb hu hv (hchord_norm s₂ (le_of_lt hs2pos) hs2) hlt
          (a := (‖L s₂‖)⁻¹ * (1 - s₂)) (b := (‖L s₂‖)⁻¹ * s₂)
          (mul_nonneg (inv_nonneg.mpr (le_of_lt hn2)) (by linarith))
          (mul_nonneg (inv_nonneg.mpr (le_of_lt hn2)) (le_of_lt hs2pos))
          (by simp [chord, L, smul_add, smul_smul])
        linarith [sphereDist_nonneg (chord s₂) v]
      -- Express `chord s₁` as a nonnegative linear combination of `u` and `chord s₂`
      have hcomb : chord s₁ =
          ((‖L s₁‖)⁻¹ * (1 - s₁ / s₂)) • u +
          ((‖L s₁‖)⁻¹ * (s₁ / s₂) * ‖L s₂‖) • chord s₂ := by
        have hs2ne : s₂ ≠ 0 := ne_of_gt hs2pos
        have hn2ne : ‖(1 - s₂) • u + s₂ • v‖ ≠ 0 := ne_of_gt hn2
        dsimp [chord, L]
        ext i
        simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        field_simp [hs2ne, hn2ne]
        ring
      exact sphereDist_add_of_nonneg_comb hu (hchord_norm s₂ (le_of_lt hs2pos) hs2)
        (hchord_norm s₁ hs1 (le_trans hs12 hs2)) hlt2
        (mul_nonneg (inv_nonneg.mpr (le_of_lt hn1)) (by rw [sub_nonneg, div_le_one hs2pos]; exact hs12))
        (mul_nonneg (mul_nonneg (inv_nonneg.mpr (le_of_lt hn1)) (div_nonneg hs1 (le_of_lt hs2pos)))
          (le_of_lt hn2))
        hcomb
  -- Finite set of hyperplane crossing parameters in `[0, 1]`
  let crossVal : Fin (n + 2) × Fin (n + 2) → ℝ := fun p =>
    let a := u.ofLp p.1 - u.ofLp p.2
    let b := v.ofLp p.1 - v.ofLp p.2
    if a = b then 0 else a / (a - b)
  let rawT : Finset ℝ :=
    insert (0 : ℝ) (insert (1 : ℝ)
      ((Finset.univ.image crossVal).filter fun s => 0 < s ∧ s < 1))
  let ts : List ℝ := rawT.sort (· ≤ ·)
  have hts_sorted : ts.Pairwise (· < ·) :=
    pairwise_lt_of_le_nodup (Finset.pairwise_sort rawT (· ≤ ·)) (Finset.sort_nodup rawT (· ≤ ·))
  have hts_mem : ∀ s, s ∈ ts ↔ s ∈ rawT := fun s => Finset.mem_sort (· ≤ ·)
  have h0_mem : (0 : ℝ) ∈ ts := (hts_mem 0).mpr (Finset.mem_insert_self 0 _)
  have h1_mem : (1 : ℝ) ∈ ts :=
    (hts_mem 1).mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _))
  have hts_bounds : ∀ s ∈ ts, 0 ≤ s ∧ s ≤ 1 := by
    intro s hs
    rw [hts_mem] at hs
    simp only [rawT, Finset.mem_insert, Finset.mem_filter] at hs
    rcases hs with rfl | rfl | ⟨_, h0, h1⟩
    · exact ⟨le_refl 0, zero_le_one⟩
    · exact ⟨zero_le_one, le_refl 1⟩
    · exact ⟨le_of_lt h0, le_of_lt h1⟩
  -- For any consecutive pair `s₁ < s₂` with no element of `rawT` strictly between them,
  -- `chord s₁` and `chord s₂` lie in a common chamber!
  have hstep_same : ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ < s₂ → s₂ ≤ 1 →
      (∀ r ∈ rawT, ¬ (s₁ < r ∧ r < s₂)) →
      ∀ (x₁ x₂ : Realization (coxeterComplex n)),
        geomEmbed x₁ = chord s₁ → geomEmbed x₂ = chord s₂ →
        SameSimplex (coxeterComplex n) x₁ x₂ := by
    intro s₁ s₂ hs1 hs12 hs2 hno x₁ x₂ hx₁ hx₂
    set smid := (s₁ + s₂) / 2
    have hsmid_def : smid = (s₁ + s₂) / 2 := rfl
    have hsmid0 : 0 ≤ smid := by linarith
    have hsmid1 : smid ≤ 1 := by linarith
    let π : Equiv.Perm (Fin (n + 2)) := Tuple.sort fun i => -(chord smid).ofLp i
    have hmid_sort : ∀ i j : Fin (n + 2), i ≤ j →
        (L smid).ofLp (π j) ≤ (L smid).ofLp (π i) := by
      intro i j hij
      have h : -(chord smid).ofLp (π i) ≤ -(chord smid).ofLp (π j) :=
        Tuple.monotone_sort (fun k => -(chord smid).ofLp k) hij
      have hchord_eq : ∀ k, (chord smid).ofLp k = (‖L smid‖)⁻¹ * (L smid).ofLp k := fun k => rfl
      rw [hchord_eq, hchord_eq] at h
      have hinv : 0 < (‖L smid‖)⁻¹ :=
        inv_pos.mpr (norm_pos_iff.mpr (hL_ne smid hsmid0 hsmid1))
      nlinarith
    -- Any affine function `(L s).ofLp (π i) - (L s).ofLp (π j)` that is `≥ 0` at `smid`
    -- must be `≥ 0` at BOTH `s₁` and `s₂` (otherwise it has a root in `(s₁, s₂) ⊆ (0, 1)`!)
    have hsign : ∀ s : ℝ, (s = s₁ ∨ s = s₂) →
        ∀ i j : Fin (n + 2), i ≤ j → (chord s).ofLp (π j) ≤ (chord s).ofLp (π i) := by
      intro s hs i j hij
      have hdiff_mid : 0 ≤ (L smid).ofLp (π i) - (L smid).ofLp (π j) := by
        linarith [hmid_sort i j hij]
      have hdiff_s : 0 ≤ (L s).ofLp (π i) - (L s).ofLp (π j) := by
        by_contra hneg
        push Not at hneg
        set a := u.ofLp (π i) - u.ofLp (π j)
        set b := v.ofLp (π i) - v.ofLp (π j)
        have hf : ∀ r : ℝ, (L r).ofLp (π i) - (L r).ofLp (π j) = a - r * (a - b) := by
          intro r; simp [L, a, b]; ring
        rw [hf smid] at hdiff_mid
        rw [hf s] at hneg
        have hab : a ≠ b := by
          intro heq; rw [heq, sub_self, mul_zero, sub_zero] at hdiff_mid hneg; linarith
        set r0 := a / (a - b)
        have hr0_in : s₁ < r0 ∧ r0 < s₂ := by
          rcases lt_or_gt_of_ne hab with hlt_ab | hgt_ab
          · have hpos : 0 < b - a := by linarith
            have hr0_eq : r0 * (b - a) = -a := by
              dsimp [r0]; field_simp [sub_ne_zero.mpr hab]; ring
            have h1 : s < r0 := by nlinarith
            have h2 : r0 ≤ smid := by nlinarith
            rcases hs with rfl | rfl
            · exact ⟨h1, by linarith⟩
            · exfalso; linarith
          · have hpos : 0 < a - b := by linarith
            have hr0_eq : r0 * (a - b) = a := div_mul_cancel₀ a (ne_of_gt hpos)
            have h1 : smid ≤ r0 := by nlinarith
            have h2 : r0 < s := by nlinarith
            rcases hs with rfl | rfl
            · exfalso; linarith
            · exact ⟨by linarith, h2⟩
        have hr0_mem : r0 ∈ rawT := by
          refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(π i, π j), Finset.mem_univ _, ?_⟩,
            ⟨by linarith, by linarith⟩⟩
          simp [crossVal, a, b, hab, r0]
        exact hno r0 hr0_mem hr0_in
      have hs0 : 0 ≤ s := by rcases hs with rfl | rfl <;> linarith
      have hs1' : s ≤ 1 := by rcases hs with rfl | rfl <;> linarith
      have hinv : 0 < (‖L s‖)⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (hL_ne s hs0 hs1'))
      simp only [chord, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      nlinarith
    rcases exists_realization_of_sorted (chord s₁) (hchord_norm s₁ hs1 (by linarith))
        (hchord_sum s₁) π (hsign s₁ (Or.inl rfl)) with ⟨y₁, hy₁_eq, hy₁_sub⟩
    rcases exists_realization_of_sorted (chord s₂) (hchord_norm s₂ (by linarith) hs2)
        (hchord_sum s₂) π (hsign s₂ (Or.inr rfl)) with ⟨y₂, hy₂_eq, hy₂_sub⟩
    have heq₁ : x₁ = y₁ := geomEmbed_injective (hx₁.trans hy₁_eq.symm)
    have heq₂ : x₂ = y₂ := geomEmbed_injective (hx₂.trans hy₂_eq.symm)
    subst heq₁; subst heq₂
    exact (coxeterComplex n).down_closed (chamber_mem π)
      (Finset.union_subset hy₁_sub hy₂_sub)
      (Finset.Nonempty.mono Finset.subset_union_left ((coxeterComplex n).nonempty_of_mem x₁.support_mem))
  -- Build the chain along any suffix of `ts`
  have hbuild : ∀ (l : List ℝ), l.Pairwise (· < ·) →
      (∀ s ∈ l, s ∈ rawT) →
      (∀ a b, a ∈ l → b ∈ l → a < b → ∀ r ∈ rawT, a < r → r < b → r ∈ l) →
      ∀ (s₀ s₁ : ℝ) (hhead : l.head? = some s₀) (hlast : l.getLast? = some s₁)
        (x₀ x₁ : Realization (coxeterComplex n)),
        geomEmbed x₀ = chord s₀ → geomEmbed x₁ = chord s₁ →
        ∃ c : Chain (coxeterComplex n) x₀ x₁,
          c.length = sphereDist u (chord s₁) - sphereDist u (chord s₀) := by
    intro l
    induction l with
    | nil => intro _ _ _ _ _ hhead; simp at hhead
    | cons a tail ih =>
      cases tail with
      | nil =>
        intro _ _ _ s₀ s₁ hhead hlast x₀ x₁ hx₀ hx₁
        simp only [List.head?_cons, Option.some.injEq] at hhead
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        subst hhead; subst hlast
        have heq : x₀ = x₁ := geomEmbed_injective (hx₀.trans hx₁.symm)
        subst heq
        exact ⟨Chain.nil x₀, by simp [Chain.length]⟩
      | cons b rest =>
        intro hpair hmem hbetw s₀ s₁ hhead hlast x₀ x₁ hx₀ hx₁
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        have hab : a < b := List.rel_of_pairwise_cons hpair (List.mem_cons_self ..)
        have htail_pair : (b :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp hpair).2
        have ha_bounds := hts_bounds a ((hts_mem a).mpr (hmem a (List.mem_cons_self ..)))
        have hb_bounds := hts_bounds b ((hts_mem b).mpr (hmem b (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
        have hno_between : ∀ r ∈ rawT, ¬ (a < r ∧ r < b) := by
          intro r hr ⟨har, hrb⟩
          have hr_in : r ∈ a :: b :: rest :=
            hbetw a b (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hab r hr har hrb
          rcases List.mem_cons.mp hr_in with rfl | hr_tail
          · linarith
          · rcases List.mem_cons.mp hr_tail with rfl | hr_rest
            · linarith
            · have hbr := List.rel_of_pairwise_cons htail_pair hr_rest
              linarith
        rcases geomEmbed_surjective (chord b) (hchord_norm b hb_bounds.1 hb_bounds.2)
            (hchord_sum b) with ⟨xb, hxb⟩
        have hsame : SameSimplex (coxeterComplex n) x₀ xb :=
          hstep_same a b ha_bounds.1 hab hb_bounds.2 hno_between x₀ xb hx₀ hxb
        have hlast' : (b :: rest).getLast? = some s₁ := by simpa using hlast
        have hbetw' : ∀ c d, c ∈ b :: rest → d ∈ b :: rest → c < d →
            ∀ r ∈ rawT, c < r → r < d → r ∈ b :: rest := by
          intro c d hc hd hcd r hr hcr hrd
          have hr_in := hbetw c d (List.mem_cons_of_mem _ hc) (List.mem_cons_of_mem _ hd) hcd r hr hcr hrd
          rcases List.mem_cons.mp hr_in with hreq | hrest
          · have hac : a < c := List.rel_of_pairwise_cons hpair hc
            linarith
          · exact hrest
        rcases ih htail_pair (fun s hs => hmem s (List.mem_cons_of_mem _ hs))
            hbetw' b s₁ rfl hlast' xb x₁ hxb hx₁ with ⟨ctail, hctail⟩
        refine ⟨Chain.cons hsame ctail, ?_⟩
        rw [chainLength_cons, simplexDist_eq_sphereDist_geomEmbed hsame, hx₀, hxb, hctail]
        have hadd := hchord_add a b ha_bounds.1 (le_of_lt hab) hb_bounds.2
        linarith
  -- Apply `hbuild` to `ts` (whose head is `0` and last element is `1`)
  have hts_ne : ts ≠ [] := List.ne_nil_of_mem h0_mem
  have hhead : ts.head? = some 0 := by
    cases hts_eq : ts with
    | nil => exact absurd hts_eq hts_ne
    | cons a rest =>
      simp only [List.head?_cons, Option.some.injEq]
      have ha_ge : 0 ≤ a := (hts_bounds a (hts_eq ▸ List.mem_cons_self ..)).1
      rcases List.mem_cons.mp (hts_eq ▸ h0_mem) with rfl | h0_rest
      · rfl
      · have hpair' := hts_eq ▸ hts_sorted
        have ha_lt := List.rel_of_pairwise_cons hpair' h0_rest
        linarith
  have hlast : ts.getLast? = some 1 := by
    rw [List.getLast?_eq_some_getLast hts_ne, Option.some.injEq]
    have hlast_le : ts.getLast hts_ne ≤ 1 := (hts_bounds _ (List.getLast_mem hts_ne)).2
    have h1_le : (1 : ℝ) ≤ ts.getLast hts_ne := le_getLast_of_pairwise_lt hts_ne hts_sorted h1_mem
    exact le_antisymm hlast_le h1_le
  rcases hbuild ts hts_sorted (fun s hs => (hts_mem s).mp hs)
      (fun _ _ _ _ _ r hr _ _ => (hts_mem r).mpr hr)
      0 1 hhead hlast x y (by rw [hchord0]) (by rw [hchord1]) with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  rw [hc, hchord0, hchord1, sphereDist_self hu, sub_zero]

lemma psEDist_coxeterComplex {n : ℕ} (hn : 2 ≤ n) (x y : Realization (coxeterComplex n)) :
    psEDist (coxeterComplex n) x y = ENNReal.ofReal (sphereDist (geomEmbed x) (geomEmbed y)) := by
  apply le_antisymm
  · by_cases hne_neg : geomEmbed x ≠ -(geomEmbed y)
    · rcases exists_chain_non_antipodal hne_neg with ⟨c, hc⟩
      rw [← hc]
      exact psEDist_le_chain c
    · push Not at hne_neg
      -- Antipodal case: pick a unit zero-sum vector `w` orthogonal to `u = geomEmbed x`.
      -- Since `n + 2 ≥ 4`, the zero-sum hyperplane has dimension `n + 1 ≥ 3`,
      -- so there exists a unit zero-sum vector `w` with `inner ℝ u w = 0`.
      set u := geomEmbed x
      have hu : ‖u‖ = 1 := geomEmbed_norm x
      have hu_sum : ∑ i, u.ofLp i = 0 := geomEmbed_sum x
      have hdist_pi : sphereDist u (geomEmbed y) = Real.pi := by
        rw [show u = -(geomEmbed y) from hne_neg, sphereDist, inner_neg_left,
            real_inner_self_eq_norm_sq, geomEmbed_norm y]
        norm_num
      -- Find a zero-sum vector `a` not collinear with `u` (among `coxeterVertex n 0` and `coxeterVertex n 1`)
      have hexists_w : ∃ w : EuclideanSpace ℝ (Fin (n + 2)),
          ‖w‖ = 1 ∧ ∑ i, w.ofLp i = 0 ∧ inner ℝ u w = 0 := by
        -- Consider `a₀ = coxeterVertex n ⟨0, _⟩` and `a₁ = coxeterVertex n ⟨1, _⟩`
        set a₀ := coxeterVertex n ⟨0, by omega⟩
        set a₁ := coxeterVertex n ⟨1, by omega⟩
        have hproj : ∀ a : EuclideanSpace ℝ (Fin (n + 2)),
            ∑ i, a.ofLp i = 0 → a - inner ℝ a u • u ≠ 0 →
            ∃ w : EuclideanSpace ℝ (Fin (n + 2)),
              ‖w‖ = 1 ∧ ∑ i, w.ofLp i = 0 ∧ inner ℝ u w = 0 := by
          intro a ha_sum hne0
          set b := a - inner ℝ a u • u
          refine ⟨(‖b‖)⁻¹ • b, ?_, ?_, ?_⟩
          · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hne0)),
                inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne0)]
          · simp only [b, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
            rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ha_sum, hu_sum]
            ring
          · rw [inner_smul_right, inner_sub_right, inner_smul_right,
                real_inner_self_eq_norm_sq, hu, real_inner_comm u a]
            ring
        by_cases h0 : a₀ - inner ℝ a₀ u • u ≠ 0
        · exact hproj a₀ (coxeterVertex_sum n _) h0
        · push Not at h0
          have h1 : a₁ - inner ℝ a₁ u • u ≠ 0 := by
            intro h1eq
            have ha0_eq : a₀ = inner ℝ a₀ u • u := sub_eq_zero.mp h0
            have ha1_eq : a₁ = inner ℝ a₁ u • u := sub_eq_zero.mp h1eq
            -- Compare coordinates `0, 1, 2` of `a₀` and `a₁`!
            have ha0_12 : a₀.ofLp ⟨1, by omega⟩ = a₀.ofLp ⟨2, by omega⟩ := by
              simp [a₀, coxeterVertex_apply]
            have ha0_01 : a₀.ofLp ⟨0, by omega⟩ ≠ a₀.ofLp ⟨1, by omega⟩ := by
              simp only [a₀, coxeterVertex_apply]
              have hpos : (0 : ℝ) < ((1 * (n + 1) * (n + 2) : ℕ) : ℝ) := by positivity
              have hden : Real.sqrt ((1 * (n + 1) * (n + 2) : ℕ) : ℝ) ≠ 0 :=
                ne_of_gt (Real.sqrt_pos.mpr hpos)
              intro heq
              have h1 : (((n + 1 : ℕ) : ℝ) + (1 : ℝ)) /
                  Real.sqrt ((1 * (n + 1) * (n + 2) : ℕ) : ℝ) = 0 := by
                simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.zero_add, Nat.sub_zero,
                  Nat.cast_one] at heq
                rw [add_div]
                rw [neg_div] at heq
                linarith
              have hnum : (((n + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
              exact div_ne_zero hnum hden h1
            have ha1_01 : a₁.ofLp ⟨0, by omega⟩ = a₁.ofLp ⟨1, by omega⟩ := by
              simp [a₁, coxeterVertex_apply]
            have ha1_12 : a₁.ofLp ⟨1, by omega⟩ ≠ a₁.ofLp ⟨2, by omega⟩ := by
              simp only [a₁, coxeterVertex_apply]
              have hpos : (0 : ℝ) < (((1 + 1) * (n + 1 - 1) * (n + 2) : ℕ) : ℝ) := by
                have : 0 < (1 + 1) * (n + 1 - 1) * (n + 2) :=
                  Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
                exact_mod_cast this
              have hden : Real.sqrt (((1 + 1) * (n + 1 - 1) * (n + 2) : ℕ) : ℝ) ≠ 0 :=
                ne_of_gt (Real.sqrt_pos.mpr hpos)
              intro heq
              have h1 : (((n + 1 - 1 : ℕ) : ℝ) + ((1 + 1 : ℕ) : ℝ)) /
                  Real.sqrt (((1 + 1) * (n + 1 - 1) * (n + 2) : ℕ) : ℝ) = 0 := by
                simp only [Nat.le_refl, ↓reduceIte, Nat.reduceLeDiff] at heq
                rw [add_div]
                rw [neg_div] at heq
                linarith
              have hnum : (((n + 1 - 1 : ℕ) : ℝ) + ((1 + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
              exact div_ne_zero hnum hden h1
            have hc0 : inner ℝ a₀ u ≠ 0 := by
              intro hz; rw [hz, zero_smul] at ha0_eq
              have := coxeterVertex_norm n ⟨0, by omega⟩
              rw [show coxeterVertex n ⟨0, by omega⟩ = a₀ from rfl, ha0_eq, norm_zero] at this
              norm_num at this
            have hc1 : inner ℝ a₁ u ≠ 0 := by
              intro hz; rw [hz, zero_smul] at ha1_eq
              have := coxeterVertex_norm n ⟨1, by omega⟩
              rw [show coxeterVertex n ⟨1, by omega⟩ = a₁ from rfl, ha1_eq, norm_zero] at this
              norm_num at this
            have hu12 : u.ofLp ⟨1, by omega⟩ = u.ofLp ⟨2, by omega⟩ := by
              have h1 := congrArg (fun v => v.ofLp ⟨1, by omega⟩) ha0_eq
              have h2 := congrArg (fun v => v.ofLp ⟨2, by omega⟩) ha0_eq
              simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at h1 h2
              exact mul_left_cancel₀ hc0 (by linarith)
            have : a₁.ofLp ⟨1, by omega⟩ = a₁.ofLp ⟨2, by omega⟩ := by
              rw [ha1_eq]
              simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hu12]
            exact ha1_12 this
          exact hproj a₁ (coxeterVertex_sum n _) h1
      rcases hexists_w with ⟨w, hw_norm, hw_sum, huw⟩
      rcases geomEmbed_surjective w hw_norm hw_sum with ⟨z, hz⟩
      have hxz_ne : geomEmbed x ≠ -(geomEmbed z) := by
        intro heq
        have h1 : inner ℝ u w = -1 := by
          rw [← hz, show u = geomEmbed x from rfl, heq, inner_neg_left,
              real_inner_self_eq_norm_sq, hz, hw_norm]
          norm_num
        linarith
      have hy_eq : geomEmbed y = -u := by rw [hne_neg, neg_neg]
      have hzy_ne : geomEmbed z ≠ -(geomEmbed y) := by
        intro heq
        have hwy : inner ℝ w (geomEmbed y) = 0 := by
          rw [hy_eq, inner_neg_right, real_inner_comm u w, huw, neg_zero]
        have h1 : inner ℝ w (geomEmbed y) = -1 := by
          rw [← hz, heq, inner_neg_left, real_inner_self_eq_norm_sq, geomEmbed_norm y]
          norm_num
        linarith
      rcases exists_chain_non_antipodal hxz_ne with ⟨c₁, hc₁⟩
      rcases exists_chain_non_antipodal hzy_ne with ⟨c₂, hc₂⟩
      have hd1 : sphereDist u w = Real.pi / 2 := by
        rw [sphereDist, huw, Real.arccos_zero]
      have hd2 : sphereDist w (geomEmbed y) = Real.pi / 2 := by
        rw [sphereDist, hy_eq, inner_neg_right, real_inner_comm u w, huw, neg_zero, Real.arccos_zero]
      have hlen : (chainAppend c₁ c₂).length = Real.pi := by
        rw [chainLength_append, hc₁, hc₂, hz, hd1, hd2]; ring
      calc psEDist (coxeterComplex n) x y
          ≤ ENNReal.ofReal (chainAppend c₁ c₂).length := psEDist_le_chain (chainAppend c₁ c₂)
        _ = ENNReal.ofReal (sphereDist (geomEmbed x) (geomEmbed y)) := by rw [hlen, hdist_pi]
  · refine le_iInf fun c => ?_
    exact ENNReal.ofReal_le_ofReal (sphereDist_le_chain_length_coxeter c)

/-! ## Part 6: `IsCAT1 (coxeterComplex n)` -/

lemma coxeterComplex_isCAT1 {n : ℕ} (hn : 2 ≤ n) : IsCAT1 (coxeterComplex n) := by
  constructor
  · -- Part 1: Geodesics between points at distance `< π`
    intro x y hlt
    rw [psEDist_coxeterComplex hn] at hlt ⊢
    set L := sphereDist (geomEmbed x) (geomEmbed y)
    have hL0 : 0 ≤ L := sphereDist_nonneg _ _
    have hLpi : L < Real.pi := by
      have h1 := (ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).mp hlt
      exact h1
    rw [ENNReal.toReal_ofReal hL0]
    have hsl_norm : ∀ t, ‖slerp (geomEmbed x) (geomEmbed y) L t‖ = 1 :=
      slerp_norm (geomEmbed_norm x) (geomEmbed_norm y) rfl hLpi
    have hsl_sum : ∀ t, ∑ i, (slerp (geomEmbed x) (geomEmbed y) L t).ofLp i = 0 := by
      intro t
      unfold slerp
      split_ifs
      · exact geomEmbed_sum x
      · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            geomEmbed_sum x, geomEmbed_sum y]
        ring
    let γ : ℝ → Realization (coxeterComplex n) := fun t =>
      (geomEmbed_surjective (slerp (geomEmbed x) (geomEmbed y) L t) (hsl_norm t) (hsl_sum t)).choose
    have hγ : ∀ t, geomEmbed (γ t) = slerp (geomEmbed x) (geomEmbed y) L t := fun t =>
      (geomEmbed_surjective (slerp (geomEmbed x) (geomEmbed y) L t) (hsl_norm t) (hsl_sum t)).choose_spec
    refine ⟨γ, hL0, ?_, ?_, ?_⟩
    · exact geomEmbed_injective ((hγ 0).trans (slerp_zero _ _ L hLpi hL0))
    · exact geomEmbed_injective ((hγ L).trans
        (slerp_end (geomEmbed_norm x) (geomEmbed_norm y) rfl hLpi))
    · intro s t hs0 hsL ht0 htL
      rw [psEDist_coxeterComplex hn, hγ s, hγ t,
          slerp_sphereDist (geomEmbed_norm x) (geomEmbed_norm y) rfl hLpi hs0 hsL ht0 htL]
  · -- Part 2: CAT(1) triangle comparison (exact equality with `S^2` comparison triangle!)
    intro p q r a b c γpq γqr γrp hgpq hgqr hgrp hperim
    intro p' q' r' γpq' γqr' γrp' hp' hq' hr' hgpq' hgqr' hgrp'
    have hdist_geod : ∀ {L : ℝ} {x y : Realization (coxeterComplex n)} {γ : ℝ → Realization (coxeterComplex n)},
        IsGeodesic (coxeterComplex n) L x y γ →
        ∀ s t, 0 ≤ s → s ≤ L → 0 ≤ t → t ≤ L →
          sphereDist (geomEmbed (γ s)) (geomEmbed (γ t)) = |t - s| := by
      intro L x y γ hg s t hs0 hsL ht0 htL
      have h1 := hg.2.2.2 s t hs0 hsL ht0 htL
      rw [psEDist_coxeterComplex hn] at h1
      exact (ENNReal.ofReal_eq_ofReal_iff (sphereDist_nonneg _ _) (abs_nonneg _)).mp h1
    have hab_d : sphereDist (geomEmbed p) (geomEmbed q) = a := by
      have := hdist_geod hgpq 0 a (le_refl 0) hgpq.1 hgpq.1 (le_refl a)
      rw [hgpq.2.1, hgpq.2.2.1, sub_zero, abs_of_nonneg hgpq.1] at this; exact this
    have hbc_d : sphereDist (geomEmbed q) (geomEmbed r) = b := by
      have := hdist_geod hgqr 0 b (le_refl 0) hgqr.1 hgqr.1 (le_refl b)
      rw [hgqr.2.1, hgqr.2.2.1, sub_zero, abs_of_nonneg hgqr.1] at this; exact this
    have hca_d : sphereDist (geomEmbed r) (geomEmbed p) = c := by
      have := hdist_geod hgrp 0 c (le_refl 0) hgrp.1 hgrp.1 (le_refl c)
      rw [hgrp.2.1, hgrp.2.2.1, sub_zero, abs_of_nonneg hgrp.1] at this; exact this
    have ha_lt_pi : a < Real.pi := by
      have htri := sphereDist_triangle (geomEmbed_norm p) (geomEmbed_norm r) (geomEmbed_norm q)
      rw [hab_d, sphereDist_comm (geomEmbed p) (geomEmbed r), hca_d,
          sphereDist_comm (geomEmbed r) (geomEmbed q), hbc_d] at htri
      linarith
    have hb_lt_pi : b < Real.pi := by
      have htri := sphereDist_triangle (geomEmbed_norm q) (geomEmbed_norm p) (geomEmbed_norm r)
      rw [hbc_d, sphereDist_comm (geomEmbed q) (geomEmbed p), hab_d,
          sphereDist_comm (geomEmbed p) (geomEmbed r), hca_d] at htri
      linarith
    have hc_lt_pi : c < Real.pi := by
      have htri := sphereDist_triangle (geomEmbed_norm r) (geomEmbed_norm q) (geomEmbed_norm p)
      rw [hca_d, sphereDist_comm (geomEmbed r) (geomEmbed q), hbc_d,
          sphereDist_comm (geomEmbed q) (geomEmbed p), hab_d] at htri
      linarith
    -- Express every geodesic point on both triangles via `slerp`
    have hgeod_slerp : ∀ {L : ℝ} {x y : Realization (coxeterComplex n)} {γ : ℝ → Realization (coxeterComplex n)},
        IsGeodesic (coxeterComplex n) L x y γ → L < Real.pi →
        ∀ t, 0 ≤ t → t ≤ L → geomEmbed (γ t) = slerp (geomEmbed x) (geomEmbed y) L t := by
      intro L x y γ hg hLpi t ht0 htL
      unfold slerp
      split_ifs with hL0
      · have ht : t = 0 := by linarith
        rw [ht, hg.2.1]
      · have hLpos : 0 < L := lt_of_le_of_ne hg.1 (Ne.symm hL0)
        have huv : sphereDist (geomEmbed x) (geomEmbed y) = L := by
          have := hdist_geod hg 0 L (le_refl 0) hg.1 hg.1 (le_refl L)
          rw [hg.2.1, hg.2.2.1, sub_zero, abs_of_nonneg hg.1] at this; exact this
        have hux : sphereDist (geomEmbed x) (geomEmbed (γ t)) = t := by
          have := hdist_geod hg 0 t (le_refl 0) hg.1 ht0 htL
          rw [hg.2.1, sub_zero, abs_of_nonneg ht0] at this; exact this
        have hxv : sphereDist (geomEmbed (γ t)) (geomEmbed y) = L - t := by
          have := hdist_geod hg t L ht0 htL hg.1 (le_refl L)
          rw [hg.2.2.1, abs_of_nonneg (sub_nonneg.mpr htL)] at this; exact this
        exact sphere_geodesic_eq (geomEmbed_norm x) (geomEmbed_norm y) (geomEmbed_norm (γ t))
          hLpos hLpi huv hux hxv
    have hsgeod_slerp : ∀ {L : ℝ} {u v : EuclideanSpace ℝ (Fin 3)} {γ : ℝ → EuclideanSpace ℝ (Fin 3)},
        ‖u‖ = 1 → ‖v‖ = 1 → IsSphereGeodesic L u v γ → L < Real.pi →
        ∀ t, 0 ≤ t → t ≤ L → γ t = slerp u v L t := by
      intro L u v γ hu hv hg hLpi t ht0 htL
      unfold slerp
      split_ifs with hL0
      · have ht : t = 0 := by linarith
        rw [ht, hg.2.1]
      · have hLpos : 0 < L := lt_of_le_of_ne hg.1 (Ne.symm hL0)
        have huv : sphereDist u v = L := by
          have := hg.2.2.2.2 0 L (le_refl 0) hg.1 hg.1 (le_refl L)
          rw [hg.2.1, hg.2.2.1, sub_zero, abs_of_nonneg hg.1] at this; exact this
        have hux : sphereDist u (γ t) = t := by
          have := hg.2.2.2.2 0 t (le_refl 0) hg.1 ht0 htL
          rw [hg.2.1, sub_zero, abs_of_nonneg ht0] at this; exact this
        have hxv : sphereDist (γ t) v = L - t := by
          have := hg.2.2.2.2 t L ht0 htL hg.1 (le_refl L)
          rw [hg.2.2.1, abs_of_nonneg (sub_nonneg.mpr htL)] at this; exact this
        exact sphere_geodesic_eq hu hv (hg.2.2.2.1 t ht0 htL) hLpos hLpi huv hux hxv
    -- Pairwise inner products of `(Φ p, Φ q, Φ r)` match `(p', q', r')`!
    have hipq : inner ℝ (geomEmbed p) (geomEmbed q) = inner ℝ p' q' := by
      rw [← cos_sphereDist (geomEmbed_norm p) (geomEmbed_norm q), ← cos_sphereDist hp' hq', hab_d]
      have h1 := hgpq'.2.2.2.2 0 a (le_refl 0) hgpq'.1 hgpq'.1 (le_refl a)
      rw [hgpq'.2.1, hgpq'.2.2.1, sub_zero, abs_of_nonneg hgpq'.1] at h1
      rw [h1]
    have hiqr : inner ℝ (geomEmbed q) (geomEmbed r) = inner ℝ q' r' := by
      rw [← cos_sphereDist (geomEmbed_norm q) (geomEmbed_norm r), ← cos_sphereDist hq' hr', hbc_d]
      have h1 := hgqr'.2.2.2.2 0 b (le_refl 0) hgqr'.1 hgqr'.1 (le_refl b)
      rw [hgqr'.2.1, hgqr'.2.2.1, sub_zero, abs_of_nonneg hgqr'.1] at h1
      rw [h1]
    have hirp : inner ℝ (geomEmbed r) (geomEmbed p) = inner ℝ r' p' := by
      rw [← cos_sphereDist (geomEmbed_norm r) (geomEmbed_norm p), ← cos_sphereDist hr' hp', hca_d]
      have h1 := hgrp'.2.2.2.2 0 c (le_refl 0) hgrp'.1 hgrp'.1 (le_refl c)
      rw [hgrp'.2.1, hgrp'.2.2.1, sub_zero, abs_of_nonneg hgrp'.1] at h1
      rw [h1]
    -- Bilinearity helper for `slerp` inner products
    have hslerp_inner_eq : ∀ {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin (n + 2))}
        {u₁' v₁' u₂' v₂' : EuclideanSpace ℝ (Fin 3)} {L₁ L₂ s t : ℝ},
        inner ℝ u₁ u₂ = inner ℝ u₁' u₂' →
        inner ℝ u₁ v₂ = inner ℝ u₁' v₂' →
        inner ℝ v₁ u₂ = inner ℝ v₁' u₂' →
        inner ℝ v₁ v₂ = inner ℝ v₁' v₂' →
        inner ℝ (slerp u₁ v₁ L₁ s) (slerp u₂ v₂ L₂ t) =
          inner ℝ (slerp u₁' v₁' L₁ s) (slerp u₂' v₂' L₂ t) := by
      intro u₁ v₁ u₂ v₂ u₁' v₁' u₂' v₂' L₁ L₂ s t h1 h2 h3 h4
      unfold slerp
      split_ifs
      · exact h1
      · simp only [inner_add_right, inner_smul_right, h1, h2]
      · simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, h1, h3]
      · simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, h1, h2, h3, h4]
    have hp_self : inner ℝ (geomEmbed p) (geomEmbed p) = inner ℝ p' p' := by
      simp [real_inner_self_eq_norm_sq, geomEmbed_norm p, hp']
    have hq_self : inner ℝ (geomEmbed q) (geomEmbed q) = inner ℝ q' q' := by
      simp [real_inner_self_eq_norm_sq, geomEmbed_norm q, hq']
    have hr_self : inner ℝ (geomEmbed r) (geomEmbed r) = inner ℝ r' r' := by
      simp [real_inner_self_eq_norm_sq, geomEmbed_norm r, hr']
    refine ⟨?_, ?_, ?_⟩
    · intro s t hs0 hsa ht0 htb
      rw [psEDist_coxeterComplex hn, hgeod_slerp hgpq ha_lt_pi s hs0 hsa,
          hgeod_slerp hgqr hb_lt_pi t ht0 htb,
          hsgeod_slerp hp' hq' hgpq' ha_lt_pi s hs0 hsa,
          hsgeod_slerp hq' hr' hgqr' hb_lt_pi t ht0 htb]
      have h := hslerp_inner_eq hipq
        (by rw [real_inner_comm (geomEmbed r), real_inner_comm r', hirp]) hq_self hiqr
        (L₁ := a) (L₂ := b) (s := s) (t := t)
      simp [sphereDist, h]
    · intro s t hs0 hsb ht0 htc
      rw [psEDist_coxeterComplex hn, hgeod_slerp hgqr hb_lt_pi s hs0 hsb,
          hgeod_slerp hgrp hc_lt_pi t ht0 htc,
          hsgeod_slerp hq' hr' hgqr' hb_lt_pi s hs0 hsb,
          hsgeod_slerp hr' hp' hgrp' hc_lt_pi t ht0 htc]
      have h := hslerp_inner_eq hiqr
        (by rw [real_inner_comm (geomEmbed p), real_inner_comm p', hipq]) hr_self hirp
        (L₁ := b) (L₂ := c) (s := s) (t := t)
      simp [sphereDist, h]
    · intro s t hs0 hsc ht0 hta
      rw [psEDist_coxeterComplex hn, hgeod_slerp hgrp hc_lt_pi s hs0 hsc,
          hgeod_slerp hgpq ha_lt_pi t ht0 hta,
          hsgeod_slerp hr' hp' hgrp' hc_lt_pi s hs0 hsc,
          hsgeod_slerp hp' hq' hgpq' ha_lt_pi t ht0 hta]
      have h := hslerp_inner_eq hirp
        (by rw [real_inner_comm (geomEmbed q), real_inner_comm q', hiqr]) hp_self hipq
        (L₁ := c) (L₂ := a) (s := s) (t := t)
      simp [sphereDist, h]

/-! ## Part 7: The punctured Coxeter sphere `H n = Σ(A_{n+1}) \ St({0, 1})` -/

/-- The deleted vertex `{0, 1}` of color `1` (valid for `n ≥ 2`). -/
def badSet (n : ℕ) (hn : 2 ≤ n) : Finset (Fin (n + 2)) :=
  {⟨0, by omega⟩, ⟨1, by omega⟩}

abbrev HType (n : ℕ) (hn : 2 ≤ n) := {v : VType n // v.val ≠ badSet n hn}

noncomputable def equivHType (n : ℕ) (hn : 2 ≤ n) :
    HType n hn ≃ Fin (Fintype.card (HType n hn)) :=
  Fintype.equivFin (HType n hn)

/-- Inclusion of vertices of `H n` into vertices of `coxeterComplex n`. -/
noncomputable def hIncVert {n : ℕ} (hn : 2 ≤ n) :
    Fin (Fintype.card (HType n hn)) → Fin (coxeterComplex n).numVertices :=
  fun v => equivSigma n ((equivHType n hn).symm v).val

lemma hIncVert_injective {n : ℕ} (hn : 2 ≤ n) : Function.Injective (hIncVert hn) := by
  intro u v h
  exact (equivHType n hn).symm.injective (Subtype.ext ((equivSigma n).injective h))

/-- The induced subcomplex `H n` of `coxeterComplex n` obtained by deleting vertex `{0, 1}`. -/
noncomputable def puncturedComplex (n : ℕ) (hn : 2 ≤ n) : FinColoredComplex n where
  numVertices := Fintype.card (HType n hn)
  color v := (coxeterComplex n).color (hIncVert hn v)
  simplices := {σ | σ.image (hIncVert hn) ∈ (coxeterComplex n).simplices}
  nonempty_of_mem h := Finset.nonempty_of_ne_empty fun he => by
    have h1 := (coxeterComplex n).nonempty_of_mem h
    rw [he, Finset.image_empty] at h1
    exact Finset.not_nonempty_empty h1
  down_closed hσ hsub hne :=
    (coxeterComplex n).down_closed hσ (Finset.image_subset_image hsub) (hne.image _)
  color_injOn hσ u hu v hv hcol :=
    hIncVert_injective hn
      ((coxeterComplex n).color_injOn hσ (Finset.mem_image_of_mem _ hu)
        (Finset.mem_image_of_mem _ hv) hcol)
  singleton_mem v := by
    show ({v} : Finset _).image (hIncVert hn) ∈ (coxeterComplex n).simplices
    rw [Finset.image_singleton]
    exact (coxeterComplex n).singleton_mem _

noncomputable def equivH (n : ℕ) (hn : 2 ≤ n) :
    HType n hn ≃ Fin (puncturedComplex n hn).numVertices :=
  equivHType n hn

noncomputable def hInc {n : ℕ} (hn : 2 ≤ n) :
    Fin (puncturedComplex n hn).numVertices → Fin (coxeterComplex n).numVertices :=
  hIncVert hn

lemma hInc_injective {n : ℕ} (hn : 2 ≤ n) : Function.Injective (hInc hn) :=
  hIncVert_injective hn

lemma hInc_eq {n : ℕ} (hn : 2 ≤ n) (v : Fin (puncturedComplex n hn).numVertices) :
    hInc hn v = equivSigma n ((equivH n hn).symm v).val := rfl

lemma hInc_equivH {n : ℕ} (hn : 2 ≤ n) (v : HType n hn) :
    hInc hn (equivH n hn v) = equivSigma n v.val := by
  rw [hInc_eq, Equiv.symm_apply_apply]

lemma puncturedComplex_color_eq {n : ℕ} (hn : 2 ≤ n) (v : Fin (puncturedComplex n hn).numVertices) :
    (puncturedComplex n hn).color v = (coxeterComplex n).color (hInc hn v) := rfl

lemma puncturedComplex_mem_iff {n : ℕ} (hn : 2 ≤ n)
    (σ : Finset (Fin (puncturedComplex n hn).numVertices)) :
    σ ∈ (puncturedComplex n hn).simplices ↔ σ.image (hInc hn) ∈ (coxeterComplex n).simplices :=
  Iff.rfl

lemma puncturedComplex_hasInduced {n : ℕ} (hn : 2 ≤ n) :
    HasInducedSubcomplex (coxeterComplex n) (puncturedComplex n hn) :=
  ⟨hInc hn, hInc_injective hn, fun _ => rfl, fun _ => Iff.rfl⟩

lemma puncturedComplex_isPure {n : ℕ} (hn : 2 ≤ n) : (puncturedComplex n hn).IsPure := by
  have hbad_not_in : ∀ (π : Equiv.Perm (Fin (n + 2))),
      (initSeg π ⟨1, by omega⟩).val ≠ badSet n hn →
      ∃ τ ∈ (puncturedComplex n hn).simplices,
        τ.image (hInc hn) = chamber π ∧ τ.card = n + 1 := by
    intro π hne
    have hall : ∀ c : Fin (n + 1), (initSeg π c).val ≠ badSet n hn := by
      intro c
      by_cases hc : c.val = 1
      · have : c = ⟨1, by omega⟩ := Fin.ext hc; rw [this]; exact hne
      · intro heq
        have h1 : (initSeg π c).val.card = (badSet n hn).card := congrArg Finset.card heq
        rw [initSeg_card] at h1
        have h2 : (badSet n hn).card = 2 := by
          have h01 : (⟨0, by omega⟩ : Fin (n + 2)) ≠ ⟨1, by omega⟩ := by intro h; cases h
          rw [badSet, Finset.card_pair h01]
        omega
    let τ : Finset (Fin (puncturedComplex n hn).numVertices) :=
      Finset.univ.image fun c : Fin (n + 1) => equivH n hn ⟨initSeg π c, hall c⟩
    have himg : τ.image (hInc hn) = chamber π := by
      ext v
      simp only [τ, chamber, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨w, ⟨c, rfl⟩, rfl⟩
        exact ⟨c, (hInc_equivH hn ⟨initSeg π c, hall c⟩).symm⟩
      · rintro ⟨c, rfl⟩
        exact ⟨equivH n hn ⟨initSeg π c, hall c⟩, ⟨c, rfl⟩, hInc_equivH hn ⟨initSeg π c, hall c⟩⟩
    have hmem : τ ∈ (puncturedComplex n hn).simplices := by
      rw [puncturedComplex_mem_iff, himg]
      exact chamber_mem π
    have hcard : τ.card = n + 1 := by
      have h1 := Finset.card_image_of_injective τ (hInc_injective hn)
      rw [himg, chamber_card] at h1
      exact h1.symm
    exact ⟨τ, hmem, himg, hcard⟩
  let i1 : Fin (n + 2) := ⟨1, by omega⟩
  let i2 : Fin (n + 2) := ⟨2, by omega⟩
  let π₀ : Equiv.Perm (Fin (n + 2)) := Equiv.swap i1 i2
  have hπ₀_ne : (initSeg π₀ ⟨1, by omega⟩).val ≠ badSet n hn := by
    intro heq
    have hmem : i2 ∈ (initSeg π₀ ⟨1, by omega⟩).val :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp only [π₀, Equiv.symm_swap, Equiv.swap_apply_right, i1]; exact le_refl 1⟩
    rw [heq] at hmem
    simp only [badSet, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · have h1 := congrArg Fin.val h; simp only [i2] at h1; omega
    · have h1 := congrArg Fin.val h; simp only [i2] at h1; omega
  constructor
  · rcases hbad_not_in π₀ hπ₀_ne with ⟨τ, hτ, _, _⟩
    exact ⟨τ, hτ⟩
  · intro σ hσ
    rw [puncturedComplex_mem_iff] at hσ
    rcases exists_chamber_containing hσ with ⟨π, hsub⟩
    by_cases hbad : (initSeg π ⟨1, by omega⟩).val ≠ badSet n hn
    · rcases hbad_not_in π hbad with ⟨τ, hτ, himg, hcard⟩
      refine ⟨τ, hτ, ?_, hcard⟩
      intro v hv
      have hv_img : hInc hn v ∈ τ.image (hInc hn) := by
        rw [himg]; exact hsub (Finset.mem_image_of_mem _ hv)
      rcases Finset.mem_image.mp hv_img with ⟨w, hw, hweq⟩
      exact (hInc_injective hn hweq) ▸ hw
    · push Not at hbad
      let π' : Equiv.Perm (Fin (n + 2)) := π * Equiv.swap i1 i2
      have hπ'_symm : ∀ j, π'.symm j = Equiv.swap i1 i2 (π.symm j) := by
        intro j
        change (π * Equiv.swap i1 i2)⁻¹ j = Equiv.swap i1 i2 (π⁻¹ j)
        rw [mul_inv_rev, Equiv.Perm.mul_apply, Equiv.swap_inv]
      have hπ'_ne : (initSeg π' ⟨1, by omega⟩).val ≠ badSet n hn := by
        intro heq
        have hmem2 : π i2 ∈ (initSeg π' ⟨1, by omega⟩).val := by
          simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and, hπ'_symm,
            Equiv.symm_apply_apply, Equiv.swap_apply_right, i1]
          omega
        rw [heq, ← hbad] at hmem2
        simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.symm_apply_apply, i2] at hmem2
        omega
      have hsub' : σ.image (hInc hn) ⊆ chamber π' := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
        have hw_in := hsub (Finset.mem_image_of_mem _ hv)
        rcases Finset.mem_image.mp hw_in with ⟨c, _, hc_eq⟩
        have hc_ne1 : c.val ≠ 1 := by
          intro hc1
          have hc_eq1 : c = ⟨1, by omega⟩ := Fin.ext hc1
          rw [hc_eq1, hInc_eq] at hc_eq
          have hv_bad : ((equivH n hn).symm v).val.val = badSet n hn := by
            have := (equivSigma n).injective hc_eq
            rw [← this, hbad]
          exact ((equivH n hn).symm v).property hv_bad
        have hseg_eq : initSeg π c = initSeg π' c := by
          apply Subtype.ext
          ext i
          simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and, hπ'_symm]
          set k := π.symm i
          by_cases hk1 : k = i1
          · rw [hk1, Equiv.swap_apply_left]; simp only [i1, i2]; omega
          · by_cases hk2 : k = i2
            · rw [hk2, Equiv.swap_apply_right]; simp only [i1, i2]; omega
            · rw [Equiv.swap_apply_of_ne_of_ne hk1 hk2]
        rw [← hc_eq, hseg_eq]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ c)
      rcases hbad_not_in π' hπ'_ne with ⟨τ, hτ, himg, hcard⟩
      refine ⟨τ, hτ, ?_, hcard⟩
      intro v hv
      have hv_img : hInc hn v ∈ τ.image (hInc hn) := by
        rw [himg]; exact hsub' (Finset.mem_image_of_mem _ hv)
      rcases Finset.mem_image.mp hv_img with ⟨w, hw, hweq⟩
      exact (hInc_injective hn hweq) ▸ hw

/-! ## Part 8: Geometric embedding of `H n` and the lower bound `psEDist (H n) x₀ x₁ ≥ 2 c_n` -/

/-- Inclusion of realizations `|H n| → |coxeterComplex n|`. -/
noncomputable def hIncReal {n : ℕ} (hn : 2 ≤ n) (x : Realization (puncturedComplex n hn)) :
    Realization (coxeterComplex n) where
  coord w := if h : ∃ v, hInc hn v = w then x.coord h.choose else 0
  nonneg w := by
    split_ifs with h
    · exact x.nonneg _
    · exact le_refl 0
  support_mem := by
    have hsupp : (Finset.univ.filter fun w =>
        (if h : ∃ v, hInc hn v = w then x.coord h.choose else 0) ≠ 0) =
        (Finset.univ.filter fun v => x.coord v ≠ 0).image (hInc hn) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hw
        split_ifs at hw with h
        · exact ⟨h.choose, hw, h.choose_spec⟩
        · exact absurd rfl hw
      · rintro ⟨v, hv, rfl⟩
        have hex : ∃ u, hInc hn u = hInc hn v := ⟨v, rfl⟩
        rw [dif_pos hex]
        have heq : hex.choose = v := hInc_injective hn hex.choose_spec
        rwa [heq]
    rw [hsupp]
    exact x.support_mem
  norm_eq_one := by
    have hsum : ∑ w : Fin (coxeterComplex n).numVertices,
        (if h : ∃ v, hInc hn v = w then x.coord h.choose else 0) •
          coxeterVertex n ((coxeterComplex n).color w) =
        ∑ v : Fin (puncturedComplex n hn).numVertices,
          x.coord v • coxeterVertex n ((puncturedComplex n hn).color v) := by
      have h1 : ∑ w ∈ Finset.univ.image (hInc hn),
          (if h : ∃ v, hInc hn v = w then x.coord h.choose else 0) •
            coxeterVertex n ((coxeterComplex n).color w) =
          ∑ w : Fin (coxeterComplex n).numVertices,
          (if h : ∃ v, hInc hn v = w then x.coord h.choose else 0) •
            coxeterVertex n ((coxeterComplex n).color w) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun w _ hnot => ?_
        have hno : ¬ ∃ v, hInc hn v = w := by
          rintro ⟨v, rfl⟩; exact hnot (Finset.mem_image_of_mem _ (Finset.mem_univ v))
        simp [hno]
      rw [← h1, Finset.sum_image (fun a _ b _ h => hInc_injective hn h)]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hex : ∃ u, hInc hn u = hInc hn v := ⟨v, rfl⟩
      rw [dif_pos hex, hInc_injective hn hex.choose_spec]
      rfl
    rw [hsum]
    exact x.norm_eq_one

noncomputable def hEmbed {n : ℕ} (hn : 2 ≤ n) (x : Realization (puncturedComplex n hn)) :
    EuclideanSpace ℝ (Fin (n + 2)) :=
  geomEmbed (hIncReal hn x)

lemma hEmbed_norm {n : ℕ} (hn : 2 ≤ n) (x : Realization (puncturedComplex n hn)) :
    ‖hEmbed hn x‖ = 1 :=
  geomEmbed_norm (hIncReal hn x)

lemma hEmbed_sum {n : ℕ} (hn : 2 ≤ n) (x : Realization (puncturedComplex n hn)) :
    ∑ i, (hEmbed hn x).ofLp i = 0 :=
  geomEmbed_sum (hIncReal hn x)

lemma hIncReal_support {n : ℕ} (hn : 2 ≤ n) (z : Realization (puncturedComplex n hn)) :
    (Finset.univ.filter fun w => (hIncReal hn z).coord w ≠ 0) =
    (Finset.univ.filter fun v => z.coord v ≠ 0).image (hInc hn) := by
  ext w
  rw [Finset.mem_filter, Finset.mem_image]
  simp only [Finset.mem_univ, true_and, Finset.mem_filter, hIncReal]
  constructor
  · intro hw
    split_ifs at hw with hex
    · exact ⟨hex.choose, hw, hex.choose_spec⟩
    · exact absurd rfl hw
  · rintro ⟨v, hv, rfl⟩
    have hex : ∃ u, hInc hn u = hInc hn v := ⟨v, rfl⟩
    rw [dif_pos hex, hInc_injective hn hex.choose_spec]
    exact hv

lemma hIncReal_sameSimplex {n : ℕ} (hn : 2 ≤ n) {x y : Realization (puncturedComplex n hn)}
    (h : SameSimplex (puncturedComplex n hn) x y) :
    SameSimplex (coxeterComplex n) (hIncReal hn x) (hIncReal hn y) := by
  unfold SameSimplex at h ⊢
  rw [hIncReal_support hn x, hIncReal_support hn y, ← Finset.image_union]
  exact (puncturedComplex_mem_iff hn _).mp h

lemma simplexDist_punctured {n : ℕ} (hn : 2 ≤ n) {x y : Realization (puncturedComplex n hn)}
    (h : SameSimplex (puncturedComplex n hn) x y) :
    simplexDist (puncturedComplex n hn) x y = sphereDist (hEmbed hn x) (hEmbed hn y) := by
  have hmodel : ∀ z : Realization (puncturedComplex n hn),
      modelEmbed (coxeterComplex n) (hIncReal hn z) = modelEmbed (puncturedComplex n hn) z := by
    intro z
    unfold modelEmbed hIncReal
    dsimp only
    have h1 : ∑ w ∈ Finset.univ.image (hInc hn),
        (if h : ∃ v, hInc hn v = w then z.coord h.choose else 0) •
          coxeterVertex n ((coxeterComplex n).color w) =
        ∑ w : Fin (coxeterComplex n).numVertices,
        (if h : ∃ v, hInc hn v = w then z.coord h.choose else 0) •
          coxeterVertex n ((coxeterComplex n).color w) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun w _ hnot => ?_
      have hno : ¬ ∃ v, hInc hn v = w := by
        rintro ⟨v, rfl⟩; exact hnot (Finset.mem_image_of_mem _ (Finset.mem_univ v))
      simp [hno]
    rw [← h1, Finset.sum_image (fun a _ b _ h => hInc_injective hn h)]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hex : ∃ u, hInc hn u = hInc hn v := ⟨v, rfl⟩
    rw [dif_pos hex, hInc_injective hn hex.choose_spec]
    rfl
  calc simplexDist (puncturedComplex n hn) x y
      = simplexDist (coxeterComplex n) (hIncReal hn x) (hIncReal hn y) := by
          simp [simplexDist, hmodel]
    _ = sphereDist (hEmbed hn x) (hEmbed hn y) :=
          simplexDist_eq_sphereDist_geomEmbed (hIncReal_sameSimplex hn h)

lemma sphereDist_le_chain_length_punctured {n : ℕ} (hn : 2 ≤ n)
    {x y : Realization (puncturedComplex n hn)} (c : Chain (puncturedComplex n hn) x y) :
    sphereDist (hEmbed hn x) (hEmbed hn y) ≤ c.length := by
  induction c with
  | nil x => rw [chainLength_nil, sphereDist_self (hEmbed_norm hn x)]
  | cons h c ih =>
    rename_i a b z
    rw [chainLength_cons, simplexDist_punctured hn h]
    exact le_trans (sphereDist_triangle (hEmbed_norm hn a) (hEmbed_norm hn b) (hEmbed_norm hn z))
      (add_le_add (le_refl _) ih)

/-- Any two points in a common simplex of `H n` lie in a common chamber `π` avoiding `{0, 1}`,
so every nonnegative linear combination `w = a • hEmbed x + b • hEmbed y` satisfies
`∃ j ≥ 2, min (w 0) (w 1) ≤ w j`. -/
lemma punctured_comb_has_large_coord {n : ℕ} (hn : 2 ≤ n)
    {x y : Realization (puncturedComplex n hn)}
    (h : SameSimplex (puncturedComplex n hn) x y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let w := a • hEmbed hn x + b • hEmbed hn y
    ∃ j : Fin (n + 2), 2 ≤ j.val ∧ min (w.ofLp ⟨0, by omega⟩) (w.ofLp ⟨1, by omega⟩) ≤ w.ofLp j := by
  rcases (puncturedComplex_isPure hn).2 _ h with ⟨τ, hτ_mem, hτ_sub, hτ_card⟩
  rw [puncturedComplex_mem_iff] at hτ_mem
  rcases exists_chamber_containing hτ_mem with ⟨π, hπ_sub⟩
  have himg_eq : τ.image (hInc hn) = chamber π := by
    apply Finset.eq_of_subset_of_card_le hπ_sub
    rw [Finset.card_image_of_injective _ (hInc_injective hn), hτ_card, chamber_card]
  have hπ_ne : (initSeg π ⟨1, by omega⟩).val ≠ badSet n hn := by
    intro heq
    have hmem : equivSigma n (initSeg π ⟨1, by omega⟩) ∈ τ.image (hInc hn) := by
      rw [himg_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rcases Finset.mem_image.mp hmem with ⟨v, _, hv_eq⟩
    rw [hInc_eq] at hv_eq
    have := (equivSigma n).injective hv_eq
    exact ((equivH n hn).symm v).property (by rw [this, heq])
  have hex_j : ∃ j : Fin (n + 2), 2 ≤ j.val ∧ (π.symm j).val ≤ 1 := by
    by_contra hnone
    push Not at hnone
    apply hπ_ne
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      have hle1 : (π.symm i).val ≤ 1 := (Finset.mem_filter.mp hi).2
      have hlt2 : i.val < 2 := by
        by_contra hge2; push Not at hge2; exact absurd hle1 (by have := hnone i hge2; omega)
      simp only [badSet, Finset.mem_insert, Finset.mem_singleton]
      have : i.val = 0 ∨ i.val = 1 := by omega
      rcases this with h0 | h1
      · left; exact Fin.ext h0
      · right; exact Fin.ext h1
    · rw [initSeg_card]
      have h01 : (⟨0, by omega⟩ : Fin (n + 2)) ≠ ⟨1, by omega⟩ := by intro h; cases h
      rw [badSet, Finset.card_pair h01]
  rcases hex_j with ⟨j, hj2, hj_pos⟩
  have hex_01 : (π.symm j).val ≤ (π.symm ⟨0, by omega⟩).val ∨
      (π.symm j).val ≤ (π.symm ⟨1, by omega⟩).val := by
    have hne0 : (π.symm j).val ≠ (π.symm ⟨0, by omega⟩).val := fun h => by
      have h1 := π.symm.injective (Fin.ext h)
      have h2 := congrArg Fin.val h1
      simp only at h2; omega
    have hne1 : (π.symm j).val ≠ (π.symm ⟨1, by omega⟩).val := fun h => by
      have h1 := π.symm.injective (Fin.ext h)
      have h2 := congrArg Fin.val h1
      simp only at h2; omega
    have h01 : (π.symm ⟨0, by omega⟩).val ≠ (π.symm ⟨1, by omega⟩).val := fun h => by
      have h1 := π.symm.injective (Fin.ext h)
      have h2 := congrArg Fin.val h1
      simp only at h2; omega
    omega
  have hsub_x : (Finset.univ.filter fun w => (hIncReal hn x).coord w ≠ 0) ⊆ chamber π := by
    rw [hIncReal_support hn x, ← himg_eq]
    exact Finset.image_subset_image (Finset.Subset.trans Finset.subset_union_left hτ_sub)
  have hsub_y : (Finset.univ.filter fun w => (hIncReal hn y).coord w ≠ 0) ⊆ chamber π := by
    rw [hIncReal_support hn y, ← himg_eq]
    exact Finset.image_subset_image (Finset.Subset.trans Finset.subset_union_right hτ_sub)
  have hdec_pt : ∀ (z : Realization (coxeterComplex n)),
      (Finset.univ.filter fun w => z.coord w ≠ 0) ⊆ chamber π →
      ∀ p q : Fin (n + 2), (π.symm p).val ≤ (π.symm q).val →
        (geomEmbed z).ofLp q ≤ (geomEmbed z).ofLp p := by
    intro z hz p q hpq
    rw [geomEmbed_eq_permAction_modelEmbed z hz, permAction_apply, permAction_apply]
    unfold modelEmbed
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_le_sum fun v _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (z.nonneg v)
    simp only [coxeterVertex_apply]
    split_ifs with h1 h2 h3
    · exact le_refl _
    · exfalso; omega
    · exact le_trans
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Real.sqrt_nonneg _))
        (div_nonneg (by positivity) (Real.sqrt_nonneg _))
    · exact le_refl _
  refine ⟨j, hj2, ?_⟩
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases hex_01 with hle | hle
  · have hxle := hdec_pt (hIncReal hn x) hsub_x j ⟨0, by omega⟩ hle
    have hyle := hdec_pt (hIncReal hn y) hsub_y j ⟨0, by omega⟩ hle
    exact le_trans (min_le_left _ _) (add_le_add (mul_le_mul_of_nonneg_left hxle ha)
      (mul_le_mul_of_nonneg_left hyle hb))
  · have hxle := hdec_pt (hIncReal hn x) hsub_x j ⟨1, by omega⟩ hle
    have hyle := hdec_pt (hIncReal hn y) hsub_y j ⟨1, by omega⟩ hle
    exact le_trans (min_le_right _ _) (add_le_add (mul_le_mul_of_nonneg_left hxle ha)
      (mul_le_mul_of_nonneg_left hyle hb))

/-- The key Cauchy–Schwarz bound: any unit zero-sum vector `q` with `q 0 = q 1 ≤ q j` (`j ≥ 2`)
has inner product at most `√((n - 1) / (3 (n + 1)))` with both `vertVec {0}` and `vertVec {1}`. -/
lemma inner_le_cos_cn {n : ℕ} (hn : 2 ≤ n)
    (q : EuclideanSpace ℝ (Fin (n + 2))) (hq_norm : ‖q‖ = 1) (hq_sum : ∑ i, q.ofLp i = 0)
    (hq01 : q.ofLp ⟨0, by omega⟩ = q.ofLp ⟨1, by omega⟩)
    {j : Fin (n + 2)} (hj2 : 2 ≤ j.val) (hqj : q.ofLp ⟨0, by omega⟩ ≤ q.ofLp j)
    (idx : Fin (n + 2)) (hidx : idx = ⟨0, by omega⟩ ∨ idx = ⟨1, by omega⟩) :
    let S : VType n := ⟨{idx}, Finset.singleton_nonempty idx, fun h => by
      have hc := congrArg Finset.card h; rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hc; omega⟩
    inner ℝ (vertVec S) q ≤ Real.sqrt (((n - 1 : ℕ) : ℝ) / (3 * ((n + 1 : ℕ) : ℝ))) := by
  intro S
  set s := q.ofLp ⟨0, by omega⟩
  have hqidx : q.ofLp idx = s := by rcases hidx with rfl | rfl; rfl; exact hq01.symm
  -- Compute `inner ℝ (vertVec S) q = √((n + 2) / (n + 1)) * s`
  have hinner_eq : inner ℝ (vertVec S) q =
      ((n + 2 : ℕ) : ℝ) / Real.sqrt ((1 * (n + 1) * (n + 2) : ℕ) : ℝ) * s := by
    rw [euclidean_inner_eq]
    have hcardS : S.val.card = 1 := Finset.card_singleton idx
    have hterm : ∀ i : Fin (n + 2),
        (vertVec S).ofLp i * q.ofLp i =
          (if i = idx then ((n + 2 : ℕ) : ℝ) / Real.sqrt ((1 * (n + 1) * (n + 2) : ℕ) : ℝ) * q.ofLp i
           else 0) +
          (-(1 : ℝ) / Real.sqrt ((1 * (n + 1) * (n + 2) : ℕ) : ℝ)) * q.ofLp i := by
      intro i
      simp only [vertVec_apply, hcardS, S, Finset.mem_singleton]
      have hm : n + 2 - 1 = n + 1 := by omega
      simp only [hm]
      split_ifs with hi
      · have hcast : ((n + 1 : ℕ) : ℝ) + 1 = ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 + 1 = n + 2)
        have : ((n + 1 : ℕ) : ℝ) / Real.sqrt ((1 * (n + 1) * (n + 2) : ℕ) : ℝ) =
            ((n + 2 : ℕ) : ℝ) / Real.sqrt ((1 * (n + 1) * (n + 2) : ℕ) : ℝ) +
            -(1 : ℝ) / Real.sqrt ((1 * (n + 1) * (n + 2) : ℕ) : ℝ) := by
          rw [← add_div]; congr 1; linarith
        rw [this]; ring
      · simp
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hq_sum, mul_zero, add_zero]
    rw [Finset.sum_eq_single idx]
    · simp [hqidx]
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ idx) h
  rw [hinner_eq]
  by_cases hs : s ≤ 0
  · have h1 : ((n + 2 : ℕ) : ℝ) / Real.sqrt ((1 * (n + 1) * (n + 2) : ℕ) : ℝ) * s ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by positivity) (Real.sqrt_nonneg _)) hs
    exact le_trans h1 (Real.sqrt_nonneg _)
  · push Not at hs
    -- Cauchy–Schwarz on `B = univ \ {0, 1, j}` (card `n - 1`)
    let i0 : Fin (n + 2) := ⟨0, by omega⟩
    let i1 : Fin (n + 2) := ⟨1, by omega⟩
    let A : Finset (Fin (n + 2)) := {i0, i1, j}
    let B : Finset (Fin (n + 2)) := Finset.univ \ A
    have h0_ne_1 : i0 ≠ i1 := fun h => by have h1 := congrArg Fin.val h; simp only [i0, i1] at h1; omega
    have h0_ne_j : i0 ≠ j := fun h => by have h1 := congrArg Fin.val h; simp only [i0] at h1; omega
    have h1_ne_j : i1 ≠ j := fun h => by have h1 := congrArg Fin.val h; simp only [i1] at h1; omega
    have hA_card : A.card = 3 := by
      dsimp [A]
      rw [Finset.card_insert_of_notMem (by simp [h0_ne_1, h0_ne_j]), Finset.card_pair h1_ne_j]
    have hB_card : B.card = n - 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin, hA_card]
      omega
    have hsumA : ∑ i ∈ A, q.ofLp i ≥ 3 * s := by
      have : ∑ i ∈ A, q.ofLp i = q.ofLp i0 + q.ofLp i1 + q.ofLp j := by
        dsimp [A]
        rw [Finset.sum_insert (by simp [h0_ne_1, h0_ne_j]), Finset.sum_pair h1_ne_j]
        ring
      linarith
    have hsumB : ∑ i ∈ B, q.ofLp i = -(∑ i ∈ A, q.ofLp i) := by
      have htot := Finset.sum_sdiff (Finset.subset_univ A) (f := fun i => q.ofLp i)
      rw [hq_sum] at htot
      linarith
    have hsumB_sq : 9 * s ^ 2 ≤ (∑ i ∈ B, q.ofLp i) ^ 2 := by
      rw [hsumB, neg_sq]; nlinarith
    have hcs := sq_sum_le_card_mul_sum_sq (s := B) (f := fun i => q.ofLp i)
    rw [hB_card] at hcs
    have hsqA : 3 * s ^ 2 ≤ ∑ i ∈ A, (q.ofLp i) ^ 2 := by
      have : ∑ i ∈ A, (q.ofLp i) ^ 2 =
          (q.ofLp i0) ^ 2 + (q.ofLp i1) ^ 2 + (q.ofLp j) ^ 2 := by
        dsimp [A]
        rw [Finset.sum_insert (by simp [h0_ne_1, h0_ne_j]), Finset.sum_pair h1_ne_j]
        ring
      rw [this, show q.ofLp i0 = s from rfl, show q.ofLp i1 = s from hq01.symm]
      nlinarith
    have hnorm_split : ∑ i ∈ B, (q.ofLp i) ^ 2 + ∑ i ∈ A, (q.ofLp i) ^ 2 = 1 := by
      have h1 := Finset.sum_sdiff (Finset.subset_univ A) (f := fun i => (q.ofLp i) ^ 2)
      rw [← euclidean_norm_sq_eq, hq_norm, one_pow] at h1
      exact h1
    have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      have : 0 < n - 1 := by omega
      exact_mod_cast this
    have hkey : 3 * ((n + 2 : ℕ) : ℝ) * s ^ 2 ≤ ((n - 1 : ℕ) : ℝ) := by
      have hcast : ((n - 1 : ℕ) : ℝ) + 3 = ((n + 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n - 1 + 3 = n + 2)
      nlinarith
    -- Now square the LHS and compare!
    have hden_pos : (0 : ℝ) < ((1 * (n + 1) * (n + 2) : ℕ) : ℝ) := by positivity
    have hden_sq : Real.sqrt ((1 * (n + 1) * (n + 2) : ℕ) : ℝ) ^ 2 =
        ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) := by
      rw [Real.sq_sqrt (le_of_lt hden_pos)]
      push_cast; ring
    have hsq_le : (((n + 2 : ℕ) : ℝ) / Real.sqrt ((1 * (n + 1) * (n + 2) : ℕ) : ℝ) * s) ^ 2 ≤
        ((n - 1 : ℕ) : ℝ) / (3 * ((n + 1 : ℕ) : ℝ)) := by
      rw [mul_pow, div_pow, hden_sq, div_mul_eq_mul_div]
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hn2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      rw [div_le_div_iff₀ (mul_pos hn1_pos hn2_pos) (mul_pos (by norm_num) hn1_pos)]
      nlinarith
    have hlhs_nn : 0 ≤ ((n + 2 : ℕ) : ℝ) / Real.sqrt ((1 * (n + 1) * (n + 2) : ℕ) : ℝ) * s :=
      mul_nonneg (div_nonneg (by positivity) (Real.sqrt_nonneg _)) (le_of_lt hs)
    rw [← Real.sqrt_sq hlhs_nn]
    exact Real.sqrt_le_sqrt hsq_le

/-- Discrete sign-change lemma along any chain in `H n`. -/
lemma chain_crossing_punctured {n : ℕ} (hn : 2 ≤ n)
    {a b : Realization (puncturedComplex n hn)} (c : Chain (puncturedComplex n hn) a b)
    (ha : (hEmbed hn a).ofLp ⟨1, by omega⟩ ≤ (hEmbed hn a).ofLp ⟨0, by omega⟩)
    (hb : (hEmbed hn b).ofLp ⟨0, by omega⟩ ≤ (hEmbed hn b).ofLp ⟨1, by omega⟩) :
    ∃ q : EuclideanSpace ℝ (Fin (n + 2)),
      ‖q‖ = 1 ∧ (∑ i, q.ofLp i = 0) ∧
      q.ofLp ⟨0, by omega⟩ = q.ofLp ⟨1, by omega⟩ ∧
      (∃ j : Fin (n + 2), 2 ≤ j.val ∧ q.ofLp ⟨0, by omega⟩ ≤ q.ofLp j) ∧
      sphereDist (hEmbed hn a) q + sphereDist q (hEmbed hn b) ≤ c.length := by
  induction c with
  | nil x =>
    have hx01 : (hEmbed hn x).ofLp ⟨0, by omega⟩ = (hEmbed hn x).ofLp ⟨1, by omega⟩ :=
      le_antisymm hb ha
    have hsame : SameSimplex (puncturedComplex n hn) x x := by
      unfold SameSimplex; rw [Finset.union_idempotent]; exact x.support_mem
    rcases punctured_comb_has_large_coord hn hsame (a := 1) (b := 0) zero_le_one (le_refl 0) with
      ⟨j, hj2, hjle⟩
    simp only [one_smul, zero_smul, add_zero, hx01, min_self] at hjle
    refine ⟨hEmbed hn x, hEmbed_norm hn x, hEmbed_sum hn x, hx01, ⟨j, hj2, by linarith⟩, ?_⟩
    rw [chainLength_nil, sphereDist_self (hEmbed_norm hn x), add_zero]
  | cons h c ih =>
    rename_i x y z
    by_cases hy : (hEmbed hn y).ofLp ⟨0, by omega⟩ ≤ (hEmbed hn y).ofLp ⟨1, by omega⟩
    · -- Crossing occurs on the step `x → y`!
      set dx := (hEmbed hn x).ofLp ⟨0, by omega⟩ - (hEmbed hn x).ofLp ⟨1, by omega⟩
      set dy := (hEmbed hn y).ofLp ⟨1, by omega⟩ - (hEmbed hn y).ofLp ⟨0, by omega⟩
      have hdx0 : 0 ≤ dx := sub_nonneg.mpr ha
      have hdy0 : 0 ≤ dy := sub_nonneg.mpr hy
      by_cases hdxz : dx = 0
      · have hx01 : (hEmbed hn x).ofLp ⟨0, by omega⟩ = (hEmbed hn x).ofLp ⟨1, by omega⟩ :=
          sub_eq_zero.mp hdxz
        rcases punctured_comb_has_large_coord hn h (a := 1) (b := 0) zero_le_one (le_refl 0) with
          ⟨j, hj2, hjle⟩
        simp only [one_smul, zero_smul, add_zero, hx01, min_self] at hjle
        refine ⟨hEmbed hn x, hEmbed_norm hn x, hEmbed_sum hn x, hx01, ⟨j, hj2, by linarith⟩, ?_⟩
        rw [sphereDist_self (hEmbed_norm hn x), zero_add, chainLength_cons, simplexDist_punctured hn h]
        exact le_trans (sphereDist_triangle (hEmbed_norm hn x) (hEmbed_norm hn y) (hEmbed_norm hn z))
          (add_le_add (le_refl _) (sphereDist_le_chain_length_punctured hn c))
      · have hsum_pos : 0 < dx + dy := by
          have : 0 < dx := lt_of_le_of_ne hdx0 (Ne.symm hdxz); linarith
        set t := dx / (dx + dy)
        have ht0 : 0 ≤ t := div_nonneg hdx0 (le_of_lt hsum_pos)
        have ht1 : t ≤ 1 := by rw [div_le_one hsum_pos]; linarith
        set w := (1 - t) • hEmbed hn x + t • hEmbed hn y
        -- Since `x, y` lie in a common simplex, `inner (hEmbed x) (hEmbed y) ≥ 0`!
        have hinner_nn : 0 ≤ inner ℝ (hEmbed hn x) (hEmbed hn y) := by
          -- Both lie in the same chamber `π`, so `inner = inner (modelEmbed x) (modelEmbed y)`
          -- and all pairwise inner products of `coxeterVertex n` are `≥ 0`!
          rcases exists_chamber_containing (hIncReal_sameSimplex hn h) with ⟨π, hsub⟩
          have hx_sub : (Finset.univ.filter fun v => (hIncReal hn x).coord v ≠ 0) ⊆ chamber π :=
            Finset.Subset.trans Finset.subset_union_left hsub
          have hy_sub : (Finset.univ.filter fun v => (hIncReal hn y).coord v ≠ 0) ⊆ chamber π :=
            Finset.Subset.trans Finset.subset_union_right hsub
          rw [hEmbed, hEmbed, geomEmbed_eq_permAction_modelEmbed _ hx_sub,
              geomEmbed_eq_permAction_modelEmbed _ hy_sub, permAction_inner]
          unfold modelEmbed
          rw [sum_inner]
          refine Finset.sum_nonneg fun u _ => ?_
          rw [inner_sum]
          refine Finset.sum_nonneg fun v _ => ?_
          rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
          refine mul_nonneg ((hIncReal hn x).nonneg u) (mul_nonneg ((hIncReal hn y).nonneg v) ?_)
          -- `inner ℝ (coxeterVertex n c₁) (coxeterVertex n c₂) ≥ 0`
          set c₁ := (coxeterComplex n).color u
          set c₂ := (coxeterComplex n).color v
          have hcv_nn : ∀ a b : Fin (n + 1), a.val ≤ b.val →
              0 ≤ inner ℝ (coxeterVertex n a) (coxeterVertex n b) := by
            intro a b hab
            rw [euclidean_inner_eq]
            set k₁ := a.val + 1; set m₁ := n + 1 - a.val
            set k₂ := b.val + 1; set m₂ := n + 1 - b.val
            set d₁ := Real.sqrt ((k₁ * m₁ * (n + 2) : ℕ) : ℝ)
            set d₂ := Real.sqrt ((k₂ * m₂ * (n + 2) : ℕ) : ℝ)
            have hsum_num : ∑ i : Fin (n + 2),
                (if i.val ≤ a.val then (m₁ : ℝ) else -(k₁ : ℝ)) *
                (if i.val ≤ b.val then (m₂ : ℝ) else -(k₂ : ℝ)) =
                ((k₁ * m₂ * (n + 2) : ℕ) : ℝ) := by
              have hsplit : ∀ i : Fin (n + 2),
                  (if i.val ≤ a.val then (m₁ : ℝ) else -(k₁ : ℝ)) *
                  (if i.val ≤ b.val then (m₂ : ℝ) else -(k₂ : ℝ)) =
                  (if i.val ≤ a.val then ((n + 2 : ℕ) : ℝ) * (m₂ : ℝ) else 0) +
                  (-(k₁ : ℝ)) * (if i.val ≤ b.val then (m₂ : ℝ) else -(k₂ : ℝ)) := by
                intro i
                by_cases hia : i.val ≤ a.val
                · have hib : i.val ≤ b.val := le_trans hia hab
                  simp only [hia, hib, ↓reduceIte]
                  have hkm : (m₁ : ℝ) + (k₁ : ℝ) = ((n + 2 : ℕ) : ℝ) := by
                    exact_mod_cast (by omega : m₁ + k₁ = n + 2)
                  nlinarith
                · simp [hia]
              simp_rw [hsplit]
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
              have hsum_b : ∑ i : Fin (n + 2), (if i.val ≤ b.val then (m₂ : ℝ) else -(k₂ : ℝ)) = 0 := by
                have h := coxeterVertex_sum n b
                have hd2_pos : 0 < d₂ := Real.sqrt_pos.mpr (by
                  have : 0 < k₂ * m₂ * (n + 2) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
                  exact_mod_cast this)
                have hmul : ∑ i : Fin (n + 2), (coxeterVertex n b).ofLp i =
                    (∑ i : Fin (n + 2), (if i.val ≤ b.val then (m₂ : ℝ) else -(k₂ : ℝ))) / d₂ := by
                  rw [Finset.sum_div]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  simp only [coxeterVertex_apply]
                  split_ifs <;> rfl
                rw [hmul, div_eq_zero_iff] at h
                exact h.resolve_right (ne_of_gt hd2_pos)
              rw [hsum_b, mul_zero, add_zero]
              rw [← Finset.sum_filter, Finset.sum_const, card_filter_le_fin, nsmul_eq_mul]
              dsimp only [k₁]
              push_cast; ring
            have hrewrite : ∑ i : Fin (n + 2), (coxeterVertex n a).ofLp i * (coxeterVertex n b).ofLp i =
                (∑ i : Fin (n + 2),
                  (if i.val ≤ a.val then (m₁ : ℝ) else -(k₁ : ℝ)) *
                  (if i.val ≤ b.val then (m₂ : ℝ) else -(k₂ : ℝ))) / (d₁ * d₂) := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [coxeterVertex_apply]
              split_ifs <;> ring
            rw [hrewrite, hsum_num]
            exact div_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          rcases le_total c₁.val c₂.val with hle | hle
          · exact hcv_nn c₁ c₂ hle
          · rw [real_inner_comm]; exact hcv_nn c₂ c₁ hle
        have hw_ne : w ≠ 0 := by
          intro hzero
          have hsq : ‖w‖ ^ 2 = (1 - t) ^ 2 + 2 * (1 - t) * t * inner ℝ (hEmbed hn x) (hEmbed hn y) + t ^ 2 := by
            dsimp [w]
            rw [norm_add_sq_real, norm_smul, norm_smul, hEmbed_norm hn x, hEmbed_norm hn y,
                mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
                inner_smul_left, inner_smul_right, RCLike.conj_to_real]
            ring
          rw [hzero, norm_zero, sq, mul_zero] at hsq
          have h1 : 0 < (1 - t) ^ 2 + t ^ 2 := by nlinarith
          have h2 : 0 ≤ 2 * (1 - t) * t * inner ℝ (hEmbed hn x) (hEmbed hn y) := by
            have : 0 ≤ (1 - t) * t := mul_nonneg (by linarith) ht0
            nlinarith
          linarith
        have hlt_pi : sphereDist (hEmbed hn x) (hEmbed hn y) < Real.pi := by
          refine sphereDist_lt_pi_of_ne_neg (hEmbed_norm hn x) (hEmbed_norm hn y) fun heq => ?_
          rw [heq, inner_neg_left, real_inner_self_eq_norm_sq, hEmbed_norm hn y] at hinner_nn
          norm_num at hinner_nn
        set q := (‖w‖)⁻¹ • w
        have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
        have hq_norm : ‖q‖ = 1 := by
          dsimp [q]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwn_pos),
              inv_mul_cancel₀ (ne_of_gt hwn_pos)]
        have hq_sum : ∑ i, q.ofLp i = 0 := by
          simp only [q, w, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              hEmbed_sum hn x, hEmbed_sum hn y]
          ring
        have hw01 : w.ofLp ⟨0, by omega⟩ = w.ofLp ⟨1, by omega⟩ := by
          simp only [w, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, t]
          have hne : dx + dy ≠ 0 := ne_of_gt hsum_pos
          dsimp [dx, dy] at hne ⊢
          field_simp [hne]
          ring
        have hq01 : q.ofLp ⟨0, by omega⟩ = q.ofLp ⟨1, by omega⟩ := by
          simp only [q, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hw01]
        rcases punctured_comb_has_large_coord hn h (a := (‖w‖)⁻¹ * (1 - t)) (b := (‖w‖)⁻¹ * t)
            (mul_nonneg (inv_nonneg.mpr (le_of_lt hwn_pos)) (by linarith))
            (mul_nonneg (inv_nonneg.mpr (le_of_lt hwn_pos)) ht0) with ⟨j, hj2, hjle⟩
        have hq_eq_comb : q = ((‖w‖)⁻¹ * (1 - t)) • hEmbed hn x + ((‖w‖)⁻¹ * t) • hEmbed hn y := by
          simp [q, w, smul_add, smul_smul]
        rw [← hq_eq_comb, hq01, min_self] at hjle
        have hadd := sphereDist_add_of_nonneg_comb (hEmbed_norm hn x) (hEmbed_norm hn y) hq_norm hlt_pi
          (mul_nonneg (inv_nonneg.mpr (le_of_lt hwn_pos)) (by linarith))
          (mul_nonneg (inv_nonneg.mpr (le_of_lt hwn_pos)) ht0) hq_eq_comb
        refine ⟨q, hq_norm, hq_sum, hq01, ⟨j, hj2, by linarith⟩, ?_⟩
        rw [chainLength_cons, simplexDist_punctured hn h, ← hadd]
        have htri := sphereDist_triangle hq_norm (hEmbed_norm hn y) (hEmbed_norm hn z)
        have hc_le := sphereDist_le_chain_length_punctured hn c
        linarith
    · -- Crossing occurs later in `c`
      push Not at hy
      rcases ih (le_of_lt hy) hb with ⟨q, hq_norm, hq_sum, hq01, hj, hlen⟩
      refine ⟨q, hq_norm, hq_sum, hq01, hj, ?_⟩
      rw [chainLength_cons, simplexDist_punctured hn h]
      have htri := sphereDist_triangle (hEmbed_norm hn x) (hEmbed_norm hn y) hq_norm
      linarith

/-! ## Part 9: Disproving `IsCAT1 (puncturedComplex n hn)` for all `n ≥ 2` -/

/-- Build a vertex realization in `puncturedComplex n hn` from `v : HType n hn`. -/
noncomputable def mkHVertex {n : ℕ} (hn : 2 ≤ n) (v : HType n hn) :
    Realization (puncturedComplex n hn) where
  coord w := if w = equivH n hn v then 1 else 0
  nonneg w := by split_ifs <;> norm_num
  support_mem := by
    have hsupp : (Finset.univ.filter fun w => (if w = equivH n hn v then (1 : ℝ) else 0) ≠ 0) =
        {equivH n hn v} := by
      ext w; simp
    rw [hsupp]
    exact (puncturedComplex n hn).singleton_mem _
  norm_eq_one := by
    rw [Finset.sum_eq_single (equivH n hn v)]
    · simp [coxeterVertex_norm]
    · intro w _ hw; simp [hw]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma hEmbed_mkHVertex {n : ℕ} (hn : 2 ≤ n) (v : HType n hn) :
    hEmbed hn (mkHVertex hn v) = vertVec v.val := by
  unfold hEmbed geomEmbed hIncReal mkHVertex
  dsimp only
  rw [Finset.sum_eq_single (hInc hn (equivH n hn v))]
  · have hex : ∃ u, hInc hn u = hInc hn (equivH n hn v) := ⟨equivH n hn v, rfl⟩
    rw [dif_pos hex, hInc_injective hn hex.choose_spec, if_pos rfl, one_smul,
        hInc_equivH, Equiv.symm_apply_apply]
  · intro w _ hwne
    split_ifs with hex hEq
    · exfalso; exact hwne (by rw [← hex.choose_spec, hEq])
    · exact zero_smul ℝ _
    · exact zero_smul ℝ _
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Unit-speed geodesic along an edge `{u, v}` of `puncturedComplex n hn` of length `L ∈ (0, π)`. -/
noncomputable def mkHEdgePoint {n : ℕ} (hn : 2 ≤ n) (u v : HType n hn)
    (hsub : u.val.val ⊆ v.val.val) (L : ℝ) (hL0 : 0 < L) (hLpi : L < Real.pi)
    (hdist : sphereDist (vertVec u.val) (vertVec v.val) = L)
    (t : ℝ) (ht0 : 0 ≤ t) (htL : t ≤ L) :
    Realization (puncturedComplex n hn) where
  coord w :=
    if w = equivH n hn u then Real.sin (L - t) / Real.sin L
    else if w = equivH n hn v then Real.sin t / Real.sin L
    else 0
  nonneg w := by
    have hsinL : 0 < Real.sin L := Real.sin_pos_of_pos_of_lt_pi hL0 hLpi
    split_ifs
    · exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) (le_of_lt hsinL)
    · exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith)) (le_of_lt hsinL)
    · exact le_refl 0
  support_mem := by
    have huv_ne : u ≠ v := fun heq => by
      subst heq
      have h1 : sphereDist (vertVec u.val) (vertVec u.val) = 0 := by
        have := hEmbed_norm hn (mkHVertex hn u)
        rw [hEmbed_mkHVertex] at this
        exact sphereDist_self this
      linarith
    have hpair_mem : ({equivH n hn u, equivH n hn v} : Finset _) ∈
        (puncturedComplex n hn).simplices := by
      rw [puncturedComplex_mem_iff, Finset.image_insert, Finset.image_singleton,
          coxeterComplex_mem_iff]
      refine ⟨Finset.insert_nonempty _ _, fun a ha b hb => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp only [hInc_equivH, Equiv.symm_apply_apply]
      · exact Or.inl (Finset.Subset.refl _)
      · exact Or.inl hsub
      · exact Or.inr hsub
      · exact Or.inl (Finset.Subset.refl _)
    have hsupp_sub : (Finset.univ.filter fun w =>
        (if w = equivH n hn u then Real.sin (L - t) / Real.sin L
         else if w = equivH n hn v then Real.sin t / Real.sin L else 0) ≠ 0) ⊆
        {equivH n hn u, equivH n hn v} := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot; push Not at hnot
      simp [hnot.1, hnot.2] at hw
    have hsupp_ne : (Finset.univ.filter fun w =>
        (if w = equivH n hn u then Real.sin (L - t) / Real.sin L
         else if w = equivH n hn v then Real.sin t / Real.sin L else 0) ≠ 0).Nonempty := by
      have hsinL : Real.sin L ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hL0 hLpi)
      by_cases ht_eq : t = 0
      · refine ⟨equivH n hn u, ?_⟩
        simp [ht_eq, hsinL]
      · refine ⟨equivH n hn v, ?_⟩
        have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
        have hne : equivH n hn v ≠ equivH n hn u := fun h =>
          huv_ne ((equivH n hn).injective h).symm
        have hsint : Real.sin t ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi htpos (by linarith))
        simp [hne, div_ne_zero hsint hsinL]
    exact (puncturedComplex n hn).down_closed hpair_mem hsupp_sub hsupp_ne
  norm_eq_one := by
    have huv_ne : u ≠ v := fun heq => by
      subst heq
      have h1 := hEmbed_norm hn (mkHVertex hn u)
      rw [hEmbed_mkHVertex] at h1
      linarith [sphereDist_self h1]
    have hne : equivH n hn u ≠ equivH n hn v := fun h => huv_ne ((equivH n hn).injective h)
    -- The pair `{u, v}` lies in a chamber `π` of `coxeterComplex n`!
    have hpair_mem : ({hInc hn (equivH n hn u), hInc hn (equivH n hn v)} : Finset _) ∈
        (coxeterComplex n).simplices := by
      rw [coxeterComplex_mem_iff]
      refine ⟨Finset.insert_nonempty _ _, fun a ha b hb => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp only [hInc_equivH, Equiv.symm_apply_apply]
      · exact Or.inl (Finset.Subset.refl _)
      · exact Or.inl hsub
      · exact Or.inr hsub
      · exact Or.inl (Finset.Subset.refl _)
    rcases exists_chamber_containing hpair_mem with ⟨π, hπ⟩
    have hsum : ∑ w : Fin (puncturedComplex n hn).numVertices,
        (if w = equivH n hn u then Real.sin (L - t) / Real.sin L
         else if w = equivH n hn v then Real.sin t / Real.sin L else 0) •
          coxeterVertex n ((puncturedComplex n hn).color w) =
        (Real.sin (L - t) / Real.sin L) • coxeterVertex n ((puncturedComplex n hn).color (equivH n hn u)) +
        (Real.sin t / Real.sin L) • coxeterVertex n ((puncturedComplex n hn).color (equivH n hn v)) := by
      rw [← Finset.sum_subset (Finset.subset_univ {equivH n hn u, equivH n hn v})]
      · rw [Finset.sum_pair hne]; simp [hne.symm]
      · intro w _ hw
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        rw [if_neg hw.1, if_neg hw.2, zero_smul]
    rw [hsum]
    have hvu : vertVec u.val = permAction π (coxeterVertex n ((puncturedComplex n hn).color (equivH n hn u))) := by
      have hm := hπ (Finset.mem_insert_self _ _)
      rcases Finset.mem_image.mp hm with ⟨c, _, hc⟩
      rw [hInc_equivH] at hc
      have hu_eq : u.val = initSeg π c := ((equivSigma n).injective hc).symm
      have hcol : (puncturedComplex n hn).color (equivH n hn u) = c := by
        rw [puncturedComplex_color_eq, hInc_equivH, hu_eq, coxeterComplex_color_initSeg]
      rw [hu_eq, hcol, vertVec_initSeg]
    have hvv : vertVec v.val = permAction π (coxeterVertex n ((puncturedComplex n hn).color (equivH n hn v))) := by
      have hm := hπ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rcases Finset.mem_image.mp hm with ⟨c, _, hc⟩
      rw [hInc_equivH] at hc
      have hv_eq : v.val = initSeg π c := ((equivSigma n).injective hc).symm
      have hcol : (puncturedComplex n hn).color (equivH n hn v) = c := by
        rw [puncturedComplex_color_eq, hInc_equivH, hv_eq, coxeterComplex_color_initSeg]
      rw [hv_eq, hcol, vertVec_initSeg]
    rw [← permAction_norm π, permAction_add, permAction_smul, permAction_smul, ← hvu, ← hvv]
    have hu_n : ‖vertVec u.val‖ = 1 := by rw [hvu, permAction_norm, coxeterVertex_norm]
    have hv_n : ‖vertVec v.val‖ = 1 := by rw [hvv, permAction_norm, coxeterVertex_norm]
    have hsl := slerp_norm hu_n hv_n hdist hLpi t
    unfold slerp at hsl
    rw [if_neg (ne_of_gt hL0)] at hsl
    exact hsl

lemma hEmbed_mkHEdgePoint {n : ℕ} (hn : 2 ≤ n) (u v : HType n hn)
    (hsub : u.val.val ⊆ v.val.val) (L : ℝ) (hL0 : 0 < L) (hLpi : L < Real.pi)
    (hdist : sphereDist (vertVec u.val) (vertVec v.val) = L)
    (t : ℝ) (ht0 : 0 ≤ t) (htL : t ≤ L) :
    hEmbed hn (mkHEdgePoint hn u v hsub L hL0 hLpi hdist t ht0 htL) =
      slerp (vertVec u.val) (vertVec v.val) L t := by
  have huv_ne : u ≠ v := fun heq => by
    subst heq
    have h1 := hEmbed_norm hn (mkHVertex hn u)
    rw [hEmbed_mkHVertex] at h1
    linarith [sphereDist_self h1]
  have hne : equivH n hn u ≠ equivH n hn v := fun h => huv_ne ((equivH n hn).injective h)
  unfold hEmbed geomEmbed hIncReal mkHEdgePoint slerp
  rw [if_neg (ne_of_gt hL0)]
  dsimp only
  have h1 : ∑ w ∈ ({hInc hn (equivH n hn u), hInc hn (equivH n hn v)} : Finset _),
      (if h : ∃ z, hInc hn z = w then
          (if h.choose = equivH n hn u then Real.sin (L - t) / Real.sin L
           else if h.choose = equivH n hn v then Real.sin t / Real.sin L else 0)
        else 0) • vertVec ((equivSigma n).symm w) =
      ∑ w : Fin (coxeterComplex n).numVertices,
      (if h : ∃ z, hInc hn z = w then
          (if h.choose = equivH n hn u then Real.sin (L - t) / Real.sin L
           else if h.choose = equivH n hn v then Real.sin t / Real.sin L else 0)
        else 0) • vertVec ((equivSigma n).symm w) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    split_ifs with hex h1 h2
    · exfalso; exact hw.1 (by rw [← hex.choose_spec, h1])
    · exfalso; exact hw.2 (by rw [← hex.choose_spec, h2])
    · exact zero_smul ℝ _
    · exact zero_smul ℝ _
  rw [← h1, Finset.sum_pair (fun h => hne (hInc_injective hn h))]
  have hex1 : ∃ z, hInc hn z = hInc hn (equivH n hn u) := ⟨equivH n hn u, rfl⟩
  have hex2 : ∃ z, hInc hn z = hInc hn (equivH n hn v) := ⟨equivH n hn v, rfl⟩
  rw [dif_pos hex1, dif_pos hex2, hInc_injective hn hex1.choose_spec,
      hInc_injective hn hex2.choose_spec, if_pos rfl, if_neg hne.symm, if_pos rfl,
      hInc_equivH, hInc_equivH, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Points on the equator of `S^2 ⊆ EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def mkS2 (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i =>
    if i = 0 then Real.cos θ else if i = 1 then Real.sin θ else 0

lemma mkS2_norm (θ : ℝ) : ‖mkS2 θ‖ = 1 := by
  have hsq : ‖mkS2 θ‖ ^ 2 = 1 := by
    rw [euclidean_norm_sq_eq, Fin.sum_univ_three]
    simp [mkS2, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (mkS2 θ)]

lemma mkS2_inner (θ₁ θ₂ : ℝ) : inner ℝ (mkS2 θ₁) (mkS2 θ₂) = Real.cos (θ₂ - θ₁) := by
  rw [euclidean_inner_eq, Fin.sum_univ_three]
  simp [mkS2, Real.cos_sub, mul_comm]

lemma mkS2_dist {θ₁ θ₂ : ℝ} (hle : |θ₂ - θ₁| ≤ Real.pi) :
    sphereDist (mkS2 θ₁) (mkS2 θ₂) = |θ₂ - θ₁| := by
  rw [sphereDist, mkS2_inner, ← Real.cos_abs, Real.arccos_cos (abs_nonneg _) hle]

set_option maxHeartbeats 800000 in
lemma puncturedComplex_not_isCAT1 {n : ℕ} (hn : 2 ≤ n) : ¬ IsCAT1 (puncturedComplex n hn) := by
  intro hcat
  -- Define the 4 vertices `x0 = {0}`, `x1 = {1}`, `y0 = {0, 1, 2}`, `y1 = {0, 1, 3}` in `H n`
  have h01 : (⟨0, by omega⟩ : Fin (n + 2)) ≠ ⟨1, by omega⟩ := by intro h; cases h
  have h02 : (⟨0, by omega⟩ : Fin (n + 2)) ≠ ⟨2, by omega⟩ := by intro h; cases h
  have h03 : (⟨0, by omega⟩ : Fin (n + 2)) ≠ ⟨3, by omega⟩ := by intro h; cases h
  have h12 : (⟨1, by omega⟩ : Fin (n + 2)) ≠ ⟨2, by omega⟩ := by intro h; cases h
  have h13 : (⟨1, by omega⟩ : Fin (n + 2)) ≠ ⟨3, by omega⟩ := by intro h; cases h
  have h23 : (⟨2, by omega⟩ : Fin (n + 2)) ≠ ⟨3, by omega⟩ := by intro h; cases h
  let S_x0 : VType n := ⟨{⟨0, by omega⟩}, Finset.singleton_nonempty _, fun h => by
    have hc := congrArg Finset.card h; rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hc; omega⟩
  let S_x1 : VType n := ⟨{⟨1, by omega⟩}, Finset.singleton_nonempty _, fun h => by
    have hc := congrArg Finset.card h; rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hc; omega⟩
  let S_y0 : VType n := ⟨{⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}, Finset.insert_nonempty _ _, fun h => by
    have hmem : (⟨3, by omega⟩ : Fin (n + 2)) ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset _) := by
      rw [h]; exact Finset.mem_univ _
    simp [h03.symm, h13.symm, h23.symm] at hmem⟩
  let S_y1 : VType n := ⟨{⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩}, Finset.insert_nonempty _ _, fun h => by
    have hmem : (⟨2, by omega⟩ : Fin (n + 2)) ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩} : Finset _) := by
      rw [h]; exact Finset.mem_univ _
    simp [h02.symm, h12.symm, h23] at hmem⟩
  have hbad_card : (badSet n hn).card = 2 := by simp [badSet, h01]
  let vx0 : HType n hn := ⟨S_x0, fun h => by
    have hc := congrArg Finset.card h; simp [S_x0, hbad_card] at hc⟩
  let vx1 : HType n hn := ⟨S_x1, fun h => by
    have hc := congrArg Finset.card h; simp [S_x1, hbad_card] at hc⟩
  let vy0 : HType n hn := ⟨S_y0, fun h => by
    have hc := congrArg Finset.card h
    have hy0c : S_y0.val.card = 3 := by simp [S_y0, h01, h02, h12]
    omega⟩
  let vy1 : HType n hn := ⟨S_y1, fun h => by
    have hc := congrArg Finset.card h
    have hy1c : S_y1.val.card = 3 := by simp [S_y1, h01, h03, h13]
    omega⟩
  let x0 := mkHVertex hn vx0
  let x1 := mkHVertex hn vx1
  let y0 := mkHVertex hn vy0
  let y1 := mkHVertex hn vy1
  -- Compute the edge length `cn = arccos √((n - 1) / (3 (n + 1)))`
  set r := Real.sqrt (((n - 1 : ℕ) : ℝ) / (3 * ((n + 1 : ℕ) : ℝ)))
  set cn := Real.arccos r
  have hr_pos : 0 < r := by
    apply Real.sqrt_pos.mpr
    have : 0 < n - 1 := by omega
    positivity
  have hr_lt1 : r < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one (by positivity)]
    have : n - 1 < 3 * (n + 1) := by omega
    exact_mod_cast this
  have hcn_pos : 0 < cn := by
    rcases lt_or_eq_of_le (Real.arccos_nonneg r) with h | h
    · exact h
    · exfalso
      have h1 := (Real.arccos_eq_zero).mp h.symm
      linarith
  have hcn_lt_half : cn < Real.pi / 2 := by
    have h1 := Real.arccos_lt_arccos (by norm_num) hr_pos (le_of_lt hr_lt1)
    rwa [Real.arccos_zero] at h1
  -- Helper: compute `sphereDist (vertVec {i}) (vertVec {0, 1, j}) = cn` for `i ∈ {0, 1}`, `j ∈ {2, 3}`
  have hedge_dist : ∀ (u v : VType n), u.val.card = 1 → v.val.card = 3 → u.val ⊆ v.val →
      sphereDist (vertVec u) (vertVec v) = cn := by
    intro u v huc hvc huv
    have hinner : inner ℝ (vertVec u) (vertVec v) = r := by
      rw [euclidean_inner_eq]
      set d₁ := Real.sqrt ((1 * (n + 1) * (n + 2) : ℕ) : ℝ)
      set d₂ := Real.sqrt ((3 * (n - 1) * (n + 2) : ℕ) : ℝ)
      have hm1 : n + 2 - 1 = n + 1 := by omega
      have hm2 : n + 2 - 3 = n - 1 := by omega
      have hterm : ∀ i : Fin (n + 2),
          (vertVec u).ofLp i * (vertVec v).ofLp i =
            ((if i ∈ u.val then ((n + 2 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) else 0) +
             (-(1 : ℝ)) * (if i ∈ v.val then ((n - 1 : ℕ) : ℝ) else -(3 : ℝ))) / (d₁ * d₂) := by
        intro i
        simp only [vertVec_apply, huc, hvc, hm1, hm2]
        by_cases hiu : i ∈ u.val
        · have hiv : i ∈ v.val := huv hiu
          simp only [hiu, hiv, ↓reduceIte]
          have hcast : ((n + 1 : ℕ) : ℝ) + 1 = ((n + 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : n + 1 + 1 = n + 2)
          have h1 : ((n + 1 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) =
              ((n + 2 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) + (-(1 : ℝ)) * ((n - 1 : ℕ) : ℝ) := by nlinarith
          rw [div_mul_div_comm, h1]
        · by_cases hiv : i ∈ v.val
          · simp only [hiu, hiv, ↓reduceIte, zero_add, div_mul_div_comm]
            ring
          · simp only [hiu, hiv, ↓reduceIte, zero_add, div_mul_div_comm]
            ring
      simp_rw [hterm]
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsum_v : ∑ i : Fin (n + 2), (if i ∈ v.val then ((n - 1 : ℕ) : ℝ) else -(3 : ℝ)) = 0 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ v.val)]
        have h1 : Finset.univ.filter (fun i => i ∈ v.val) = v.val := by ext i; simp
        have h2 : (Finset.univ.filter (fun i => i ∉ v.val)).card = n - 1 := by
          have htot := Finset.sum_filter_add_sum_filter_not
            (s := (Finset.univ : Finset (Fin (n + 2))))
            (p := fun i => i ∈ v.val) (f := fun _ => (1 : ℕ))
          simp only [Finset.sum_const, smul_eq_mul, mul_one, h1, hvc, Finset.card_univ,
            Fintype.card_fin] at htot
          omega
        have hs1 : ∑ i ∈ Finset.univ.filter (fun i => i ∈ v.val),
            (if i ∈ v.val then ((n - 1 : ℕ) : ℝ) else -(3 : ℝ)) =
            (3 : ℝ) * ((n - 1 : ℕ) : ℝ) := by
          calc ∑ i ∈ Finset.univ.filter (fun i => i ∈ v.val),
                (if i ∈ v.val then ((n - 1 : ℕ) : ℝ) else -(3 : ℝ))
              = ∑ _i ∈ Finset.univ.filter (fun i => i ∈ v.val), ((n - 1 : ℕ) : ℝ) :=
                Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
            _ = (3 : ℝ) * ((n - 1 : ℕ) : ℝ) := by
                rw [Finset.sum_const, h1, hvc, nsmul_eq_mul]; norm_num
        have hs2 : ∑ i ∈ Finset.univ.filter (fun i => i ∉ v.val),
            (if i ∈ v.val then ((n - 1 : ℕ) : ℝ) else -(3 : ℝ)) =
            ((n - 1 : ℕ) : ℝ) * (-(3 : ℝ)) := by
          calc ∑ i ∈ Finset.univ.filter (fun i => i ∉ v.val),
                (if i ∈ v.val then ((n - 1 : ℕ) : ℝ) else -(3 : ℝ))
              = ∑ _i ∈ Finset.univ.filter (fun i => i ∉ v.val), (-(3 : ℝ)) :=
                Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
            _ = ((n - 1 : ℕ) : ℝ) * (-(3 : ℝ)) := by
                rw [Finset.sum_const, h2, nsmul_eq_mul]
        rw [hs1, hs2]; ring
      rw [hsum_v, mul_zero, add_zero]
      have hsum_u : ∑ i : Fin (n + 2), (if i ∈ u.val then ((n + 2 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) else 0) =
          ((n + 2 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) := by
        rw [← Finset.sum_filter, show Finset.univ.filter (fun i => i ∈ u.val) = u.val by ext i; simp,
            Finset.sum_const, huc, one_smul]
      rw [hsum_u]
      -- Show `((n + 2) * (n - 1)) / (d₁ * d₂) = √((n - 1) / (3 * (n + 1)))`
      have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
        have : 0 < n - 1 := by omega
        exact_mod_cast this
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hn2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      have hd1_sq : d₁ ^ 2 = ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) := by
        rw [Real.sq_sqrt (by positivity)]; push_cast; ring
      have hd2_sq : d₂ ^ 2 = 3 * ((n - 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) := by
        rw [Real.sq_sqrt (by positivity)]; push_cast; ring
      have hd1_pos : 0 < d₁ := Real.sqrt_pos.mpr (by positivity)
      have hd2_pos : 0 < d₂ := Real.sqrt_pos.mpr (by
        have : 0 < 3 * (n - 1) * (n + 2) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
        exact_mod_cast this)
      have hlhs_pos : 0 ≤ ((n + 2 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) / (d₁ * d₂) := by positivity
      rw [← Real.sqrt_sq hlhs_pos]
      congr 1
      rw [div_pow, mul_pow, mul_pow, hd1_sq, hd2_sq]
      field_simp [ne_of_gt hn1_pos, ne_of_gt hn2_pos, ne_of_gt hnm1_pos]
    rw [sphereDist, hinner]
  have hx0_c : S_x0.val.card = 1 := Finset.card_singleton _
  have hx1_c : S_x1.val.card = 1 := Finset.card_singleton _
  have hy0_c : S_y0.val.card = 3 := by simp [S_y0, h01, h02, h12]
  have hy1_c : S_y1.val.card = 3 := by simp [S_y1, h01, h03, h13]
  have hsub_00 : vx0.val.val ⊆ vy0.val.val := by intro i hi; simp [vx0, vy0, S_x0, S_y0] at hi ⊢; left; exact hi
  have hsub_10 : vx1.val.val ⊆ vy0.val.val := by intro i hi; simp [vx1, vy0, S_x1, S_y0] at hi ⊢; right; left; exact hi
  have hsub_01 : vx0.val.val ⊆ vy1.val.val := by intro i hi; simp [vx0, vy1, S_x0, S_y1] at hi ⊢; left; exact hi
  have hsub_11 : vx1.val.val ⊆ vy1.val.val := by intro i hi; simp [vx1, vy1, S_x1, S_y1] at hi ⊢; right; left; exact hi
  have hd_00 : sphereDist (vertVec vx0.val) (vertVec vy0.val) = cn := hedge_dist S_x0 S_y0 hx0_c hy0_c hsub_00
  have hd_10 : sphereDist (vertVec vx1.val) (vertVec vy0.val) = cn := hedge_dist S_x1 S_y0 hx1_c hy0_c hsub_10
  have hd_01 : sphereDist (vertVec vx0.val) (vertVec vy1.val) = cn := hedge_dist S_x0 S_y1 hx0_c hy1_c hsub_01
  have hd_11 : sphereDist (vertVec vx1.val) (vertVec vy1.val) = cn := hedge_dist S_x1 S_y1 hx1_c hy1_c hsub_11
  -- Lower bound: `ENNReal.ofReal (2 * cn) ≤ psEDist (puncturedComplex n hn) x0 x1`
  have hlb_x0_x1 : ENNReal.ofReal (2 * cn) ≤ psEDist (puncturedComplex n hn) x0 x1 := by
    refine le_iInf fun c => ENNReal.ofReal_le_ofReal ?_
    have ha : (hEmbed hn x0).ofLp ⟨1, by omega⟩ ≤ (hEmbed hn x0).ofLp ⟨0, by omega⟩ := by
      dsimp only [x0]
      rw [hEmbed_mkHVertex]
      simp only [vertVec_apply, vx0, S_x0, Finset.mem_singleton, ↓reduceIte, h01.symm]
      exact le_trans
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Real.sqrt_nonneg _))
        (div_nonneg (by positivity) (Real.sqrt_nonneg _))
    have hb : (hEmbed hn x1).ofLp ⟨0, by omega⟩ ≤ (hEmbed hn x1).ofLp ⟨1, by omega⟩ := by
      dsimp only [x1]
      rw [hEmbed_mkHVertex]
      simp only [vertVec_apply, vx1, S_x1, Finset.mem_singleton, ↓reduceIte, h01]
      exact le_trans
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Real.sqrt_nonneg _))
        (div_nonneg (by positivity) (Real.sqrt_nonneg _))
    rcases chain_crossing_punctured hn c ha hb with ⟨q, hq_norm, hq_sum, hq01, ⟨j, hj2, hqj⟩, hlen⟩
    have hi0 := inner_le_cos_cn hn q hq_norm hq_sum hq01 hj2 hqj ⟨0, by omega⟩ (Or.inl rfl)
    have hi1 := inner_le_cos_cn hn q hq_norm hq_sum hq01 hj2 hqj ⟨1, by omega⟩ (Or.inr rfl)
    have hd0 : cn ≤ sphereDist (hEmbed hn x0) q := by
      rw [hEmbed_mkHVertex]
      exact Real.arccos_le_arccos hi0
    have hd1 : cn ≤ sphereDist q (hEmbed hn x1) := by
      rw [sphereDist_comm, hEmbed_mkHVertex]
      exact Real.arccos_le_arccos hi1
    linarith
  -- Construct the two unit-speed geodesics `γ₁` (through `y0`) and `γ₂` (through `y1`) from `x0` to `x1`!
  have hmk_geod : ∀ (vy : HType n hn) (hsub0 : vx0.val.val ⊆ vy.val.val) (hsub1 : vx1.val.val ⊆ vy.val.val)
      (hd0 : sphereDist (vertVec vx0.val) (vertVec vy.val) = cn)
      (hd1 : sphereDist (vertVec vx1.val) (vertVec vy.val) = cn),
      ∃ γ : ℝ → Realization (puncturedComplex n hn),
        IsGeodesic (puncturedComplex n hn) (2 * cn) x0 x1 γ ∧ γ cn = mkHVertex hn vy := by
    intro vy hsub0 hsub1 hd0 hd1
    have hcn_lt_pi : cn < Real.pi := by linarith
    let γ : ℝ → Realization (puncturedComplex n hn) := fun t =>
      if ht : 0 ≤ t ∧ t ≤ cn then
        mkHEdgePoint hn vx0 vy hsub0 cn hcn_pos hcn_lt_pi hd0 t ht.1 ht.2
      else if ht2 : cn ≤ t ∧ t ≤ 2 * cn then
        mkHEdgePoint hn vx1 vy hsub1 cn hcn_pos hcn_lt_pi hd1 (2 * cn - t) (by linarith) (by linarith)
      else x0
    have hγ_emb_left : ∀ t (h0 : 0 ≤ t) (h1 : t ≤ cn),
        hEmbed hn (γ t) = slerp (vertVec vx0.val) (vertVec vy.val) cn t := by
      intro t h0 h1
      simp only [γ, dif_pos (And.intro h0 h1)]
      exact hEmbed_mkHEdgePoint hn vx0 vy hsub0 cn hcn_pos hcn_lt_pi hd0 t h0 h1
    have hγ_emb_right : ∀ t (h0 : cn ≤ t) (h1 : t ≤ 2 * cn),
        hEmbed hn (γ t) = slerp (vertVec vx1.val) (vertVec vy.val) cn (2 * cn - t) := by
      intro t h0 h1
      by_cases hteq : t = cn
      · subst hteq
        rw [hγ_emb_left cn (le_of_lt hcn_pos) (le_refl cn),
            show 2 * cn - cn = cn by ring]
        have hu0 : ‖vertVec vx0.val‖ = 1 := by rw [← hEmbed_mkHVertex hn vx0]; exact hEmbed_norm hn x0
        have hu1 : ‖vertVec vx1.val‖ = 1 := by rw [← hEmbed_mkHVertex hn vx1]; exact hEmbed_norm hn x1
        have hvy_n : ‖vertVec vy.val‖ = 1 := by rw [← hEmbed_mkHVertex hn vy]; exact hEmbed_norm hn (mkHVertex hn vy)
        rw [slerp_end hu0 hvy_n hd0 hcn_lt_pi, slerp_end hu1 hvy_n hd1 hcn_lt_pi]
      · have hnot : ¬ (0 ≤ t ∧ t ≤ cn) := fun h => hteq (le_antisymm h.2 h0)
        simp only [γ, dif_neg hnot, dif_pos (And.intro h0 h1)]
        exact hEmbed_mkHEdgePoint hn vx1 vy hsub1 cn hcn_pos hcn_lt_pi hd1 (2 * cn - t) (by linarith) (by linarith)
    have hγ0 : γ 0 = x0 := by
      apply realization_ext; ext w
      dsimp only [γ]
      rw [dif_pos (And.intro (le_refl 0) (le_of_lt hcn_pos))]
      dsimp only [mkHEdgePoint, x0, mkHVertex]
      have hsin : Real.sin cn ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hcn_pos hcn_lt_pi)
      simp only [sub_zero, Real.sin_zero, zero_div, div_self hsin]
      split_ifs <;> rfl
    have hγ_mid : γ cn = mkHVertex hn vy := by
      apply realization_ext; ext w
      dsimp only [γ]
      rw [dif_pos (And.intro (le_of_lt hcn_pos) (le_refl cn))]
      dsimp only [mkHEdgePoint, mkHVertex]
      have hne : vx0 ≠ vy := fun h => by
        have hvy_n : ‖vertVec vy.val‖ = 1 := by rw [← hEmbed_mkHVertex hn vy]; exact hEmbed_norm hn (mkHVertex hn vy)
        rw [h] at hd0; linarith [sphereDist_self hvy_n]
      have hne_eq : equivH n hn vx0 ≠ equivH n hn vy := fun h => hne ((equivH n hn).injective h)
      have hsin : Real.sin cn ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hcn_pos hcn_lt_pi)
      simp only [sub_self, Real.sin_zero, zero_div, div_self hsin]
      split_ifs with h1' h2'
      · exfalso; exact hne_eq (h1'.symm.trans h2')
      · rfl
      · rfl
      · rfl
    have hγ_end : γ (2 * cn) = x1 := by
      apply realization_ext; ext w
      have hnot : ¬ (0 ≤ 2 * cn ∧ 2 * cn ≤ cn) := fun h => by linarith
      dsimp only [γ]
      rw [dif_neg hnot, dif_pos (And.intro (by linarith : cn ≤ 2 * cn) (le_refl (2 * cn)))]
      dsimp only [mkHEdgePoint, x1, mkHVertex]
      have hsin : Real.sin cn ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hcn_pos hcn_lt_pi)
      simp only [sub_self, sub_zero, Real.sin_zero, zero_div, div_self hsin]
      split_ifs <;> rfl
    -- Helper: any two points on the same half of `γ` satisfy `SameSimplex`!
    have hsame_left : ∀ s t (hs0 : 0 ≤ s) (hs1 : s ≤ cn) (ht0 : 0 ≤ t) (ht1 : t ≤ cn),
        SameSimplex (puncturedComplex n hn) (γ s) (γ t) := by
      intro s t hs0 hs1 ht0 ht1
      have hpair_mem : ({equivH n hn vx0, equivH n hn vy} : Finset _) ∈
          (puncturedComplex n hn).simplices := by
        rw [puncturedComplex_mem_iff, Finset.image_insert, Finset.image_singleton,
            coxeterComplex_mem_iff]
        refine ⟨Finset.insert_nonempty _ _, fun a ha b hb => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          simp only [hInc_equivH, Equiv.symm_apply_apply]
        · exact Or.inl (Finset.Subset.refl _)
        · exact Or.inl hsub0
        · exact Or.inr hsub0
        · exact Or.inl (Finset.Subset.refl _)
      have hsub_pt : ∀ r (hr0 : 0 ≤ r) (hr1 : r ≤ cn),
          (Finset.univ.filter fun w => (γ r).coord w ≠ 0) ⊆ {equivH n hn vx0, equivH n hn vy} := by
        intro r hr0 hr1 w hw
        simp only [γ, dif_pos (And.intro hr0 hr1), mkHEdgePoint, Finset.mem_filter,
          Finset.mem_univ, true_and] at hw
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hnot; push Not at hnot; simp [hnot.1, hnot.2] at hw
      exact (puncturedComplex n hn).down_closed hpair_mem
        (Finset.union_subset (hsub_pt s hs0 hs1) (hsub_pt t ht0 ht1))
        (Finset.Nonempty.mono Finset.subset_union_left ((puncturedComplex n hn).nonempty_of_mem (γ s).support_mem))
    have hsame_right : ∀ s t (hs0 : cn ≤ s) (hs1 : s ≤ 2 * cn) (ht0 : cn ≤ t) (ht1 : t ≤ 2 * cn),
        SameSimplex (puncturedComplex n hn) (γ s) (γ t) := by
      intro s t hs0 hs1 ht0 ht1
      have hpair_mem : ({equivH n hn vx1, equivH n hn vy} : Finset _) ∈
          (puncturedComplex n hn).simplices := by
        rw [puncturedComplex_mem_iff, Finset.image_insert, Finset.image_singleton,
            coxeterComplex_mem_iff]
        refine ⟨Finset.insert_nonempty _ _, fun a ha b hb => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          simp only [hInc_equivH, Equiv.symm_apply_apply]
        · exact Or.inl (Finset.Subset.refl _)
        · exact Or.inl hsub1
        · exact Or.inr hsub1
        · exact Or.inl (Finset.Subset.refl _)
      have hsub_pt : ∀ r (hr0 : cn ≤ r) (hr1 : r ≤ 2 * cn),
          (Finset.univ.filter fun w => (γ r).coord w ≠ 0) ⊆ {equivH n hn vx1, equivH n hn vy} := by
        intro r hr0 hr1 w hw
        by_cases hreq : r = cn
        · subst hreq
          rw [hγ_mid] at hw
          simp only [mkHVertex, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_contra hnot; push Not at hnot; simp [hnot.2] at hw
        · have hnot : ¬ (0 ≤ r ∧ r ≤ cn) := fun h => hreq (le_antisymm h.2 hr0)
          simp only [γ, dif_neg hnot, dif_pos (And.intro hr0 hr1), mkHEdgePoint,
            Finset.mem_filter, Finset.mem_univ, true_and] at hw
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_contra hnot2; push Not at hnot2; simp [hnot2.1, hnot2.2] at hw
      exact (puncturedComplex n hn).down_closed hpair_mem
        (Finset.union_subset (hsub_pt s hs0 hs1) (hsub_pt t ht0 ht1))
        (Finset.Nonempty.mono Finset.subset_union_left ((puncturedComplex n hn).nonempty_of_mem (γ s).support_mem))
    -- Upper bound `psEDist (γ s) (γ t) ≤ |t - s|` for `0 ≤ s ≤ t ≤ 2 * cn`
    have hub : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 2 * cn →
        psEDist (puncturedComplex n hn) (γ s) (γ t) ≤ ENNReal.ofReal (t - s) := by
      intro s t hs0 hst ht2
      have hu0 : ‖vertVec vx0.val‖ = 1 := by rw [← hEmbed_mkHVertex hn vx0]; exact hEmbed_norm hn x0
      have hu1 : ‖vertVec vx1.val‖ = 1 := by rw [← hEmbed_mkHVertex hn vx1]; exact hEmbed_norm hn x1
      have hvy_n : ‖vertVec vy.val‖ = 1 := by rw [← hEmbed_mkHVertex hn vy]; exact hEmbed_norm hn (mkHVertex hn vy)
      by_cases ht_le : t ≤ cn
      · have hs_le : s ≤ cn := le_trans hst ht_le
        have hsame := hsame_left s t hs0 hs_le (le_trans hs0 hst) ht_le
        have hlen : (Chain.cons hsame (Chain.nil (γ t))).length = t - s := by
          rw [chainLength_cons, chainLength_nil, add_zero, simplexDist_punctured hn hsame,
              hγ_emb_left s hs0 hs_le, hγ_emb_left t (le_trans hs0 hst) ht_le,
              slerp_sphereDist hu0 hvy_n hd0 hcn_lt_pi hs0 hs_le (le_trans hs0 hst) ht_le,
              abs_of_nonneg (sub_nonneg.mpr hst)]
        rw [← hlen]; exact psEDist_le_chain _
      · push Not at ht_le
        by_cases hs_ge : cn ≤ s
        · have hsame := hsame_right s t hs_ge (le_trans hst ht2) (le_of_lt ht_le) ht2
          have hlen : (Chain.cons hsame (Chain.nil (γ t))).length = t - s := by
            rw [chainLength_cons, chainLength_nil, add_zero, simplexDist_punctured hn hsame,
                hγ_emb_right s hs_ge (le_trans hst ht2), hγ_emb_right t (le_of_lt ht_le) ht2,
                slerp_sphereDist hu1 hvy_n hd1 hcn_lt_pi (by linarith) (by linarith) (by linarith) (by linarith)]
            rw [show (2 * cn - t) - (2 * cn - s) = -(t - s) by ring, abs_neg,
                abs_of_nonneg (sub_nonneg.mpr hst)]
          rw [← hlen]; exact psEDist_le_chain _
        · push Not at hs_ge
          have h1 := hsame_left s cn hs0 (le_of_lt hs_ge) (le_of_lt hcn_pos) (le_refl cn)
          have h2 := hsame_right cn t (le_refl cn) (by linarith) (le_of_lt ht_le) ht2
          have hlen : (Chain.cons h1 (Chain.cons h2 (Chain.nil (γ t)))).length = t - s := by
            have hd_1 : sphereDist (hEmbed hn (γ s)) (hEmbed hn (γ cn)) = cn - s := by
              rw [hγ_emb_left s hs0 (le_of_lt hs_ge), hγ_emb_left cn (le_of_lt hcn_pos) (le_refl cn),
                  slerp_sphereDist hu0 hvy_n hd0 hcn_lt_pi hs0 (le_of_lt hs_ge) (le_of_lt hcn_pos) (le_refl cn),
                  abs_of_nonneg (by linarith)]
            have hd_2 : sphereDist (hEmbed hn (γ cn)) (hEmbed hn (γ t)) = t - cn := by
              rw [hγ_emb_right cn (le_refl cn) (by linarith), hγ_emb_right t (le_of_lt ht_le) ht2,
                  slerp_sphereDist hu1 hvy_n hd1 hcn_lt_pi (by linarith) (by linarith) (by linarith) (by linarith),
                  show (2 * cn - t) - (2 * cn - cn) = -(t - cn) by ring, abs_neg,
                  abs_of_nonneg (by linarith)]
            rw [chainLength_cons, chainLength_cons, chainLength_nil, add_zero,
                simplexDist_punctured hn h1, simplexDist_punctured hn h2, hd_1, hd_2]
            ring
          rw [← hlen]; exact psEDist_le_chain _
    -- Exact equality via triangle inequality against `hlb_x0_x1`!
    refine ⟨γ, ⟨by linarith, hγ0, hγ_end, ?_⟩, hγ_mid⟩
    intro s t hs0 hs2 ht0 ht2
    have hordered : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 2 * cn →
        psEDist (puncturedComplex n hn) (γ a) (γ b) = ENNReal.ofReal (b - a) := by
      intro a b ha0 hab hb2
      apply le_antisymm (hub a b ha0 hab hb2)
      have htri : psEDist (puncturedComplex n hn) x0 x1 ≤
          psEDist (puncturedComplex n hn) (γ 0) (γ a) +
          psEDist (puncturedComplex n hn) (γ a) (γ b) +
          psEDist (puncturedComplex n hn) (γ b) (γ (2 * cn)) := by
        rw [hγ0, hγ_end]
        exact le_trans (psEDist_triangle _ x0 (γ b) x1)
          (add_le_add (psEDist_triangle _ x0 (γ a) (γ b)) (le_refl _))
      have h0a := hub 0 a (le_refl 0) ha0 (le_trans hab hb2)
      have hb1 := hub b (2 * cn) (le_trans ha0 hab) hb2 (le_refl (2 * cn))
      rw [sub_zero] at h0a
      have hsum_le : ENNReal.ofReal (2 * cn) ≤
          ENNReal.ofReal a + psEDist (puncturedComplex n hn) (γ a) (γ b) +
          ENNReal.ofReal (2 * cn - b) :=
        le_trans hlb_x0_x1 (le_trans htri (add_le_add (add_le_add h0a (le_refl _)) hb1))
      have hrew : ENNReal.ofReal (2 * cn) =
          ENNReal.ofReal a + ENNReal.ofReal (b - a) + ENNReal.ofReal (2 * cn - b) := by
        rw [← ENNReal.ofReal_add ha0 (sub_nonneg.mpr hab),
            ← ENNReal.ofReal_add (by linarith) (sub_nonneg.mpr hb2)]
        congr 1; ring
      rw [hrew] at hsum_le
      have hfin1 : ENNReal.ofReal (2 * cn - b) ≠ ⊤ := ENNReal.ofReal_ne_top
      have hfin2 : ENNReal.ofReal a ≠ ⊤ := ENNReal.ofReal_ne_top
      have h1 := (ENNReal.add_le_add_iff_right hfin1).mp hsum_le
      exact (ENNReal.add_le_add_iff_left hfin2).mp h1
    rcases le_total s t with hst | hts
    · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
      exact hordered s t hs0 hst ht2
    · rw [psEDist_comm, show |t - s| = s - t by rw [abs_of_nonpos (sub_nonpos.mpr hts)]; ring]
      exact hordered t s ht0 hts hs2
  rcases hmk_geod vy0 hsub_00 hsub_10 hd_00 hd_10 with ⟨γ₁, hγ₁_geod, hγ₁_mid⟩
  rcases hmk_geod vy1 hsub_01 hsub_11 hd_01 hd_11 with ⟨γ₂, hγ₂_geod, hγ₂_mid⟩
  -- Reverse `γ₂` to get a geodesic `γrp` from `x1` to `x0`
  let γrp : ℝ → Realization (puncturedComplex n hn) := fun t => γ₂ (2 * cn - t)
  have hγrp_geod : IsGeodesic (puncturedComplex n hn) (2 * cn) x1 x0 γrp := by
    refine ⟨by linarith, ?_, ?_, ?_⟩
    · simp [γrp, hγ₂_geod.2.2.1]
    · simp [γrp, hγ₂_geod.2.1]
    · intro s t hs0 hs2 ht0 ht2
      dsimp [γrp]
      rw [hγ₂_geod.2.2.2 (2 * cn - s) (2 * cn - t) (by linarith) (by linarith) (by linarith) (by linarith)]
      congr 1
      rw [show (2 * cn - t) - (2 * cn - s) = -(t - s) by ring, abs_neg]
  have hγqr_geod : IsGeodesic (puncturedComplex n hn) 0 x1 x1 (fun _ => x1) := by
    refine ⟨le_refl 0, rfl, rfl, fun s t hs0 hsL ht0 htL => ?_⟩
    have hs : s = 0 := by linarith
    have ht : t = 0 := by linarith
    subst hs; subst ht
    simp [psEDist_self]
  -- Explicit comparison triangle on `S^2 ⊆ EuclideanSpace ℝ (Fin 3)`
  let p' := mkS2 0
  let q' := mkS2 (2 * cn)
  let γpq' : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => mkS2 t
  let γqr' : ℝ → EuclideanSpace ℝ (Fin 3) := fun _ => q'
  let γrp' : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => mkS2 (2 * cn - t)
  have hgpq' : IsSphereGeodesic (2 * cn) p' q' γpq' := by
    refine ⟨by linarith, rfl, rfl, fun t _ _ => mkS2_norm t, fun s t hs0 hs2 ht0 ht2 => ?_⟩
    exact mkS2_dist (by rw [abs_le]; constructor <;> linarith)
  have hgqr' : IsSphereGeodesic 0 q' q' γqr' := by
    refine ⟨le_refl 0, rfl, rfl, fun _ _ _ => mkS2_norm _, fun s t hs0 hsL ht0 htL => ?_⟩
    have hs : s = 0 := le_antisymm hsL hs0
    have ht : t = 0 := le_antisymm htL ht0
    subst hs; subst ht
    rw [sphereDist_self (mkS2_norm _)]
    simp
  have hgrp' : IsSphereGeodesic (2 * cn) q' p' γrp' := by
    refine ⟨by linarith, by simp [γrp', q'], by simp [γrp', p'],
      fun t _ _ => mkS2_norm _, fun s t hs0 hs2 ht0 ht2 => ?_⟩
    dsimp [γrp']
    rw [mkS2_dist (by rw [abs_le]; constructor <;> linarith)]
    rw [show (2 * cn - t) - (2 * cn - s) = -(t - s) by ring, abs_neg]
  -- Apply CAT(1) triangle comparison!
  have hcomp := hcat.2 x0 x1 x1 (2 * cn) 0 (2 * cn) γ₁ (fun _ => x1) γrp
    hγ₁_geod hγqr_geod hγrp_geod (by linarith)
    p' q' q' γpq' γqr' γrp' (mkS2_norm 0) (mkS2_norm _) (mkS2_norm _)
    hgpq' hgqr' hgrp'
  have hle0 := hcomp.2.2 cn cn (le_of_lt hcn_pos) (by linarith) (le_of_lt hcn_pos) (by linarith)
  have hγrp_mid : γrp cn = y1 := by
    simp [γrp, show 2 * cn - cn = cn by ring, hγ₂_mid, y1]
  have hγrp'_mid : γrp' cn = γpq' cn := by
    simp [γrp', γpq', show 2 * cn - cn = cn by ring]
  rw [hγrp_mid, hγ₁_mid, hγrp'_mid, sphereDist_self (mkS2_norm cn), ENNReal.ofReal_zero] at hle0
  -- Yet `hEmbed hn y1 ≠ hEmbed hn y0` (coordinate `2` has opposite signs!), so `psEDist y1 y0 > 0`!
  have hdist_le : ENNReal.ofReal (sphereDist (hEmbed hn y1) (hEmbed hn y0)) ≤
      psEDist (puncturedComplex n hn) y1 y0 :=
    le_iInf fun c => ENNReal.ofReal_le_ofReal (sphereDist_le_chain_length_punctured hn c)
  have hne_y : hEmbed hn y1 ≠ hEmbed hn y0 := by
    intro heq
    have hc2 := congrArg (fun v => v.ofLp ⟨2, by omega⟩) heq
    dsimp only [y1, y0] at hc2
    rw [hEmbed_mkHVertex, hEmbed_mkHVertex] at hc2
    simp only [vertVec_apply, vy1, vy0, S_y1, S_y0, hy1_c, hy0_c] at hc2
    have h2_in : (⟨2, by omega⟩ : Fin (n + 2)) ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset _) := by simp
    have h2_out : (⟨2, by omega⟩ : Fin (n + 2)) ∉ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩} : Finset _) := by
      simp [h02.symm, h12.symm, h23]
    simp only [h2_in, h2_out, ↓reduceIte] at hc2
    have hden_pos : 0 < Real.sqrt ((3 * (n + 2 - 3) * (n + 2) : ℕ) : ℝ) := by
      apply Real.sqrt_pos.mpr
      have h3pos : 0 < n + 2 - 3 := by omega
      have hprod : 0 < 3 * (n + 2 - 3) * (n + 2) :=
        Nat.mul_pos (Nat.mul_pos (by decide) h3pos) (by omega)
      exact Nat.cast_pos.mpr hprod
    have hneg : -(3 : ℝ) / Real.sqrt ((3 * (n + 2 - 3) * (n + 2) : ℕ) : ℝ) < 0 :=
      div_neg_of_neg_of_pos (by norm_num) hden_pos
    have hpos : 0 < ((n + 2 - 3 : ℕ) : ℝ) / Real.sqrt ((3 * (n + 2 - 3) * (n + 2) : ℕ) : ℝ) := by
      apply div_pos _ hden_pos
      have h3pos : 0 < n + 2 - 3 := by omega
      exact Nat.cast_pos.mpr h3pos
    linarith
  have hpos_d : 0 < sphereDist (hEmbed hn y1) (hEmbed hn y0) :=
    sphereDist_pos_of_ne (hEmbed_norm hn y1) (hEmbed_norm hn y0) hne_y
  have hpos_ed : 0 < ENNReal.ofReal (sphereDist (hEmbed hn y1) (hEmbed hn y0)) :=
    ENNReal.ofReal_pos.mpr hpos_d
  have hle_zero := le_trans hdist_le hle0
  exact not_lt_of_ge hle_zero hpos_ed

/-! ## Part 10: Main theorem -/

lemma main_proof :
    ∀ n : ℕ, 2 ≤ n →
      ¬ ∃ (F : Set (FinColoredComplex n)),
        ∀ K : FinColoredComplex n, K.IsPure →
          (IsCAT1 K ↔ ∀ H ∈ F, ¬ HasInducedSubcomplex K H) := by
  intro n hn ⟨F, hF⟩
  have hSigma_cat : IsCAT1 (coxeterComplex n) := coxeterComplex_isCAT1 hn
  have hSigma_avoids : ∀ M ∈ F, ¬ HasInducedSubcomplex (coxeterComplex n) M :=
    (hF (coxeterComplex n) (coxeterComplex_isPure n)).mp hSigma_cat
  have hH_avoids : ∀ M ∈ F, ¬ HasInducedSubcomplex (puncturedComplex n hn) M := fun M hM hsub =>
    hSigma_avoids M hM (hasInducedSubcomplex_trans (puncturedComplex_hasInduced hn) hsub)
  have hH_cat : IsCAT1 (puncturedComplex n hn) :=
    (hF (puncturedComplex n hn) (puncturedComplex_isPure hn)).mpr hH_avoids
  exact puncturedComplex_not_isCAT1 hn hH_cat

end OMA.P_mo_139274

theorem OMA.solution : type_of% @OMA.S_mo_139274.main :=
  OMA.P_mo_139274.main_proof
