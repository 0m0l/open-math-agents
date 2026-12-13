import OMAStatements.S_mo_420506
/- References:
Douglas Somerset, Is every quasi-nilpotent element in a C*-algebra a norm-limit of nilpotent elements?, 2022, https://mathoverflow.net/questions/420506
Gian-Carlo Rota, similarity theorem, 1960. The unital C*-algebra version is stated as Theorem 5.1.4 in Zachary Cramer, Normal Limits of Nilpotents and Normal Operator Similarity Orbits, https://www.math.uwaterloo.ca/~zcramer/Documents/thesis_master.pdf
-/

-- Problem: mo-420506 (statement written in this run, statements/mo-420506.lean)
-- Credit: @julianibarz

open Filter Topology
open scoped ENNReal

namespace OMA.MO420506

variable {A : Type} [CStarAlgebra A]

section

variable [PartialOrder A] [StarOrderedRing A]

private lemma spectrum_ge_one {b : A} (hb : (1 : A) ≤ b) :
    ∀ x ∈ spectrum ℝ b, 1 ≤ x := by
  have hsa : IsSelfAdjoint b := .of_nonneg (zero_le_one.trans hb)
  have h : cfc (fun _ : ℝ => (1 : ℝ)) b ≤ cfc (id : ℝ → ℝ) b := by
    simpa only [cfc_const_one ℝ b hsa, cfc_id ℝ b hsa] using hb
  exact (cfc_le_iff (fun _ : ℝ => (1 : ℝ)) (id : ℝ → ℝ) b (ha := hsa)).1 h

private lemma star_self_le (z : A) {r : ℝ} (hr : 0 ≤ r) (hz : ‖z‖ ≤ r) :
    star z * z ≤ algebraMap ℝ A (r ^ 2) := by
  apply (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg r) (star_mul_self_nonneg z)).1
  rw [CStarRing.norm_star_mul_self]
  nlinarith [norm_nonneg z]

private lemma norm_le_of_star_self (z : A) {r : ℝ} (hr : 0 ≤ r)
    (hz : star z * z ≤ algebraMap ℝ A (r ^ 2)) : ‖z‖ ≤ r := by
  have h := (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg r) (star_mul_self_nonneg z)).2 hz
  rw [CStarRing.norm_star_mul_self] at h
  nlinarith [norm_nonneg z]

end

private lemma exists_small_power (a : A) (ha : spectralRadius ℂ a = 0) {t : ℝ} (ht : 0 < t) :
    ∃ k : ℕ, ‖a ^ (k + 1)‖ ≤ t ^ (k + 1) := by
  have H := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a
  rw [ha] at H
  obtain ⟨n, hn, hn₀⟩ := ((H.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr ht))).and
    (eventually_gt_atTop (0 : ℕ))).exists
  have hn' : ‖a ^ n‖ ^ (1 / (n : ℝ)) < t := (ENNReal.ofReal_lt_ofReal_iff ht).1 hn
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hn'.le
    (Nat.cast_nonneg (α := ℝ) n)
  simp only [Real.rpow_natCast, one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) hn₀.ne'] at hh
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn₀.ne'
  exact ⟨k, hh⟩

variable [PartialOrder A] [StarOrderedRing A]

-- The finite sum of squares shifts by one term under conjugation by x.
private lemma exists_lyapunov (x : A) (k : ℕ) (hx : ‖x ^ (k + 1)‖ ≤ 1) :
    ∃ P : A, 1 ≤ P ∧ star x * P * x ≤ P := by
  let F (j : ℕ) := star (x ^ j) * x ^ j
  let P := ∑ j ∈ Finset.range (k + 1), F j
  have hF0 : F 0 = 1 := by simp [F]
  have hF (j : ℕ) : star x * F j * x = F (j + 1) := by
    simp only [F, pow_succ x j, star_mul, mul_assoc]
  have hFP : 1 ≤ P := by
    dsimp only [P]
    rw [Finset.sum_range_succ', hF0]
    simpa [F] using Finset.sum_nonneg (fun j (_ : j ∈ Finset.range k) => star_mul_self_nonneg (x ^ (j + 1)))
  have hsum : star x * P * x + 1 = P + F (k + 1) := by
    simp only [P, Finset.mul_sum, Finset.sum_mul, hF, ← hF0]
    rw [← Finset.sum_range_succ' F (k + 1), Finset.sum_range_succ]
  have hlast : F (k + 1) ≤ 1 := by simpa [F] using star_self_le (x ^ (k + 1)) zero_le_one hx
  refine ⟨P, hFP, (add_le_add_iff_right (1 : A)).1 ?_⟩
  rw [hsum]
  exact add_le_add_right hlast P

private lemma positive_similarity (a : A) (ha : spectralRadius ℂ a = 0) {t : ℝ} (ht : 0 < t) :
    ∃ b r : A, 1 ≤ b ∧ b * r = 1 ∧ r * b = 1 ∧ ‖b * a * r‖ ≤ t := by
  obtain ⟨k, hk⟩ := exists_small_power a ha ht
  let x := t⁻¹ • a
  have hx : ‖x ^ (k + 1)‖ ≤ 1 := by
    dsimp only [x]
    rw [smul_pow, norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr ht.le) _), inv_pow]
    calc
      (t ^ (k + 1))⁻¹ * ‖a ^ (k + 1)‖ ≤ (t ^ (k + 1))⁻¹ * t ^ (k + 1) := by gcongr
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero _ ht.ne')
  obtain ⟨P, hP, hPx⟩ := exists_lyapunov x k hx
  have hPsa : IsSelfAdjoint P := .of_nonneg (zero_le_one.trans hP)
  have hspec := spectrum_ge_one hP
  let b := cfc Real.sqrt P
  let r := cfc (fun y : ℝ => (√(max 1 y))⁻¹) P
  have hcr : Continuous (fun y : ℝ => (√(max 1 y))⁻¹) := by
    apply (Real.continuous_sqrt.comp (continuous_const.max continuous_id)).inv₀
    intro y
    exact (Real.sqrt_pos.2 (zero_lt_one.trans_le (le_max_left _ _))).ne'
  have hb : 1 ≤ b := by
    dsimp only [b]
    rw [← cfc_const_one ℝ P hPsa]
    refine (cfc_le_iff _ _ _ (ha := hPsa)).2 fun y hy => ?_
    simpa using Real.sqrt_le_sqrt (hspec y hy)
  have hbb : b * b = P := by
    dsimp only [b]
    rw [← cfc_mul Real.sqrt Real.sqrt P]
    calc
      _ = cfc (id : ℝ → ℝ) P :=
        cfc_congr fun y hy => Real.mul_self_sqrt (zero_le_one.trans (hspec y hy))
      _ = P := cfc_id ℝ P hPsa
  have hbr : b * r = 1 := by
    dsimp only [b, r]
    rw [← cfc_mul _ _ P Real.continuous_sqrt.continuousOn hcr.continuousOn,
      ← cfc_const_one ℝ P hPsa]
    apply cfc_congr
    intro y hy
    dsimp only
    rw [max_eq_right (hspec y hy), mul_inv_cancel₀ (Real.sqrt_pos.2 (zero_lt_one.trans_le (hspec y hy))).ne']
  have hrb : r * b = 1 := by
    dsimp only [r, b]
    rw [← cfc_mul _ _ P hcr.continuousOn Real.continuous_sqrt.continuousOn,
      ← cfc_const_one ℝ P hPsa]
    apply cfc_congr
    intro y hy
    dsimp only
    rw [max_eq_right (hspec y hy), inv_mul_cancel₀ (Real.sqrt_pos.2 (zero_lt_one.trans_le (hspec y hy))).ne']
  have hbs : star b = b := (cfc_predicate Real.sqrt P).star_eq
  have hrs : star r = r := (cfc_predicate (fun y : ℝ => (√(max 1 y))⁻¹) P).star_eq
  have hy : ‖b * x * r‖ ≤ 1 := by
    apply norm_le_of_star_self _ zero_le_one
    simp only [one_pow, map_one, star_mul, hbs, hrs]
    have h := star_left_conjugate_le_conjugate hPx r
    rw [hrs, ← hbb] at h
    calc
      r * (star x * b) * (b * x * r) = r * (star x * (b * b) * x) * r := by noncomm_ring
      _ ≤ r * (b * b) * r := h
      _ = 1 := by rw [← mul_assoc, hrb, one_mul, hbr]
  have hax : a = t • x := by
    dsimp only [x]
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  refine ⟨b, r, hb, hbr, hrb, ?_⟩
  rw [hax, mul_smul_comm, smul_mul_assoc, norm_smul, Real.norm_of_nonneg ht.le]
  simpa using mul_le_mul_of_nonneg_left hy ht.le

end OMA.MO420506

namespace OMA.MO420506

-- Each band is the difference of consecutive cutoffs on dyadic scales.
private noncomputable def ramp (i : ℕ) (x : ℝ) : ℝ := min 1 (max 0 (2 * (x / (2 : ℝ) ^ i) - 1))

private noncomputable def band (i : ℕ) (x : ℝ) : ℝ := ramp i x - ramp (i + 1) x

private noncomputable def weight (i : ℕ) (x : ℝ) : ℝ := √(band i x)

private noncomputable def leftWeight (i : ℕ) (x : ℝ) : ℝ := weight i x * 2 ^ i / max 1 x

private noncomputable def rightWeight (i : ℕ) (x : ℝ) : ℝ := x * (1 - ramp (i + 2) x) / 2 ^ i

private noncomputable def energy (i : ℕ) (x : ℝ) : ℝ := min 1 ((x / (2 : ℝ) ^ i) ^ 2)

private lemma continuous_ramp (i : ℕ) : Continuous (ramp i) := by
  unfold ramp
  fun_prop

private lemma continuous_band (i : ℕ) : Continuous (band i) :=
  (continuous_ramp i).sub (continuous_ramp (i + 1))

private lemma continuous_weight (i : ℕ) : Continuous (weight i) :=
  Real.continuous_sqrt.comp (continuous_band i)

private lemma continuous_leftWeight (i : ℕ) : Continuous (leftWeight i) := by
  refine ((continuous_weight i).mul continuous_const).div (continuous_const.max continuous_id) ?_
  intro x
  exact (zero_lt_one.trans_le (le_max_left 1 x)).ne'

private lemma continuous_rightWeight (i : ℕ) : Continuous (rightWeight i) := by
  exact (continuous_id.mul (continuous_const.sub (continuous_ramp (i + 2)))).div_const _

private lemma ramp_nonneg (i : ℕ) (x : ℝ) : 0 ≤ ramp i x := by
  unfold ramp
  exact le_min zero_le_one (le_max_left ..)

private lemma ramp_le_one (i : ℕ) (x : ℝ) : ramp i x ≤ 1 := by
  unfold ramp
  exact min_le_left ..

private lemma ramp_zero (i : ℕ) {x : ℝ} (hx : x ≤ 2 ^ i / 2) : ramp i x = 0 := by
  have h : x / (2 : ℝ) ^ i ≤ 1 / 2 := (div_le_iff₀ (by positivity)).2 (by linarith)
  simp [ramp, max_eq_left (show 2 * (x / (2 : ℝ) ^ i) - 1 ≤ 0 by linarith)]

private lemma ramp_one (i : ℕ) {x : ℝ} (hx : 2 ^ i ≤ x) : ramp i x = 1 := by
  have h : 1 ≤ x / (2 : ℝ) ^ i := (le_div_iff₀ (by positivity)).2 (by simpa using hx)
  exact min_eq_left (le_max_of_le_right (by linarith : 1 ≤ 2 * (x / 2 ^ i) - 1))

private lemma quot_antitone {i j : ℕ} (hij : i ≤ j) {x : ℝ} (hx : 0 ≤ x) :
    x / (2 : ℝ) ^ j ≤ x / 2 ^ i :=
  div_le_div_of_nonneg_left hx (by positivity) (pow_le_pow_right₀ (by norm_num) hij)

private lemma ramp_antitone {i j : ℕ} (hij : i ≤ j) {x : ℝ} (hx : 0 ≤ x) :
    ramp j x ≤ ramp i x := by
  unfold ramp
  exact min_le_min_left _ (max_le_max_left _ (by linarith [quot_antitone hij hx]))

private lemma band_nonneg (i : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ band i x :=
  sub_nonneg.mpr (ramp_antitone (Nat.le_succ i) hx)

private lemma weight_sq (i : ℕ) {x : ℝ} (hx : 0 ≤ x) : weight i x ^ 2 = band i x :=
  Real.sq_sqrt (band_nonneg i hx)

private lemma weight_le_one (i : ℕ) (x : ℝ) : weight i x ≤ 1 := by
  have h : band i x ≤ 1 := by unfold band; linarith [ramp_le_one i x, ramp_nonneg (i + 1) x]
  simpa only [weight, Real.sqrt_one] using Real.sqrt_le_sqrt h

private lemma leftWeight_bound (i : ℕ) {x : ℝ} (hx : 1 ≤ x) : ‖leftWeight i x‖ ≤ 2 := by
  rw [leftWeight, max_eq_right hx, Real.norm_of_nonneg (by unfold weight; positivity)]
  by_cases h : x ≤ (2 : ℝ) ^ i / 2
  · have h0 : ramp (i + 1) x = 0 := by
      apply ramp_zero
      rw [pow_succ]
      linarith [show 0 ≤ (2 : ℝ) ^ i by positivity]
    simp [weight, band, ramp_zero i h, h0]
  · apply (div_le_iff₀ (zero_lt_one.trans_le hx)).2
    calc
      weight i x * 2 ^ i ≤ 1 * 2 ^ i := mul_le_mul_of_nonneg_right (weight_le_one i x) (by positivity)
      _ ≤ 2 * x := by linarith

private lemma ramp_mul_band_eq_zero {i j : ℕ} (hji : j ≤ i) (x : ℝ) :
    ramp (i + 2) x * band j x = 0 := by
  by_cases hx : x ≤ (2 : ℝ) ^ (i + 2) / 2
  · simp [ramp_zero _ hx]
  · have h : (2 : ℝ) ^ (j + 1) ≤ x := by
      calc
        (2 : ℝ) ^ (j + 1) ≤ 2 ^ (i + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ x := by rw [pow_succ' _ (i + 1)] at hx; linarith
    have h' : (2 : ℝ) ^ j ≤ x := (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)).trans h
    simp [band, ramp_one _ h, ramp_one _ h']

private lemma band_sum (n : ℕ) {x : ℝ} (hx : 1 ≤ x) (hxn : x ≤ 2 ^ n / 2) :
    ∑ i ∈ Finset.range n, band i x = 1 := by
  unfold band
  rw [Finset.sum_range_sub', ramp_zero n hxn, ramp_one 0 (by simpa using hx), sub_zero]

private lemma energy_antitone {i j : ℕ} (hij : i ≤ j) {x : ℝ} (hx : 0 ≤ x) :
    energy j x ≤ energy i x := by
  unfold energy
  exact min_le_min_left _ (pow_le_pow_left₀ (by positivity) (quot_antitone hij hx) _)

-- Bound the square by a telescoping difference to make the estimate uniform in the number of bands.
private lemma rightWeight_sq_le (i : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    rightWeight i x ^ 2 ≤ 32 * (energy (i + 2) x - energy (i + 3) x) := by
  by_cases h : (2 : ℝ) ^ (i + 2) ≤ x
  · rw [rightWeight, ramp_one (i + 2) h, sub_self, mul_zero, zero_div, zero_pow (by decide)]
    linarith [energy_antitone (i := i + 2) (j := i + 3) (by omega) hx]
  · have hp : 0 < (2 : ℝ) ^ i := by positivity
    have hx' : x / (2 : ℝ) ^ i ≤ 4 := by
      apply (div_le_iff₀ hp).2
      have hlt := lt_of_not_ge h
      rw [pow_add] at hlt
      norm_num at hlt
      linarith
    have hxa : x / (2 : ℝ) ^ (i + 2) = (x / (2 : ℝ) ^ i) / 4 := by
      rw [pow_add, div_div]; norm_num
    have hxb : x / (2 : ℝ) ^ (i + 3) = (x / (2 : ℝ) ^ i) / 8 := by
      rw [pow_add, div_div]; norm_num
    have hq : 0 ≤ x / (2 : ℝ) ^ i := by positivity
    have ha : (x / (2 : ℝ) ^ i / 4) ^ 2 ≤ 1 := by nlinarith
    have hb : (x / (2 : ℝ) ^ i / 8) ^ 2 ≤ 1 := by nlinarith
    have hw₀ : 0 ≤ rightWeight i x := by
      unfold rightWeight
      exact div_nonneg (mul_nonneg hx (sub_nonneg.2 (ramp_le_one ..))) hp.le
    have hw : rightWeight i x ≤ x / 2 ^ i := by
      unfold rightWeight
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hx
        (by linarith [ramp_nonneg (i + 2) x])) hp.le
    have hw' : rightWeight i x ^ 2 ≤ (x / 2 ^ i) ^ 2 := by gcongr
    rw [energy, energy, hxa, hxb, min_eq_right ha, min_eq_right hb]
    nlinarith [sq_nonneg (x / (2 : ℝ) ^ i)]

private lemma rightWeight_sum_sq (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ i ∈ Finset.range n, rightWeight i x ^ 2 ≤ 32 := by
  calc
    _ ≤ ∑ i ∈ Finset.range n, 32 * (energy (i + 2) x - energy (i + 3) x) :=
      Finset.sum_le_sum (fun i _ => rightWeight_sq_le i hx)
    _ = 32 * (energy 2 x - energy (n + 2) x) := by
      rw [← Finset.mul_sum]
      congr 1
      simpa only [Nat.add_right_comm, Nat.zero_add] using
        (Finset.sum_range_sub' (fun i => energy (i + 2) x) n)
    _ ≤ 32 := by
      have h₁ : energy 2 x ≤ 1 := min_le_left _ _
      have h₂ : 0 ≤ energy (n + 2) x := le_min zero_le_one (sq_nonneg _)
      linarith

end OMA.MO420506

namespace OMA.MO420506

variable {A : Type} [CStarAlgebra A]

section

variable [PartialOrder A] [StarOrderedRing A]

-- Expand the sum of squares of w i - l i * e, where e is the row sum.
private lemma sum_rows_le (n : ℕ) (l w : ℕ → A)
    (hl : ∀ i, star (l i) = l i) (hpart : ∑ i ∈ Finset.range n, l i * l i = 1) :
    star (∑ i ∈ Finset.range n, l i * w i) * (∑ i ∈ Finset.range n, l i * w i) ≤
      ∑ i ∈ Finset.range n, star (w i) * w i := by
  let e := ∑ i ∈ Finset.range n, l i * w i
  change star e * e ≤ _
  have h₁ : ∑ i ∈ Finset.range n, star (w i) * (l i * e) = star e * e := by
    have term (i : ℕ) : star (w i) * (l i * e) = star (l i * w i) * e := by
      simp only [star_mul, hl, mul_assoc]
    simp_rw [term]
    rw [← Finset.sum_mul, ← star_sum]
  have h₂ : ∑ i ∈ Finset.range n, star e * l i * w i = star e * e := by
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
  have h₃ : ∑ i ∈ Finset.range n, star e * l i * (l i * e) = star e * e := by
    calc
      _ = ∑ i ∈ Finset.range n, star e * ((l i * l i) * e) := by simp only [mul_assoc]
      _ = star e * e := by rw [← Finset.mul_sum, ← Finset.sum_mul, hpart, one_mul]
  have hp := Finset.sum_nonneg (s := Finset.range n)
    (fun i _ => star_mul_self_nonneg (w i - l i * e))
  simp only [star_sub, star_mul, hl, sub_mul, mul_sub, Finset.sum_sub_distrib, h₁, h₂, h₃] at hp
  have hdiff : 0 ≤ (∑ i ∈ Finset.range n, star (w i) * w i) - star e * e := by
    convert hp using 1
    abel
  exact sub_nonneg.mp hdiff

private lemma approx_error_bound (n : ℕ) (l u v : ℕ → A) (s : A) {t : ℝ}
    (ht : 0 ≤ t) (hs : ‖s‖ ≤ t) (hl : ∀ i, star (l i) = l i)
    (hpart : ∑ i ∈ Finset.range n, l i * l i = 1)
    (hu : ∀ i, ‖u i‖ ≤ 2)
    (hv : ∑ i ∈ Finset.range n, star (v i) * v i ≤ algebraMap ℝ A 32) :
    ‖∑ i ∈ Finset.range n, l i * (u i * s * v i)‖ ≤ 16 * t := by
  let e := ∑ i ∈ Finset.range n, l i * (u i * s * v i)
  change ‖e‖ ≤ _
  have hterm (i : ℕ) : star (u i * s * v i) * (u i * s * v i) ≤
      ((2 * t) ^ 2) • (star (v i) * v i) := by
    have h : ‖u i * s‖ ≤ 2 * t := (norm_mul_le _ _).trans (by gcongr; exact hu i)
    have h' := star_left_conjugate_le_conjugate
      (star_self_le _ (by positivity) h) (v i)
    simpa only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc,
      star_mul, mul_assoc] using h'
  have horder : star e * e ≤ algebraMap ℝ A ((2 * t) ^ 2 * 32) := by
    calc
      _ ≤ ∑ i ∈ Finset.range n, star (u i * s * v i) * (u i * s * v i) :=
        sum_rows_le n l _ hl hpart
      _ ≤ ∑ i ∈ Finset.range n, ((2 * t) ^ 2) • (star (v i) * v i) :=
        Finset.sum_le_sum fun i _ => hterm i
      _ ≤ algebraMap ℝ A ((2 * t) ^ 2 * 32) := by
        rw [← Finset.smul_sum, map_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        exact smul_le_smul_of_nonneg_left hv (sq_nonneg _)
  have hnorm := (CStarAlgebra.norm_le_iff_le_algebraMap _ (by positivity) (star_mul_self_nonneg e)).2 horder
  rw [CStarRing.norm_star_mul_self] at hnorm
  nlinarith [norm_nonneg e, sq_nonneg t]

end

-- Every nonzero product of consecutive summands has strictly increasing band indices.
private lemma triangular_nilpotent (n : ℕ) (f g : ℕ → A) (a : A)
    (hfg : ∀ i j, j ≤ i → g i * f j = 0) :
    IsNilpotent (∑ i ∈ Finset.range n, f i * a * g i) := by
  let N := ∑ i ∈ Finset.range n, f i * a * g i
  change IsNilpotent N
  have hann : ∀ k j : ℕ, j < k → N ^ k * f j = 0 := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      intro j hj
      rw [pow_succ]
      change (N ^ k * ∑ i ∈ Finset.range n, f i * a * g i) * f j = 0
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_eq_zero
      intro i hi
      by_cases hji : j ≤ i
      · simp only [mul_assoc, hfg i j hji, mul_zero]
      · have hik : i < k := by omega
        simp only [← mul_assoc, ih i hik, zero_mul]
  refine ⟨n + 1, ?_⟩
  rw [pow_succ]
  change N ^ n * (∑ i ∈ Finset.range n, f i * a * g i) = 0
  rw [Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro i hi
  simp only [← mul_assoc, hann n i (Finset.mem_range.mp hi), zero_mul]

end OMA.MO420506

namespace OMA.MO420506

variable {A : Type} [CStarAlgebra A]

private lemma cfc_sum_apply (b : A) (n : ℕ) (f : ℕ → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) :
    cfc (fun x => ∑ i ∈ Finset.range n, f i x) b = ∑ i ∈ Finset.range n, cfc (f i) b := by
  have h : (fun x => ∑ i ∈ Finset.range n, f i x) = ∑ i ∈ Finset.range n, f i := by
    funext x
    simp only [Finset.sum_apply]
  rw [h]
  exact cfc_sum f b _ (fun i _ => (hf i).continuousOn)

variable [PartialOrder A] [StarOrderedRing A] [Nontrivial A]

private lemma approx_of_small_similarity (a b r : A) (hb : 1 ≤ b) (hrb : r * b = 1)
    {t : ℝ} (ht : 0 ≤ t) (hs : ‖b * a * r‖ ≤ t) :
    ∃ N : A, IsNilpotent N ∧ ‖a - N‖ ≤ 16 * t := by
  have hbs : IsSelfAdjoint b := .of_nonneg (zero_le_one.trans hb)
  have hid : cfc (fun y : ℝ => y) b = b := cfc_id ℝ b hbs
  have hlower := spectrum_ge_one hb
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * ‖b‖) (by norm_num : (1 : ℝ) < 2)
  have hupper (y : ℝ) (hy : y ∈ spectrum ℝ b) : y ≤ 2 ^ n / 2 := by
    have hh := spectrum.norm_le_norm_of_mem hy
    rw [Real.norm_of_nonneg (zero_le_one.trans (hlower y hy))] at hh
    linarith
  let F (i : ℕ) := cfc (band i) b
  let G (i : ℕ) := cfc (ramp (i + 2)) b
  let L (i : ℕ) := cfc (weight i) b
  let U (i : ℕ) := cfc (leftWeight i) b
  let V (i : ℕ) := cfc (rightWeight i) b
  have hF (i : ℕ) : L i * L i = F i := by
    change cfc (weight i) b * cfc (weight i) b = cfc (band i) b
    rw [← cfc_mul _ _ b (continuous_weight i).continuousOn (continuous_weight i).continuousOn]
    apply cfc_congr
    intro y hy
    simpa only [pow_two] using weight_sq i (zero_le_one.trans (hlower y hy))
  have hsumF : ∑ i ∈ Finset.range n, F i = 1 := by
    change ∑ i ∈ Finset.range n, cfc (band i) b = 1
    rw [← cfc_sum_apply b n band continuous_band, ← cfc_const_one ℝ b hbs]
    exact cfc_congr fun y hy => band_sum n (hlower y hy) (hupper y hy)
  have hGF (i j : ℕ) (hji : j ≤ i) : G i * F j = 0 := by
    change cfc (ramp (i + 2)) b * cfc (band j) b = 0
    rw [← cfc_mul _ _ b (continuous_ramp (i + 2)).continuousOn (continuous_band j).continuousOn,
      ← cfc_zero ℝ b]
    exact cfc_congr fun y _ => ramp_mul_band_eq_zero hji y
  have hLs (i : ℕ) : star (L i) = L i := (cfc_predicate (weight i) b).star_eq
  have hVs (i : ℕ) : star (V i) = V i := (cfc_predicate (rightWeight i) b).star_eq
  have hU (i : ℕ) : ‖U i‖ ≤ 2 :=
    norm_cfc_le (by norm_num) fun y hy => leftWeight_bound i (hlower y hy)
  have hV : ∑ i ∈ Finset.range n, star (V i) * V i ≤ algebraMap ℝ A 32 := by
    simp only [hVs, ← pow_two]
    change ∑ i ∈ Finset.range n, cfc (rightWeight i) b ^ 2 ≤ _
    simp_rw [← cfc_pow _ _ _ (continuous_rightWeight _).continuousOn hbs]
    rw [← cfc_sum_apply b n (fun i y => rightWeight i y ^ 2) (fun i => (continuous_rightWeight i).pow _),
      ← cfc_const 32 b hbs]
    refine (cfc_le_iff _ _ _ (ha := hbs) (hf := (continuous_finsetSum _ fun i _ =>
      (continuous_rightWeight i).pow 2).continuousOn)).2 fun y hy => ?_
    exact rightWeight_sum_sq n (zero_le_one.trans (hlower y hy))
  have hLU (i : ℕ) : L i * U i * b = ((2 : ℝ) ^ i) • F i := by
    calc
      _ = cfc (fun y : ℝ => weight i y * leftWeight i y * y) b := by
        rw [cfc_mul (fun y : ℝ => weight i y * leftWeight i y) (fun y : ℝ => y) b
          ((continuous_weight i).mul (continuous_leftWeight i)).continuousOn,
          cfc_mul (weight i) (leftWeight i) b (continuous_weight i).continuousOn (continuous_leftWeight i).continuousOn,
          hid]
      _ = cfc (fun y : ℝ => (2 : ℝ) ^ i * band i y) b := by
        apply cfc_congr
        intro y hy
        have hy₁ := hlower y hy
        dsimp only
        rw [leftWeight, max_eq_right hy₁, ← weight_sq i (zero_le_one.trans hy₁)]
        field_simp [show y ≠ 0 by linarith]
      _ = _ := by
        rw [cfc_mul _ _ b continuousOn_const (continuous_band i).continuousOn,
          cfc_const _ b hbs, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hRV (i : ℕ) : r * V i = ((2 : ℝ) ^ i)⁻¹ • (1 - G i) := by
    have hc : Continuous (fun y : ℝ => 1 - ramp (i + 2) y) :=
      continuous_const.sub (continuous_ramp (i + 2))
    have hv : V i = ((2 : ℝ) ^ i)⁻¹ • (b * (1 - G i)) := by
      calc
        _ = cfc (fun y : ℝ => ((2 : ℝ) ^ i)⁻¹ * (y * (1 - ramp (i + 2) y))) b := by
          apply cfc_congr
          intro y _
          simp only [rightWeight, div_eq_mul_inv]
          ring
        _ = _ := by
          rw [cfc_mul (fun _ : ℝ => ((2 : ℝ) ^ i)⁻¹) (fun y => y * (1 - ramp (i + 2) y)) b
              continuousOn_const (continuous_id.mul hc).continuousOn,
            cfc_const _ b hbs, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
            cfc_mul (fun y : ℝ => y) (fun y => 1 - ramp (i + 2) y) b continuous_id.continuousOn hc.continuousOn, hid,
            cfc_sub (fun _ : ℝ => 1) (ramp (i + 2)) b
              continuousOn_const (continuous_ramp (i + 2)).continuousOn,
            cfc_const_one ℝ b hbs]
    rw [hv, mul_smul_comm, ← mul_assoc r, hrb, one_mul]
  -- Keep the part that maps from a higher spectral band into a lower band.
  let N := ∑ i ∈ Finset.range n, F i * a * G i
  refine ⟨N, triangular_nilpotent n F G a hGF, ?_⟩
  let s := b * a * r
  have hdiff : a - N = ∑ i ∈ Finset.range n, L i * (U i * s * V i) := by
    calc
      _ = (∑ i ∈ Finset.range n, F i) * a - N := by rw [hsumF, one_mul]
      _ = ∑ i ∈ Finset.range n, F i * a * (1 - G i) := by
        change (∑ i ∈ Finset.range n, F i) * a - (∑ i ∈ Finset.range n, F i * a * G i) = _
        simp only [Finset.sum_mul, ← Finset.sum_sub_distrib, mul_sub, mul_one]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        have hfac : L i * (U i * s * V i) = (L i * U i * b) * a * (r * V i) := by
          simp only [s, mul_assoc]
        rw [hfac, hLU, hRV, smul_mul_assoc, smul_mul_smul_comm,
          mul_inv_cancel₀ (show (2 : ℝ) ^ i ≠ 0 by positivity), one_smul]
  rw [hdiff]
  exact approx_error_bound n L U V s ht hs hLs (by simpa only [hF] using hsumF) hU hV

end OMA.MO420506

open OMA.MO420506

theorem OMA.solution : type_of% @OMA.S_mo_420506.main := by
  intro A _ a ha
  cases subsingleton_or_nontrivial A with
  | inl h =>
    rw [Subsingleton.elim a 0]
    exact subset_closure IsNilpotent.zero
  | inr h =>
    let _ : PartialOrder A := CStarAlgebra.spectralOrder A
    let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    rw [Metric.mem_closure_iff]
    intro ε hε
    have ht : 0 < ε / 32 := by positivity
    obtain ⟨b, r, hb, _, hrb, hs⟩ := positive_similarity a ha ht
    obtain ⟨N, hN, hdist⟩ := approx_of_small_similarity a b r hb hrb ht.le hs
    exact ⟨N, hN, by rw [dist_eq_norm]; linarith⟩
