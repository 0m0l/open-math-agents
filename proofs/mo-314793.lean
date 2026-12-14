import OMAStatements.S_mo_314793
import Mathlib

namespace MO314793

open OMA.S_mo_314793

theorem hitMass_one (i : ℕ) : hitMass 1 i = if i = 0 then 1 else 0 := by
  cases i with
  | zero => norm_num [hitMass]
  | succ i => simp [hitMass]

theorem winProbability_one (v : ℝ) : winProbability 1 v = closedForm 1 v := by
  classical
  have inner (i : ℕ) :
      (∑' j : ℕ, hitMass 1 i * hitMass 1 j * winsGivenCounts (v / (1 + v)) i j) =
        hitMass 1 i * winsGivenCounts (v / (1 + v)) i 0 := by
    rw [tsum_eq_single 0]
    · simp [hitMass_one]
    · intro j hj
      simp [hitMass_one, hj]
  unfold winProbability
  simp_rw [inner]
  rw [tsum_eq_single 0]
  · simp [hitMass_one, winsGivenCounts, closedForm]
  · intro i hi
    simp [hitMass_one, hi]

theorem hitMass_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (i : ℕ) :
    0 ≤ hitMass p i := by
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  unfold hitMass
  positivity

theorem hitMass_le_geometric {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (i : ℕ) :
    hitMass p i ≤ p * (4 * p * (1 - p)) ^ i := by
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hdenom : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
  have hc : (Nat.choose (2 * i) i : ℝ) ≤ (2 : ℝ) ^ (2 * i) := by
    exact_mod_cast Nat.choose_le_two_pow (2 * i) i
  have hdiv : (Nat.choose (2 * i) i : ℝ) / ((i + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * i) :=
    (div_le_self (by positivity) hdenom).trans hc
  unfold hitMass
  calc
    _ ≤ (2 : ℝ) ^ (2 * i) * p ^ (i + 1) * (1 - p) ^ i :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv (by positivity)) (by positivity)
    _ = _ := by
      rw [pow_mul, pow_succ p, mul_pow, mul_pow]
      norm_num
      ring

theorem summable_hitMass {p : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1) :
    Summable (hitMass p) := by
  have hp0 : 0 ≤ p := by linarith
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hratio : 4 * p * (1 - p) < 1 := by
    nlinarith [sq_pos_of_pos (show 0 < 2 * p - 1 by linarith)]
  exact Summable.of_nonneg_of_le (hitMass_nonneg hp0 hp1) (hitMass_le_geometric hp0 hp1)
    ((summable_geometric_of_lt_one (by positivity) hratio).mul_left p)

private theorem catalan_quarter_step (n : ℕ) :
    (catalan n : ℝ) * (1 / 4) ^ n =
      2 * ((n.centralBinom : ℝ) * (1 / 4) ^ n -
        ((n + 1).centralBinom : ℝ) * (1 / 4) ^ (n + 1)) := by
  have hcat : ((n : ℝ) + 1) * (catalan n : ℝ) = n.centralBinom := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  have hnext : ((n : ℝ) + 1) * ((n + 1).centralBinom : ℝ) =
      2 * (2 * (n : ℝ) + 1) * (n.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  have h : (catalan n : ℝ) = 2 * (n.centralBinom : ℝ) - ((n + 1).centralBinom : ℝ) / 2 := by
    apply mul_left_cancel₀ (show (n : ℝ) + 1 ≠ 0 by positivity)
    linear_combination hcat + hnext / 2
  rw [h, pow_succ]
  ring

private theorem catalan_partial_le_two {x : ℝ} (hx : 0 ≤ x) (hx4 : x ≤ 1 / 4) (n : ℕ) :
    ∑ i ∈ Finset.range n, (catalan i : ℝ) * x ^ i ≤ 2 := by
  calc
    _ ≤ ∑ i ∈ Finset.range n, (catalan i : ℝ) * (1 / 4) ^ i :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hx4 i) (by positivity)
    _ = 2 * (1 - (n.centralBinom : ℝ) * (1 / 4) ^ n) := by
      simp_rw [catalan_quarter_step]
      rw [← Finset.mul_sum, Finset.sum_range_sub']
      norm_num
    _ ≤ 2 := by
      have h : 0 ≤ (n.centralBinom : ℝ) * (1 / 4) ^ n := by positivity
      linarith

theorem catalan_tsum {x : ℝ} (hx : 0 ≤ x) (hx4 : x < 1 / 4) :
    (∑' i : ℕ, (catalan i : ℝ) * x ^ i) = 2 / (1 + Real.sqrt (1 - 4 * x)) := by
  let f (i : ℕ) := (catalan i : ℝ) * x ^ i
  have hnonneg : ∀ i, 0 ≤ f i := fun i => by dsimp [f]; positivity
  have hbound : ∀ n, ∑ i ∈ Finset.range n, f i ≤ 2 := catalan_partial_le_two hx hx4.le
  have hsum : Summable f := summable_of_sum_range_le hnonneg hbound
  have habs : Summable fun i => ‖f i‖ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hnonneg _)] using hsum
  let s := ∑' i : ℕ, f i
  have hle : s ≤ 2 := Real.tsum_le_of_sum_range_le hnonneg hbound
  have hrec (n : ℕ) : f (n + 1) =
      x * ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, f ij.1 * f ij.2 := by
    unfold f
    rw [catalan_succ', Nat.cast_sum, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ij hij
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [Nat.cast_mul, pow_succ, ← hs, pow_add]
    ring
  have hquad : s = 1 + x * s ^ 2 := by
    calc
      s = f 0 + ∑' i : ℕ, f (i + 1) := hsum.tsum_eq_zero_add
      _ = 1 + x * (∑' i : ℕ, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal i, f ij.1 * f ij.2) := by
        simp only [hrec, tsum_mul_left, f, catalan_zero, Nat.cast_one, pow_zero, mul_one]
      _ = _ := by
        rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm habs habs, ← sq]
  have hdisc : 0 < 1 - 4 * x := by linarith
  have hsqrt := Real.sq_sqrt hdisc.le
  have hspos : 0 < Real.sqrt (1 - 4 * x) := Real.sqrt_pos.2 hdisc
  have hsign : 0 ≤ 1 - 2 * x * s := by
    have hm := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 * x by positivity)
    nlinarith
  have hsquare : (1 - 2 * x * s) ^ 2 = 1 - 4 * x := by
    linear_combination -4 * x * hquad
  have hroot : 1 - 2 * x * s = Real.sqrt (1 - 4 * x) := by
    rw [← hsquare, Real.sqrt_sq_eq_abs, abs_of_nonneg hsign]
  change s = _
  apply (eq_div_iff (show 1 + Real.sqrt (1 - 4 * x) ≠ 0 by positivity)).2
  linear_combination 2 * hquad - s * hroot

theorem hitMass_eq_catalan (p : ℝ) (i : ℕ) :
    hitMass p i = p * ((catalan i : ℝ) * (p * (1 - p)) ^ i) := by
  have hc : ((i + 1 : ℕ) : ℝ) * (catalan i : ℝ) = Nat.choose (2 * i) i := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom i
  have hdiv : (Nat.choose (2 * i) i : ℝ) / ((i + 1 : ℕ) : ℝ) = catalan i := by
    apply (div_eq_iff (by positivity)).2
    exact hc.symm.trans (mul_comm _ _)
  rw [hitMass, hdiv, pow_succ p, mul_pow]
  ring

theorem hitMass_transform {p z : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    (∑' i : ℕ, hitMass p i * z ^ (2 * i + 1)) =
      2 * p * z / (1 + Real.sqrt (1 - 4 * (p * (1 - p) * z ^ 2))) := by
  have hp0 : 0 ≤ p := by linarith
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hratio : p * (1 - p) < 1 / 4 := by
    nlinarith [sq_pos_of_pos (show 0 < 2 * p - 1 by linarith)]
  have hx : p * (1 - p) * z ^ 2 < 1 / 4 :=
    (mul_le_of_le_one_right (by positivity : 0 ≤ p * (1 - p)) (by nlinarith)).trans_lt hratio
  calc
    _ = ∑' i : ℕ, (p * z) * ((catalan i : ℝ) * (p * (1 - p) * z ^ 2) ^ i) := by
      apply tsum_congr
      intro i
      rw [hitMass_eq_catalan, pow_succ z (2 * i), pow_mul z 2 i]
      simp only [mul_pow]
      ring
    _ = _ := by
      rw [tsum_mul_left, catalan_tsum (by positivity) hx]
      ring

theorem tsum_hitMass {p : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1) :
    ∑' i : ℕ, hitMass p i = 1 := by
  have hs : Real.sqrt (1 - 4 * (p * (1 - p))) = 2 * p - 1 := by
    rw [show 1 - 4 * (p * (1 - p)) = (2 * p - 1) ^ 2 by ring,
      Real.sqrt_sq_eq_abs, abs_of_nonneg (by linarith)]
  simpa [hs, show 1 + (2 * p - 1) = 2 * p by ring,
    show 2 * p ≠ 0 by linarith] using hitMass_transform hp hp1 (z := 1) zero_le_one le_rfl

theorem hitMass_laplace {p y : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (hy : 1 ≤ y) :
    (∑' i : ℕ, hitMass p i * y⁻¹ ^ (2 * i + 1)) =
      (y - Real.sqrt (y ^ 2 - 4 * p * (1 - p))) / (2 * (1 - p)) := by
  have hy0 : 0 < y := by linarith
  have hd : 0 ≤ y ^ 2 - 4 * p * (1 - p) := by
    nlinarith [sq_nonneg (2 * p - 1), mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ y + 1 by linarith)]
  have hr :
      Real.sqrt (1 - 4 * (p * (1 - p) * y⁻¹ ^ 2)) =
        Real.sqrt (y ^ 2 - 4 * p * (1 - p)) / y := by
    rw [show 1 - 4 * (p * (1 - p) * y⁻¹ ^ 2) =
        (y ^ 2 - 4 * p * (1 - p)) / y ^ 2 by field_simp, Real.sqrt_div hd,
      Real.sqrt_sq_eq_abs, abs_of_pos hy0]
  rw [hitMass_transform hp hp1.le (inv_nonneg.mpr hy0.le) (inv_le_one_of_one_le₀ hy), hr]
  have hsq := Real.sq_sqrt hd
  have ht : 0 ≤ Real.sqrt (y ^ 2 - 4 * p * (1 - p)) := Real.sqrt_nonneg _
  set t := Real.sqrt (y ^ 2 - 4 * p * (1 - p))
  field_simp [hy0.ne', sub_ne_zero.mpr hp1.ne.symm,
    show 1 + t / y ≠ 0 by positivity]
  linear_combination hsq

end MO314793

namespace MO314793

open Real Set intervalIntegral

private theorem cosDenom_pos {y r : ℝ} (hy : |r| < y) (t : ℝ) :
    0 < y + r * cos t := by
  have h : |r * cos t| ≤ |r| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨neg_one_le_cos t, cos_le_one t⟩)
  linarith [(neg_abs_le (r * cos t))]

private theorem integral_sinSq_div_cos {y r : ℝ} (hy : |r| < y) :
    (∫ t in 0..π, r ^ 2 * sin t ^ 2 / (y + r * cos t)) =
      π * (y - sqrt (y ^ 2 - r ^ 2)) := by
  have hd0 : 0 < y ^ 2 - r ^ 2 := by
    nlinarith [sq_abs r, mul_pos (sub_pos.mpr hy)
      (show 0 < y + |r| by linarith [abs_nonneg r])]
  let d := sqrt (y ^ 2 - r ^ 2)
  have hd : d ^ 2 = y ^ 2 - r ^ 2 := sq_sqrt hd0.le
  have hdpos : 0 < d := sqrt_pos.2 hd0
  let B := y + d
  have hB : 0 < B := by dsimp [B]; linarith [abs_nonneg r]
  let D (t : ℝ) := B + r * cos t
  have hD (t : ℝ) : 0 < D t := by
    dsimp [D, B]
    linarith [cosDenom_pos hy t]
  let F (t : ℝ) := y * t - r * sin t - d * (t - 2 * arctan (r * sin t / D t))
  have hderiv (t : ℝ) : HasDerivAt F (r ^ 2 * sin t ^ 2 / (y + r * cos t)) t := by
    have hsin := (hasDerivAt_sin t).const_mul r
    have hcos := ((hasDerivAt_cos t).const_mul r).const_add B
    have hquot := hsin.div hcos (hD t).ne'
    have hangle := (hasDerivAt_arctan (r * sin t / D t)).comp t hquot
    have htrig := sin_sq_add_cos_sq t
    have hnum : r * cos t * D t - r * sin t * (r * -sin t) =
        r * (B * cos t + r) := by
      unfold D
      linear_combination r ^ 2 * htrig
    have hden : D t ^ 2 + (r * sin t) ^ 2 = 2 * B * (y + r * cos t) := by
      unfold D B
      linear_combination hd + r ^ 2 * htrig
    have hdenpos : 0 < D t ^ 2 + (r * sin t) ^ 2 :=
      add_pos_of_pos_of_nonneg (pow_pos (hD t) _) (sq_nonneg _)
    have hangle' : HasDerivAt (fun t => arctan (r * sin t / D t))
        (r * (B * cos t + r) / (2 * B * (y + r * cos t))) t := by
      have he :
          (1 / (1 + (r * sin t / D t) ^ 2)) *
              ((r * cos t * D t - r * sin t * (r * -sin t)) / D t ^ 2) =
            r * (B * cos t + r) / (2 * B * (y + r * cos t)) := by
        rw [hnum, ← hden]
        field_simp [(hD t).ne', hdenpos.ne']
      rw [← he]
      exact hangle
    have hF := ((hasDerivAt_id t).const_mul y).sub hsin |>.sub
      (((hasDerivAt_id t).sub (hangle'.const_mul 2)).const_mul d)
    have he : r ^ 2 * sin t ^ 2 / (y + r * cos t) = y * 1 - r * cos t -
        d * (1 - 2 * (r * (B * cos t + r) / (2 * B * (y + r * cos t)))) := by
      field_simp [(cosDenom_pos hy t).ne', hB.ne']
      unfold B
      linear_combination (y + d) * r ^ 2 * htrig + y * hd
    rw [he]
    exact hF
  have hcont : Continuous fun t : ℝ => r ^ 2 * sin t ^ 2 / (y + r * cos t) := by
    fun_prop (disch := exact fun t => (cosDenom_pos hy t).ne')
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) (hcont.intervalIntegrable _ _)]
  simp [F, D]
  ring

private theorem sqrt_semicircle_cos {r t : ℝ} (hr : 0 ≤ r) (ht : t ∈ uIcc 0 π) :
    sqrt (r ^ 2 - (-r * cos t) ^ 2) = r * sin t := by
  have ht' : t ∈ Icc 0 π := by simpa [uIcc_of_le pi_pos.le] using ht
  have hs : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht'.1 ht'.2
  rw [show r ^ 2 - (-r * cos t) ^ 2 = (r * sin t) ^ 2 by
    linear_combination -(r ^ 2) * sin_sq_add_cos_sq t,
    sqrt_sq_eq_abs, abs_of_nonneg (mul_nonneg hr hs)]

theorem semicircle_stieltjes {y r : ℝ} (hr : 0 ≤ r) (hy : r < y) :
    (∫ x in -r..r, sqrt (r ^ 2 - x ^ 2) / (y + x)) =
      π * (y - sqrt (y ^ 2 - r ^ 2)) := by
  let g (x : ℝ) := sqrt (r ^ 2 - x ^ 2) / (y + x)
  let f (t : ℝ) := -r * cos t
  have hf (t : ℝ) : HasDerivAt f (r * sin t) t := by
    simpa [f] using (hasDerivAt_cos t).const_mul (-r)
  have hg : ContinuousOn g (f '' uIcc 0 π) := by
    apply (continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).continuousOn.div
      (continuous_const.add continuous_id).continuousOn
    rintro x ⟨t, _, rfl⟩
    exact (cosDenom_pos (y := y) (r := -r) (by rwa [abs_neg, abs_of_nonneg hr]) t).ne'
  have hchange := integral_comp_mul_deriv' (fun t _ => hf t)
    ((continuous_sin.const_mul r).continuousOn) hg
  have harg (t : ℝ) (ht : t ∈ uIcc 0 π) :
      (g ∘ f) t * (r * sin t) = (-r) ^ 2 * sin t ^ 2 / (y + (-r) * cos t) := by
    simp only [Function.comp_apply, g, f, sqrt_semicircle_cos hr ht]
    ring
  change (∫ x in -r..r, g x) = _
  calc
    _ = ∫ t in 0..π, (g ∘ f) t * (r * sin t) := by
      simpa [f] using hchange.symm
    _ = ∫ t in 0..π, (-r) ^ 2 * sin t ^ 2 / (y + (-r) * cos t) :=
      integral_congr harg
    _ = _ := by
      simpa only [neg_sq] using
        integral_sinSq_div_cos (y := y) (r := -r) (by rwa [abs_neg, abs_of_nonneg hr])

theorem shifted_semicircle_stieltjes {r s : ℝ} (hr : 0 ≤ r) (hy : r < 1 + s) :
    (∫ x in 1 - r..1 + r, sqrt (r ^ 2 - (x - 1) ^ 2) / (x + s)) =
      π * (1 + s - sqrt ((1 + s) ^ 2 - r ^ 2)) := by
  let g (x : ℝ) := sqrt (r ^ 2 - (x - 1) ^ 2) / (x + s)
  have h := integral_comp_add_right (a := -r) (b := r) (f := g) 1
  change (∫ x in 1 - r..1 + r, g x) = _
  rw [show 1 - r = -r + 1 by ring, add_comm 1 r, ← h]
  calc
    _ = ∫ x in -r..r, sqrt (r ^ 2 - x ^ 2) / (1 + s + x) := by
      apply integral_congr
      intro x _
      simp only [g, add_sub_cancel_right]
      rw [show x + 1 + s = 1 + s + x by ring]
    _ = _ := semicircle_stieltjes hr hy

theorem semicircle_integral {r : ℝ} (hr : 0 ≤ r) :
    (∫ x in -r..r, sqrt (r ^ 2 - x ^ 2)) = π * r ^ 2 / 2 := by
  let g (x : ℝ) := sqrt (r ^ 2 - x ^ 2)
  let f (t : ℝ) := -r * cos t
  have hf (t : ℝ) : HasDerivAt f (r * sin t) t := by
    simpa [f] using (hasDerivAt_cos t).const_mul (-r)
  have hg : Continuous g := continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
  have hchange := integral_comp_mul_deriv (a := 0) (b := π) (fun t _ => hf t)
    ((continuous_sin.const_mul r).continuousOn) hg
  calc
    _ = ∫ t in 0..π, (g ∘ f) t * (r * sin t) := by
      simpa [f, g] using hchange.symm
    _ = ∫ t in 0..π, r ^ 2 * sin t ^ 2 := by
      apply integral_congr
      intro t ht
      simp only [Function.comp_apply, g, f, sqrt_semicircle_cos hr ht]
      ring
    _ = _ := by
      rw [integral_const_mul, integral_sin_sq]
      simp
      ring

theorem shifted_semicircle_integral {r : ℝ} (hr : 0 ≤ r) :
    (∫ x in 1 - r..1 + r, sqrt (r ^ 2 - (x - 1) ^ 2)) = π * r ^ 2 / 2 := by
  let g (x : ℝ) := sqrt (r ^ 2 - (x - 1) ^ 2)
  have h := integral_comp_add_right (a := -r) (b := r) (f := g) 1
  change (∫ x in 1 - r..1 + r, g x) = _
  rw [show 1 - r = -r + 1 by ring, add_comm 1 r, ← h]
  simpa only [g, add_sub_cancel_right] using semicircle_integral hr

theorem semicircle_rateRadius_lt_one {p : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1) :
    2 * sqrt (p * (1 - p)) < 1 := by
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hs := sq_sqrt (mul_nonneg (by linarith : 0 ≤ p) hq)
  have hn := sqrt_nonneg (p * (1 - p))
  by_contra! h
  nlinarith [sq_pos_of_pos (show 0 < 2 * p - 1 by linarith),
    mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2 * sqrt (p * (1 - p)) + 1 by positivity)]

theorem rateDensity_stieltjes {p s : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (hs : 0 ≤ s) :
    let r := 2 * sqrt (p * (1 - p))
    (∫ x in 1 - r..1 + r, (sqrt (r ^ 2 - (x - 1) ^ 2) / (2 * π * (1 - p))) / (x + s)) =
      (1 + s - sqrt ((1 + s) ^ 2 - 4 * p * (1 - p))) / (2 * (1 - p)) := by
  dsimp only
  set r := 2 * sqrt (p * (1 - p))
  have hr : 0 ≤ r := by positivity
  have hr1 : r < 1 := semicircle_rateRadius_lt_one hp hp1.le
  have hq : 0 < 1 - p := by linarith
  have hrsq : r ^ 2 = 4 * p * (1 - p) := by
    change (2 * sqrt (p * (1 - p))) ^ 2 = _
    rw [mul_pow, sq_sqrt (by positivity)]
    ring
  calc
    _ = ∫ x in 1 - r..1 + r,
        (2 * π * (1 - p))⁻¹ * (sqrt (r ^ 2 - (x - 1) ^ 2) / (x + s)) := by
      apply integral_congr
      intro x _
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by
      rw [integral_const_mul, shifted_semicircle_stieltjes hr (by linarith), hrsq]
      field_simp [Real.pi_ne_zero, hq.ne']

theorem rateDensity_mixing_mass {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    let r := 2 * sqrt (p * (1 - p))
    (∫ x in 1 - r..1 + r, (sqrt (r ^ 2 - (x - 1) ^ 2) / (2 * π * (1 - p))) / x) = 1 := by
  have hs : sqrt (1 - 4 * p * (1 - p)) = 2 * p - 1 := by
    rw [show 1 - 4 * p * (1 - p) = (2 * p - 1) ^ 2 by ring,
      sqrt_sq_eq_abs, abs_of_nonneg (by linarith)]
  have he := rateDensity_stieltjes hp hp1 (s := 0) le_rfl
  simp only [add_zero, one_pow, hs] at he
  dsimp only
  rw [he, show 1 - (2 * p - 1) = 2 * (1 - p) by ring,
    div_self (by linarith : 2 * (1 - p) ≠ 0)]

end MO314793

namespace MO314793

open Finset OMA.S_mo_314793

private def binomialTerm (u : ℝ) (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * u ^ (n - k) * (1 - u) ^ k

private theorem binomialTerm_succ (u : ℝ) {n k : ℕ} (hk : k < n) :
    binomialTerm u (n + 1) (k + 1) =
      (1 - u) * binomialTerm u n k + u * binomialTerm u n (k + 1) := by
  unfold binomialTerm
  rw [Nat.choose_succ_succ', Nat.cast_add,
    show n + 1 - (k + 1) = n - k by omega,
    show n - k = (n - (k + 1)) + 1 by omega, pow_succ (1 - u), pow_succ u]
  ring

private theorem binomialTail_succ (u : ℝ) (a b : ℕ) :
    (∑ k ∈ range (b + 2), binomialTerm u (a + (b + 1) + 1) k) =
      (∑ k ∈ range (b + 1), binomialTerm u (a + b + 1) k) +
        ((a + b + 1).choose (b + 1) : ℝ) * u ^ (a + 1) * (1 - u) ^ (b + 1) := by
  let n := a + b + 1
  have hn : a + (b + 1) + 1 = n + 1 := by dsimp [n]; omega
  have hnb : n - (b + 1) = a := by dsimp [n]; omega
  rw [hn]
  calc
    _ = binomialTerm u (n + 1) 0 +
        ∑ k ∈ range (b + 1), binomialTerm u (n + 1) (k + 1) := by
      rw [sum_range_succ', add_comm]
    _ = u * binomialTerm u n 0 +
        ∑ k ∈ range (b + 1), ((1 - u) * binomialTerm u n k + u * binomialTerm u n (k + 1)) := by
      congr 1
      · simp [binomialTerm, pow_succ, mul_comm]
      · apply sum_congr rfl
        intro k hk
        exact binomialTerm_succ u (by dsimp [n]; exact (mem_range.mp hk).trans_le (by omega))
    _ = (1 - u) * (∑ k ∈ range (b + 1), binomialTerm u n k) +
        u * (∑ k ∈ range (b + 2), binomialTerm u n k) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_range_succ' (binomialTerm u n) (b + 1)]
      ring
    _ = _ := by
      rw [sum_range_succ (binomialTerm u n) (b + 1), binomialTerm, hnb, pow_succ u]
      ring

private theorem binomialTail_eq_waitingSum (u : ℝ) (a b : ℕ) :
    (∑ k ∈ range (b + 1), binomialTerm u (a + b + 1) k) =
      ∑ k ∈ range (b + 1), ((a + k).choose k : ℝ) * u ^ (a + 1) * (1 - u) ^ k := by
  induction b with
  | zero => simp [binomialTerm]
  | succ b ih =>
    rw [binomialTail_succ, ih, sum_range_succ _ (b + 1), Nat.add_assoc]

theorem winsGivenCounts_eq_waitingSum (u : ℝ) (i j : ℕ) :
    winsGivenCounts u i j =
      ∑ k ∈ range (2 * j + 1), ((2 * i + k).choose k : ℝ) * u ^ (2 * i + 1) * (1 - u) ^ k := by
  unfold winsGivenCounts
  calc
    _ = ∑ k ∈ range (2 * j + 1), binomialTerm u (2 * i + 2 * j + 1) k := by
      rw [← sum_range_reflect (binomialTerm u (2 * i + 2 * j + 1)) (2 * j + 1)]
      apply sum_congr rfl
      intro k hk
      have hk' := mem_range.mp hk
      unfold binomialTerm
      rw [show 2 * j + 1 - 1 - k = 2 * j - k by omega,
        show 2 * i + 2 * j + 1 - (2 * j - k) = 2 * i + 1 + k by omega,
        ← Nat.choose_symm (show 2 * i + 1 + k ≤ 2 * i + 2 * j + 1 by omega),
        show 2 * i + 2 * j + 1 - (2 * i + 1 + k) = 2 * j - k by omega]
    _ = _ := binomialTail_eq_waitingSum u (2 * i) (2 * j)

open Real MeasureTheory Set

noncomputable def erlangDensity (a : ℕ) (v t : ℝ) : ℝ :=
  v ^ (a + 1) / (a.factorial : ℝ) * (t ^ a * exp (-(v * t)))

noncomputable def erlangTail (b : ℕ) (t : ℝ) : ℝ :=
  exp (-t) * ∑ k ∈ range (b + 1), t ^ k / (k.factorial : ℝ)

theorem integrableOn_pow_exp_neg_mul (n : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ n * exp (-(r * t))) (Ioi 0) := by
  simpa only [rpow_natCast, rpow_one, neg_mul] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) zero_lt_one hr

theorem integral_pow_exp_neg_mul (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (∫ t in Ioi (0 : ℝ), t ^ n * exp (-(r * t))) = (n.factorial : ℝ) / r ^ (n + 1) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (by positivity) hr
  simp only [add_sub_cancel_right, rpow_natCast] at h
  rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by simp, rpow_natCast] at h
  rw [Nat.cast_succ, Gamma_nat_eq_factorial, div_pow, one_pow, div_mul_eq_mul_div, one_mul] at h
  exact h

theorem integral_erlangDensity_exp {v s : ℝ} (hv : 0 < v) (hs : 0 ≤ s) (a : ℕ) :
    (∫ t in Ioi (0 : ℝ), erlangDensity a v t * exp (-(s * t))) =
      (v / (v + s)) ^ (a + 1) := by
  have hvs : 0 < v + s := by linarith
  have hf : (a.factorial : ℝ) ≠ 0 := by positivity
  calc
    _ = ∫ t in Ioi (0 : ℝ), (v ^ (a + 1) / (a.factorial : ℝ)) *
          (t ^ a * exp (-((v + s) * t))) := by
      apply integral_congr_ae
      filter_upwards with t
      rw [erlangDensity, show -((v + s) * t) = -(v * t) + -(s * t) by ring, exp_add]
      ring
    _ = _ := by
      rw [integral_const_mul, integral_pow_exp_neg_mul _ hvs, div_pow]
      field_simp [hf, hvs.ne']

theorem integral_erlangDensity {v : ℝ} (hv : 0 < v) (a : ℕ) :
    (∫ t in Ioi (0 : ℝ), erlangDensity a v t) = 1 := by
  simpa [hv.ne'] using integral_erlangDensity_exp hv (le_refl (0 : ℝ)) a

theorem erlangDensity_scale (a : ℕ) (v t : ℝ) :
    erlangDensity a v t = v * erlangDensity a 1 (v * t) := by
  simp only [erlangDensity, one_pow, one_mul, mul_pow, pow_succ v]
  ring

private theorem erlangTail_succ (b : ℕ) (t : ℝ) :
    erlangTail (b + 1) t = erlangTail b t + erlangDensity (b + 1) 1 t := by
  simp only [erlangTail, sum_range_succ _ (b + 1), mul_add, erlangDensity, one_pow, one_mul]
  ring

theorem hasDerivAt_erlangTail (b : ℕ) (t : ℝ) :
    HasDerivAt (erlangTail b) (-erlangDensity b 1 t) t := by
  induction b with
  | zero =>
    have hfun : erlangTail 0 = fun x => exp (-x) := by
      funext x
      simp [erlangTail]
    simpa [hfun, erlangDensity] using ((hasDerivAt_id t).neg.exp)
  | succ b ih =>
    have hpow : HasDerivAt (fun x : ℝ => x ^ (b + 1)) ((b + 1 : ℝ) * t ^ b) t := by
      simpa using (hasDerivAt_pow (b + 1) t)
    have hexp : HasDerivAt (fun x : ℝ => exp (-x)) (-exp (-t)) t := by
      simpa using ((hasDerivAt_id t).neg.exp)
    have h := ih.add ((hpow.mul hexp).const_mul (1 / ((b + 1).factorial : ℝ)))
    have hfun : erlangTail (b + 1) = erlangTail b +
        fun x => 1 / ((b + 1).factorial : ℝ) * (x ^ (b + 1) * exp (-x)) := by
      funext x
      rw [erlangTail_succ]
      simp [erlangDensity]
    rw [hfun]
    convert h using 1 <;> try rfl
    simp only [erlangDensity, one_pow, one_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hfac : (b.factorial : ℝ) ≠ 0 := by positivity
    have hb : (b : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hfac, hb]
    ring

open Filter
open scoped Topology

private theorem tendsto_erlangTail (b : ℕ) :
    Tendsto (erlangTail b) atTop (𝓝 0) := by
  induction b with
  | zero =>
    apply (tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).congr
    intro x
    simp [erlangTail]
  | succ b ih =>
    have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero (b + 1)).const_mul
      (1 / ((b + 1).factorial : ℝ))
    have hh := ih.add h
    rw [mul_zero, add_zero] at hh
    apply hh.congr
    intro x
    simp [erlangTail_succ, erlangDensity]

theorem erlangTail_eq_integral (b : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    erlangTail b t = ∫ x in Ioi t, erlangDensity b 1 x := by
  have hi : IntegrableOn (erlangDensity b 1) (Ioi (0 : ℝ)) := by
    have heq : erlangDensity b 1 = fun x =>
        (1 / (b.factorial : ℝ)) * (x ^ b * exp (-(1 * x))) := by
      funext x
      simp only [erlangDensity, one_pow]
    rw [heq]
    exact (integrableOn_pow_exp_neg_mul b zero_lt_one).const_mul _
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x (_ : x ∈ Ici t) => hasDerivAt_erlangTail b x)
    (hi.neg.mono_set (Ioi_subset_Ioi ht)) (tendsto_erlangTail b)
  rw [integral_neg, zero_sub, neg_inj] at h
  exact h.symm

private theorem erlangProductTerm (a k : ℕ) {v : ℝ} (hv : 0 < v) :
    (∫ t in Ioi (0 : ℝ), (v ^ (a + 1) / ((a.factorial : ℝ) * (k.factorial : ℝ))) *
        (t ^ (a + k) * exp (-((v + 1) * t)))) =
      ((a + k).choose k : ℝ) * (v / (1 + v)) ^ (a + 1) * (1 - v / (1 + v)) ^ k := by
  have hv1 : 0 < v + 1 := by positivity
  have hc : ((a + k).choose k : ℝ) * (a.factorial : ℝ) * (k.factorial : ℝ) =
      ((a + k).factorial : ℝ) := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial a k
  rw [integral_const_mul, integral_pow_exp_neg_mul _ hv1, ← hc]
  rw [show 1 + v = v + 1 by ring, show 1 - v / (v + 1) = 1 / (v + 1) by
    field_simp [hv1.ne']; ring]
  rw [div_pow, div_pow, one_pow, show a + k + 1 = (a + 1) + k by omega, pow_add]
  field_simp [hv1.ne', show (a.factorial : ℝ) ≠ 0 by positivity,
    show (k.factorial : ℝ) ≠ 0 by positivity]
  ring

theorem winsGivenCounts_eq_integral {v : ℝ} (hv : 0 < v) (i j : ℕ) :
    winsGivenCounts (v / (1 + v)) i j =
      ∫ t in Ioi (0 : ℝ), erlangDensity (2 * i) v t * erlangTail (2 * j) t := by
  rw [winsGivenCounts_eq_waitingSum]
  simp_rw [← erlangProductTerm (2 * i) _ hv]
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards with t
    unfold erlangDensity erlangTail
    rw [← mul_assoc, mul_sum]
    apply sum_congr rfl
    intro k _
    rw [pow_add, show -((v + 1) * t) = -(v * t) + -t by ring, exp_add]
    ring
  · intro k _
    exact (integrableOn_pow_exp_neg_mul (2 * i + k) (by positivity : 0 < v + 1)).const_mul _

end MO314793

namespace MO314793

open MeasureTheory Set Real BoundedContinuousFunction

private theorem unitInterval_measure_ext
    {μ ν : Measure (Icc (0 : ℝ) 1)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, (∫ x, (x : ℝ) ^ n ∂μ) = ∫ x, (x : ℝ) ^ n ∂ν) : μ = ν := by
  let S := Icc (0 : ℝ) 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp isCompact_Icc
  have : PolishSpace S := (isClosed_Icc (α := ℝ) (a := 0) (b := 1)).polishSpace
  let A : StarSubalgebra ℝ C(S, ℝ) :=
    { polynomialFunctions S with
      star_mem' := fun {f} hf => by
        have he : star f = f := by ext x; rfl
        rwa [he] }
  let B := A.comap (toContinuousMapStarₐ ℝ)
  apply ext_of_forall_mem_subalgebra_integral_eq_of_polish (A := B)
  · refine Subalgebra.separatesPoints_monotone ?_ (polynomialFunctions_separatesPoints S)
    intro f hf
    let g := mkOfCompact f
    have hg : toContinuousMapStarₐ ℝ g = f := by ext x; rfl
    exact StarSubalgebra.mem_map.mpr ⟨g, by change toContinuousMapStarₐ ℝ g ∈ A; rwa [hg], hg⟩
  · intro g hg
    change toContinuousMapStarₐ ℝ g ∈ polynomialFunctions S at hg
    rw [← SetLike.mem_coe, polynomialFunctions_coe] at hg
    obtain ⟨p, hp⟩ := hg
    have he (x : S) : g x = p.eval (x : ℝ) := congrArg (fun f : C(S, ℝ) => f x) hp.symm
    have hi (n : ℕ) (ρ : Measure S) [IsFiniteMeasure ρ] :
        Integrable (fun x : S => (x : ℝ) ^ n) ρ :=
      (mkOfCompact (⟨_, continuous_subtype_val.pow n⟩ : C(S, ℝ))).integrable (μ := ρ)
    simp_rw [he, Polynomial.eval_eq_sum_range]
    rw [integral_finsetSum, integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro n _
      rw [integral_const_mul, integral_const_mul, h]
    · intro n _
      exact (hi n ν).const_mul _
    · intro n _
      exact (hi n μ).const_mul _

theorem measure_eq_of_laplace_nat
    {μ ν : Measure (Ici (0 : ℝ))} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, (∫ t, exp (-(n * (t : ℝ))) ∂μ) =
      ∫ t, exp (-(n * (t : ℝ))) ∂ν) : μ = ν := by
  let f : Ici (0 : ℝ) → Icc (0 : ℝ) 1 :=
    fun t => ⟨exp (-(t : ℝ)), (exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr t.property)⟩
  have hc : Continuous f := (continuous_exp.comp continuous_subtype_val.neg).subtype_mk _
  have : PolishSpace (Ici (0 : ℝ)) := (isClosed_Ici (a := (0 : ℝ))).polishSpace
  have hf : MeasurableEmbedding f :=
    hc.measurableEmbedding fun x y hxy =>
      Subtype.ext (neg_injective (exp_injective (congrArg Subtype.val hxy)))
  apply hf.map_injective
  apply unitInterval_measure_ext
  intro n
  have hm : Measurable (fun x : Icc (0 : ℝ) 1 => (x : ℝ) ^ n) :=
    (continuous_subtype_val.pow n).measurable
  rw [integral_map hf.measurable.aemeasurable hm.aestronglyMeasurable,
      integral_map hf.measurable.aemeasurable hm.aestronglyMeasurable]
  simpa only [f, ← exp_nat_mul, mul_neg] using h n

theorem restrict_Ici_eq_of_laplace_nat {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, (∫ t in Ici 0, exp (-(n * t)) ∂μ) =
      ∫ t in Ici 0, exp (-(n * t)) ∂ν) :
    μ.restrict (Ici 0) = ν.restrict (Ici 0) := by
  let f : Ici (0 : ℝ) → ℝ := Subtype.val
  have he : μ.comap f = ν.comap f := by
    apply measure_eq_of_laplace_nat
    intro n
    exact (integral_subtype_comap (μ := μ) measurableSet_Ici
      (fun t => exp (-(n * t)))).trans ((h n).trans
        (integral_subtype_comap (μ := ν) measurableSet_Ici (fun t => exp (-(n * t)))).symm)
  simpa only [f, map_comap_subtype_coe measurableSet_Ici] using congrArg (Measure.map f) he

theorem restrict_Ioi_eq_of_laplace_nat {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, (∫ t in Ioi 0, exp (-(n * t)) ∂μ) =
      ∫ t in Ioi 0, exp (-(n * t)) ∂ν) :
    μ.restrict (Ioi 0) = ν.restrict (Ioi 0) := by
  have hr (ρ : Measure ℝ) :
      (ρ.restrict (Ioi 0)).restrict (Ici 0) = ρ.restrict (Ioi 0) := by
    rw [Measure.restrict_restrict measurableSet_Ici, inter_eq_right.mpr Ioi_subset_Ici_self]
  have he := restrict_Ici_eq_of_laplace_nat
    (μ := μ.restrict (Ioi 0)) (ν := ν.restrict (Ioi 0)) (fun n => by
      simpa only [hr] using h n)
  simpa only [hr] using he

end MO314793

namespace MO314793

open MeasureTheory Set Real OMA.S_mo_314793

noncomputable def densityOn (s : Set ℝ) (d : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict s).withDensity (fun t => ENNReal.ofReal (d t))

theorem densityOn_apply_univ {s : Set ℝ} {d : ℝ → ℝ}
    (hi : IntegrableOn d s) (hn : 0 ≤ᵐ[volume.restrict s] d) :
    densityOn s d univ = ENNReal.ofReal (∫ t in s, d t) := by
  rw [densityOn, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal hi hn]

theorem integral_densityOn {s : Set ℝ} {d : ℝ → ℝ}
    (hm : Measurable d) (hn : 0 ≤ᵐ[volume.restrict s] d) (f : ℝ → ℝ) :
    (∫ t, f t ∂densityOn s d) = ∫ t in s, d t * f t := by
  rw [densityOn, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f]
  apply integral_congr_ae
  filter_upwards [hn] with t ht
  rw [Pi.zero_apply] at ht
  rw [ENNReal.toReal_ofReal ht, smul_eq_mul]

theorem densityOn_compl {s : Set ℝ} (hs : MeasurableSet s) (d : ℝ → ℝ) :
    densityOn s d sᶜ = 0 := by
  rw [densityOn, withDensity_apply _ hs.compl, Measure.restrict_restrict hs.compl,
    compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]

theorem erlangDensity_nonneg (a : ℕ) {v t : ℝ} (hv : 0 ≤ v) (ht : 0 ≤ t) :
    0 ≤ erlangDensity a v t := by
  unfold erlangDensity
  positivity

theorem erlangDensity_continuous (a : ℕ) (v : ℝ) : Continuous (erlangDensity a v) := by
  unfold erlangDensity
  fun_prop

theorem erlangDensity_integrableOn (a : ℕ) {v : ℝ} (hv : 0 < v) :
    IntegrableOn (erlangDensity a v) (Ioi 0) :=
  (integrableOn_pow_exp_neg_mul a hv).const_mul _

noncomputable def erlangTerm (p v : ℝ) (i : ℕ) : Measure ℝ :=
  densityOn (Ioi 0) (fun t => hitMass p i * erlangDensity (2 * i) v t)

noncomputable def erlangMixture (p v : ℝ) : Measure ℝ :=
  Measure.sum (erlangTerm p v)

theorem erlangTerm_univ {p v : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hv : 0 < v) (i : ℕ) :
    erlangTerm p v i univ = ENNReal.ofReal (hitMass p i) := by
  rw [erlangTerm, densityOn_apply_univ ((erlangDensity_integrableOn _ hv).const_mul _),
    integral_const_mul, integral_erlangDensity hv, mul_one]
  exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
    mul_nonneg (hitMass_nonneg hp hp1 i) (erlangDensity_nonneg _ hv.le ht.le)

theorem erlangMixture_univ {p v : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1) (hv : 0 < v) :
    erlangMixture p v univ = 1 := by
  rw [erlangMixture, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [erlangTerm_univ (by linarith : 0 ≤ p) hp1 hv]
  rw [← ENNReal.ofReal_tsum_of_nonneg (hitMass_nonneg (by linarith) hp1)
    (summable_hitMass hp hp1), tsum_hitMass hp hp1, ENNReal.ofReal_one]

theorem erlangMixture_restrict (p v : ℝ) :
    (erlangMixture p v).restrict (Ioi 0) = erlangMixture p v := by
  apply Measure.restrict_eq_self_of_ae_mem
  change erlangMixture p v (Ioi 0)ᶜ = 0
  rw [erlangMixture, Measure.sum_apply _ measurableSet_Ioi.compl]
  simp only [erlangTerm, densityOn_compl measurableSet_Ioi, tsum_zero]

theorem integral_erlangTerm {p v : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hv : 0 < v)
    (i : ℕ) (f : ℝ → ℝ) :
    (∫ t, f t ∂erlangTerm p v i) = hitMass p i * ∫ t in Ioi 0, erlangDensity (2 * i) v t * f t := by
  rw [erlangTerm, integral_densityOn ((erlangDensity_continuous _ _).const_mul _).measurable,
    ← integral_const_mul]
  · simp only [mul_assoc]
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      mul_nonneg (hitMass_nonneg hp hp1 i) (erlangDensity_nonneg _ hv.le ht.le)

theorem erlangMixture_laplace {p v s : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1)
    (hv : 0 < v) (hs : 0 ≤ s) :
    (∫ t, exp (-(s * t)) ∂erlangMixture p v) =
      let y := 1 + s / v
      (y - sqrt (y ^ 2 - 4 * p * (1 - p))) / (2 * (1 - p)) := by
  have : IsFiniteMeasure (erlangMixture p v) := ⟨by rw [erlangMixture_univ hp hp1.le hv]; exact ENNReal.one_lt_top⟩
  have hi : Integrable (fun t : ℝ => exp (-(s * t))) (erlangMixture p v) := by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    have ht : ∀ᵐ t ∂erlangMixture p v, t ∈ Ioi (0 : ℝ) := by
      nth_rw 1 [← erlangMixture_restrict p v]
      exact ae_restrict_mem measurableSet_Ioi
    filter_upwards [ht] with t ht
    rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg hs ht.le)
  rw [erlangMixture, integral_sum_measure hi]
  simp_rw [integral_erlangTerm (by linarith : 0 ≤ p) hp1.le hv, integral_erlangDensity_exp hv hs]
  have he : v / (v + s) = (1 + s / v)⁻¹ := by
    have hvs : v + s ≠ 0 := by linarith
    field_simp [hv.ne', hvs]
  rw [he, hitMass_laplace hp hp1 (by linarith [div_nonneg hs hv.le] : 1 ≤ 1 + s / v)]

noncomputable def rateRadius (p : ℝ) : ℝ := 2 * sqrt (p * (1 - p))

noncomputable def rateInterval (p : ℝ) : Set ℝ := Icc (1 - rateRadius p) (1 + rateRadius p)

noncomputable def rateDensity (p x : ℝ) : ℝ :=
  (sqrt (rateRadius p ^ 2 - (x - 1) ^ 2) / (2 * π * (1 - p))) / x

noncomputable def rateMeasure (p : ℝ) : Measure ℝ :=
  densityOn (rateInterval p) (rateDensity p)

theorem rateInterval_pos {p x : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1) (hx : x ∈ rateInterval p) :
    0 < x := by
  have hr : rateRadius p < 1 := semicircle_rateRadius_lt_one hp hp1
  exact (sub_pos.mpr hr).trans_le hx.1

theorem rateMeasure_univ {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    rateMeasure p univ = 1 := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hc : ContinuousOn (rateDensity p) (rateInterval p) := by
    unfold rateDensity
    refine ContinuousOn.div (by fun_prop) continuous_id.continuousOn fun x hx =>
      (rateInterval_pos hp hp1.le hx).ne'
  have hn : 0 ≤ᵐ[volume.restrict (rateInterval p)] rateDensity p :=
    ae_restrict_of_forall_mem measurableSet_Icc fun x hx => by
      have := rateInterval_pos hp hp1.le hx
      unfold rateDensity
      positivity
  have hr : 0 ≤ rateRadius p := by unfold rateRadius; positivity
  rw [rateMeasure, densityOn_apply_univ (hc.integrableOn_compact (show IsCompact (rateInterval p) from isCompact_Icc)) hn]
  unfold rateInterval
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith :
    1 - rateRadius p ≤ 1 + rateRadius p)]
  change ENNReal.ofReal _ = 1
  rw [show (∫ x in 1 - rateRadius p..1 + rateRadius p, rateDensity p x) = 1 from
    rateDensity_mixing_mass hp hp1, ENNReal.ofReal_one]

theorem ae_rateMeasure_pos {p : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1) :
    ∀ᵐ x ∂rateMeasure p, 0 < x := by
  have h : ∀ᵐ x ∂rateMeasure p, x ∈ rateInterval p :=
    densityOn_compl (s := rateInterval p) measurableSet_Icc _
  exact h.mono fun _ hx => rateInterval_pos hp hp1 hx

noncomputable def standardExponential : Measure ℝ :=
  densityOn (Ioi 0) (erlangDensity 0 1)

theorem standardExponential_univ : standardExponential univ = 1 := by
  rw [standardExponential, densityOn_apply_univ (erlangDensity_integrableOn 0 zero_lt_one),
    integral_erlangDensity zero_lt_one, ENNReal.ofReal_one]
  exact ae_restrict_of_forall_mem measurableSet_Ioi fun _ hx =>
    erlangDensity_nonneg _ zero_le_one hx.le

theorem ae_standardExponential_pos : ∀ᵐ t ∂standardExponential, 0 < t :=
  densityOn_compl (s := Ioi 0) measurableSet_Ioi _

noncomputable def scaledClock (v : ℝ) (z : ℝ × ℝ) : ℝ := z.2 / (v * z.1)

theorem scaledClock_measurable (v : ℝ) : Measurable (scaledClock v) := by
  unfold scaledClock
  fun_prop

noncomputable def exponentialMixture (p v : ℝ) : Measure ℝ :=
  (rateMeasure p |>.prod standardExponential).map (scaledClock v)

theorem exponentialMixture_univ {p v : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    exponentialMixture p v univ = 1 := by
  have : IsFiniteMeasure standardExponential := ⟨by rw [standardExponential_univ]; exact ENNReal.one_lt_top⟩
  rw [exponentialMixture, Measure.map_apply (scaledClock_measurable v) MeasurableSet.univ,
    preimage_univ, ← univ_prod_univ, Measure.prod_prod, rateMeasure_univ hp hp1, standardExponential_univ, one_mul]

theorem ae_scaledClock_pos {p v : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (hv : 0 < v) :
    ∀ᵐ z ∂(rateMeasure p).prod standardExponential, 0 < scaledClock v z := by
  have : IsFiniteMeasure standardExponential := ⟨by rw [standardExponential_univ]; exact ENNReal.one_lt_top⟩
  apply (Measure.ae_prod_iff_ae_ae ((scaledClock_measurable v) measurableSet_Ioi)).mpr
  filter_upwards [ae_rateMeasure_pos hp hp1.le] with x hx
  filter_upwards [ae_standardExponential_pos] with t ht
  exact div_pos ht (mul_pos hv hx)

theorem exponentialMixture_restrict {p v : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (hv : 0 < v) :
    (exponentialMixture p v).restrict (Ioi 0) = exponentialMixture p v := by
  apply Measure.restrict_eq_self_of_ae_mem
  change ∀ᵐ x ∂exponentialMixture p v, 0 < x
  rw [exponentialMixture, ae_map_iff (scaledClock_measurable v).aemeasurable measurableSet_Ioi]
  exact ae_scaledClock_pos hp hp1 hv

theorem exponentialMixture_laplace {p v s : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1)
    (hv : 0 < v) (hs : 0 ≤ s) :
    (∫ t, exp (-(s * t)) ∂exponentialMixture p v) =
      let y := 1 + s / v
      (y - sqrt (y ^ 2 - 4 * p * (1 - p))) / (2 * (1 - p)) := by
  have : IsFiniteMeasure standardExponential := ⟨by rw [standardExponential_univ]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure (rateMeasure p) := ⟨by rw [rateMeasure_univ hp hp1]; exact ENNReal.one_lt_top⟩
  let f (z : ℝ × ℝ) := exp (-(s * scaledClock v z))
  have hm : Measurable f := continuous_exp.measurable.comp
    (((measurable_const.mul (scaledClock_measurable v))).neg)
  have hi : Integrable f ((rateMeasure p).prod standardExponential) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
    filter_upwards [ae_scaledClock_pos hp hp1 hv] with z hz
    rw [show f z = exp (-(s * scaledClock v z)) by rfl, Real.norm_of_nonneg (exp_pos _).le,
      exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg hs hz.le)
  have hone (x : ℝ) (hx : 0 < x) :
      (∫ t, f (x, t) ∂standardExponential) = x / (x + s / v) := by
    have hvx := mul_pos hv hx
    have hsx := div_nonneg hs hvx.le
    rw [standardExponential, integral_densityOn (erlangDensity_continuous _ _).measurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht => erlangDensity_nonneg _ zero_le_one ht.le)]
    simp only [f, scaledClock]
    simp_rw [show ∀ t : ℝ, s * (t / (v * x)) = (s / (v * x)) * t by intro t; ring]
    rw [integral_erlangDensity_exp zero_lt_one hsx, Nat.zero_add, pow_one]
    have h1 : 0 < 1 + s / (v * x) := by linarith
    have h2 : 0 < x + s / v := by linarith [div_nonneg hs hv.le]
    field_simp [hv.ne', hx.ne', h1.ne', h2.ne']
  rw [exponentialMixture, integral_map (scaledClock_measurable v).aemeasurable
    (by fun_prop : Continuous (fun t : ℝ => exp (-(s * t)))).measurable.aestronglyMeasurable]
  change (∫ z, f z ∂(rateMeasure p).prod standardExponential) = _
  rw [integral_prod f hi]
  have he : (∫ x, ∫ t, f (x, t) ∂standardExponential ∂rateMeasure p) =
      ∫ x, x / (x + s / v) ∂rateMeasure p := by
    apply integral_congr_ae
    filter_upwards [ae_rateMeasure_pos hp hp1.le] with x hx
    exact hone x hx
  rw [he, rateMeasure, integral_densityOn (by unfold rateDensity; fun_prop)]
  · have hr : 0 ≤ rateRadius p := by unfold rateRadius; positivity
    rw [show rateInterval p = Icc (1 - rateRadius p) (1 + rateRadius p) from rfl,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith :
        1 - rateRadius p ≤ 1 + rateRadius p)]
    refine Eq.trans (intervalIntegral.integral_congr ?_) (rateDensity_stieltjes hp hp1 (div_nonneg hs hv.le))
    intro x hx
    rw [uIcc_of_le (by linarith : 1 - rateRadius p ≤ 1 + rateRadius p)] at hx
    have hx0 := rateInterval_pos hp hp1.le hx
    have hxv : 0 < x + s / v := by linarith [div_nonneg hs hv.le]
    unfold rateDensity
    field_simp [hx0.ne', hxv.ne', hv.ne']
    simp only [rateRadius, mul_pow]
  · refine ae_restrict_of_forall_mem measurableSet_Icc fun x hx => ?_
    have := rateInterval_pos hp hp1.le hx
    have : 0 < 1 - p := sub_pos.mpr hp1
    unfold rateDensity
    positivity

theorem erlangMixture_eq_exponentialMixture {p v : ℝ}
    (hp : 1 / 2 < p) (hp1 : p < 1) (hv : 0 < v) :
    erlangMixture p v = exponentialMixture p v := by
  have : IsFiniteMeasure (erlangMixture p v) := ⟨by rw [erlangMixture_univ hp hp1.le hv]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure (exponentialMixture p v) := ⟨by rw [exponentialMixture_univ hp hp1]; exact ENNReal.one_lt_top⟩
  have h := restrict_Ioi_eq_of_laplace_nat (μ := erlangMixture p v) (ν := exponentialMixture p v)
    (fun n => by
      rw [erlangMixture_restrict, exponentialMixture_restrict hp hp1 hv,
        erlangMixture_laplace hp hp1 hv (Nat.cast_nonneg n),
        exponentialMixture_laplace hp hp1 hv (Nat.cast_nonneg n)])
  simpa only [erlangMixture_restrict, exponentialMixture_restrict hp hp1 hv] using h

end MO314793

namespace MO314793

open MeasureTheory Set Real OMA.S_mo_314793

private noncomputable def ahead (t u : ℝ) : ℝ := (Ioi t).indicator (fun _ => 1) u

private theorem ahead_measurable : Measurable (Function.uncurry ahead) := by
  change Measurable ({z : ℝ × ℝ | z.1 < z.2}.indicator (fun _ => (1 : ℝ)))
  exact measurable_const.indicator (measurableSet_lt measurable_fst measurable_snd)

private theorem norm_ahead_le_one (t u : ℝ) : ‖ahead t u‖ ≤ 1 := by
  by_cases h : u ∈ Ioi t <;> simp [ahead, h]

noncomputable def raceTail (μ : Measure ℝ) (t : ℝ) : ℝ := ∫ u, ahead t u ∂μ

theorem raceTail_measurable (μ : Measure ℝ) [SFinite μ] : Measurable (raceTail μ) :=
  ahead_measurable.stronglyMeasurable.integral_prod_right'.measurable

theorem norm_raceTail_le_one {μ : Measure ℝ} (hμ : μ univ = 1) (t : ℝ) :
    ‖raceTail μ t‖ ≤ 1 := by
  have : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.one_lt_top⟩
  calc
    _ ≤ 1 * μ.real univ := norm_integral_le_of_norm_le_const (ae_of_all μ (norm_ahead_le_one t))
    _ = _ := by simp [measureReal_def, hμ]

theorem erlangTerm_raceTail {p t : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 < t) (j : ℕ) :
    raceTail (erlangTerm p 1 j) t = hitMass p j * erlangTail (2 * j) t := by
  rw [raceTail, integral_erlangTerm hp hp1 zero_lt_one, erlangTail_eq_integral _ ht.le]
  congr 1
  have he (u : ℝ) : erlangDensity (2 * j) 1 u * ahead t u =
      (Ioi t).indicator (erlangDensity (2 * j) 1) u := by
    by_cases h : u ∈ Ioi t <;> simp [ahead, h]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict_of_subset (Ioi_subset_Ioi ht.le)]

theorem raceTail_erlangMixture {p : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1) (t : ℝ) :
    HasSum (fun j => raceTail (erlangTerm p 1 j) t) (raceTail (erlangMixture p 1) t) := by
  have : IsFiniteMeasure (erlangMixture p 1) :=
    ⟨by rw [erlangMixture_univ hp hp1 zero_lt_one]; exact ENNReal.one_lt_top⟩
  apply hasSum_integral_measure
  change Integrable (ahead t) (erlangMixture p 1)
  exact Integrable.of_bound (measurable_const.indicator measurableSet_Ioi).aestronglyMeasurable
    1 (ae_of_all _ (norm_ahead_le_one t))

theorem winProbability_eq_raceIntegral {p v : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1) (hv : 0 < v) :
    winProbability p v = ∫ t, raceTail (erlangMixture p 1) t ∂erlangMixture p v := by
  have : IsFiniteMeasure (erlangMixture p 1) :=
    ⟨by rw [erlangMixture_univ hp hp1 zero_lt_one]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure (erlangMixture p v) :=
    ⟨by rw [erlangMixture_univ hp hp1 hv]; exact ENNReal.one_lt_top⟩
  have h0 : 0 ≤ p := by linarith
  have hi : Integrable (raceTail (erlangMixture p 1)) (erlangMixture p v) :=
    Integrable.of_bound (raceTail_measurable _).aestronglyMeasurable 1
      (ae_of_all _ (norm_raceTail_le_one (erlangMixture_univ hp hp1 zero_lt_one)))
  rw [winProbability, erlangMixture, integral_sum_measure hi]
  apply tsum_congr
  intro i
  have : IsFiniteMeasure (erlangTerm p v i) :=
    ⟨by rw [erlangTerm_univ h0 hp1 hv]; exact ENNReal.ofReal_lt_top⟩
  have hj (j : ℕ) : AEStronglyMeasurable (raceTail (erlangTerm p 1 j)) (erlangTerm p v i) := by
    have : IsFiniteMeasure (erlangTerm p 1 j) :=
      ⟨by rw [erlangTerm_univ h0 hp1 zero_lt_one]; exact ENNReal.ofReal_lt_top⟩
    exact (raceTail_measurable _).aestronglyMeasurable
  have hbound (j : ℕ) (t : ℝ) : ‖raceTail (erlangTerm p 1 j) t‖ ≤ hitMass p j := by
    have : IsFiniteMeasure (erlangTerm p 1 j) :=
      ⟨by rw [erlangTerm_univ h0 hp1 zero_lt_one]; exact ENNReal.ofReal_lt_top⟩
    calc
      _ ≤ 1 * (erlangTerm p 1 j).real univ :=
        norm_integral_le_of_norm_le_const (ae_of_all (erlangTerm p 1 j) (norm_ahead_le_one t))
      _ = _ := by rw [measureReal_def, erlangTerm_univ h0 hp1 zero_lt_one,
        ENNReal.toReal_ofReal (hitMass_nonneg h0 hp1 j), one_mul]
  have hswap := hasSum_integral_of_dominated_convergence (μ := erlangTerm p v i)
    (fun j (_ : ℝ) => hitMass p j) hj (fun j => ae_of_all _ (hbound j))
    (ae_of_all _ fun _ => summable_hitMass hp hp1)
    (integrable_const (∑' j, hitMass p j))
    (ae_of_all _ (raceTail_erlangMixture hp hp1))
  rw [← hswap.tsum_eq]
  apply tsum_congr
  intro j
  rw [integral_erlangTerm h0 hp1 hv, winsGivenCounts_eq_integral hv]
  have he : (∫ t in Ioi (0 : ℝ), erlangDensity (2 * i) v t * raceTail (erlangTerm p 1 j) t) =
      ∫ t in Ioi (0 : ℝ), hitMass p j * (erlangDensity (2 * i) v t * erlangTail (2 * j) t) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [erlangTerm_raceTail h0 hp1 ht]
    ring
  rw [he, integral_const_mul]
  ring

private theorem standardExponential_tail {t : ℝ} (ht : 0 ≤ t) :
    raceTail standardExponential t = exp (-t) := by
  rw [raceTail, standardExponential, integral_densityOn (erlangDensity_continuous _ _).measurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hu => erlangDensity_nonneg _ zero_le_one hu.le)]
  have he (u : ℝ) : erlangDensity 0 1 u * ahead t u =
      (Ioi t).indicator (erlangDensity 0 1) u := by
    by_cases h : u ∈ Ioi t <;> simp [ahead, h]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict_of_subset (Ioi_subset_Ioi ht),
    ← erlangTail_eq_integral 0 ht]
  simp [erlangTail]

theorem raceTail_exponentialMixture {p t : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (ht : 0 ≤ t) :
    raceTail (exponentialMixture p 1) t = ∫ x, exp (-(x * t)) ∂rateMeasure p := by
  have : IsFiniteMeasure standardExponential :=
    ⟨by rw [standardExponential_univ]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure (rateMeasure p) :=
    ⟨by rw [rateMeasure_univ hp hp1]; exact ENNReal.one_lt_top⟩
  have hm : Measurable (ahead t) := measurable_const.indicator measurableSet_Ioi
  let f (z : ℝ × ℝ) := ahead t (scaledClock 1 z)
  have hi : Integrable f ((rateMeasure p).prod standardExponential) :=
    Integrable.of_bound (hm.comp (scaledClock_measurable 1)).aestronglyMeasurable 1
      (ae_of_all _ fun z => norm_ahead_le_one t (scaledClock 1 z))
  rw [raceTail, exponentialMixture,
    integral_map (scaledClock_measurable 1).aemeasurable hm.aestronglyMeasurable]
  change (∫ z, f z ∂(rateMeasure p).prod standardExponential) = _
  rw [integral_prod f hi]
  apply integral_congr_ae
  filter_upwards [ae_rateMeasure_pos hp hp1.le] with x hx
  have he (u : ℝ) : f (x, u) = ahead (x * t) u := by
    have H : u / x ∈ Ioi t ↔ u ∈ Ioi (x * t) := by
      change t < u / x ↔ x * t < u
      rw [lt_div_iff₀ hx, mul_comm t x]
    simp only [f, scaledClock, one_mul, ahead, indicator, H]
  simp_rw [he]
  exact standardExponential_tail (mul_nonneg hx.le ht)

theorem winProbability_eq_rateIntegral {p v : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (hv : 0 < v) :
    winProbability p v = ∫ x,
      (1 + x / v - sqrt ((1 + x / v) ^ 2 - 4 * p * (1 - p))) / (2 * (1 - p)) ∂rateMeasure p := by
  have : IsFiniteMeasure (rateMeasure p) :=
    ⟨by rw [rateMeasure_univ hp hp1]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure (exponentialMixture p v) :=
    ⟨by rw [exponentialMixture_univ hp hp1]; exact ENNReal.one_lt_top⟩
  have ht : ∀ᵐ t ∂exponentialMixture p v, t ∈ Ioi (0 : ℝ) := by
    nth_rw 1 [← exponentialMixture_restrict hp hp1 hv]
    exact ae_restrict_mem measurableSet_Ioi
  rw [winProbability_eq_raceIntegral hp hp1.le hv, erlangMixture_eq_exponentialMixture hp hp1 hv,
    erlangMixture_eq_exponentialMixture hp hp1 zero_lt_one]
  calc
    _ = ∫ t, ∫ x, exp (-(x * t)) ∂rateMeasure p ∂exponentialMixture p v := by
      apply integral_congr_ae
      filter_upwards [ht] with t ht
      exact raceTail_exponentialMixture hp hp1 ht.le
    _ = ∫ x, ∫ t, exp (-(x * t)) ∂exponentialMixture p v ∂rateMeasure p := by
      apply integral_integral_swap
      have hm : Measurable (fun z : ℝ × ℝ => exp (-(z.2 * z.1))) := by fun_prop
      refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
      apply (Measure.ae_prod_iff_ae_ae (hm.norm measurableSet_Iic)).mpr
      filter_upwards [ht] with t ht
      filter_upwards [ae_rateMeasure_pos hp hp1.le] with x hx
      rw [mem_Iic, Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg hx.le ht.le)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_rateMeasure_pos hp hp1.le] with x hx
      exact exponentialMixture_laplace hp hp1 hv hx.le

theorem rateMeasure_firstMoment {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    (∫ x, x ∂rateMeasure p) = p := by
  have hr : 0 ≤ rateRadius p := by unfold rateRadius; positivity
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hrsq : rateRadius p ^ 2 = 4 * p * (1 - p) := by
    unfold rateRadius
    rw [mul_pow, sq_sqrt (by positivity)]
    ring
  rw [rateMeasure, integral_densityOn (by unfold rateDensity; fun_prop)]
  · unfold rateInterval
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith :
      1 - rateRadius p ≤ 1 + rateRadius p)]
    calc
      _ = ∫ x in 1 - rateRadius p..1 + rateRadius p,
          (2 * π * (1 - p))⁻¹ * sqrt (rateRadius p ^ 2 - (x - 1) ^ 2) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (by linarith : 1 - rateRadius p ≤ 1 + rateRadius p)] at hx
        have hx0 := rateInterval_pos hp hp1.le hx
        unfold rateDensity
        field_simp [hx0.ne', pi_ne_zero, hq.ne']
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, shifted_semicircle_integral hr, hrsq]
        field_simp [pi_ne_zero, hq.ne']; ring
  · refine ae_restrict_of_forall_mem measurableSet_Icc fun x hx => ?_
    have := rateInterval_pos hp hp1.le hx
    unfold rateDensity
    positivity

private theorem rateMeasure_integrable_continuous {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1)
    {f : ℝ → ℝ} (hf : Continuous f) : Integrable f (rateMeasure p) := by
  have : IsFiniteMeasure (rateMeasure p) :=
    ⟨by rw [rateMeasure_univ hp hp1]; exact ENNReal.one_lt_top⟩
  have hK : IsCompact (rateInterval p) := isCompact_Icc
  obtain ⟨C, hC⟩ := hK.bddAbove_image hf.norm.continuousOn
  have hmem : ∀ᵐ x ∂rateMeasure p, x ∈ rateInterval p :=
    densityOn_compl (s := rateInterval p) measurableSet_Icc _
  refine Integrable.of_bound hf.measurable.aestronglyMeasurable C ?_
  filter_upwards [hmem] with x hx
  exact hC ⟨x, hx, rfl⟩

theorem winProbability_eq_sqrtIntegral {p v : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (hv : 0 < v) :
    winProbability p v = (1 + p / v) / (2 * (1 - p)) -
      (∫ x, sqrt ((1 + x / v) ^ 2 - 4 * p * (1 - p)) ∂rateMeasure p) / (2 * (1 - p)) := by
  have hi := rateMeasure_integrable_continuous hp hp1
    (f := fun x => 1 + x / v) (by fun_prop)
  have hs := rateMeasure_integrable_continuous hp hp1
    (f := fun x => sqrt ((1 + x / v) ^ 2 - 4 * p * (1 - p))) (by fun_prop)
  have : IsFiniteMeasure (rateMeasure p) :=
    ⟨by rw [rateMeasure_univ hp hp1]; exact ENNReal.one_lt_top⟩
  have hx := rateMeasure_integrable_continuous hp hp1 (f := fun x => x) continuous_id
  rw [winProbability_eq_rateIntegral hp hp1 hv, integral_div, integral_sub hi hs]
  have hlin : (∫ x, (1 + x / v) ∂rateMeasure p) = 1 + p / v := by
    rw [integral_add (integrable_const (1 : ℝ)) (hx.div_const v), integral_const, integral_div]
    simp [measureReal_def, rateMeasure_univ hp hp1, rateMeasure_firstMoment hp hp1]
  rw [hlin, sub_div]

end MO314793

namespace MO314793

open Real Set MeasureTheory intervalIntegral OMA.S_mo_314793

private theorem affine_radicals {r v : ℝ} (hr : 0 < r) (hr1 : r < 1) (hv : 0 < v) :
    let a := 1 - r
    let b := 1 + r
    let h := b - a
    (∫ x in a..b, sqrt (r ^ 2 - (x - 1) ^ 2) / x * sqrt ((1 + x / v) ^ 2 - r ^ 2)) =
      h ^ 2 * sqrt (a * (1 + v) * (a + v * b)) / (v * a) * (π / 8) *
        lauricella (-h / a) (-h / (a * (1 + v))) (-h / (a + v * b)) := by
  dsimp only
  set a := 1 - r with ha
  set b := 1 + r with hb
  set h := b - a with hh
  let A := a * (1 + v)
  let B := a + v * b
  have ha0 : 0 < a := sub_pos.mpr hr1
  have hb0 : 0 < b := by linarith
  have hh0 : 0 < h := by linarith
  have hA0 : 0 < A := by dsimp [A]; positivity
  have hB0 : 0 < B := by dsimp [B]; positivity
  let f (x : ℝ) := sqrt (r ^ 2 - (x - 1) ^ 2) / x * sqrt ((1 + x / v) ^ 2 - r ^ 2)
  let g (t : ℝ) := sqrt (t * (1 - t)) * sqrt (1 - (-h / A) * t) *
    sqrt (1 - (-h / B) * t) / (1 - (-h / a) * t)
  let K := h * sqrt (A * B) / (v * a)
  have he (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : f (h * t + a) = K * g t := by
    rw [uIcc_of_le zero_le_one] at ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have ht' : 0 ≤ t * (1 - t) := by positivity
    have hx : 0 < h * t + a := by positivity
    have h1 : 0 ≤ 1 - (-h / A) * t := by
      rw [neg_div, neg_mul, sub_neg_eq_add]
      positivity
    have h2 : 0 ≤ 1 - (-h / B) * t := by
      rw [neg_div, neg_mul, sub_neg_eq_add]
      positivity
    have hden : 1 - (-h / a) * t = (h * t + a) / a := by
      field_simp [ha0.ne']
      ring
    have hs1 : r ^ 2 - (h * t + a - 1) ^ 2 = h ^ 2 * (t * (1 - t)) := by
      rw [hh, ha, hb]
      ring
    have hmul :
        (1 + (h * t + a) / v) ^ 2 - r ^ 2 =
          ((A * B) * ((1 - (-h / A) * t) * (1 - (-h / B) * t))) / v ^ 2 := by
      field_simp [hv.ne', hA0.ne', hB0.ne']
      dsimp [A, B]
      rw [ha, hb]
      ring
    unfold f g K
    rw [hs1, sqrt_mul (sq_nonneg h), sqrt_sq hh0.le, hmul, sqrt_div (by positivity),
      sqrt_mul (by positivity : 0 ≤ A * B), sqrt_mul h1, sqrt_sq hv.le]
    rw [hden]
    field_simp [hx.ne', ha0.ne', hv.ne']
  change (∫ x in a..b, f x) = _
  have hchange := smul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1) f h a
  rw [mul_zero, zero_add, mul_one, sub_add_cancel] at hchange
  rw [← hchange, smul_eq_mul, integral_congr he, intervalIntegral.integral_const_mul]
  change h * (K * (∫ t in (0 : ℝ)..1, g t)) =
    h ^ 2 * sqrt (A * B) / (v * a) * (π / 8) * lauricella (-h / a) (-h / A) (-h / B)
  unfold lauricella K
  change h * (h * sqrt (A * B) / (v * a) * (∫ t in (0 : ℝ)..1, g t)) =
    _ * ((8 / π) * (∫ t in (0 : ℝ)..1, g t))
  field_simp [ha0.ne', hv.ne', pi_ne_zero]

theorem winProbability_eq_closedForm {p v : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1) (hv : 0 < v) :
    winProbability p v = closedForm p v := by
  rcases hp1.eq_or_lt with rfl | hp1
  · exact winProbability_one v
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hr : 0 < rateRadius p := by unfold rateRadius; positivity
  have hr1 := semicircle_rateRadius_lt_one hp hp1.le
  set r := rateRadius p
  have hrsq : r ^ 2 = 4 * p * (1 - p) := by
    change (2 * sqrt (p * (1 - p))) ^ 2 = _
    rw [mul_pow, sq_sqrt (by positivity)]
    ring
  set a := 1 - r
  set b := 1 + r
  set h := b - a
  let g (x : ℝ) := sqrt ((1 + x / v) ^ 2 - r ^ 2)
  let f (x : ℝ) := sqrt (r ^ 2 - (x - 1) ^ 2) / x * g x
  have ha : 0 < a := sub_pos.mpr hr1
  have hab : a ≤ b := by dsimp [a, b]; linarith
  rw [winProbability_eq_sqrtIntegral hp hp1 hv, ← hrsq]
  have hmeasure : (∫ x, g x ∂rateMeasure p) =
      (2 * π * (1 - p))⁻¹ * ∫ x in a..b, f x := by
    rw [rateMeasure, integral_densityOn (by unfold rateDensity; fun_prop)]
    · change (∫ x in Icc a b, rateDensity p x * g x) = _
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
        ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _
      simp only [rateDensity, f, div_eq_mul_inv]
      ring
    · refine ae_restrict_of_forall_mem measurableSet_Icc fun x hx => ?_
      have := rateInterval_pos hp hp1.le hx
      unfold rateDensity
      positivity
  change (1 + p / v) / (2 * (1 - p)) - (∫ x, g x ∂rateMeasure p) / (2 * (1 - p)) = _
  rw [hmeasure]
  have hEuler := affine_radicals hr hr1 hv
  change (∫ x in a..b, f x) =
    h ^ 2 * sqrt (a * (1 + v) * (a + v * b)) / (v * a) * (π / 8) *
      lauricella (-h / a) (-h / (a * (1 + v))) (-h / (a + v * b)) at hEuler
  rw [hEuler, closedForm, if_neg hp1.ne]
  change _ - _ = _ - h ^ 2 * sqrt (a * (1 + v) * (a + v * b)) /
    (32 * (1 - p) ^ 2 * v * a) * lauricella (-h / a) (-h / (a * (1 + v))) (-h / (a + v * b))
  field_simp [pi_ne_zero, hq.ne', hv.ne', ha.ne']; ring

end MO314793

theorem OMA.solution : type_of% @OMA.S_mo_314793.main :=
  @MO314793.winProbability_eq_closedForm
