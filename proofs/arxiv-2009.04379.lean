import OMAStatements.S_arxiv_2009_04379

-- Problem: Some new series for 1/pi motivated by congruences (arXiv:2009.04379)
-- Assembled: reduction R1 by @artnoage (PR #181898), leaf R1.H1 by @para1lel (PR #297202),
-- leaf R1.H2 by @fufuminiuno-create (PR #302244).


/-!
Reduction R1 for arXiv:2009.04379 (Zhi-Wei Sun, 2020/2023):
We reduce Sun's conjectural Ramanujan-type series for `1 / π`,
  `∑_{k ≥ 0} (4290 k + 367) / 3136^k * choose(2k, k) * T_k(14, 1) * T_k(17, 16) = 5390 / π`,
into two clean components:
- `H1`: exact identity expressing the infinite series as a 1-dimensional integral of
  the complete elliptic integrals `E(m(v))` and `K(m(v))` with parameter
  `m(v) = (25 - 16 sin^2 v) / (121 + 48 sin^2 v)` (proved unconditionally in `R1.H1`
  via the trigonometric integral representation of `T_k(b, c)`, termwise binomial
  summation, and half-angle elliptic reduction);
- `H2`: the exact evaluation of that 1-dimensional complete elliptic integral to `110 * π`
  (corresponding to the CM discriminant `-15` singular modulus `k_15`).
-/

namespace OMA.R_arxiv_2009_04379_R1

def H1 : Prop :=
  HasSum
    (fun k : ℕ =>
      (4290 * (k : ℝ) + 367) / (3136 : ℝ) ^ k *
        ((Nat.choose (2 * k) k : ℝ) *
          (OMA.S_arxiv_2009_04379.T k 14 1 : ℝ) *
          (OMA.S_arxiv_2009_04379.T k 17 16 : ℝ)))
    ((49 / Real.pi ^ 2) *
      ∫ v in (0 : ℝ)..(Real.pi / 2),
        (1 / Real.sqrt (121 + 48 * (Real.sin v) ^ 2)) *
          ((15015 / (3 + 2 * (Real.sin v) ^ 2)) *
              (∫ u in (0 : ℝ)..(Real.pi / 2),
                Real.sqrt
                  (1 - ((25 - 16 * (Real.sin v) ^ 2) / (121 + 48 * (Real.sin v) ^ 2)) *
                    (Real.sin u) ^ 2)) -
            2032 *
              (∫ u in (0 : ℝ)..(Real.pi / 2),
                1 / Real.sqrt
                  (1 - ((25 - 16 * (Real.sin v) ^ 2) / (121 + 48 * (Real.sin v) ^ 2)) *
                    (Real.sin u) ^ 2))))

def H2 : Prop :=
  (∫ v in (0 : ℝ)..(Real.pi / 2),
    (1 / Real.sqrt (121 + 48 * (Real.sin v) ^ 2)) *
      ((15015 / (3 + 2 * (Real.sin v) ^ 2)) *
          (∫ u in (0 : ℝ)..(Real.pi / 2),
            Real.sqrt
              (1 - ((25 - 16 * (Real.sin v) ^ 2) / (121 + 48 * (Real.sin v) ^ 2)) *
                (Real.sin u) ^ 2)) -
        2032 *
          (∫ u in (0 : ℝ)..(Real.pi / 2),
            1 / Real.sqrt
              (1 - ((25 - 16 * (Real.sin v) ^ 2) / (121 + 48 * (Real.sin v) ^ 2)) *
                (Real.sin u) ^ 2)))) = 110 * Real.pi

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2009_04379.main := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  rw [h2] at h1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have heq : (49 / Real.pi ^ 2) * (110 * Real.pi) = 5390 / Real.pi := by
    field_simp [hpi]
    ring
  rw [heq] at h1
  exact h1

end OMA.R_arxiv_2009_04379_R1


section LeafH1

-- Step arxiv-2009.04379.R1.H1: hypothesis H1 of reduction arxiv-2009.04379.R1
-- Credit: @para1lel
-- Following the elliptic reduction of @artnoage, arXiv:2009.04379, R1.

noncomputable section
open Real Polynomial Filter MeasureTheory
open scoped Topology
namespace SunMoment
open OMA.S_arxiv_2009_04379

private lemma central_step (k : ℕ) : ((k : ℝ) + 1) * (Nat.centralBinom (k + 1) : ℝ) =
    2 * (2 * k + 1) * (Nat.centralBinom k : ℝ) := by
  exact_mod_cast Nat.succ_mul_centralBinom_succ k

private lemma sin_moment (k : ℕ) :
    (∫ u in (0:ℝ)..π / 2, sin u ^ (2*k)) = π / 2 * Nat.centralBinom k / 4 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, integral_sin_pow, ih, sin_zero, cos_pi_div_two, zero_pow (by omega),
      zero_mul, mul_zero, sub_self, zero_div, zero_add, pow_succ]
    push_cast
    field_simp
    linear_combination -2 * central_step k

-- The shift (X+d)² + (b-2d)X gives both moments, with d=1 and d=-4.
private lemma moment (k : ℕ) (b d : ℤ) :
    (∫ u in (0:ℝ)..π / 2, ((b : ℝ) - 2*d + 4*d*sin u ^ 2)^k) = π / 2 * T k b (d^2) := by
  have heq : (X ^ 2 + C b * X + C (d^2) : ℤ[X]) = (X+C d)^2 + C (b-2*d) * X := by
    simp only [map_sub, map_pow, map_mul, map_ofNat]
    ring
  unfold T
  rw [heq, add_pow, finsetSum_coeff, Int.cast_sum, Finset.mul_sum]
  simp_rw [show ∀ u : ℝ, (b : ℝ) - 2*d + 4*d*sin u ^ 2 = 4*d*sin u ^ 2 + ((b:ℝ)-2*d)
    from fun u => add_comm _ _, add_pow (4 * (d : ℝ) * sin _ ^ 2) ((b : ℝ) - 2*d) k]
  rw [intervalIntegral.integral_finsetSum (by intros; exact (by fun_prop : Continuous _).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hj' : j ≤ k := by simpa [Nat.lt_succ_iff] using hj
  have hshift (p : ℤ[X]) : (p * X ^ (k - j)).coeff k = p.coeff j := by
    simpa only [Nat.add_sub_of_le hj'] using coeff_mul_X_pow p (k-j) j
  have hcoef : (((X + C d) ^ 2) ^ j * (C (b - 2*d) * X) ^ (k - j) * (k.choose j : ℤ[X]) : ℤ[X]).coeff k =
      d ^ j * j.centralBinom * (b - 2*d) ^ (k-j) * (k.choose j : ℤ) := by
    rw [coeff_mul_natCast, ← pow_mul, mul_pow, ← C_pow, ← mul_assoc,
        hshift,
        coeff_mul_C, coeff_X_add_C_pow, show 2*j-j = j by omega, Nat.centralBinom_eq_two_mul_choose]
  rw [hcoef]
  simp_rw [mul_pow, ← pow_mul (sin _) 2 j, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul, sin_moment]
  push_cast
  field_simp

-- Weight the self-convolution by its index, reflect it, and use the one-step recurrence.
private lemma convolution (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), (i.centralBinom : ℝ) * (n-i).centralBinom = 4^n := by
  let w (m i : ℕ) : ℝ := i * ((i.centralBinom : ℝ) * (m-i).centralBinom)
  have hw (m : ℕ) :
      2 * (∑ i ∈ Finset.range (m+1), w m i) =
      m * ∑ i ∈ Finset.range (m+1), (i.centralBinom : ℝ) * (m-i).centralBinom := by
    rw [two_mul]
    nth_rw 1 [← Finset.sum_range_reflect (w m) (m+1)]
    rw [Nat.add_sub_cancel,
        ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ m := by simpa using hi
    dsimp [w]
    rw [Nat.sub_sub_self hi', Nat.cast_sub hi']
    ring
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : (∑ i ∈ Finset.range (n+1+1), w (n+1) i) =
        4 * (∑ i ∈ Finset.range (n+1), w n i) +
        2 * ∑ i ∈ Finset.range (n+1), (i.centralBinom : ℝ) * (n-i).centralBinom := by
      rw [Finset.sum_range_succ', show w (n+1) 0 = 0 by simp [w], add_zero,
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [w]
      rw [Nat.add_sub_add_right, Nat.cast_add, Nat.cast_one, ← mul_assoc, central_step]
      ring
    apply mul_left_cancel₀ (show (((n+1:ℕ) : ℝ)) ≠ 0 by positivity)
    rw [← hw, hstep, ih, pow_succ]
    have h := hw n
    rw [ih] at h
    push_cast
    linear_combination 4 * h

private def Cb (x : ℝ) (k : ℕ) : ℝ := k.centralBinom * x ^ k

private lemma Cb_le {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : Cb x k ≤ (4*x)^k := by
  rw [Cb, mul_pow]
  gcongr
  exact_mod_cast Nat.centralBinom_le_four_pow k

private lemma generating {x : ℝ} (hx : 0 ≤ x) (hx' : 4*x < 1) :
    HasSum (Cb x) (1 / √(1-4*x)) := by
  have hg := hasSum_geometric_of_lt_one (by positivity) hx'
  have hs := Summable.of_nonneg_of_le (fun k => show 0 ≤ Cb x k by unfold Cb; positivity)
    (Cb_le hx) hg.summable
  rw [hs.hasSum_iff]
  have he : (∑' k, Cb x k)^2 = (1-4*x)⁻¹ := by
    rw [sq, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hs.norm hs.norm, ← hg.tsum_eq]
    refine tsum_congr fun n => ?_
    rw [mul_pow, ← convolution, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := by simpa using hi
    unfold Cb
    rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hi']
  have hn : 0 ≤ ∑' k, Cb x k := tsum_nonneg fun k => by unfold Cb; positivity
  rw [← Real.sqrt_sq hn, he, Real.sqrt_inv, one_div]

private lemma weighted {x : ℝ} (hx : 0 ≤ x) (hx' : 4*x < 1) :
    HasSum (fun k : ℕ => (4290 * (k:ℝ) + 367) * Cb x k)
      (2145 / (√(1-4*x))^3 - 1778 / √(1-4*x)) := by
  have h := generating hx hx'
  have hgeo := hasSum_coe_mul_geometric_of_norm_lt_one (r := 4*x)
    (by rw [Real.norm_of_nonneg (by positivity)]; exact hx')
  let w : ℕ → ℝ := fun k => k * Cb x k
  have hw : Summable w := Summable.of_nonneg_of_le
    (fun k => by dsimp [w, Cb]; positivity)
    (fun k => mul_le_mul_of_nonneg_left (Cb_le hx k) (Nat.cast_nonneg k)) hgeo.summable
  have hstep : HasSum w (4*x*(∑' k, w k) + 2*x*(1 / √(1-4*x))) := by
    have hs : HasSum (fun k => w (k+1)) (4*x*(∑' k, w k) + 2*x*(1 / √(1-4*x))) := by
      refine ((hw.hasSum.mul_left (4*x)).add (h.mul_left (2*x))).congr_fun fun k => ?_
      dsimp [w, Cb]
      rw [Nat.cast_add, Nat.cast_one, ← mul_assoc, central_step, pow_succ]
      ring
    simpa [w] using (hasSum_nat_add_iff 1 (f := w)).mp hs
  have hp : 0 < 1 - 4*x := by linarith
  have he : (∑' k, w k) = 2*x / (√(1-4*x))^3 := by
    rw [pow_succ, Real.sq_sqrt hp.le, eq_div_iff (by positivity)]
    have heq := hstep.tsum_eq
    field_simp at heq
    linarith
  have hw' := hw.hasSum
  rw [he] at hw'
  convert! (hw'.mul_left 4290).add (h.mul_left 367) using 1
  · ext k; dsimp [w]; ring
  · rw [pow_succ, Real.sq_sqrt hp.le]
    field_simp
    ring

private def rad (m u : ℝ) := √(1-m*sin u^2)

private lemma inside {m : ℝ} (hm : 0 ≤ m) (hm' : m < 1) (u : ℝ) : 0 < 1-m*sin u^2 := by
  have h := mul_le_mul_of_nonneg_left (sin_sq_le_one u) hm
  linarith

-- A total derivative eliminates the cubic power of the square root.
private lemma elliptic {m : ℝ} (hm : 0 ≤ m) (hm' : m < 1) :
    (∫ u in (0:ℝ)..π/2, rad m u) =
    (1-m) * (∫ u in (0:ℝ)..π/2, 1 / (rad m u)^3) := by
  have hn (u : ℝ) : rad m u ≠ 0 := (Real.sqrt_pos.mpr (inside hm hm' u)).ne'
  have hc : Continuous (rad m) := by unfold rad; fun_prop
  have hi : Continuous (fun u => (1:ℝ) / (rad m u)^3) :=
    continuous_const.div (hc.pow 3) fun u => pow_ne_zero _ (hn u)
  let F (u : ℝ) := m * sin u * cos u / rad m u
  have hd (u : ℝ) : HasDerivAt F (rad m u - (1-m) * (1 / (rad m u)^3)) u := by
    have h := ((((hasDerivAt_sin u).const_mul m).mul (hasDerivAt_cos u)).div
      (((((hasDerivAt_sin u).pow 2).const_mul m).const_sub 1).sqrt
         (inside hm hm' u).ne') (hn u))
    convert! h using 1
    have hn' := hn u
    change rad m u - (1-m)*(1/(rad m u)^3) =
      ((m*cos u*cos u + m*sin u*(-sin u))*rad m u -
         (m*sin u*cos u)* (-(m*((2:ℕ) * sin u^(2-1:ℕ)*cos u)) / (2*rad m u))) / (rad m u)^2
    have hr : (rad m u)^2 = 1-m*sin u^2 := Real.sq_sqrt (inside hm hm' u).le
    have hcos : cos u ^ 2 = 1 - sin u ^ 2 := by linarith [sin_sq_add_cos_sq u]
    norm_num
    field_simp
    ring_nf
    simp only [show (rad m u)^4 = ((rad m u)^2)^2 by ring, hr, hcos]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := π/2) (fun u _ => hd u)
    ((hc.sub (continuous_const.mul hi)).intervalIntegrable _ _)
  have hc' : Continuous (fun u => (1-m) * (1 / (rad m u)^3)) := continuous_const.mul hi
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
      (hc'.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul] at h
  simpa [F, sub_eq_zero] using h

private lemma exchange {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {M : ℕ → ℝ}
    (hc : ∀ k, Continuous (F k)) (hb : ∀ k u, ‖F k u‖ ≤ M k) (hs : Summable M)
    (hg : ∀ u, HasSum (fun k => F k u) (G u)) :
    HasSum (fun k => ∫ u in (0:ℝ)..π/2, F k u) (∫ u in (0:ℝ)..π/2, G u) := by
  apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ => M k)
    (fun k => (hc k).aestronglyMeasurable)
    (fun k => Filter.Eventually.of_forall fun u _ => hb k u)
    (Filter.Eventually.of_forall fun _ _ => hs) intervalIntegrable_const
    (Filter.Eventually.of_forall fun u _ => hg u)

private def A (u : ℝ) := 12 + 4*sin u^2
private def B (v : ℝ) := 25 - 16*sin v^2
private def D (v : ℝ) := 121 + 48*sin v^2
private def M (v : ℝ) := B v / D v
private def Xval (u v : ℝ) := A u * B v / 3136
private def term (k : ℕ) (u v : ℝ) := (4290*(k:ℝ)+367)*Cb (Xval u v) k
private def bound (k : ℕ) := (4290*(k:ℝ)+367)*Cb (400 / 3136) k

private lemma bounds (u v : ℝ) : 0 ≤ Xval u v ∧ Xval u v ≤ 400 / 3136 := by
  have hA : 0 ≤ A u := by unfold A; positivity
  have hB : 0 ≤ B v := by unfold B; linarith [sin_sq_le_one v]
  have ha : A u ≤ 16 := by unfold A; linarith [sin_sq_le_one u]
  have hb : B v ≤ 25 := by unfold B; linarith [sq_nonneg (sin v)]
  unfold Xval
  exact ⟨by positivity, div_le_div_of_nonneg_right (by nlinarith [mul_le_mul ha hb hB (by norm_num)])
    (by norm_num)⟩

private lemma term_bound (k : ℕ) (u v : ℝ) : ‖term k u v‖ ≤ bound k := by
  obtain ⟨ha,hb⟩ := bounds u v
  unfold term bound Cb
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr

private lemma bound_sum : Summable bound :=
  (weighted (x := 400 / 3136) (by norm_num) (by norm_num)).summable

private def kernel (u v : ℝ) := 2145 / (√(1-4*Xval u v))^3 - 1778 / √(1-4*Xval u v)

private lemma inner (k : ℕ) (v : ℝ) :
    (∫ u in (0:ℝ)..π/2, term k u v) =
      (4290*(k:ℝ)+367) / 3136^k * k.centralBinom * (π/2 * T k 14 1) * B v ^ k := by
  have hm : (∫ u in (0:ℝ)..π/2, A u ^ k) = π/2 * T k 14 1 := by
    have h := moment k 14 1
    norm_num at h
    exact h
  rw [← hm, mul_assoc, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp [term, Cb, Xval]
  rw [div_pow, mul_pow]
  ring

private lemma outer (k : ℕ) :
    (4/π^2) * (∫ v in (0:ℝ)..π/2, ∫ u in (0:ℝ)..π/2, term k u v) =
    (4290*(k:ℝ)+367) / 3136^k *
      ((Nat.choose (2*k) k : ℝ) * T k 14 1 * T k 17 16) := by
  have hm : (∫ v in (0:ℝ)..π/2, B v ^ k) = π/2 * T k 17 16 := by
    have h := moment k 17 (-4)
    norm_num at h
    exact h
  simp_rw [inner]
  rw [intervalIntegral.integral_const_mul, hm, Nat.centralBinom_eq_two_mul_choose]
  field_simp [Real.pi_ne_zero]
  ring

-- |A B| ≤ 400 provides the same summable majorant for both integrations.
private lemma integrate : HasSum
    (fun k => ∫ v in (0:ℝ)..π/2, ∫ u in (0:ℝ)..π/2, term k u v)
    (∫ v in (0:ℝ)..π/2, ∫ u in (0:ℝ)..π/2, kernel u v) := by
  apply exchange (M := fun k => bound k * |π/2 - 0|)
  · intro k; simp_rw [inner]; unfold B; fun_prop
  · intro k v
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => term_bound k u v
  · exact bound_sum.mul_right _
  · intro v
    refine exchange ?_ (fun k u => term_bound k u v) bound_sum ?_
    · intro k; unfold term Cb Xval A; fun_prop
    · intro u
      obtain ⟨hx,hx'⟩ := bounds u v
      exact weighted hx (by linarith)

private lemma m_bound (v : ℝ) : 0 ≤ M v ∧ M v < 1 := by
  have hD : 0 < D v := by unfold D; positivity
  unfold M
  exact ⟨div_nonneg (by unfold B; linarith [sin_sq_le_one v]) hD.le,
    (div_lt_one hD).mpr (by unfold B D; linarith [sq_nonneg (sin v)])⟩

private lemma kernel_eq (u v : ℝ) : kernel u v =
    (2145 * 14^3 / (√(D v))^3) * (1 / (rad (M v) u)^3) -
    (1778 * 14 / √(D v)) * (1 / rad (M v) u) := by
  have hD : 0 < D v := by unfold D; positivity
  have he : 1 - 4*Xval u v = D v * (1-M v * sin u^2) / 196 := by
    unfold M Xval
    field_simp
    unfold D A B
    ring
  unfold kernel rad
  have hi := inside (m_bound v).1 (m_bound v).2 u
  rw [he, Real.sqrt_div (by positivity), Real.sqrt_mul hD.le,
      show √(196:ℝ) = 14 from by norm_num]
  field_simp

private def integrand (v : ℝ) :=
  (1 / √(D v)) * ((15015 / (3 + 2 * sin v^2)) * (∫ u in (0:ℝ)..π/2, rad (M v) u) -
      2032 * (∫ u in (0:ℝ)..π/2, 1 / rad (M v) u))

private lemma reduce (v : ℝ) :
    (∫ u in (0:ℝ)..π/2, kernel u v) = (49/4) * integrand v := by
  have hD : 0 < D v := by unfold D; positivity
  have hr : Continuous (rad (M v)) := by unfold rad; fun_prop
  obtain ⟨hm,hlt⟩ := m_bound v
  have hn (u : ℝ) : rad (M v) u ≠ 0 := (Real.sqrt_pos.mpr (inside hm hlt u)).ne'
  have h₁ : Continuous (fun u =>
      (2145 * 14^3 / (√(D v))^3) * (1 / (rad (M v) u)^3)) :=
    continuous_const.mul (continuous_const.div (hr.pow 3) fun u => pow_ne_zero _ (hn u))
  have h₂ : Continuous (fun u => (1778 * 14 / √(D v)) * (1 / rad (M v) u)) :=
    continuous_const.mul (continuous_const.div hr hn)
  simp_rw [kernel_eq]
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integrand,
    elliptic hm hlt, show (√(D v))^3 = D v * √(D v) from by rw [pow_succ, Real.sq_sqrt hD.le]]
  have hd : 1 - M v = 32 * (3 + 2 * sin v^2) / D v := by
    unfold M
    field_simp
    unfold D B
    ring
  rw [hd]
  field_simp
  ring

private lemma series : HasSum
    (fun k : ℕ => (4290 * (k:ℝ) + 367) / 3136^k *
      ((Nat.choose (2*k) k : ℝ) * T k 14 1 * T k 17 16))
    ((49 / π^2) * (∫ v in (0:ℝ)..π/2, integrand v)) := by
  have h := integrate.mul_left (4/π^2)
  simp_rw [outer, reduce, intervalIntegral.integral_const_mul] at h
  convert! h using 1
  ring

end SunMoment

theorem OMA.R_arxiv_2009_04379_R1.leafH1 : OMA.R_arxiv_2009_04379_R1.H1 := by
  exact SunMoment.series


end
end LeafH1

section LeafH2

-- Step arxiv-2009.04379.R1.H2
-- Credit: @fufuminiuno-create
/- Sun, arXiv:2009.04379, Conjecture 4.1 (IX1). H2 is the integral
   evaluation in the R1 reduction by @artnoage (PR #181898).
   The five rational rows and their cleared polynomial identities are
   from Project YUUKA, Idea 002 (Y05). The proof uses no series identity.

   Put t = sin² v, q = cos² u. The two fluxes F, G have divergence H
   on v < π/2 in the first quadrant. Truncate before taking the limit:
   the corner (u,v) = (0,π/2) contributes the full integral. -/

noncomputable section
namespace SunFlux
open Real MeasureTheory Set Filter Topology
def T (v : ℝ) := sin v ^ 2
def Q (u : ℝ) := cos u ^ 2
def Y (u : ℝ) := sin u * cos u
lemma T0 (v : ℝ) : 0 ≤ T v := sq_nonneg _
lemma Q0 (u : ℝ) : 0 ≤ Q u := sq_nonneg _
lemma T1 (v : ℝ) : T v ≤ 1 := sin_sq_le_one _
lemma Q1 (u : ℝ) : Q u ≤ 1 := cos_sq_le_one _
lemma Y2 (u : ℝ) : Y u ^ 2 = Q u * (1-Q u) := by
  unfold Y Q
  rw [mul_pow, sin_sq]; ring
lemma dY (u : ℝ) : HasDerivAt Y (2*Q u-1) u := by
  apply ((hasDerivAt_sin u).fun_mul (hasDerivAt_cos u)).congr_deriv
  unfold Q
  nlinarith [sin_sq_add_cos_sq u]
lemma dQ (u : ℝ) : HasDerivAt Q (-2*Y u) u := by
  apply ((hasDerivAt_cos u).pow 2).congr_deriv
  simp [Y]; ring
lemma dT (u : ℝ) : HasDerivAt T (2*Y u) u := by
  apply ((hasDerivAt_sin u).pow 2).congr_deriv
  simp [Y]; ring
lemma posD1 (u v : ℝ) (hv : 0 < cos v) : 0 < 1-T v*Q u := by
  have h := mul_le_mul_of_nonneg_left (Q1 u) (T0 v)
  unfold T at *
  nlinarith [cos_sq' v, sq_pos_of_pos hv]

-- The arctangent correction makes the primitive regular at both endpoints.
lemma atanAlg (z q y : ℝ) (hy : y^2 = q*(1-q))
    (hb : 0 < 1-(1-z)*q) (hd : 0 < 1-(1-z^2)*q) :
    1 + 1 / (1 + ((1-z)*y / (1-(1-z)*q))^2) *
      (((1-z)*(2*q-1)*(1-(1-z)*q) - (1-z)*y*(-((1-z)*(-2*y)))) /
        (1-(1-z)*q)^2) = z / (1-(1-z^2)*q) := by
  have he : 1 + ((1-z)*y / (1-(1-z)*q))^2 =
      (1-(1-z^2)*q) / (1-(1-z)*q)^2 := by
    rw [div_pow, mul_pow, hy]
    field_simp
    ring
  rw [he, one_div, inv_div, div_mul_div_comm, mul_comm ((1-(1-z)*q)^2), mul_div_mul_right _ _ (pow_ne_zero 2 hb.ne')]
  rw [eq_div_iff hd.ne', add_mul, div_mul_cancel₀ _ hd.ne']
  linear_combination -2 * (1-z)^2 * hy

lemma kernCont (v : ℝ) (hv : 0 < cos v) :
    Continuous (fun u => cos v / (1-T v*Q u)) :=
  continuous_const.div (by unfold Q; fun_prop) (fun u => (posD1 u v hv).ne')

lemma corner (v : ℝ) (hv : 0 < cos v) :
    (∫ u in (0:ℝ)..π/2, cos v / (1-T v*Q u)) = π/2 := by
  let f := fun u => u + arctan ((1-cos v)*Y u / (1-(1-cos v)*Q u))
  have hf (u : ℝ) : HasDerivAt f (cos v / (1-T v*Q u)) u := by
    have hb : 0 < 1-(1-cos v)*Q u := by
      nlinarith [Q0 u, Q1 u, cos_le_one v]
    have hd := posD1 u v hv
    have h := (hasDerivAt_id' u).add
      ((((dY u).const_mul (1-cos v)).fun_div
        (((dQ u).const_mul (1-cos v)).const_sub 1) hb.ne').arctan)
    apply h.congr_deriv
    unfold T at hd ⊢
    rw [sin_sq v] at hd ⊢
    exact (atanAlg _ _ _ (Y2 u) hb hd)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hf u)
    ((kernCont v hv).intervalIntegrable _ _)]
  simp [f, Y]

-- Polynomial certificates, over an arbitrary commutative ring.
section
variable {R : Type} [CommRing R]
def A (t : R) := 121+48*t
def B (t : R) := 25-16*t
def S (t : R) := 3+2*t
def D (t q : R) := 96+64*t+B t*q
def p (t : R) := 11+2*t
def r (t : R) := 33-20*t
def d₁ (t q : R) := 1-t*q
def d₂ (t q : R) := (p t)^2 + 4*t*(1-t)*q
def d₃ (t q : R) := (r t)^2 + 12*t*(1-t)*B t*q
def row (t q m n e mt nq et eq : R) : R :=
  D t q * ((1-2*t)*m*e + 2*t*(1-t)*(mt*e-m*et)
      + (2*q-1)*n*e - 2*q*(1-q)*(nq*e-n*eq))
    - t*(1-t)*(64-16*q)*m*e + q*(1-q)*B t*n*e

def c₁ (t q : R) := 105600+239360*t+112640*t^2+q*(-105600+133760*t-28160*t^2)
def c₂ (t q : R) := -554400+1061760*t+470400*t^2-322560*t^3 +
    q*(554400-248640*t-960960*t^2)
def c₃ (t q : R) := -1900800+5082624*t-1959936*t^2-2654208*t^3+983040*t^4 +
    q*(1900800-64512*t-2926080*t^2+1784832*t^3-245760*t^4)

theorem first (t q : R) :
    row t q (220*(5+8*t)*q) (-220*(5+8*t)) (d₁ t q) (1760*q) 0 (-q) (-t)
    = c₁ t q * (d₁ t q)^2 := by
  unfold row d₁ c₁ D B
  grind

theorem second (t q : R) :
    row t q (-105*(5-2*t)*A t*q) (105*(5-2*t)*(11-24*t)*p t)
      (p t*d₂ t q) (-105*((-2)*A t+(5-2*t)*48)*q) 0
      (2*d₂ t q+p t*(4*p t+4*(1-2*t)*q)) (p t*4*t*(1-t))
    = c₂ t q * (d₂ t q)^2 := by
  unfold row c₂ d₂ p D A B
  grind

theorem third (t q : R) :
    row t q (-24*(3-4*t)*(3-2*t)*B t*A t*q)
      (8*(3-4*t)*(825-1656*t+480*t^2)*r t) (r t*d₃ t q)
      (-24*(((-4)*(3-2*t)-2*(3-4*t))*B t*A t +
        (3-4*t)*(3-2*t)*((-16)*A t+B t*48))*q) 0
      ((-20)*d₃ t q + r t*((-40)*r t+12*((1-2*t)*B t-16*t*(1-t))*q))
      (r t*12*t*(1-t)*B t)
    = c₃ t q * (d₃ t q)^2 := by
  unfold row c₃ d₃ r D A B
  grind

theorem combine (t q : R) :
    row t q (8*(87978-38920*t-8992*t^2)) 0 (p t*r t)
       (8*(-38920-17984*t)) 0 (2*r t-20*p t) 0
      + c₁ t q*(p t*r t)^2 + c₂ t q*(r t)^2 + c₃ t q*(p t)^2
    = (480480-2032*D t q)*(p t*r t)^2 := by
  unfold row c₁ c₂ c₃ D p r B
  grind

theorem fourth (t q : R) :
    row t q 0 (15015*B t) (S t*A t) 0 0 (2*A t+48*S t) 0
    = (15015*(D t q)^2-480480*S t*A t)*(S t*A t) := by
  unfold row D S A B
  grind

theorem atanAux (q z : R) :
    (z*q+(1-q))^2+(1-z)^2*q*(1-q) = (1-q)+z^2*q := by
  grind

end

lemma bpos (v : ℝ) : 0 < B (T v) := by unfold B; linarith [T1 v]
lemma apos (v : ℝ) : 0 < A (T v) := by unfold A; linarith [T0 v]
lemma spos (v : ℝ) : 0 < S (T v) := by unfold S; linarith [T0 v]
lemma ppos (v : ℝ) : 0 < p (T v) := by unfold p; linarith [T0 v]
lemma rpos (v : ℝ) : 0 < r (T v) := by unfold r; linarith [T1 v]
lemma d2pos (u v : ℝ) : 0 < d₂ (T v) (Q u) := by
  have := ppos v
  have := T0 v
  have := Q0 u
  have := sub_nonneg.mpr (T1 v)
  unfold d₂
  positivity
lemma d3pos (u v : ℝ) : 0 < d₃ (T v) (Q u) := by
  have := rpos v
  have := T0 v
  have := Q0 u
  have := sub_nonneg.mpr (T1 v)
  have := bpos v
  unfold d₃
  positivity
lemma dlow (u v : ℝ) : 96 ≤ D (T v) (Q u) := by
  unfold D
  linarith [T0 v, mul_nonneg (bpos v).le (Q0 u)]
lemma dpos (u v : ℝ) : 0 < D (T v) (Q u) := by linarith [dlow u v]
lemma rootpos (u v : ℝ) : 0 < √(D (T v) (Q u)) := sqrt_pos.2 (dpos u v)

-- After extracting the Cauchy kernel the residual quotient stays bounded.
lemma errorBound (u v : ℝ) (hv : 0 < cos v) :
    |Q u / d₁ (T v) (Q u) / √(D (T v) (Q u)) -
      1 / 13 / d₁ (T v) (Q u)| ≤ 10 := by
  let d := d₁ (T v) (Q u)
  let x := √(D (T v) (Q u))
  have hd : 0 < d := posD1 _ _ hv
  have hx : 0 < x := rootpos _ _
  have hsq : x^2 = D (T v) (Q u) := sq_sqrt (dpos u v).le
  have h1 : 1 ≤ x := by nlinarith [dlow u v]
  have hq : 1-Q u ≤ d := by
    unfold d d₁
    nlinarith [T1 v, Q0 u]
  have ht : 1-T v ≤ d := by
    unfold d d₁
    nlinarith [T0 v, Q1 u]
  have hh : 169-x^2 = 48*(1-T v) + B (T v)*(1-Q u) := by
    rw [hsq]; unfold D B; ring
  have h13 : x ≤ 13 := by
    nlinarith [T1 v, mul_nonneg (bpos v).le (sub_nonneg.mpr (Q1 u))]
  have h73 : 169-x^2 ≤ 73*d := by
    have hm := mul_le_mul_of_nonneg_left hq (bpos v).le
    have hb : B (T v) ≤ 25 := by unfold B; linarith [T0 v]
    linarith [mul_le_mul_of_nonneg_right hb hd.le]
  have hh' : 13-x ≤ 73*d := by nlinarith
  change |Q u / d / x - 1 / 13 / d| ≤ 10
  rw [show Q u / d / x - 1 / 13 / d = (13*Q u-x)/(13*d*x) by field_simp,
    abs_div, abs_of_pos (show 0 < 13*d*x by positivity), div_le_iff₀ (by positivity)]
  have hdx := mul_le_mul_of_nonneg_left h1 hd.le
  rw [abs_le]
  constructor <;> linarith [Q1 u]

-- Common derivative for either coordinate, including the square root factor.
def K (d a b c m e i j : ℝ) :=
  (d*(a*m*e+2*b*(i*e-m*j))-b*c*m*e) / e^2 / (d*√d)

lemma calcK (x y a s c m e i j : ℝ) (hx : 0 < x) (he : 0 < e) :
    ((a*(m/e)+y*((i*(2*s*y)*e-m*(j*(2*s*y)))/e^2))*x -
      y*(m/e)*(c*(2*s*y)/(2*x))) / x^2 =
    (x^2*(a*m*e+2*(s*y^2)*(i*e-m*j))-(s*y^2)*c*m*e) / e^2 / (x^2*x) := by
  field_simp

lemma diffK {m e d w : ℝ → ℝ} {u a b c i j s : ℝ}
    (hw : HasDerivAt w (2*s*Y u) u) (hy : HasDerivAt Y a u)
    (hb : s*Y u^2 = b)
    (hm : HasDerivAt m i (w u)) (he : HasDerivAt e j (w u))
    (hd : HasDerivAt d c (w u)) (ep : 0 < e (w u)) (dp : 0 < d (w u)) :
    HasDerivAt (fun z => Y z*(m (w z)/e (w z))/√(d (w z)))
      (K (d (w u)) a b c (m (w u)) (e (w u)) i j) u := by
  have hx := sqrt_pos.2 dp
  apply ((hy.fun_mul ((hm.comp u hw).fun_div (he.comp u hw) ep.ne')).fun_div
    ((hd.comp u hw).sqrt dp.ne') hx.ne').congr_deriv
  have h := calcK _ (Y u) a s c (m (w u)) _ i j hx ep
  rw [hb, sq_sqrt dp.le] at h
  unfold K
  simpa only [Function.comp_apply, sq_sqrt dp.le] using h

-- Each row stores m, n, e, and the partials m_t, e_t, e_q. All n_q vanish.
structure Entry where
  m : ℝ → ℝ → ℝ
  n : ℝ → ℝ
  e : ℝ → ℝ → ℝ
  mt : ℝ → ℝ → ℝ
  et : ℝ → ℝ → ℝ
  eq : ℝ → ℝ → ℝ

def Entry.f (l : Entry) (u v : ℝ) :=
  Y v * (l.m (T v) (Q u) / l.e (T v) (Q u)) / √(D (T v) (Q u))
def Entry.g (l : Entry) (u v : ℝ) :=
  Y u * (l.n (T v) / l.e (T v) (Q u)) / √(D (T v) (Q u))
def Entry.k (l : Entry) (u v : ℝ) :=
  K (D (T v) (Q u)) (1-2*T v) (T v*(1-T v)) (64-16*Q u)
    (l.m (T v) (Q u)) (l.e (T v) (Q u)) (l.mt (T v) (Q u)) (l.et (T v) (Q u))
def Entry.R (l : Entry) (t q : ℝ) :=
  row t q (l.m t q) (l.n t) (l.e t q) (l.mt t q) 0 (l.et t q) (l.eq t q) / l.e t q ^ 2

structure Valid (l : Entry) : Prop where
  dm : ∀ t q, HasDerivAt (fun x => l.m x q) (l.mt t q) t
  det : ∀ t q, HasDerivAt (fun x => l.e x q) (l.et t q) t
  deq : ∀ t q, HasDerivAt (l.e t) (l.eq t q) q
  pos : ∀ u v, 0 < cos v → 0 < l.e (T v) (Q u)

lemma diffF {l : Entry} (h : Valid l) (u v : ℝ) (hv : 0 < cos v) :
    HasDerivAt (l.f u) (l.k u v) v := by
  apply diffK (m := fun t => l.m t (Q u)) (e := fun t => l.e t (Q u))
    (d := fun t => D t (Q u)) (w := T) (s := 1) _ _ _ (h.dm _ _) (h.det _ _) _
    (h.pos u v hv) (dpos u v)
  · simpa using dT v
  · apply (dY v).congr_deriv
    unfold Q T
    linarith [sin_sq_add_cos_sq v]
  · unfold T Y
    rw [mul_pow, cos_sq']; ring
  · unfold D B
    apply (((hasDerivAt_id' _).const_mul 64).const_add 96 |>.add
      ((((hasDerivAt_id' _).const_mul 16).const_sub 25).mul_const (Q u))).congr_deriv
    ring

lemma diffG {l : Entry} (h : Valid l) (u v : ℝ) (hv : 0 < cos v) :
    HasDerivAt (fun x => l.g x v)
      (l.R (T v) (Q u) / (D (T v) (Q u)*√(D (T v) (Q u))) - l.k u v) u := by
  have hw : HasDerivAt Q (2*(-1)*Y u) u := (dQ u).congr_deriv (by ring)
  have hd : HasDerivAt (D (T v)) (B (T v)) (Q u) := by
    unfold D
    apply (((hasDerivAt_id' _).const_mul (B (T v))).const_add (96+64*T v)).congr_deriv
    ring
  apply (diffK hw (dY u) (b := -(Q u*(1-Q u))) (by rw [Y2]; ring)
    (hasDerivAt_const (Q u) (l.n (T v))) (h.deq _ _) hd (h.pos u v hv)
    (dpos u v)).congr_deriv
  unfold Entry.R Entry.k K row
  ring

def L3 : Entry :=
  ⟨fun t q => -24*(3-4*t)*(3-2*t)*B t*A t*q,
   fun t => 8*(3-4*t)*(825-1656*t+480*t^2)*r t,
   fun t q => r t*d₃ t q,
   fun t q => -24*(((-4)*(3-2*t)-2*(3-4*t))*B t*A t +
        (3-4*t)*(3-2*t)*((-16)*A t+B t*48))*q,
   fun t q => (-20)*d₃ t q + r t*((-40)*r t+12*((1-2*t)*B t-16*t*(1-t))*q),
   fun t _ => r t*12*t*(1-t)*B t⟩

lemma valid3 : Valid L3 := by
  constructor
  · intro t q
    have h := hasDerivAt_id' t
    apply (((((((h.const_mul 4).const_sub 3).const_mul (-24)).fun_mul
      ((h.const_mul 2).const_sub 3)).fun_mul ((h.const_mul 16).const_sub 25)).fun_mul
        ((h.const_mul 48).const_add 121)).mul_const q).congr_deriv
    simp only [L3, A, B]; ring
  · intro t q
    have h := hasDerivAt_id' t
    have hr := (h.const_mul 20).const_sub 33
    apply (hr.fun_mul ((hr.pow 2).add
      ((((h.const_mul 12).fun_mul (h.const_sub 1)).fun_mul
        ((h.const_mul 16).const_sub 25)).mul_const q))).congr_deriv
    simp only [L3, d₃, B, r, Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.add_apply, Pi.pow_apply]; ring
  · intro t q
    apply ((((hasDerivAt_id' q).const_mul (12*t*(1-t)*B t)).const_add
      (r t ^ 2)).const_mul (r t)).congr_deriv
    simp [L3]; ring
  · exact fun u v _ => mul_pos (rpos v) (d3pos u v)

def L0 : Entry :=
  ⟨fun t _ => 8*(87978-38920*t-8992*t^2), fun _ => 0, fun t _ => p t*r t,
   fun t _ => 8*(-38920-17984*t), fun t _ => 2*r t-20*p t, fun _ _ => 0⟩
def L1 : Entry :=
  ⟨fun t q => 220*(5+8*t)*q, fun t => -220*(5+8*t), d₁,
   fun _ q => 1760*q, fun _ q => -q, fun t _ => -t⟩
def L2 : Entry :=
  ⟨fun t q => -105*(5-2*t)*A t*q, fun t => 105*(5-2*t)*(11-24*t)*p t,
   fun t q => p t*d₂ t q, fun t q => -105*((-2)*A t+(5-2*t)*48)*q,
   fun t q => 2*d₂ t q+p t*(4*p t+4*(1-2*t)*q), fun t _ => p t*4*t*(1-t)⟩
def L4 : Entry :=
  ⟨fun _ _ => 0, fun t => 15015*B t, fun t _ => S t*A t,
   fun _ _ => 0, fun t _ => 2*A t+48*S t, fun _ _ => 0⟩

lemma valid0 : Valid L0 := by
  constructor
  · intro t q
    have h := hasDerivAt_id' t
    apply ((((h.const_mul 38920).const_sub 87978).sub
      ((h.pow 2).const_mul 8992)).const_mul 8).congr_deriv
    simp only [L0, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  · intro t q
    have h := hasDerivAt_id' t
    apply (((h.const_mul 2).const_add 11).fun_mul ((h.const_mul 20).const_sub 33)).congr_deriv
    simp only [L0, p, r]; ring
  · exact fun t q => hasDerivAt_const q _
  · exact fun u v _ => mul_pos (ppos v) (rpos v)

lemma valid1 : Valid L1 := by
  constructor
  · intro t q
    apply (((((hasDerivAt_id' t).const_mul 8).const_add 5).const_mul 220).mul_const q).congr_deriv
    simp only [L1]; ring
  · intro t q
    apply (((hasDerivAt_id' t).mul_const q).const_sub 1).congr_deriv
    simp [L1]
  · intro t q
    apply (((hasDerivAt_id' q).const_mul t).const_sub 1).congr_deriv
    simp [L1]
  · exact posD1

lemma valid2 : Valid L2 := by
  constructor
  · intro t q
    have h := hasDerivAt_id' t
    apply (((((h.const_mul 2).const_sub 5).const_mul (-105)).fun_mul
      ((h.const_mul 48).const_add 121)).mul_const q).congr_deriv
    simp only [L2, A]; ring
  · intro t q
    have h := hasDerivAt_id' t
    have hp := (h.const_mul 2).const_add 11
    apply (hp.fun_mul ((hp.pow 2).add
      (((h.const_mul 4).fun_mul (h.const_sub 1)).mul_const q))).congr_deriv
    simp only [L2, d₂, p, Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.add_apply, Pi.pow_apply]; ring
  · intro t q
    apply ((((hasDerivAt_id' q).const_mul (4*t*(1-t))).const_add
      (p t ^ 2)).const_mul (p t)).congr_deriv
    simp only [L2]; ring
  · exact fun u v _ => mul_pos (ppos v) (d2pos u v)

lemma valid4 : Valid L4 := by
  constructor
  · exact fun t q => hasDerivAt_const t 0
  · intro t q
    have h := hasDerivAt_id' t
    apply (((h.const_mul 2).const_add 3).fun_mul ((h.const_mul 48).const_add 121)).congr_deriv
    simp only [L4, S, A]; ring
  · exact fun t q => hasDerivAt_const q _
  · exact fun u v _ => mul_pos (spos v) (apos v)

def H (u v : ℝ) := (15015*D (T v) (Q u)/(S (T v)*A (T v))-2032)/√(D (T v) (Q u))
def F (u v : ℝ) := L0.f u v + L1.f u v + L2.f u v + L3.f u v + L4.f u v
def G (u v : ℝ) := L0.g u v + L1.g u v + L2.g u v + L3.g u v + L4.g u v
def J (u v : ℝ) := L0.k u v + L1.k u v + L2.k u v + L3.k u v + L4.k u v

-- Cancel row denominators before combining the resulting polynomials.
lemma cert (u v : ℝ) (hv : 0 < cos v) :
    L0.R (T v) (Q u) +
      L1.R (T v) (Q u) +
      L2.R (T v) (Q u) +
      L3.R (T v) (Q u) +
      L4.R (T v) (Q u) =
      15015*D (T v) (Q u)^2/(S (T v)*A (T v))-2032*D (T v) (Q u) := by
  let t := T v
  let q := Q u
  have hp := ppos v
  have hr := rpos v
  have hs := spos v
  have ha := apos v
  have h1 : L1.R t q = c₁ t q := by
    simp only [Entry.R, L1, first]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 2 (posD1 u v hv).ne')
  have h2 : L2.R t q = c₂ t q / p t ^ 2 := by
    simp only [Entry.R, L2, second, mul_pow]
    exact mul_div_mul_right _ _ (pow_ne_zero 2 (d2pos u v).ne')
  have h3 : L3.R t q = c₃ t q / r t ^ 2 := by
    simp only [Entry.R, L3, third, mul_pow]
    exact mul_div_mul_right _ _ (pow_ne_zero 2 (d3pos u v).ne')
  have h4 : L4.R t q = 15015*D t q^2/(S t*A t)-480480 := by
    simp only [Entry.R, L4, fourth]
    have hs' : 0 < S t := hs
    have ha' : 0 < A t := ha
    field_simp
  have h03 : L0.R t q + c₁ t q + c₂ t q / p t ^ 2 + c₃ t q / r t ^ 2 =
      480480-2032*D t q := by
    simp only [Entry.R, L0]
    have h := combine t q
    have hp' : 0 < p t := hp
    have hr' : 0 < r t := hr
    rw [show _ = _ from (eq_sub_of_add_eq (eq_sub_of_add_eq (eq_sub_of_add_eq h)))]
    field_simp
    ring
  rw [h1, h2, h3, h4, h03]
  unfold t q
  ring

lemma derivF (u v : ℝ) (hv : 0 < cos v) : HasDerivAt (F u) (J u v) v :=
  (((((diffF valid0 u v hv).add (diffF valid1 u v hv)).add (diffF valid2 u v hv)).add (diffF valid3 u v hv)).add (diffF valid4 u v hv))

lemma derivG (u v : ℝ) (hv : 0 < cos v) :
    HasDerivAt (fun x => G x v) (H u v-J u v) u := by
  apply (((((diffG valid0 u v hv).add (diffG valid1 u v hv)).add (diffG valid2 u v hv)).add (diffG valid3 u v hv)).add (diffG valid4 u v hv)).congr_deriv
  have h := cert u v hv
  unfold H J
  have hd := dpos u v
  have hx := rootpos u v
  have hs := spos v
  have ha := apos v
  rw [show L0.R (T v) (Q u) = _ from
    (eq_sub_of_add_eq (eq_sub_of_add_eq (eq_sub_of_add_eq (eq_sub_of_add_eq h))))]
  field_simp
  ring

lemma contH : Continuous (fun x : ℝ × ℝ => H x.1 x.2) := by
  unfold H D B T Q A S
  fun_prop (disch := first | exact fun x => (mul_pos (spos x.2) (apos x.2)).ne'
                           | exact fun x => (rootpos x.1 x.2).ne')

set_option maxHeartbeats 1800000 in
lemma contJ (x : ℝ × ℝ) (hv : 0 < cos x.2) :
    ContinuousAt (fun y : ℝ × ℝ => J y.1 y.2) x := by
  have hd := (mul_pos (dpos x.1 x.2) (rootpos x.1 x.2)).ne'
  have h0 := pow_ne_zero 2 (valid0.pos x.1 x.2 hv).ne'
  have h1 := pow_ne_zero 2 (valid1.pos x.1 x.2 hv).ne'
  have h2 := pow_ne_zero 2 (valid2.pos x.1 x.2 hv).ne'
  have h3 := pow_ne_zero 2 (valid3.pos x.1 x.2 hv).ne'
  have h4 := pow_ne_zero 2 (valid4.pos x.1 x.2 hv).ne'
  simp only [J, Entry.k, K, L0, L1, L2, L3, L4, d₁, d₂, d₃, p, r, A, S, D, B, T, Q]
  fun_prop (disch := first | exact hd | exact h0 | exact h1 | exact h2 | exact h3 | exact h4)

def regular (u v : ℝ) :=
  (L0.m (T v) (Q u) / L0.e (T v) (Q u) +
    L2.m (T v) (Q u) / L2.e (T v) (Q u) +
    L3.m (T v) (Q u) / L3.e (T v) (Q u)) / √(D (T v) (Q u))
lemma contReg : Continuous (fun x : ℝ × ℝ => regular x.1 x.2) := by
  simp only [regular, L0, L2, L3, d₂, d₃, p, r, A, D, B, T, Q]
  fun_prop (disch := first | exact fun x => (mul_pos (ppos x.2) (rpos x.2)).ne'
                           | exact fun x => (mul_pos (ppos x.2) (d2pos x.1 x.2)).ne'
                           | exact fun x => (mul_pos (rpos x.2) (d3pos x.1 x.2)).ne'
                           | exact fun x => (rootpos x.1 x.2).ne')

-- Only interchange integrals on the truncated rectangle.
lemma swapJ (V : ℝ) (hV : V ∈ Ioo 0 (π/2)) :
    (∫ v in (0:ℝ)..V, ∫ u in (0:ℝ)..π/2, J u v) =
    ∫ u in (0:ℝ)..π/2, ∫ v in (0:ℝ)..V, J u v := by
  have hp := Real.pi_div_two_pos
  have hc : ContinuousOn (Function.uncurry J) (Icc 0 (π/2) ×ˢ Icc 0 V) := by
    intro x hx
    exact (contJ x (cos_pos_of_mem_Ioo ⟨by linarith [hx.2.1], hx.2.2.trans_lt hV.2⟩)).continuousWithinAt
  have hi : Integrable (Function.uncurry J)
      ((volume.restrict (Ioc 0 (π/2))).prod (volume.restrict (Ioc 0 V))) := by
    rw [Measure.prod_restrict]
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simp only [intervalIntegral.integral_of_le hp.le, intervalIntegral.integral_of_le hV.1.le]
  exact (integral_integral_swap hi).symm

lemma inner (v : ℝ) (hv : 0 < cos v) :
    (∫ u in (0:ℝ)..π/2, H u v) = ∫ u in (0:ℝ)..π/2, J u v := by
  have hh : Continuous (fun u => H u v) := by
    have a := contH.comp (show Continuous (fun x : ℝ => (x,v)) by fun_prop)
    exact a
  have hj : Continuous (fun u => J u v) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    exact (contJ (u,v) hv).comp (f := fun x => (x,v))
      (continuous_id.prodMk continuous_const).continuousAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => G x v) (f' := fun x => H x v-J x v) (a := 0) (b := π/2)
    (fun x _ => derivG x v hv) ((hh.sub hj).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hh.intervalIntegrable _ _) (hj.intervalIntegrable _ _)] at h
  apply sub_eq_zero.mp
  simpa [G, Entry.g, Y] using h

lemma truncated (V : ℝ) (hV : V ∈ Ioo 0 (π/2)) :
    (∫ v in (0:ℝ)..V, ∫ u in (0:ℝ)..π/2, H u v) =
    ∫ u in (0:ℝ)..π/2, F u V := by
  have hpos (v : ℝ) (hv : v ∈ uIcc 0 V) : 0 < cos v := by
    rw [uIcc_of_le hV.1.le] at hv
    exact cos_pos_of_mem_Ioo ⟨by linarith [hv.1, pi_pos], hv.2.trans_lt hV.2⟩
  refine (intervalIntegral.integral_congr (g := fun v => ∫ u in (0:ℝ)..π/2, J u v)
    (fun v hv => inner v (hpos v hv))).trans ?_
  rw [swapJ V hV]
  apply intervalIntegral.integral_congr
  intro u _
  have hj : ContinuousOn (J u) (uIcc 0 V) := by
    intro v hv
    exact ((contJ (u,v) (hpos v hv)).comp (f := fun x => (u,x))
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  change (∫ v in (0:ℝ)..V, J u v) = F u V
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v hv => derivF u v (hpos v hv)) hj.intervalIntegrable]
  simp [F, Entry.f, Y]

lemma continuousIntegral :
    Continuous (fun V => ∫ v in (0:ℝ)..V, ∫ u in (0:ℝ)..π/2, H u v) := by
  have hc : Continuous (fun v => ∫ u in (0:ℝ)..π/2, H u v) := by
    simp only [intervalIntegral.integral_of_le pi_div_two_pos.le,
      ← integral_Icc_eq_integral_Ioc]
    have a := contH.comp (show Continuous (fun x : ℝ × ℝ => (x.2,x.1)) by fun_prop)
    exact continuous_parametric_integral_of_continuous
      (f := fun v u => H u v) a isCompact_Icc
  exact intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) _

def coeff (v : ℝ) := 220*(5+8*T v)*sin v

lemma contCoeff : Continuous coeff := by unfold coeff T; fun_prop

lemma contF (v : ℝ) (hv : 0 < cos v) : Continuous (fun u => F u v) := by
  simp only [F, Entry.f, L0, L1, L2, L3, L4, d₁, d₂, d₃, p, r, A, S, D, B, T, Q]
  fun_prop (disch := first | exact fun u => (rootpos u v).ne'
                           | exact fun u => (valid0.pos u v hv).ne'
                           | exact fun u => (valid1.pos u v hv).ne'
                           | exact fun u => (valid2.pos u v hv).ne'
                           | exact fun u => (valid3.pos u v hv).ne'
                           | exact fun u => (valid4.pos u v hv).ne')

lemma remainder (u v : ℝ) :
    F u v - coeff v / 13 * (cos v / (1-T v*Q u)) =
    cos v * (sin v * regular u v + coeff v *
     (Q u / d₁ (T v) (Q u) / √(D (T v) (Q u)) - 1/13/d₁ (T v) (Q u))) := by
  simp only [F, Entry.f, regular, L1, L4, Y, coeff, d₁]
  ring

-- Compactness bounds the regular rows. The remainder is O(cos v) uniformly.
lemma boundary :
    ∃ C : ℝ, ∀ v ∈ Ioo 0 (π/2),
      ‖(∫ u in (0:ℝ)..π/2, F u v) - coeff v / 13 * (π/2)‖ ≤ cos v * C * (π/2) := by
  let W := fun x : ℝ × ℝ => |sin x.2 * regular x.1 x.2| + |coeff x.2| * 10
  have hw : Continuous W :=
    (((Real.continuous_sin.comp continuous_snd).mul contReg).abs).add ((contCoeff.comp continuous_snd).abs.mul continuous_const)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := π/2) |>.prod
    (isCompact_Icc (a := (0:ℝ)) (b := π/2))).exists_bound_of_continuousOn hw.continuousOn
  refine ⟨C, ?_⟩
  intro v hv
  have hp : 0 < cos v := cos_pos_of_mem_Ioo ⟨by linarith [hv.1, pi_pos], hv.2⟩
  have hk : Continuous (fun u => coeff v / 13 * (cos v / (1-T v*Q u))) := (continuous_const (y := coeff v / 13)).mul (kernCont v hp)
  have he : coeff v / 13 * (π/2) =
      ∫ u in (0:ℝ)..π/2, coeff v / 13 * (cos v / (1-T v*Q u)) := by
    rw [intervalIntegral.integral_const_mul, corner v hp]
  rw [he, ← intervalIntegral.integral_sub ((contF v hp).intervalIntegrable _ _)
    (hk.intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := cos v*C) ?_).trans
    (by rw [sub_zero, abs_of_pos pi_div_two_pos])
  intro u hu
  rw [uIoc_of_le pi_div_two_pos.le] at hu
  rw [remainder, Real.norm_eq_abs, abs_mul, abs_of_pos hp]
  apply mul_le_mul_of_nonneg_left _ hp.le
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (coeff v)]
  have hc := hC (u,v) ⟨⟨hu.1.le,hu.2⟩,hv.1.le,hv.2.le⟩
  rw [Real.norm_eq_abs] at hc
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (errorBound u v hp)
    (abs_nonneg (coeff v))) _).trans ((le_abs_self (W (u,v))).trans hc)

lemma evaluated :
    (∫ v in (0:ℝ)..π/2, ∫ u in (0:ℝ)..π/2, H u v) = 110*π := by
  obtain ⟨C,hC⟩ := boundary
  let I := fun V => ∫ v in (0:ℝ)..V, ∫ u in (0:ℝ)..π/2, H u v
  let f := fun v => ‖I v - coeff v / 13 * (π/2)‖
  have hf : Continuous f :=
    (continuousIntegral.sub ((contCoeff.div_const 13).mul continuous_const)).norm
  have hg : Continuous (fun v => cos v*C*(π/2)) := by fun_prop
  have hl : f (π/2) ≤ cos (π/2)*C*(π/2) := by
    apply le_of_tendsto_of_tendsto (hf.continuousWithinAt (s := Iio (π/2)) (x := π/2))
      (hg.continuousWithinAt (s := Iio (π/2)) (x := π/2))
    filter_upwards [Ioo_mem_nhdsLT pi_div_two_pos] with v hv
    unfold f I
    rw [truncated v hv]
    exact hC v hv
  rw [cos_pi_div_two, zero_mul, zero_mul] at hl
  have he := sub_eq_zero.mp (norm_le_zero_iff.mp hl)
  change I (π/2) = _
  rw [he]
  simp [coeff, T]
  ring

-- Return to the original elliptic integral, with parameter B/A.
def rad (v u : ℝ) := 1 - B (T v) / A (T v) * sin u ^ 2

lemma rad_eq (v u : ℝ) : rad v u = D (T v) (Q u) / A (T v) := by
  have ha := apos v
  unfold rad
  rw [sin_sq u]
  change 1 - B (T v) / A (T v) * (1-Q u) = _
  field_simp
  unfold D A B
  ring

lemma kernel (u v : ℝ) :
    1 / √(A (T v)) *
      (15015 / S (T v) * √(rad v u) - 2032 * (1 / √(rad v u))) = H u v := by
  rw [rad_eq, sqrt_div (dpos u v).le]
  have hd := rootpos u v
  have hs := spos v
  have ha := apos v
  have hx := sqrt_pos.2 ha
  unfold H
  field_simp
  ring_nf
  rw [sq_sqrt ha.le, sq_sqrt (dpos u v).le]
  ring

lemma original (v : ℝ) :
    1 / √(A (T v)) *
      (15015 / S (T v) * (∫ u in (0:ℝ)..π/2, √(rad v u)) -
        2032 * (∫ u in (0:ℝ)..π/2, 1 / √(rad v u))) =
      ∫ u in (0:ℝ)..π/2, H u v := by
  have h : Continuous (fun u => √(rad v u)) := by unfold rad; fun_prop
  have hn (u : ℝ) : √(rad v u) ≠ 0 := by
    rw [rad_eq]
    exact (sqrt_pos.2 (div_pos (dpos u v) (apos v))).ne'
  have he : Continuous (fun u => 15015 / S (T v) * √(rad v u)) :=
    continuous_const.mul h
  have hk : Continuous (fun u => 2032 * (1 / √(rad v u))) :=
    continuous_const.mul (continuous_const.div h hn)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (he.intervalIntegrable _ _) (hk.intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun u _ => kernel u v

end SunFlux
open SunFlux

theorem OMA.R_arxiv_2009_04379_R1.leafH2 : OMA.R_arxiv_2009_04379_R1.H2 := by
  unfold OMA.R_arxiv_2009_04379_R1.H2
  exact (intervalIntegral.integral_congr (a := 0) (b := Real.pi/2)
    (fun v _ => original v)).trans evaluated

end
end LeafH2

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_04379.main :=
  OMA.R_arxiv_2009_04379_R1.main OMA.R_arxiv_2009_04379_R1.leafH1 OMA.R_arxiv_2009_04379_R1.leafH2
