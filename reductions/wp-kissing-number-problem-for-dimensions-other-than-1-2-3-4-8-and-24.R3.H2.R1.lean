import OMAReductions.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R3

-- Reduction wp-kissing-number-problem-for-dimensions-other-than-1-2-3-4-8-and-24.R3.H2.R1 of step wp-kissing-number-problem-for-dimensions-other-than-1-2-3-4-8-and-24.R3.H2
-- Credit: @para1lel

/-!
# Saturated-cap rigidity, spherical 3-design forbidden bands, and harmonic upgrades in dimension 6

Starting from a hypothetical 73-point configuration in R3.H2 on the radius-2 sphere in R^6
with minimal separation r in [2, sqrt(526/125)), we establish four families of unconditional
obstructions and split the remaining problem into three mutually exclusive geometric regimes:

1. Global degree-6 harmonic upgrades on S^5 (reusing the positive-definite harmonic kernels of R3):
   - every unit pole sees a center with inner product strictly below -1/4 (improving -2/11),
   - every open hemisphere contains at least 8 centers (every closed hemisphere at most 65),
   - every unit pole sees a center outside the equatorial belt |<y_i, p>| <= 11/20,
   - every hyperplane through the origin contains at most 47 centers (tight deg-5 code + integrality).

2. Higher contact-graph clique bounds and stress balance:
   - every contact triangle has at most 7 common contact neighbors (S^2 link at t <= 1/5),
   - every contact K_4 has at most 4 common contact neighbors (S^1 link at t <= 1/6),
   - the contact graph is K_7-free (Gram positive definiteness in R^6),
   - the equilibrium stress weights satisfy the center-of-mass balance sum_i (sum_j w_ij) y_i = 0.

3. 16-point E_6-demicube cap rigidity and forbidden band:
   - every cap <y_i, p> >= sqrt(3/2) has size at most 16, dropping to at most 15 when r > 2,
   - at size 16, necessarily r = 2, all 16 centers sit at exact height sqrt(3/2), their projections
     to p^perp form an exact spherical 3-design on S^4 with pairwise dots in {1/5, -3/5}, and
     every other center satisfies <y_j, p> <= (sqrt(6) - sqrt(2))/2 via a cubic 3-design identity.

4. 10-point 5-orthoplex cap rigidity and forbidden band:
   - every cap <y_i, p> >= sqrt(2) has size at most 10, collapsing to at most 6 when r > 2
     (Rankin simplex bound),
   - at size 10, necessarily r = 2, all 10 centers sit at exact height sqrt(2), their projections
     form a centered 5-orthoplex in p^perp, and every other center satisfies
     <y_j, p> <= (5*sqrt(2) - sqrt(14))/6.

The three hypotheses H1, H2, H3 isolate respectively: a saturated 16-point demicube cap (H1),
no 16-cap with a saturated 10-point orthoplex cap (H2), and the cap-free core (H3).
-/

namespace OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R3_H2_R1

open OMA.S_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24
open OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R3
open OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R3.Spherical
open scoped InnerProductSpace
open Module

noncomputable section

section HarmonicTools

set_option maxHeartbeats 1600000 in
/-- Degree-6 Delsarte bound with pole corrections across all six harmonics K_1..K_6,
parameterized by unscaled multipliers q_k = c_k * p_k so certificates stay integral. -/
private lemma pole_bound6 {d m : ℕ} (hd : 0 < d)
    (u : Fin m → Fin d → ℝ) (hu : ∀ i, u i ⬝ᵥ u i = 1)
    (f : ℝ → ℝ) (hf : ∀ i j, i ≠ j → f (u i ⬝ᵥ u j) ≤ 0)
    (a b c e g h k : ℝ)
    (hb : 0 < b) (hc : 0 < c) (he : 0 < e) (hg : 0 < g) (hh : 0 < h) (hk : 0 < k)
    (heq : ∀ z : ℝ, f z = a + b * z + c * ((d : ℝ) * z ^ 2 - 1) +
      e * ((d + 2 : ℝ) * z ^ 3 - 3 * z) +
      g * ((d + 2 : ℝ) * (d + 4) * z ^ 4 - 6 * (d + 2) * z ^ 2 + 3) +
      h * ((d + 4 : ℝ) * (d + 6) * z ^ 5 - 10 * (d + 4) * z ^ 3 + 15 * z) +
      k * ((d + 4 : ℝ) * (d + 6) * (d + 8) * z ^ 6 - 15 * (d + 4) * (d + 6) * z ^ 4 +
        45 * (d + 4) * z ^ 2 - 15))
    (v : Fin d → ℝ) (hv : v ⬝ᵥ v = 1)
    (q1 q2 q3 q4 q5 q6 J : ℝ)
    (hp : ∀ i, let z := u i ⬝ᵥ v
      J ≤ q1 * z + q2 * ((d : ℝ) * z ^ 2 - 1) +
        q3 * ((d + 2 : ℝ) * z ^ 3 - 3 * z) +
        q4 * ((d + 2 : ℝ) * (d + 4) * z ^ 4 - 6 * (d + 2) * z ^ 2 + 3) +
        q5 * ((d + 4 : ℝ) * (d + 6) * z ^ 5 - 10 * (d + 4) * z ^ 3 + 15 * z) +
        q6 * ((d + 4 : ℝ) * (d + 6) * (d + 8) * z ^ 6 - 15 * (d + 4) * (d + 6) * z ^ 4 +
          45 * (d + 4) * z ^ 2 - 15)) :
    (m : ℝ) * ((m : ℝ) * a + 2 * J) ≤
      (m : ℝ) * f 1 +
        q1 ^ 2 / b +
        q2 ^ 2 / c * ((d : ℝ) - 1) +
        q3 ^ 2 / e * ((d : ℝ) - 1) +
        q4 ^ 2 / g * (((d : ℝ) - 1) * ((d : ℝ) + 1)) +
        q5 ^ 2 / h * (((d : ℝ) - 1) * ((d : ℝ) + 1)) +
        q6 ^ 2 / k * (((d : ℝ) - 1) * ((d : ℝ) + 1) * ((d : ℝ) + 3)) := by
  let L : (ℝ → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun F => ∑ i, ∑ j, F (u i ⬝ᵥ u j)
      map_add' := fun F G => by simp only [Pi.add_apply, Finset.sum_add_distrib]
      map_smul' := fun r F => by simp [Finset.mul_sum] }
  let K1 : ℝ → ℝ := (fun _ z => z) 1
  let K2 : ℝ → ℝ := (fun u z => (d : ℝ) * z ^ 2 - u) 1
  let K3 : ℝ → ℝ := (fun u z => (d + 2 : ℝ) * z ^ 3 - 3 * (u * z)) 1
  let K4 : ℝ → ℝ := (fun u z => (d + 2 : ℝ) * (d + 4 : ℝ) * z ^ 4 - 6 * (d + 2 : ℝ) * (u * z ^ 2) + 3 * u ^ 2) 1
  let K5 : ℝ → ℝ := (fun u z => (d + 4 : ℝ) * (d + 6 : ℝ) * z ^ 5 - 10 * (d + 4 : ℝ) * (u * z ^ 3) + 15 * (u ^ 2 * z)) 1
  let K6 : ℝ → ℝ := (fun u z => (d + 4 : ℝ) * (d + 6 : ℝ) * (d + 8 : ℝ) * z ^ 6 -
    15 * (d + 4 : ℝ) * (d + 6 : ℝ) * (u * z ^ 4) + 45 * (d + 4 : ℝ) * (u ^ 2 * z ^ 2) - 15 * u ^ 3) 1
  have h1 := gram_pole (fun _ z => z) (kernel1 hd) u hu v hv (q1 / b)
  have h2 := gram_pole (fun u z => (d : ℝ) * z ^ 2 - u) (kernel2 hd) u hu v hv (q2 / c)
  have h3 := gram_pole (fun u z => (d + 2 : ℝ) * z ^ 3 - 3 * (u * z)) (kernel3 hd) u hu v hv (q3 / e)
  have h4 := gram_pole (fun u z => (d + 2 : ℝ) * (d + 4 : ℝ) * z ^ 4 - 6 * (d + 2 : ℝ) * (u * z ^ 2) + 3 * u ^ 2)
    (kernel4 hd) u hu v hv (q4 / g)
  have h5 := gram_pole (fun u z => (d + 4 : ℝ) * (d + 6 : ℝ) * z ^ 5 - 10 * (d + 4 : ℝ) * (u * z ^ 3) + 15 * (u ^ 2 * z))
    (kernel5 hd) u hu v hv (q5 / h)
  have h6 := gram_pole (fun u z => (d + 4 : ℝ) * (d + 6 : ℝ) * (d + 8 : ℝ) * z ^ 6 -
    15 * (d + 4 : ℝ) * (d + 6 : ℝ) * (u * z ^ 4) + 45 * (d + 4 : ℝ) * (u ^ 2 * z ^ 2) - 15 * u ^ 3)
    (kernel6 hd) u hu v hv (q6 / k)
  change 2 * (q1 / b) * (∑ i, K1 (u i ⬝ᵥ v)) - (q1 / b) ^ 2 * K1 1 ≤ L K1 at h1
  change 2 * (q2 / c) * (∑ i, K2 (u i ⬝ᵥ v)) - (q2 / c) ^ 2 * K2 1 ≤ L K2 at h2
  change 2 * (q3 / e) * (∑ i, K3 (u i ⬝ᵥ v)) - (q3 / e) ^ 2 * K3 1 ≤ L K3 at h3
  change 2 * (q4 / g) * (∑ i, K4 (u i ⬝ᵥ v)) - (q4 / g) ^ 2 * K4 1 ≤ L K4 at h4
  change 2 * (q5 / h) * (∑ i, K5 (u i ⬝ᵥ v)) - (q5 / h) ^ 2 * K5 1 ≤ L K5 at h5
  change 2 * (q6 / k) * (∑ i, K6 (u i ⬝ᵥ v)) - (q6 / k) ^ 2 * K6 1 ≤ L K6 at h6
  have hK1 : K1 1 = 1 := rfl
  have hK2 : K2 1 = (d : ℝ) - 1 := by dsimp [K2]; ring
  have hK3 : K3 1 = (d : ℝ) - 1 := by dsimp [K3]; ring
  have hK4 : K4 1 = ((d : ℝ) - 1) * ((d : ℝ) + 1) := by dsimp [K4]; ring
  have hK5 : K5 1 = ((d : ℝ) - 1) * ((d : ℝ) + 1) := by dsimp [K5]; ring
  have hK6 : K6 1 = ((d : ℝ) - 1) * ((d : ℝ) + 1) * ((d : ℝ) + 3) := by dsimp [K6]; ring
  rw [hK1] at h1; rw [hK2] at h2; rw [hK3] at h3
  rw [hK4] at h4; rw [hK5] at h5; rw [hK6] at h6
  have mul1 : 2 * q1 * (∑ i, K1 (u i ⬝ᵥ v)) - q1 ^ 2 / b ≤ b * L K1 := by
    have := mul_le_mul_of_nonneg_left h1 hb.le
    have hb0 : b ≠ 0 := hb.ne'
    have eq1 : b * (2 * (q1 / b) * (∑ i, K1 (u i ⬝ᵥ v)) - (q1 / b) ^ 2 * 1) =
        2 * q1 * (∑ i, K1 (u i ⬝ᵥ v)) - q1 ^ 2 / b := by field_simp
    rwa [eq1] at this
  have mul2 : 2 * q2 * (∑ i, K2 (u i ⬝ᵥ v)) - q2 ^ 2 / c * ((d : ℝ) - 1) ≤ c * L K2 := by
    have := mul_le_mul_of_nonneg_left h2 hc.le
    have hc0 : c ≠ 0 := hc.ne'
    have eq2 : c * (2 * (q2 / c) * (∑ i, K2 (u i ⬝ᵥ v)) - (q2 / c) ^ 2 * ((d : ℝ) - 1)) =
        2 * q2 * (∑ i, K2 (u i ⬝ᵥ v)) - q2 ^ 2 / c * ((d : ℝ) - 1) := by field_simp
    rwa [eq2] at this
  have mul3 : 2 * q3 * (∑ i, K3 (u i ⬝ᵥ v)) - q3 ^ 2 / e * ((d : ℝ) - 1) ≤ e * L K3 := by
    have := mul_le_mul_of_nonneg_left h3 he.le
    have he0 : e ≠ 0 := he.ne'
    have eq3 : e * (2 * (q3 / e) * (∑ i, K3 (u i ⬝ᵥ v)) - (q3 / e) ^ 2 * ((d : ℝ) - 1)) =
        2 * q3 * (∑ i, K3 (u i ⬝ᵥ v)) - q3 ^ 2 / e * ((d : ℝ) - 1) := by field_simp
    rwa [eq3] at this
  have mul4 : 2 * q4 * (∑ i, K4 (u i ⬝ᵥ v)) - q4 ^ 2 / g * (((d : ℝ) - 1) * ((d : ℝ) + 1)) ≤ g * L K4 := by
    have := mul_le_mul_of_nonneg_left h4 hg.le
    have hg0 : g ≠ 0 := hg.ne'
    have eq4 : g * (2 * (q4 / g) * (∑ i, K4 (u i ⬝ᵥ v)) - (q4 / g) ^ 2 * (((d : ℝ) - 1) * ((d : ℝ) + 1))) =
        2 * q4 * (∑ i, K4 (u i ⬝ᵥ v)) - q4 ^ 2 / g * (((d : ℝ) - 1) * ((d : ℝ) + 1)) := by field_simp
    rwa [eq4] at this
  have mul5 : 2 * q5 * (∑ i, K5 (u i ⬝ᵥ v)) - q5 ^ 2 / h * (((d : ℝ) - 1) * ((d : ℝ) + 1)) ≤ h * L K5 := by
    have := mul_le_mul_of_nonneg_left h5 hh.le
    have hh0 : h ≠ 0 := hh.ne'
    have eq5 : h * (2 * (q5 / h) * (∑ i, K5 (u i ⬝ᵥ v)) - (q5 / h) ^ 2 * (((d : ℝ) - 1) * ((d : ℝ) + 1))) =
        2 * q5 * (∑ i, K5 (u i ⬝ᵥ v)) - q5 ^ 2 / h * (((d : ℝ) - 1) * ((d : ℝ) + 1)) := by field_simp
    rwa [eq5] at this
  have mul6 : 2 * q6 * (∑ i, K6 (u i ⬝ᵥ v)) - q6 ^ 2 / k * (((d : ℝ) - 1) * ((d : ℝ) + 1) * ((d : ℝ) + 3)) ≤ k * L K6 := by
    have := mul_le_mul_of_nonneg_left h6 hk.le
    have hk0 : k ≠ 0 := hk.ne'
    have eq6 : k * (2 * (q6 / k) * (∑ i, K6 (u i ⬝ᵥ v)) - (q6 / k) ^ 2 * (((d : ℝ) - 1) * ((d : ℝ) + 1) * ((d : ℝ) + 3))) =
        2 * q6 * (∑ i, K6 (u i ⬝ᵥ v)) - q6 ^ 2 / k * (((d : ℝ) - 1) * ((d : ℝ) + 1) * ((d : ℝ) + 3)) := by field_simp
    rwa [eq6] at this
  have ident : f = (fun _ => a) + b • K1 + c • K2 + e • K3 + g • K4 + h • K5 + k • K6 := by
    funext z
    rw [heq]
    simp only [K1, K2, K3, K4, K5, K6, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have polar : (m : ℝ) * J ≤
      q1 * (∑ i, K1 (u i ⬝ᵥ v)) + q2 * (∑ i, K2 (u i ⬝ᵥ v)) + q3 * (∑ i, K3 (u i ⬝ᵥ v)) +
      q4 * (∑ i, K4 (u i ⬝ᵥ v)) + q5 * (∑ i, K5 (u i ⬝ᵥ v)) + q6 * (∑ i, K6 (u i ⬝ᵥ v)) := by
    calc
      (m : ℝ) * J = ∑ _ : Fin m, J := by simp
      _ ≤ ∑ i, (q1 * K1 (u i ⬝ᵥ v) + q2 * K2 (u i ⬝ᵥ v) + q3 * K3 (u i ⬝ᵥ v) +
          q4 * K4 (u i ⬝ᵥ v) + q5 * K5 (u i ⬝ᵥ v) + q6 * K6 (u i ⬝ᵥ v)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        apply le_trans (hp i)
        apply le_of_eq
        dsimp [K1, K2, K3, K4, K5, K6]
        ring
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have ha : L (fun _ => a) = (m : ℝ) * ((m : ℝ) * a) := by simp [L]
  have htop := congrArg L ident.symm
  simp only [map_add, map_smul, smul_eq_mul, ha] at htop
  have hup : L f ≤ (m : ℝ) * f 1 := code_sum_upper u hu f hf
  linarith

/-- If a positive-definite kernel has zero double sum over a unit code, then the feature sum
vanishes and the corresponding zonal harmonic sums to zero against every unit vector. -/
private lemma design_of_kernel_zero {d m : ℕ} (p : ℝ → ℝ → ℝ)
    (hp : ∃ (n : ℕ) (f : (Fin d → ℝ) → Fin n → ℝ) (c : ℝ), 0 < c ∧
      ∀ x y, f x ⬝ᵥ f y = c * p ((x ⬝ᵥ x) * (y ⬝ᵥ y)) (x ⬝ᵥ y))
    (u : Fin m → Fin d → ℝ) (hu : ∀ i, u i ⬝ᵥ u i = 1)
    (hzero : ∑ i, ∑ j, p 1 (u i ⬝ᵥ u j) = 0)
    (v : Fin d → ℝ) (hv : v ⬝ᵥ v = 1) :
    ∑ i, p 1 (u i ⬝ᵥ v) = 0 := by
  obtain ⟨n, f, c, hc, hf⟩ := hp
  let s := ∑ i, f (u i)
  have hs0 : s ⬝ᵥ s = 0 := by
    have eq : s ⬝ᵥ s = c * ∑ i, ∑ j, p 1 (u i ⬝ᵥ u j) := by
      unfold s
      rw [sum_dotProduct]
      simp only [dotProduct_sum, hf, hu, one_mul, ← Finset.mul_sum]
    rw [eq, hzero, mul_zero]
  have hz : s = 0 := zero_of_dot_self s hs0
  have hdot : s ⬝ᵥ f v = 0 := by rw [hz, zero_dotProduct]
  have eq2 : s ⬝ᵥ f v = c * ∑ i, p 1 (u i ⬝ᵥ v) := by
    simp only [s, sum_dotProduct, hf, hu, hv, one_mul, ← Finset.mul_sum]
  rw [eq2] at hdot
  exact (mul_eq_zero.mp hdot).resolve_left hc.ne'

set_option maxHeartbeats 1200000 in
/-- Tightness of a degree-5 Delsarte certificate: forces every off-diagonal inner product to be
a root of f, and forces the double sum of every harmonic with strictly positive coefficient
to vanish. -/
private lemma tight_code_deg5 {d m : ℕ} (hd : 0 < d)
    (u : Fin m → Fin d → ℝ) (hu : ∀ i, u i ⬝ᵥ u i = 1)
    (f : ℝ → ℝ) (hf : ∀ i j, i ≠ j → f (u i ⬝ᵥ u j) ≤ 0)
    (a b c e g h : ℝ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) (hg : 0 ≤ g) (hh : 0 ≤ h)
    (heq : ∀ z : ℝ, f z = a + b * z + c * ((d : ℝ) * z ^ 2 - 1) +
      e * ((d + 2 : ℝ) * z ^ 3 - 3 * z) +
      g * ((d + 2 : ℝ) * (d + 4) * z ^ 4 - 6 * (d + 2) * z ^ 2 + 3) +
      h * ((d + 4 : ℝ) * (d + 6) * z ^ 5 - 10 * (d + 4) * z ^ 3 + 15 * z))
    (ht : f 1 = (m : ℝ) * a) :
    (∀ i j, i ≠ j → f (u i ⬝ᵥ u j) = 0) ∧
    (0 < b → ∑ i, ∑ j, (u i ⬝ᵥ u j) = 0) ∧
    (0 < c → ∑ i, ∑ j, ((d : ℝ) * (u i ⬝ᵥ u j) ^ 2 - 1) = 0) ∧
    (0 < e → ∑ i, ∑ j, ((d + 2 : ℝ) * (u i ⬝ᵥ u j) ^ 3 - 3 * (u i ⬝ᵥ u j)) = 0) := by
  let S1 : ℝ := ∑ i, ∑ j, (u i ⬝ᵥ u j)
  let S2 : ℝ := ∑ i, ∑ j, ((d : ℝ) * (u i ⬝ᵥ u j) ^ 2 - 1)
  let S3 : ℝ := ∑ i, ∑ j, ((d + 2 : ℝ) * (u i ⬝ᵥ u j) ^ 3 - 3 * (u i ⬝ᵥ u j))
  let S4 : ℝ := ∑ i, ∑ j, ((d + 2 : ℝ) * (d + 4) * (u i ⬝ᵥ u j) ^ 4 - 6 * (d + 2) * (u i ⬝ᵥ u j) ^ 2 + 3)
  let S5 : ℝ := ∑ i, ∑ j, ((d + 4 : ℝ) * (d + 6) * (u i ⬝ᵥ u j) ^ 5 - 10 * (d + 4) * (u i ⬝ᵥ u j) ^ 3 + 15 * (u i ⬝ᵥ u j))
  have h1 : 0 ≤ S1 := gram_sum (fun _ z => z) (kernel1 hd) u hu
  have h2 : 0 ≤ S2 := gram_sum (fun u z => (d : ℝ) * z ^ 2 - u) (kernel2 hd) u hu
  have h3 : 0 ≤ S3 := by
    simpa [S3] using gram_sum (fun u z => (d + 2 : ℝ) * z ^ 3 - 3 * (u * z)) (kernel3 hd) u hu
  have h4 : 0 ≤ S4 := by
    simpa [S4] using gram_sum (fun u z => (d + 2 : ℝ) * (d + 4 : ℝ) * z ^ 4 - 6 * (d + 2 : ℝ) * (u * z ^ 2) + 3 * u ^ 2)
      (kernel4 hd) u hu
  have h5 : 0 ≤ S5 := by
    simpa [S5] using gram_sum (fun u z => (d + 4 : ℝ) * (d + 6 : ℝ) * z ^ 5 - 10 * (d + 4 : ℝ) * (u * z ^ 3) + 15 * (u ^ 2 * z))
      (kernel5 hd) u hu
  have hsum : ∑ i, ∑ j, f (u i ⬝ᵥ u j) =
      (m : ℝ) * ((m : ℝ) * a) + b * S1 + c * S2 + e * S3 + g * S4 + h * S5 := by
    simp_rw [heq]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, S1, S2, S3, S4, S5]
  have hup : ∑ i, ∑ j, f (u i ⬝ᵥ u j) ≤ (m : ℝ) * f 1 := code_sum_upper u hu f hf
  rw [ht] at hup
  have hnonneg : 0 ≤ b * S1 + c * S2 + e * S3 + g * S4 + h * S5 := by
    have := mul_nonneg hb h1; have := mul_nonneg hc h2; have := mul_nonneg he h3
    have := mul_nonneg hg h4; have := mul_nonneg hh h5
    linarith
  have htot : ∑ i, ∑ j, f (u i ⬝ᵥ u j) = (m : ℝ) * ((m : ℝ) * a) := by linarith
  have hzero : b * S1 + c * S2 + e * S3 + g * S4 + h * S5 = 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have bd : ∀ i j : Fin m, f (u i ⬝ᵥ u j) ≤ if i = j then f 1 else 0 := by
      intro i j
      by_cases hij : i = j
      · subst j; simp [hu]
      · simpa [hij] using hf i j hij
    have hdiag : ∑ i : Fin m, ∑ j : Fin m, (if i = j then f 1 else 0) = (m : ℝ) * f 1 := by simp
    have heqsum : (∑ i : Fin m, ∑ j : Fin m, f (u i ⬝ᵥ u j)) =
        ∑ i : Fin m, ∑ j : Fin m, (if i = j then f 1 else 0) := by
      rw [hdiag, ht, htot]
    have rows := (Finset.sum_eq_sum_iff_of_le (fun i _ => Finset.sum_le_sum (fun j _ => bd i j))).mp heqsum
    intro i j hij
    have cell := (Finset.sum_eq_sum_iff_of_le (fun j _ => bd i j)).mp (rows i (Finset.mem_univ i)) j (Finset.mem_univ j)
    simpa [hij] using cell
  · intro hbpos
    have hle : b * S1 ≤ 0 := by
      have := mul_nonneg hc h2; have := mul_nonneg he h3
      have := mul_nonneg hg h4; have := mul_nonneg hh h5
      linarith
    exact le_antisymm (nonpos_of_mul_nonpos_right hle hbpos) h1
  · intro hcpos
    have hle : c * S2 ≤ 0 := by
      have := mul_nonneg hb h1; have := mul_nonneg he h3
      have := mul_nonneg hg h4; have := mul_nonneg hh h5
      linarith
    exact le_antisymm (nonpos_of_mul_nonpos_right hle hcpos) h2
  · intro hepos
    have hle : e * S3 ≤ 0 := by
      have := mul_nonneg hb h1; have := mul_nonneg hc h2
      have := mul_nonneg hg h4; have := mul_nonneg hh h5
      linarith
    exact le_antisymm (nonpos_of_mul_nonpos_right hle hepos) h3

end HarmonicTools

section GlobalUpgrades

set_option maxHeartbeats 1200000 in
/-- Every unit pole sees a center with inner product strictly below -1/4 (improving -2/11 in R3.H2). -/
private lemma pole6_deep (y : Fin 73 → EuclideanSpace ℝ (Fin 6)) (hy : ∀ i, ‖y i‖ = 2)
    (hs : ∀ i j, i ≠ j → 2 ≤ dist (y i) (y j)) :
    ∀ x : EuclideanSpace ℝ (Fin 6), ‖x‖ = 1 → ∃ i, ⟪y i, x⟫_ℝ < -1 / 4 := by
  intro x hx
  by_contra! h
  obtain ⟨u, hu, hg, coord⟩ := unit_gram (by norm_num) y hy hs
  obtain ⟨v, hv, hv'⟩ := coord x hx
  let f (z : ℝ) := 120 * (2 * z - 1) * (z + 1) * (14 * z + 9) ^ 2 * (21 * z + 2) ^ 2
  have hf : ∀ i j, i ≠ j → f (u i ⬝ᵥ u j) ≤ 0 := by
    intro i j hij
    obtain ⟨hl, hh⟩ := hg i j hij
    have h0 : 0 ≤ u i ⬝ᵥ u j + 1 := by linarith
    have h1 : 2 * (u i ⬝ᵥ u j) - 1 ≤ 0 := by linarith
    have h2 : 0 ≤ 120 * (u i ⬝ᵥ u j + 1) * (14 * (u i ⬝ᵥ u j) + 9) ^ 2 * (21 * (u i ⬝ᵥ u j) + 2) ^ 2 := by
      positivity
    have heq' : f (u i ⬝ᵥ u j) = (2 * (u i ⬝ᵥ u j) - 1) *
        (120 * (u i ⬝ᵥ u j + 1) * (14 * (u i ⬝ᵥ u j) + 9) ^ 2 * (21 * (u i ⬝ᵥ u j) + 2) ^ 2) := by
      dsimp [f]; ring
    rw [heq']
    exact mul_nonpos_of_nonpos_of_nonneg h1 h2
  have hc := pole_bound6 (by decide : 0 < 6) u hu f hf
    798925 4344615 2190352 3455865 512589 341628 12348
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro z; dsimp [f]; ring)
    v hv 37642500 (-10586800) 5113500 650400 (-747600) 8000 9394000 (by
      intro i
      dsimp only
      push_cast
      have hlo : 0 ≤ 8 * (u i ⬝ᵥ v) + 1 := by rw [hv']; linarith [h i]
      have hup : u i ⬝ᵥ v ≤ 1 := by
        have hsq : 0 ≤ (u i - v) ⬝ᵥ (u i - v) := Finset.sum_nonneg fun k _ => mul_self_nonneg _
        rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm v (u i), hu i, hv] at hsq
        linarith
      have h1 : 0 ≤ 1 - u i ⬝ᵥ v := by linarith
      have h2 : 0 ≤ 6 - u i ⬝ᵥ v := by linarith
      have h3 : 0 ≤ 5 * (u i ⬝ᵥ v) + 6 := by linarith
      have hprod : 0 ≤ 84000 * (8 * (u i ⬝ᵥ v) + 1) * (1 - u i ⬝ᵥ v) *
          (2 * (u i ⬝ᵥ v) - 1) ^ 2 * (6 - u i ⬝ᵥ v) * (5 * (u i ⬝ᵥ v) + 6) := by positivity
      linear_combination hprod)
  norm_num [f] at hc

set_option maxHeartbeats 1200000 in
/-- No 66 centers of a radius-2 kissing configuration in R^6 can lie in a single closed hemisphere. -/
private lemma no_closed_hemisphere_66 (u : Fin 66 → Fin 6 → ℝ) (hu : ∀ i, u i ⬝ᵥ u i = 1)
    (hg : ∀ i j, i ≠ j → -1 ≤ u i ⬝ᵥ u j ∧ u i ⬝ᵥ u j ≤ 1 / 2)
    (v : Fin 6 → ℝ) (hv : v ⬝ᵥ v = 1) (hhemi : ∀ i, u i ⬝ᵥ v ≤ 0) : False := by
  let f (z : ℝ) := 120 * (2 * z - 1) * (z + 1) * (14 * z + 9) ^ 2 * (21 * z + 2) ^ 2
  have hf : ∀ i j, i ≠ j → f (u i ⬝ᵥ u j) ≤ 0 := by
    intro i j hij
    obtain ⟨hl, hh⟩ := hg i j hij
    have h0 : 0 ≤ u i ⬝ᵥ u j + 1 := by linarith
    have h1 : 2 * (u i ⬝ᵥ u j) - 1 ≤ 0 := by linarith
    have h2 : 0 ≤ 120 * (u i ⬝ᵥ u j + 1) * (14 * (u i ⬝ᵥ u j) + 9) ^ 2 * (21 * (u i ⬝ᵥ u j) + 2) ^ 2 := by
      positivity
    have heq' : f (u i ⬝ᵥ u j) = (2 * (u i ⬝ᵥ u j) - 1) *
        (120 * (u i ⬝ᵥ u j + 1) * (14 * (u i ⬝ᵥ u j) + 9) ^ 2 * (21 * (u i ⬝ᵥ u j) + 2) ^ 2) := by
      dsimp [f]; ring
    rw [heq']
    exact mul_nonpos_of_nonpos_of_nonneg h1 h2
  have hc := pole_bound6 (by decide : 0 < 6) u hu f hf
    798925 4344615 2190352 3455865 512589 341628 12348
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro z; dsimp [f]; ring)
    v hv (-47504625) (-9921100) 336875 1201425 434350 (-28900) 13958875 (by
      intro i
      dsimp only
      push_cast
      have hhi : 0 ≤ -(u i ⬝ᵥ v) := by linarith [hhemi i]
      have hlo : -1 ≤ u i ⬝ᵥ v := by
        have hsq : 0 ≤ (u i + v) ⬝ᵥ (u i + v) := Finset.sum_nonneg fun k _ => mul_self_nonneg _
        rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm v (u i), hu i, hv] at hsq
        linarith
      have h1 : 0 ≤ u i ⬝ᵥ v + 1 := by linarith
      have h2 : 0 ≤ 2 - u i ⬝ᵥ v := by linarith [hhemi i]
      have h3 : 0 ≤ 5 - 4 * (u i ⬝ᵥ v) := by linarith [hhemi i]
      have hprod : 0 ≤ 42000 * (-(u i ⬝ᵥ v)) * (u i ⬝ᵥ v + 1) *
          (17 * (u i ⬝ᵥ v) + 10) ^ 2 * (2 - u i ⬝ᵥ v) * (5 - 4 * (u i ⬝ᵥ v)) := by positivity
      linear_combination hprod)
  norm_num [f] at hc

/-- Every open hemisphere contains at least 8 centers of a 73-point kissing configuration in R^6. -/
private lemma open_hemisphere_ge_8 (y : Fin 73 → EuclideanSpace ℝ (Fin 6)) (hy : ∀ i, ‖y i‖ = 2)
    (hs : ∀ i j, i ≠ j → 2 ≤ dist (y i) (y j)) :
    ∀ x : EuclideanSpace ℝ (Fin 6), ‖x‖ = 1 →
      8 ≤ (Finset.univ.filter fun i => 0 < ⟪y i, x⟫_ℝ).card := by
  intro x hx
  by_contra hlt
  push Not at hlt
  let S := Finset.univ.filter fun i : Fin 73 => ⟪y i, x⟫_ℝ ≤ 0
  have hcompl : (Finset.univ.filter fun i : Fin 73 => 0 < ⟪y i, x⟫_ℝ).card + S.card = 73 := by
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin 73 => 0 < ⟪y i, x⟫_ℝ) S := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2
      linarith
    have hunion : (Finset.univ.filter fun i : Fin 73 => 0 < ⟪y i, x⟫_ℝ) ∪ S = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S]
      exact iff_true_intro (lt_or_ge 0 ⟪y i, x⟫_ℝ)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hS : 66 ≤ S.card := by omega
  obtain ⟨u, hu, hg, coord⟩ := unit_gram (by norm_num) y hy hs
  obtain ⟨v, hv, hv'⟩ := coord x hx
  let e : Fin 66 → { i : Fin 73 // i ∈ S } := fun i => S.equivFin.symm (Fin.castLE hS i)
  have he : ∀ i j : Fin 66, i ≠ j → (e i).val ≠ (e j).val := by
    intro i j hij eq
    exact hij (Fin.castLE_injective hS (S.equivFin.symm.injective (Subtype.ext eq)))
  refine no_closed_hemisphere_66 (fun i => u (e i).val) (fun i => hu _) ?_ v hv ?_
  · intro i j hij
    obtain ⟨hl, hh⟩ := hg _ _ (he i j hij)
    exact ⟨hl, by linarith⟩
  · intro i
    rw [hv']
    have hmem : ⟪y (e i).val, x⟫_ℝ ≤ 0 := (Finset.mem_filter.mp (e i).property).2
    linarith

set_option maxHeartbeats 1200000 in
/-- No 73-point kissing configuration in R^6 can be contained in the equatorial slab |<y_i, x>| <= 11/20. -/
private lemma equatorial_band_exclusion (y : Fin 73 → EuclideanSpace ℝ (Fin 6)) (hy : ∀ i, ‖y i‖ = 2)
    (hs : ∀ i j, i ≠ j → 2 ≤ dist (y i) (y j)) :
    ∀ x : EuclideanSpace ℝ (Fin 6), ‖x‖ = 1 → ∃ i, 11 / 20 < |⟪y i, x⟫_ℝ| := by
  intro x hx
  by_contra! h
  obtain ⟨u, hu, hg, coord⟩ := unit_gram (by norm_num) y hy hs
  obtain ⟨v, hv, hv'⟩ := coord x hx
  let f (z : ℝ) := 120 * (2 * z - 1) * (z + 1) * (14 * z + 9) ^ 2 * (21 * z + 2) ^ 2
  have hf : ∀ i j, i ≠ j → f (u i ⬝ᵥ u j) ≤ 0 := by
    intro i j hij
    obtain ⟨hl, hh⟩ := hg i j hij
    have h0 : 0 ≤ u i ⬝ᵥ u j + 1 := by linarith
    have h1 : 2 * (u i ⬝ᵥ u j) - 1 ≤ 0 := by linarith
    have h2 : 0 ≤ 120 * (u i ⬝ᵥ u j + 1) * (14 * (u i ⬝ᵥ u j) + 9) ^ 2 * (21 * (u i ⬝ᵥ u j) + 2) ^ 2 := by
      positivity
    have heq' : f (u i ⬝ᵥ u j) = (2 * (u i ⬝ᵥ u j) - 1) *
        (120 * (u i ⬝ᵥ u j + 1) * (14 * (u i ⬝ᵥ u j) + 9) ^ 2 * (21 * (u i ⬝ᵥ u j) + 2) ^ 2) := by
      dsimp [f]; ring
    rw [heq']
    exact mul_nonpos_of_nonpos_of_nonneg h1 h2
  have hc := pole_bound (by decide : 0 < 6) u hu f hf
    798925 4344615 2190352 3455865 512589 341628 12348
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro z; dsimp [f]; ring)
    v hv 0 (-8) 0 (239295956 / 25) (by
      intro i
      dsimp only
      push_cast
      have habs : |u i ⬝ᵥ v| ≤ 11 / 40 := by
        rw [hv', abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [h i]
      have hsq : (u i ⬝ᵥ v) ^ 2 ≤ (11 / 40 : ℝ) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      nlinarith)
  norm_num [f] at hc

set_option maxHeartbeats 1200000 in
/-- No 48 unit vectors in R^5 can have pairwise inner products at most 1/2: the tight degree-5
Delsarte polynomial forces all off-diagonal dots into {1/2, -1/7, -5/7} and forces
5 * sum_{i,j} (u_i . u_j)^2 = 48^2, contradicting integrality of 196 * sum_{i,j} (u_i . u_j)^2. -/
private lemma no_equator_5_48 (u : Fin 48 → Fin 5 → ℝ) (hu : ∀ i, u i ⬝ᵥ u i = 1)
    (hs : ∀ i j, i ≠ j → -1 ≤ u i ⬝ᵥ u j ∧ u i ⬝ᵥ u j ≤ 1 / 2) : False := by
  let f (z : ℝ) := 99 * (2 * z - 1) * (7 * z + 5) ^ 2 * (7 * z + 1) ^ 2
  have hf : ∀ i j, i ≠ j → f (u i ⬝ᵥ u j) ≤ 0 := by
    intro i j hij
    have h1 : 2 * (u i ⬝ᵥ u j) - 1 ≤ 0 := by linarith [(hs i j hij).2]
    have h2 : 0 ≤ 99 * (7 * (u i ⬝ᵥ u j) + 5) ^ 2 * (7 * (u i ⬝ᵥ u j) + 1) ^ 2 := by positivity
    have heq' : f (u i ⬝ᵥ u j) = (2 * (u i ⬝ᵥ u j) - 1) *
        (99 * (7 * (u i ⬝ᵥ u j) + 5) ^ 2 * (7 * (u i ⬝ᵥ u j) + 1) ^ 2) := by
      dsimp [f]; ring
    rw [heq']
    exact mul_nonpos_of_nonpos_of_nonneg h1 h2
  obtain ⟨hroots, _, hK2, _⟩ := tight_code_deg5 (by decide : 0 < 5) u hu f hf
    19008 93192 48972 67284 9163 4802
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro z; dsimp [f]; ring)
    (by norm_num [f])
  have hsum2 : ∑ i : Fin 48, ∑ j : Fin 48, (5 : ℝ) * (u i ⬝ᵥ u j) ^ 2 = (48 : ℝ) ^ 2 := by
    have h0 := hK2 (by norm_num)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h0
    push_cast at h0 ⊢
    linarith
  have hcell : ∀ i j : Fin 48, ∃ n : ℤ, (196 : ℝ) * (u i ⬝ᵥ u j) ^ 2 = (n : ℝ) := by
    intro i j
    by_cases hij : i = j
    · subst j; refine ⟨196, ?_⟩; rw [hu i]; norm_num
    · have hr := hroots i j hij
      dsimp [f] at hr
      rcases mul_eq_zero.mp hr with h1 | h2
      · rcases mul_eq_zero.mp h1 with h1a | h1b
        · rcases mul_eq_zero.mp h1a with h99 | hhalf
          · norm_num at h99
          · refine ⟨49, ?_⟩
            have hd : u i ⬝ᵥ u j = 1 / 2 := by linarith
            rw [hd]; norm_num
        · refine ⟨100, ?_⟩
          have hd : u i ⬝ᵥ u j = -5 / 7 := by
            have := sq_eq_zero_iff.mp h1b
            linarith
          rw [hd]; norm_num
      · refine ⟨4, ?_⟩
        have hd : u i ⬝ᵥ u j = -1 / 7 := by
          have := sq_eq_zero_iff.mp h2
          linarith
        rw [hd]; norm_num
  choose g hg using hcell
  have hint : (196 : ℝ) * ∑ i : Fin 48, ∑ j : Fin 48, (u i ⬝ᵥ u j) ^ 2 =
      ((∑ i : Fin 48, ∑ j : Fin 48, g i j : ℤ) : ℝ) := by
    push_cast
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hg i j
  have hval : (5 : ℝ) * ((∑ i : Fin 48, ∑ j : Fin 48, g i j : ℤ) : ℝ) = 451584 := by
    rw [← hint]
    have h5 : ∑ i : Fin 48, ∑ j : Fin 48, (5 : ℝ) * (u i ⬝ᵥ u j) ^ 2 =
        5 * ∑ i : Fin 48, ∑ j : Fin 48, (u i ⬝ᵥ u j) ^ 2 := by
      simp only [← Finset.mul_sum]
    linarith
  have hmod : (5 : ℤ) * (∑ i : Fin 48, ∑ j : Fin 48, g i j) = 451584 := by
    exact_mod_cast hval
  omega

/-- Every hyperplane through the origin in R^6 contains at most 47 centers of a kissing configuration. -/
private lemma hyperplane_le_47 (y : Fin 73 → EuclideanSpace ℝ (Fin 6)) (hy : ∀ i, ‖y i‖ = 2)
    (hs : ∀ i j, i ≠ j → 2 ≤ dist (y i) (y j)) :
    ∀ x : EuclideanSpace ℝ (Fin 6), ‖x‖ = 1 →
      (Finset.univ.filter fun i => ⟪y i, x⟫_ℝ = 0).card ≤ 47 := by
  intro x hx
  have hx1 : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  obtain ⟨P, hP⟩ := project_link (d := 5) x hx1 0 (by norm_num)
  let u (i : Fin 73) := (1 / 2 : ℝ) • y i
  have hu : ∀ i j : Fin 73, ⟪u i, u j⟫_ℝ = 1 - dist (y i) (y j) ^ 2 / 8 := by
    intro i j
    dsimp [u]
    rw [real_inner_smul_left, real_inner_smul_right, dist_eq_norm, norm_sub_sq_real, hy i, hy j]
    ring
  let S := Finset.univ.filter fun i : Fin 73 => ⟪y i, x⟫_ℝ = 0
  have hS0 : ∀ i ∈ S, ⟪x, u i⟫_ℝ = 0 := by
    intro i hi
    have h0 : ⟪y i, x⟫_ℝ = 0 := (Finset.mem_filter.mp hi).2
    dsimp [u]
    rw [real_inner_comm, real_inner_smul_left, h0, mul_zero]
  refine link_size no_equator_5_48 (fun i => P (u i)) S ?_ ?_
  · intro i hi
    rw [hP (u i) (u i) (hS0 i hi) (hS0 i hi), hu i i]
    simp
  · intro i hi j hj hij
    rw [hP (u i) (u j) (hS0 i hi) (hS0 j hj), hu i j]
    have hdist : 4 ≤ dist (y i) (y j) ^ 2 := by
      have h2 := hs i j hij
      nlinarith
    linarith

end GlobalUpgrades

section CliquesAndStress

set_option maxHeartbeats 800000 in
/-- At most 7 points fit on S^2 with pairwise inner products at most 1/5. -/
private lemma no_link_3_8 (u : Fin 8 → Fin 3 → ℝ) (hu : ∀ i, u i ⬝ᵥ u i = 1)
    (hs : ∀ i j, i ≠ j → -1 ≤ u i ⬝ᵥ u j ∧ u i ⬝ᵥ u j ≤ 1 / 5) : False := by
  let f (z : ℝ) := (5 * z - 1) * (7 * z + 4) ^ 2
  have hf : ∀ i j, i ≠ j → f (u i ⬝ᵥ u j) ≤ 0 := by
    intro i j hij
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(hs i j hij).2]) (by positivity)
  have limit := code_bound (by decide : 0 < 3) (by decide : 0 < 8) u hu f hf
    61 171 77 49 0 0 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro z; dsimp [f]; ring)
  norm_num [f] at limit

set_option maxHeartbeats 800000 in
/-- At most 4 points fit on S^1 with pairwise inner products at most 1/6. -/
private lemma no_link_2_5 (u : Fin 5 → Fin 2 → ℝ) (hu : ∀ i, u i ⬝ᵥ u i = 1)
    (hs : ∀ i j, i ≠ j → -1 ≤ u i ⬝ᵥ u j ∧ u i ⬝ᵥ u j ≤ 1 / 6) : False := by
  let f (z : ℝ) := (6 * z - 1) * (4 * z + 3) ^ 2
  have hf : ∀ i j, i ≠ j → f (u i ⬝ᵥ u j) ≤ 0 := by
    intro i j hij
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(hs i j hij).2]) (by positivity)
  have limit := code_bound (by decide : 0 < 2) (by decide : 0 < 5) u hu f hf
    55 102 64 24 0 0 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro z; dsimp [f]; ring)
  norm_num [f] at limit

set_option maxHeartbeats 1200000 in
/-- Higher contact-graph link bounds: every contact triangle has at most 7 common contact
neighbors (K_4-link <= 7), and every contact K_4 has at most 4 common contact neighbors
(K_5-link <= 4). -/
private lemma higher_link_bounds {r : ℝ} (hr : 2 ≤ r) (hr' : r ^ 2 < 8)
    (y : Fin 73 → EuclideanSpace ℝ (Fin 6)) (hy : ∀ i, ‖y i‖ = 2)
    (hs : ∀ i j, i ≠ j → r ≤ dist (y i) (y j)) :
    (∀ i j k, dist (y i) (y j) = r → dist (y i) (y k) = r → dist (y j) (y k) = r →
      ∀ S : Finset (Fin 73),
        (∀ a ∈ S, dist (y i) (y a) = r ∧ dist (y j) (y a) = r ∧ dist (y k) (y a) = r) →
        S.card ≤ 7) ∧
    (∀ i j k l, dist (y i) (y j) = r → dist (y i) (y k) = r → dist (y i) (y l) = r →
      dist (y j) (y k) = r → dist (y j) (y l) = r → dist (y k) (y l) = r →
      ∀ S : Finset (Fin 73),
        (∀ a ∈ S, dist (y i) (y a) = r ∧ dist (y j) (y a) = r ∧
          dist (y k) (y a) = r ∧ dist (y l) (y a) = r) →
        S.card ≤ 4) := by
  let s := 1 - r ^ 2 / 8
  have sp : 0 ≤ s := by dsimp [s]; linarith
  have sb : s ≤ 1 / 2 := by dsimp [s]; nlinarith
  have slt : s < 1 := by linarith
  let t1 := s / (1 + s)
  have t1p : 0 ≤ t1 := by dsimp [t1]; positivity
  have t1b : t1 ≤ 1 / 3 := by dsimp [t1]; rw [div_le_iff₀ (by positivity : 0 < 1 + s)]; linarith
  have t1lt : t1 < 1 := by linarith
  let t2 := t1 / (1 + t1)
  have t2p : 0 ≤ t2 := by dsimp [t2]; positivity
  have t2b : t2 ≤ 1 / 4 := by dsimp [t2]; rw [div_le_iff₀ (by positivity : 0 < 1 + t1)]; linarith
  have t2lt : t2 < 1 := by linarith
  let t3 := t2 / (1 + t2)
  have t3p : 0 ≤ t3 := by dsimp [t3]; positivity
  have t3b : t3 ≤ 1 / 5 := by dsimp [t3]; rw [div_le_iff₀ (by positivity : 0 < 1 + t2)]; linarith
  have t3lt : t3 < 1 := by linarith
  let t4 := t3 / (1 + t3)
  have t4b : t4 ≤ 1 / 6 := by dsimp [t4]; rw [div_le_iff₀ (by positivity : 0 < 1 + t3)]; linarith
  let x (i : Fin 73) := (1 / 2 : ℝ) • y i
  have eqdot (i j : Fin 73) : ⟪x i, x j⟫_ℝ = 1 - dist (y i) (y j) ^ 2 / 8 := by
    dsimp [x]
    rw [real_inner_smul_left, real_inner_smul_right, dist_eq_norm, norm_sub_sq_real, hy, hy]
    ring
  have lev (i j : Fin 73) (h : dist (y i) (y j) = r) : ⟪x i, x j⟫_ℝ = s := by rw [eqdot, h]
  have unitx (i : Fin 73) (_ : True) : ⟪x i, x i⟫_ℝ = 1 := by rw [eqdot]; simp
  have sepx (i j : Fin 73) (_ _ : True) (hij : i ≠ j) : ⟪x i, x j⟫_ℝ ≤ s := by
    rw [eqdot]; dsimp [s]; nlinarith [hs i j hij]
  constructor
  · intro i j k hij hik hjk S hS
    obtain ⟨z1, hz1, hg1, he1⟩ := project_step sp slt x (fun _ => True) unitx sepx i trivial
    let A1 (a : Fin 73) := ⟪x i, x a⟫_ℝ = s
    have ej := lev i j hij
    obtain ⟨z2, hz2, hg2, he2⟩ := project_step t1p t1lt z1 A1 (fun a => hz1 a trivial)
      (fun a b => hg1 a b trivial trivial) j ej
    let A2 (a : Fin 73) := A1 a ∧ ⟪z1 j, z1 a⟫_ℝ = t1
    have ek1 : A1 k := lev i k hik
    have ek2 : A2 k := ⟨ek1, he1 j k ej ek1 (lev j k hjk)⟩
    obtain ⟨z3, hz3, hg3, _⟩ := project_step t2p t2lt z2 A2 (fun a ha => hz2 a ha.1 ha.2)
      (fun a b ha hb => hg2 a b ha.1 hb.1 ha.2 hb.2) k ek2
    have mem3 (a : Fin 73) (ha : a ∈ S) : A2 a ∧ ⟪z2 k, z2 a⟫_ℝ = t2 := by
      have ha1 : A1 a := lev i a (hS a ha).1
      have ha2 : ⟪z1 j, z1 a⟫_ℝ = t1 := he1 j a ej ha1 (lev j a (hS a ha).2.1)
      have hka : ⟪z1 k, z1 a⟫_ℝ = t1 := he1 k a ek1 ha1 (lev k a (hS a ha).2.2)
      exact ⟨⟨ha1, ha2⟩, he2 k a ek2.2 ha2 hka⟩
    exact link_size no_link_3_8 z3 S (fun a ha => hz3 a (mem3 a ha).1 (mem3 a ha).2)
      (fun a ha b hb ne => (hg3 a b (mem3 a ha).1 (mem3 b hb).1
        (mem3 a ha).2 (mem3 b hb).2 ne).trans t3b)
  · intro i j k l hij hik hil hjk hjl hkl S hS
    obtain ⟨z1, hz1, hg1, he1⟩ := project_step sp slt x (fun _ => True) unitx sepx i trivial
    let A1 (a : Fin 73) := ⟪x i, x a⟫_ℝ = s
    have ej := lev i j hij
    obtain ⟨z2, hz2, hg2, he2⟩ := project_step t1p t1lt z1 A1 (fun a => hz1 a trivial)
      (fun a b => hg1 a b trivial trivial) j ej
    let A2 (a : Fin 73) := A1 a ∧ ⟪z1 j, z1 a⟫_ℝ = t1
    have ek1 : A1 k := lev i k hik
    have ek2 : A2 k := ⟨ek1, he1 j k ej ek1 (lev j k hjk)⟩
    obtain ⟨z3, hz3, hg3, he3⟩ := project_step t2p t2lt z2 A2 (fun a ha => hz2 a ha.1 ha.2)
      (fun a b ha hb => hg2 a b ha.1 hb.1 ha.2 hb.2) k ek2
    let A3 (a : Fin 73) := A2 a ∧ ⟪z2 k, z2 a⟫_ℝ = t2
    have el1 : A1 l := lev i l hil
    have el2 : A2 l := ⟨el1, he1 j l ej el1 (lev j l hjl)⟩
    have el3 : A3 l := ⟨el2, he2 k l ek2.2 el2.2 (he1 k l ek1 el1 (lev k l hkl))⟩
    obtain ⟨z4, hz4, hg4, _⟩ := project_step t3p t3lt z3 A3 (fun a ha => hz3 a ha.1 ha.2)
      (fun a b ha hb => hg3 a b ha.1 hb.1 ha.2 hb.2) l el3
    have mem4 (a : Fin 73) (ha : a ∈ S) : A3 a ∧ ⟪z3 l, z3 a⟫_ℝ = t3 := by
      have ha1 : A1 a := lev i a (hS a ha).1
      have ha2 : ⟪z1 j, z1 a⟫_ℝ = t1 := he1 j a ej ha1 (lev j a (hS a ha).2.1)
      have ha3 : ⟪z2 k, z2 a⟫_ℝ = t2 := he2 k a ek2.2 ha2 (he1 k a ek1 ha1 (lev k a (hS a ha).2.2.1))
      have hla2 : ⟪z2 l, z2 a⟫_ℝ = t2 := he2 l a el2.2 ha2 (he1 l a el1 ha1 (lev l a (hS a ha).2.2.2))
      exact ⟨⟨⟨ha1, ha2⟩, ha3⟩, he3 l a el3.2 ha3 hla2⟩
    exact link_size no_link_2_5 z4 S (fun a ha => hz4 a (mem4 a ha).1 (mem4 a ha).2)
      (fun a ha b hb ne => (hg4 a b (mem4 a ha).1 (mem4 b hb).1
        (mem4 a ha).2 (mem4 b hb).2 ne).trans t4b)

/-- No 7 pairwise contact centers can exist on S^5(2) when 0 < r^2 < 8, since the Gram matrix
(1 - s) I_7 + s J_7 is strictly positive definite for 0 < s < 1. -/
private lemma contact_clique_le_6 {r : ℝ} (hr0 : 0 < r) (hr8 : r ^ 2 < 8)
    (y : Fin 73 → EuclideanSpace ℝ (Fin 6)) (hy : ∀ i, ‖y i‖ = 2)
    (T : Finset (Fin 73)) (hT : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → dist (y a) (y b) = r) :
    T.card ≤ 6 := by
  let s : ℝ := 1 - r ^ 2 / 8
  have hs0 : 0 < s := by dsimp [s]; linarith
  have hs1 : s < 1 := by dsimp [s]; nlinarith
  let u (i : Fin 73) := (1 / 2 : ℝ) • y i
  have hdot (a b : Fin 73) : ⟪u a, u b⟫_ℝ = 1 - dist (y a) (y b) ^ 2 / 8 := by
    dsimp [u]
    rw [real_inner_smul_left, real_inner_smul_right, dist_eq_norm, norm_sub_sq_real, hy, hy]
    ring
  have hlin : LinearIndependent ℝ (fun a : T => u a.val) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hnorm : ⟪∑ a : T, c a • u a.val, ∑ b : T, c b • u b.val⟫_ℝ = 0 := by
      rw [hc, inner_zero_left]
    rw [sum_inner] at hnorm
    simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right] at hnorm
    have hterm : ∀ a b : T, c a * (c b * ⟪u a.val, u b.val⟫_ℝ) =
        (if a = b then (1 - s) * c a ^ 2 else 0) + s * (c a * c b) := by
      intro a b
      by_cases hab : a = b
      · subst b
        rw [if_pos rfl, hdot, dist_self]
        ring
      · rw [if_neg hab, hdot, hT a.val a.property b.val b.property (fun e => hab (Subtype.ext e))]
        dsimp [s]
        ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      ← Finset.mul_sum, ← Finset.sum_mul] at hnorm
    have hsq : 0 ≤ (∑ a : T, c a) ^ 2 := sq_nonneg _
    have hsumsq : ∑ a : T, c a ^ 2 = 0 := by
      have hge : 0 ≤ ∑ a : T, c a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg (c a)
      have hmul : (1 - s) * (∑ a : T, c a ^ 2) + s * (∑ a : T, c a) ^ 2 = 0 := by
        rw [sq]; linarith
      have hle : (1 - s) * (∑ a : T, c a ^ 2) ≤ 0 := by nlinarith
      exact le_antisymm (nonpos_of_mul_nonpos_right hle (by linarith)) hge
    intro a
    have ha0 : c a ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg (c b)).mp hsumsq a (Finset.mem_univ a)
    exact sq_eq_zero_iff.mp ha0
  have hcard := hlin.fintype_card_le_finrank
  rw [Fintype.card_coe, finrank_euclideanSpace_fin] at hcard
  exact hcard

/-- Any symmetric equilibrium stress on S^5(2) with r > 0 has center of mass at the origin. -/
private lemma stress_center_of_mass {r : ℝ} (hr : 0 < r)
    (y : Fin 73 → EuclideanSpace ℝ (Fin 6))
    (w : Fin 73 → Fin 73 → ℝ) (hsym : ∀ i j, w i j = w j i)
    (heq : ∀ i, (∑ j, w i j • (y j - (1 - r ^ 2 / 8) • y i)) = 0) :
    (∑ i, (∑ j, w i j) • y i) = 0 := by
  let s : ℝ := 1 - r ^ 2 / 8
  have hsum : ∑ i : Fin 73, ∑ j : Fin 73, w i j • (y j - s • y i) = 0 := by
    simp [s, heq]
  have hexpand : ∑ i : Fin 73, ∑ j : Fin 73, w i j • (y j - s • y i) =
      (1 - s) • (∑ i : Fin 73, (∑ j : Fin 73, w i j) • y i) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, smul_smul]
    have h1 : (∑ i : Fin 73, ∑ j : Fin 73, w i j • y j) =
        ∑ i : Fin 73, (∑ j : Fin 73, w i j) • y i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => by rw [hsym i j]
    have h2 : (∑ i : Fin 73, ∑ j : Fin 73, (w i j * s) • y i) =
        s • (∑ i : Fin 73, (∑ j : Fin 73, w i j) • y i) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => by rw [mul_comm]
    rw [h1, h2]
    exact ((sub_smul (1 : ℝ) s _).trans (by rw [one_smul])).symm
  rw [hexpand] at hsum
  have h1s : (1 : ℝ) - s ≠ 0 := by dsimp [s]; nlinarith
  exact (smul_eq_zero.mp hsum).resolve_left h1s

end CliquesAndStress

section CapRigidity

/-- Rankin simplex bound: at most d + 1 nonzero vectors in R^d can have all pairwise inner
products strictly negative. -/
private lemma rankin_strict_neg : ∀ (d : ℕ) (u : Fin (d + 2) → EuclideanSpace ℝ (Fin d)),
    (∀ i, u i ≠ 0) → (∀ i j, i ≠ j → ⟪u i, u j⟫_ℝ < 0) → False
  | 0, u, hne, _ => by
    apply hne 0
    ext i
    exact Fin.elim0 i
  | d + 1, u, hne, hneg => by
    let u0 := u 0
    have hu0 : u0 ≠ 0 := hne 0
    have hu0sq : 0 < ⟪u0, u0⟫_ℝ := real_inner_self_pos.mpr hu0
    let V := (ℝ ∙ u0)ᗮ
    let _fact : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    have hv : finrank ℝ V = d := Submodule.finrank_orthogonal_span_singleton (n := d) hu0
    let T := ((stdOrthonormalBasis ℝ V).reindex (finCongr hv)).repr
    let proj (w : EuclideanSpace ℝ (Fin (d + 1))) : V :=
      ⟨w - (⟪u0, w⟫_ℝ / ⟪u0, u0⟫_ℝ) • u0, by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
          real_inner_smul_right, div_mul_cancel₀ _ hu0sq.ne', sub_self]⟩
    let v (k : Fin (d + 2)) : EuclideanSpace ℝ (Fin d) := T (proj (u k.succ))
    have hdot (a b : Fin (d + 2)) :
        ⟪v a, v b⟫_ℝ = ⟪u a.succ, u b.succ⟫_ℝ -
          ⟪u0, u a.succ⟫_ℝ * ⟪u0, u b.succ⟫_ℝ / ⟪u0, u0⟫_ℝ := by
      dsimp [v]
      rw [T.inner_map_map]
      change ⟪u a.succ - (⟪u0, u a.succ⟫_ℝ / ⟪u0, u0⟫_ℝ) • u0,
        u b.succ - (⟪u0, u b.succ⟫_ℝ / ⟪u0, u0⟫_ℝ) • u0⟫_ℝ = _
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm (u a.succ) u0, real_inner_comm (u b.succ) u0]
      have hne0 : ⟪u0, u0⟫_ℝ ≠ 0 := hu0sq.ne'
      field_simp
      ring
    have hv_neg : ∀ a b : Fin (d + 2), a ≠ b → ⟪v a, v b⟫_ℝ < 0 := by
      intro a b hab
      rw [hdot]
      have h1 : ⟪u a.succ, u b.succ⟫_ℝ < 0 := hneg a.succ b.succ (fun e => hab (Fin.succ_injective _ e))
      have ha : ⟪u0, u a.succ⟫_ℝ < 0 := hneg 0 a.succ (Fin.succ_ne_zero _).symm
      have hb : ⟪u0, u b.succ⟫_ℝ < 0 := hneg 0 b.succ (Fin.succ_ne_zero _).symm
      have hpos : 0 < ⟪u0, u a.succ⟫_ℝ * ⟪u0, u b.succ⟫_ℝ / ⟪u0, u0⟫_ℝ :=
        div_pos (mul_pos_of_neg_of_neg ha hb) hu0sq
      linarith
    have hv_ne : ∀ a : Fin (d + 2), v a ≠ 0 := by
      intro a hva
      have h0 : ⟪v a, v a⟫_ℝ = 0 := by rw [hva, inner_zero_left]
      obtain ⟨b, hba⟩ : ∃ b : Fin (d + 2), b ≠ a := by
        by_cases ha0 : a = 0
        · exact ⟨⟨1, by omega⟩, by subst ha0; intro h; have := congrArg Fin.val h; simp at this⟩
        · exact ⟨0, Ne.symm ha0⟩
      have h1 := hv_neg a b hba.symm
      rw [hva, inner_zero_left] at h1
      exact lt_irrefl 0 h1
    exact rankin_strict_neg d v hv_ne hv_neg

/-- Project onto the orthogonal complement of a unit pole p in R^6, returning an isometric map
into R^5 with explicit inner-product formula. -/
private lemma pole_orth_proj (p : EuclideanSpace ℝ (Fin 6)) (hp : ‖p‖ = 1) :
    ∃ T : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 5),
      ∀ w1 w2 : EuclideanSpace ℝ (Fin 6),
        ⟪T w1, T w2⟫_ℝ = ⟪w1, w2⟫_ℝ - ⟪w1, p⟫_ℝ * ⟪w2, p⟫_ℝ := by
  have hp1 : ⟪p, p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hp]; norm_num
  have hp0 : p ≠ 0 := by intro h; simp [h] at hp
  let V := (ℝ ∙ p)ᗮ
  let _fact : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 6)) = 6) := ⟨finrank_euclideanSpace_fin⟩
  have hv : finrank ℝ V = 5 := Submodule.finrank_orthogonal_span_singleton (n := 5) hp0
  let R := ((stdOrthonormalBasis ℝ V).reindex (finCongr hv)).repr
  let G (w : EuclideanSpace ℝ (Fin 6)) : V :=
    ⟨w - ⟪w, p⟫_ℝ • p, by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
        real_inner_smul_right, real_inner_comm p w, hp1, mul_one, sub_self]⟩
  refine ⟨fun w => R (G w), fun w1 w2 => ?_⟩
  rw [R.inner_map_map]
  change ⟪w1 - ⟪w1, p⟫_ℝ • p, w2 - ⟪w2, p⟫_ℝ • p⟫_ℝ = _
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm p w1, real_inner_comm p w2, hp1]
  ring

/-- Key algebraic inequality for projecting a cap at height >= sqrt(3/8):
for a, b in [sqrt(3/8), 1) and s <= 1/2, (s - a*b) / sqrt((1-a^2)*(1-b^2)) <= 1/5,
with equality only when s = 1/2 and a = b = sqrt(3/8). -/
private lemma cap16_proj_ineq {a b s : ℝ}
    (ha : Real.sqrt (3 / 8) ≤ a) (hb : Real.sqrt (3 / 8) ≤ b)
    (ha1 : a < 1) (hb1 : b < 1) (hs : s ≤ 1 / 2) :
    (s - a * b) / (Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2)) ≤ 1 / 5 ∧
    ((s - a * b) / (Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2)) = 1 / 5 →
      s = 1 / 2 ∧ a = Real.sqrt (3 / 8) ∧ b = Real.sqrt (3 / 8)) := by
  have ha0 : 0 < a := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) ha
  have hb0 : 0 < b := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hb
  have ha2 : 3 / 8 ≤ a ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) ha 2
    rwa [Real.sq_sqrt (by norm_num)] at this
  have hb2 : 3 / 8 ≤ b ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 2
    rwa [Real.sq_sqrt (by norm_num)] at this
  have h1a : 0 < 1 - a ^ 2 := by nlinarith
  have h1b : 0 < 1 - b ^ 2 := by nlinarith
  have hden : 0 < Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) :=
    mul_pos (Real.sqrt_pos.mpr h1a) (Real.sqrt_pos.mpr h1b)
  have hab : 3 / 8 ≤ a * b := by
    have hsq : (3 / 8 : ℝ) ^ 2 ≤ (a * b) ^ 2 := by
      have : (a * b) ^ 2 = a ^ 2 * b ^ 2 := by ring
      rw [this]; nlinarith
    nlinarith [mul_pos ha0 hb0]
  have hmain : ∀ t : ℝ, t ≤ 1 / 2 → 5 * (t - a * b) ≤ Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) := by
    intro t ht
    by_cases hpos : t - a * b ≤ 0
    · linarith
    · push Not at hpos
      have hab_half : a * b < 1 / 2 := by linarith
      have hsq_id : (1 - a ^ 2) * (1 - b ^ 2) - 25 * (1 / 2 - a * b) ^ 2 =
          (8 / 3) * (a ^ 2 - 3 / 8) * (b ^ 2 - 3 / 8) +
          (5 / 24) * (8 * (a * b) - 3) * (9 - 16 * (a * b)) := by ring
      have hterm1 : 0 ≤ (8 / 3) * (a ^ 2 - 3 / 8) * (b ^ 2 - 3 / 8) :=
        mul_nonneg (mul_nonneg (by norm_num) (by linarith only [ha2])) (by linarith only [hb2])
      have hterm2 : 0 ≤ (5 / 24) * (8 * (a * b) - 3) * (9 - 16 * (a * b)) :=
        mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hab])) (by linarith only [hab_half])
      have hsq : (5 * (t - a * b)) ^ 2 ≤ (Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt h1a.le, Real.sq_sqrt h1b.le]
        have hcomp : (t - a * b) ^ 2 ≤ (1 / 2 - a * b) ^ 2 := by
          nlinarith only [ht, hpos]
        linarith only [hsq_id, hterm1, hterm2, hcomp]
      nlinarith only [hsq, hden, hpos]
  constructor
  · rw [div_le_iff₀ hden]
    linarith [hmain s hs]
  · intro heq
    have h5 : 5 * (s - a * b) = Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) := by
      have := (div_eq_iff hden.ne').mp heq
      linarith
    have hpos : 0 < s - a * b := by linarith
    have hab_half : a * b < 1 / 2 := by linarith
    have hsq_eq : 25 * (s - a * b) ^ 2 = (1 - a ^ 2) * (1 - b ^ 2) := by
      have := congrArg (fun x : ℝ => x ^ 2) h5
      rw [mul_pow, mul_pow, Real.sq_sqrt h1a.le, Real.sq_sqrt h1b.le] at this
      linarith only [this]
    have hsq_id : (1 - a ^ 2) * (1 - b ^ 2) - 25 * (1 / 2 - a * b) ^ 2 =
        (8 / 3) * (a ^ 2 - 3 / 8) * (b ^ 2 - 3 / 8) +
        (5 / 24) * (8 * (a * b) - 3) * (9 - 16 * (a * b)) := by ring
    have hterm1 : 0 ≤ (8 / 3) * (a ^ 2 - 3 / 8) * (b ^ 2 - 3 / 8) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith only [ha2])) (by linarith only [hb2])
    have hterm2 : 0 ≤ (5 / 24) * (8 * (a * b) - 3) * (9 - 16 * (a * b)) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hab])) (by linarith only [hab_half])
    have hcomp : (s - a * b) ^ 2 ≤ (1 / 2 - a * b) ^ 2 := by nlinarith only [hs, hpos]
    have hcomp_eq : (s - a * b) ^ 2 = (1 / 2 - a * b) ^ 2 := by
      linarith only [hsq_eq, hsq_id, hterm1, hterm2, hcomp]
    have hs_eq : s = 1 / 2 := by nlinarith only [hs, hpos, hcomp_eq]
    have hterm2_zero : (5 / 24) * (8 * (a * b) - 3) * (9 - 16 * (a * b)) = 0 := by
      linarith only [hsq_eq, hsq_id, hterm1, hterm2, hcomp_eq]
    have hab_eq : a * b = 3 / 8 := by nlinarith only [hterm2_zero, hab, hab_half]
    have ha_eq2 : a ^ 2 = 3 / 8 := by
      have : a ^ 2 * b ^ 2 = (3 / 8) ^ 2 := by
        calc a ^ 2 * b ^ 2 = (a * b) ^ 2 := by ring
        _ = (3 / 8) ^ 2 := by rw [hab_eq]
      nlinarith only [ha2, hb2, this]
    have hb_eq2 : b ^ 2 = 3 / 8 := by
      have : a ^ 2 * b ^ 2 = (3 / 8) ^ 2 := by
        calc a ^ 2 * b ^ 2 = (a * b) ^ 2 := by ring
        _ = (3 / 8) ^ 2 := by rw [hab_eq]
      nlinarith only [ha_eq2, this]
    refine ⟨hs_eq, ?_, ?_⟩
    · have : a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha0.le).symm
      rw [this, ha_eq2]
    · have : b = Real.sqrt (b ^ 2) := (Real.sqrt_sq hb0.le).symm
      rw [this, hb_eq2]

/-- Cubic 3-design covering-radius identity: for any 16 reals with sum 0, sum of squares 16/5,
and sum of cubes 0, at least one entry is at least 1/sqrt(5). -/
private lemma design3_max_ge {t : Fin 16 → ℝ}
    (h1 : ∑ i, t i = 0) (h2 : ∑ i, t i ^ 2 = 16 / 5) (h3 : ∑ i, t i ^ 3 = 0)
    (M : ℝ) (hM : ∀ i, t i ≤ M) : 0 < M ∧ 1 / 5 ≤ M ^ 2 := by
  have hMpos : 0 < M := by
    by_contra hle
    push Not at hle
    have h0 : ∀ i, t i = 0 := by
      intro i
      by_contra hne
      have hlt : t i < 0 := lt_of_le_of_ne (le_trans (hM i) hle) hne
      have hsum : ∑ j : Fin 16, t j < 0 := by
        calc ∑ j : Fin 16, t j < ∑ _j : Fin 16, (0 : ℝ) :=
              Finset.sum_lt_sum (fun j _ => le_trans (hM j) hle) ⟨i, Finset.mem_univ i, hlt⟩
          _ = 0 := by simp
      linarith
    have h20 : ∑ i : Fin 16, t i ^ 2 = 0 := by simp [h0]
    linarith
  have hnonneg : 0 ≤ ∑ i : Fin 16, (t i + M) ^ 2 * (M - t i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (by linarith [hM i])
  have hid : ∑ i : Fin 16, (t i + M) ^ 2 * (M - t i) =
      16 * M ^ 3 + M ^ 2 * (∑ i, t i) - M * (∑ i, t i ^ 2) - ∑ i, t i ^ 3 := by
    have hpt : ∀ i : Fin 16, (t i + M) ^ 2 * (M - t i) =
        M ^ 3 + M ^ 2 * t i - M * t i ^ 2 - t i ^ 3 := fun i => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [hid, h1, h2, h3] at hnonneg
  refine ⟨hMpos, ?_⟩
  nlinarith

set_option maxHeartbeats 1600000 in
/-- 16-point E_6-demicube cap theorem:
(a) Every cap <y_i, p> >= sqrt(3/2) has size at most 16, and at most 15 when 2 < r.
(b) At size 16, necessarily r = 2, all 16 points lie at exact height sqrt(3/2), their projections
    to p^perp form a spherical 3-design on S^4 with pairwise dots in {1/5, -3/5}, and every
    other center satisfies <y_j, p> <= (sqrt(6) - sqrt(2))/2. -/
private lemma cap16_demicube {r : ℝ} (hr : 2 ≤ r)
    (y : Fin 73 → EuclideanSpace ℝ (Fin 6)) (hy : ∀ i, ‖y i‖ = 2)
    (hsep : ∀ i j, i ≠ j → r ≤ dist (y i) (y j))
    (p : EuclideanSpace ℝ (Fin 6)) (hp : ‖p‖ = 1) :
    let C := Finset.univ.filter fun i : Fin 73 => Real.sqrt (3 / 2) ≤ ⟪y i, p⟫_ℝ
    C.card ≤ 16 ∧ (2 < r → C.card ≤ 15) ∧
    (C.card = 16 →
      r = 2 ∧
      (∀ i ∈ C, ⟪y i, p⟫_ℝ = Real.sqrt (3 / 2)) ∧
      (∀ j ∉ C, ⟪y j, p⟫_ℝ ≤ (Real.sqrt 6 - Real.sqrt 2) / 2) ∧
      ∃ x : Fin 73 → EuclideanSpace ℝ (Fin 5),
        (∀ i ∈ C, ‖x i‖ = 1) ∧
        (∀ i ∈ C, ∀ j ∈ C, i ≠ j → ⟪x i, x j⟫_ℝ = 1 / 5 ∨ ⟪x i, x j⟫_ℝ = -3 / 5) ∧
        (∑ i ∈ C, x i = 0) ∧
        (∀ v : EuclideanSpace ℝ (Fin 5), ∑ i ∈ C, ⟪v, x i⟫_ℝ ^ 2 = (16 / 5 : ℝ) * ‖v‖ ^ 2) ∧
        (∀ v : EuclideanSpace ℝ (Fin 5), ∑ i ∈ C, ⟪v, x i⟫_ℝ ^ 3 = 0) ∧
        (∀ i ∈ C, ∀ j ∈ C, ⟪y i, y j⟫_ℝ = 3 / 2 + (5 / 2) * ⟪x i, x j⟫_ℝ)) := by
  intro C
  let u (i : Fin 73) := (1 / 2 : ℝ) • y i
  let s : ℝ := 1 - r ^ 2 / 8
  have hs : s ≤ 1 / 2 := by dsimp [s]; nlinarith
  have hdot (i j : Fin 73) : ⟪u i, u j⟫_ℝ = 1 - dist (y i) (y j) ^ 2 / 8 := by
    dsimp [u]
    rw [real_inner_smul_left, real_inner_smul_right, dist_eq_norm, norm_sub_sq_real, hy, hy]
    ring
  have hu1 (i : Fin 73) : ⟪u i, u i⟫_ℝ = 1 := by rw [hdot]; simp
  have husep (i j : Fin 73) (hij : i ≠ j) : ⟪u i, u j⟫_ℝ ≤ s := by
    rw [hdot]; dsimp [s]; nlinarith [hsep i j hij]
  have hz_eq (i : Fin 73) : ⟪u i, p⟫_ℝ = ⟪y i, p⟫_ℝ / 2 := by
    dsimp [u]; rw [real_inner_smul_left]; ring
  have hsqrt_half : Real.sqrt (3 / 2) / 2 = Real.sqrt (3 / 8) := by
    have h1 : (Real.sqrt (3 / 2) / 2) ^ 2 = 3 / 8 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [← h1, Real.sqrt_sq (by positivity)]
  have hmem_z (i : Fin 73) (hi : i ∈ C) : Real.sqrt (3 / 8) ≤ ⟪u i, p⟫_ℝ := by
    rw [hz_eq, ← hsqrt_half]
    exact div_le_div_of_nonneg_right (Finset.mem_filter.mp hi).2 (by norm_num)
  have hproj_lt_one (hcard : 2 ≤ C.card) (i : Fin 73) (hi : i ∈ C) : ⟪u i, p⟫_ℝ < 1 := by
    have hle1 : ⟪u i, p⟫_ℝ ≤ 1 := by
      have hsq : 0 ≤ ‖u i - p‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, hu1, hp] at hsq
      linarith
    apply lt_of_le_of_ne hle1
    intro heq
    have huip : u i = p := by
      have h0 : ‖u i - p‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, hu1, hp, heq]; norm_num
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
    obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne (by omega : 1 < C.card) i
    have h1 := hmem_z j hj
    have h2 : ⟪u j, p⟫_ℝ ≤ 1 / 2 := by rw [← huip]; exact (husep j i hji).trans hs
    have h3 : (Real.sqrt (3 / 8)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (h1.trans h2) 2
    rw [Real.sq_sqrt (by norm_num)] at h3
    norm_num at h3
  obtain ⟨T, hT⟩ := pole_orth_proj p hp
  let x (i : Fin 73) : EuclideanSpace ℝ (Fin 5) :=
    (Real.sqrt (1 - ⟪u i, p⟫_ℝ ^ 2))⁻¹ • T (u i)
  have hx_unit (hcard : 2 ≤ C.card) (i : Fin 73) (hi : i ∈ C) : ⟪x i, x i⟫_ℝ = 1 := by
    have hlt := hproj_lt_one hcard i hi
    have hge := hmem_z i hi
    have hpos : 0 < 1 - ⟪u i, p⟫_ℝ ^ 2 := by
      have : 0 < Real.sqrt (3 / 8) := Real.sqrt_pos.mpr (by norm_num)
      nlinarith
    dsimp [x]
    rw [real_inner_smul_left, real_inner_smul_right, hT, hu1, ← mul_assoc, ← sq, ← sq, inv_pow,
      Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  have hx_dot (i j : Fin 73) :
      ⟪x i, x j⟫_ℝ = (⟪u i, u j⟫_ℝ - ⟪u i, p⟫_ℝ * ⟪u j, p⟫_ℝ) /
        (Real.sqrt (1 - ⟪u i, p⟫_ℝ ^ 2) * Real.sqrt (1 - ⟪u j, p⟫_ℝ ^ 2)) := by
    dsimp [x]
    rw [real_inner_smul_left, real_inner_smul_right, hT]
    ring
  have hx_le (hcard : 2 ≤ C.card) (i j : Fin 73) (hi : i ∈ C) (hj : j ∈ C) (hij : i ≠ j) :
      ⟪x i, x j⟫_ℝ ≤ 1 / 5 := by
    rw [hx_dot]
    have hlti := hproj_lt_one hcard i hi
    have hltj := hproj_lt_one hcard j hj
    have hgei := hmem_z i hi
    have hgej := hmem_z j hj
    have hden : 0 < Real.sqrt (1 - ⟪u i, p⟫_ℝ ^ 2) * Real.sqrt (1 - ⟪u j, p⟫_ℝ ^ 2) := by
      have h0 : 0 < Real.sqrt (3 / 8) := Real.sqrt_pos.mpr (by norm_num)
      exact mul_pos (Real.sqrt_pos.mpr (by nlinarith)) (Real.sqrt_pos.mpr (by nlinarith))
    have hstep : (⟪u i, u j⟫_ℝ - ⟪u i, p⟫_ℝ * ⟪u j, p⟫_ℝ) /
        (Real.sqrt (1 - ⟪u i, p⟫_ℝ ^ 2) * Real.sqrt (1 - ⟪u j, p⟫_ℝ ^ 2)) ≤
        (s - ⟪u i, p⟫_ℝ * ⟪u j, p⟫_ℝ) /
        (Real.sqrt (1 - ⟪u i, p⟫_ℝ ^ 2) * Real.sqrt (1 - ⟪u j, p⟫_ℝ ^ 2)) :=
      div_le_div_of_nonneg_right (sub_le_sub_right (husep i j hij) _) hden.le
    exact hstep.trans (cap16_proj_ineq hgei hgej hlti hltj hs).1
  have hle16 : C.card ≤ 16 := by
    by_contra hgt
    push Not at hgt
    have h2 : 2 ≤ C.card := by omega
    have hforbid : ∀ w : Fin 17 → Fin 5 → ℝ, (∀ i, w i ⬝ᵥ w i = 1) →
        (∀ i j, i ≠ j → -1 ≤ w i ⬝ᵥ w j ∧ w i ⬝ᵥ w j ≤ 1 / 5) → False := by
      intro w hw hws
      let f (z : ℝ) := 7 * (5 * z - 1) * (5 * z + 3) ^ 2
      have hf : ∀ i j, i ≠ j → f (w i ⬝ᵥ w j) ≤ 0 := by
        intro i j hij
        have h1 : 5 * (w i ⬝ᵥ w j) - 1 ≤ 0 := by linarith [(hws i j hij).2]
        have h2' : 0 ≤ 7 * (5 * (w i ⬝ᵥ w j) + 3) ^ 2 := by positivity
        have heq' : f (w i ⬝ᵥ w j) = (5 * (w i ⬝ᵥ w j) - 1) * (7 * (5 * (w i ⬝ᵥ w j) + 3) ^ 2) := by
          dsimp [f]; ring
        rw [heq']
        exact mul_nonpos_of_nonpos_of_nonneg h1 h2'
      have hc := code_bound (by decide : 0 < 5) (by decide : 0 < 17) w hw f hf
        112 480 175 125 0 0 0
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by intro z; dsimp [f]; ring)
      norm_num [f] at hc
    have hle := link_size hforbid x C (fun i hi => hx_unit h2 i hi)
      (fun i hi j hj hij => hx_le h2 i j hi hj hij)
    omega
  have h16_struct : C.card = 16 →
      r = 2 ∧
      (∀ i ∈ C, ⟪y i, p⟫_ℝ = Real.sqrt (3 / 2)) ∧
      (∀ j ∉ C, ⟪y j, p⟫_ℝ ≤ (Real.sqrt 6 - Real.sqrt 2) / 2) ∧
      ∃ x' : Fin 73 → EuclideanSpace ℝ (Fin 5),
        (∀ i ∈ C, ‖x' i‖ = 1) ∧
        (∀ i ∈ C, ∀ j ∈ C, i ≠ j → ⟪x' i, x' j⟫_ℝ = 1 / 5 ∨ ⟪x' i, x' j⟫_ℝ = -3 / 5) ∧
        (∑ i ∈ C, x' i = 0) ∧
        (∀ v : EuclideanSpace ℝ (Fin 5), ∑ i ∈ C, ⟪v, x' i⟫_ℝ ^ 2 = (16 / 5 : ℝ) * ‖v‖ ^ 2) ∧
        (∀ v : EuclideanSpace ℝ (Fin 5), ∑ i ∈ C, ⟪v, x' i⟫_ℝ ^ 3 = 0) ∧
        (∀ i ∈ C, ∀ j ∈ C, ⟪y i, y j⟫_ℝ = 3 / 2 + (5 / 2) * ⟪x' i, x' j⟫_ℝ) := by
    intro h16
    have h2 : 2 ≤ C.card := by omega
    let e : Fin 16 ≃ { i : Fin 73 // i ∈ C } := (Fin.castOrderIso h16.symm).toEquiv.trans C.equivFin.symm
    let w (a : Fin 16) : Fin 5 → ℝ := (x (e a).val).ofLp
    have hdotw (a b : Fin 16) : w a ⬝ᵥ w b = ⟪x (e a).val, x (e b).val⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, w]
      exact dotProduct_comm _ _
    have hw1 (a : Fin 16) : w a ⬝ᵥ w a = 1 := by rw [hdotw]; exact hx_unit h2 _ (e a).property
    let f (z : ℝ) := 7 * (5 * z - 1) * (5 * z + 3) ^ 2
    have hwf : ∀ a b : Fin 16, a ≠ b → f (w a ⬝ᵥ w b) ≤ 0 := by
      intro a b hab
      have hne : (e a).val ≠ (e b).val := fun eq => hab (e.injective (Subtype.ext eq))
      have hle := hx_le h2 _ _ (e a).property (e b).property hne
      rw [← hdotw] at hle
      have h1 : 5 * (w a ⬝ᵥ w b) - 1 ≤ 0 := by linarith
      have h2' : 0 ≤ 7 * (5 * (w a ⬝ᵥ w b) + 3) ^ 2 := by positivity
      have heq' : f (w a ⬝ᵥ w b) = (5 * (w a ⬝ᵥ w b) - 1) * (7 * (5 * (w a ⬝ᵥ w b) + 3) ^ 2) := by
        dsimp [f]; ring
      rw [heq']
      exact mul_nonpos_of_nonpos_of_nonneg h1 h2'
    obtain ⟨hroots, hK1, hK2, hK3⟩ := tight_code_deg5 (by decide : 0 < 5) w hw1 f hwf
      112 480 175 125 0 0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro z; dsimp [f]; ring)
      (by norm_num [f])
    have hpair : ∀ a b : Fin 16, a ≠ b → w a ⬝ᵥ w b = 1 / 5 ∨ w a ⬝ᵥ w b = -3 / 5 := by
      intro a b hab
      have hr0 := hroots a b hab
      dsimp [f] at hr0
      rcases mul_eq_zero.mp hr0 with h1 | h2'
      · rcases mul_eq_zero.mp h1 with h7 | h5
        · norm_num at h7
        · left; linarith
      · right; have := sq_eq_zero_iff.mp h2'; linarith
    have hdes1 : ∀ v : Fin 5 → ℝ, v ⬝ᵥ v = 1 → ∑ a : Fin 16, w a ⬝ᵥ v = 0 :=
      design_of_kernel_zero (fun _ z => z) (kernel1 (by decide : 0 < 5)) w hw1 (hK1 (by norm_num))
    have hdes2 : ∀ v : Fin 5 → ℝ, v ⬝ᵥ v = 1 → ∑ a : Fin 16, (w a ⬝ᵥ v) ^ 2 = 16 / 5 := by
      intro v hv
      have hz := design_of_kernel_zero (fun u z => (5 : ℝ) * z ^ 2 - u)
        (kernel2 (by decide : 0 < 5)) w hw1 (by simpa using hK2 (by norm_num)) v hv
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hz
      norm_num at hz
      linarith
    have hdes3 : ∀ v : Fin 5 → ℝ, v ⬝ᵥ v = 1 → ∑ a : Fin 16, (w a ⬝ᵥ v) ^ 3 = 0 := by
      intro v hv
      have hz := design_of_kernel_zero (fun u z => ((5 : ℕ) + 2 : ℝ) * z ^ 3 - 3 * (u * z))
        (kernel3 (by decide : 0 < 5)) w hw1 (by simpa using hK3 (by norm_num)) v hv
      simp only [one_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at hz
      have h1 := hdes1 v hv
      norm_num at hz
      linarith
    have hrow_pos : ∀ a : Fin 16, ∃ b : Fin 16, a ≠ b ∧ w a ⬝ᵥ w b = 1 / 5 := by
      intro a
      by_contra hall
      push Not at hall
      have hsum : ∑ b : Fin 16, w b ⬝ᵥ w a = 0 := hdes1 (w a) (hw1 a)
      have hval : ∀ b : Fin 16, w b ⬝ᵥ w a = if b = a then 1 else -3 / 5 := by
        intro b
        by_cases hba : b = a
        · subst b; simp [hw1]
        · rw [if_neg hba, dotProduct_comm]
          rcases hpair a b (Ne.symm hba) with h5 | hm
          · exact False.elim (hall b (Ne.symm hba) h5)
          · exact hm
      simp_rw [hval] at hsum
      have hcalc : (∑ b : Fin 16, if b = a then (1 : ℝ) else -3 / 5) = -8 := by
        rw [Finset.sum_ite, Finset.filter_eq', if_pos (Finset.mem_univ a),
          Finset.sum_singleton, Finset.sum_const, Finset.filter_ne',
          Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
        norm_num
      linarith
    have htight_all : ∀ a : Fin 16, s = 1 / 2 ∧ ⟪u (e a).val, p⟫_ℝ = Real.sqrt (3 / 8) := by
      intro a
      obtain ⟨b, hab, hwb⟩ := hrow_pos a
      have hne : (e a).val ≠ (e b).val := fun eq => hab (e.injective (Subtype.ext eq))
      have hdotab : ⟪x (e a).val, x (e b).val⟫_ℝ = 1 / 5 := by rwa [← hdotw]
      rw [hx_dot] at hdotab
      have hlti := hproj_lt_one h2 _ (e a).property
      have hltj := hproj_lt_one h2 _ (e b).property
      have hgei := hmem_z _ (e a).property
      have hgej := hmem_z _ (e b).property
      have hden : 0 < Real.sqrt (1 - ⟪u (e a).val, p⟫_ℝ ^ 2) * Real.sqrt (1 - ⟪u (e b).val, p⟫_ℝ ^ 2) := by
        have h0 : 0 < Real.sqrt (3 / 8) := Real.sqrt_pos.mpr (by norm_num)
        exact mul_pos (Real.sqrt_pos.mpr (by nlinarith)) (Real.sqrt_pos.mpr (by nlinarith))
      have hle_s := (cap16_proj_ineq hgei hgej hlti hltj hs).1
      have hge_s : 1 / 5 ≤ (s - ⟪u (e a).val, p⟫_ℝ * ⟪u (e b).val, p⟫_ℝ) /
          (Real.sqrt (1 - ⟪u (e a).val, p⟫_ℝ ^ 2) * Real.sqrt (1 - ⟪u (e b).val, p⟫_ℝ ^ 2)) := by
        rw [← hdotab]
        exact div_le_div_of_nonneg_right (sub_le_sub_right (husep _ _ hne) _) hden.le
      have heq_s := le_antisymm hle_s hge_s
      have ⟨hs2, ha2, _⟩ := (cap16_proj_ineq hgei hgej hlti hltj hs).2 heq_s
      exact ⟨hs2, ha2⟩
    have hr2 : r = 2 := by
      have hs2 := (htight_all 0).1
      dsimp [s] at hs2
      nlinarith
    have hheights : ∀ i ∈ C, ⟪y i, p⟫_ℝ = Real.sqrt (3 / 2) := by
      intro i hi
      let a := e.symm ⟨i, hi⟩
      have hea : (e a).val = i := by simp [a]
      have hz := (htight_all a).2
      rw [hea, hz_eq, ← hsqrt_half] at hz
      linarith
    have hband : ∀ j ∉ C, ⟪y j, p⟫_ℝ ≤ (Real.sqrt 6 - Real.sqrt 2) / 2 := by
      intro j hj
      by_contra! hgt
      have hzj_gt : (Real.sqrt 6 - Real.sqrt 2) / 4 < ⟪u j, p⟫_ℝ := by
        rw [hz_eq]; linarith
      have hzj_lt : ⟪u j, p⟫_ℝ < Real.sqrt (3 / 8) := by
        have hnot : ¬ Real.sqrt (3 / 2) ≤ ⟪y j, p⟫_ℝ := by
          intro hle; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩)
        push Not at hnot
        rw [hz_eq, ← hsqrt_half]
        linarith
      have h6gt2 : Real.sqrt 2 < Real.sqrt 6 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hzj_pos : 0 < ⟪u j, p⟫_ℝ := by linarith
      have hzj_lt1 : ⟪u j, p⟫_ℝ < 1 := by
        have : Real.sqrt (3 / 8) < 1 := by
          rw [Real.sqrt_lt' (by norm_num)]; norm_num
        linarith
      have h1j : 0 < 1 - ⟪u j, p⟫_ℝ ^ 2 := by nlinarith
      let v : Fin 5 → ℝ := (x j).ofLp
      have hv1 : v ⬝ᵥ v = 1 := by
        have hxj : ⟪x j, x j⟫_ℝ = 1 := by
          dsimp [x]
          rw [real_inner_smul_left, real_inner_smul_right, hT, hu1, ← mul_assoc, ← sq, ← sq, inv_pow,
            Real.sq_sqrt h1j.le, inv_mul_cancel₀ h1j.ne']
        rw [EuclideanSpace.inner_eq_star_dotProduct] at hxj
        simpa [v] using hxj
      let M : ℝ := (1 / 2 - ⟪u j, p⟫_ℝ * Real.sqrt (3 / 8)) /
        (Real.sqrt (5 / 8) * Real.sqrt (1 - ⟪u j, p⟫_ℝ ^ 2))
      have hbound : ∀ a : Fin 16, w a ⬝ᵥ v ≤ M := by
        intro a
        have hne : (e a).val ≠ j := fun eq => hj (eq ▸ (e a).property)
        have hdot' : w a ⬝ᵥ v = ⟪x (e a).val, x j⟫_ℝ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp only [star_trivial, w, v]
          exact dotProduct_comm _ _
        rw [hdot', hx_dot, (htight_all a).2, Real.sq_sqrt (by norm_num)]
        have hden : 0 < Real.sqrt (1 - 3 / 8) * Real.sqrt (1 - ⟪u j, p⟫_ℝ ^ 2) :=
          mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr h1j)
        have h58 : (1 : ℝ) - 3 / 8 = 5 / 8 := by norm_num
        rw [h58] at hden ⊢
        apply div_le_div_of_nonneg_right _ hden.le
        have := husep (e a).val j hne
        have hs2 := (htight_all a).1
        linarith
      obtain ⟨hMpos, hMsq⟩ := design3_max_ge (hdes1 v hv1) (hdes2 v hv1) (hdes3 v hv1) M hbound
      have hden : 0 < Real.sqrt (5 / 8) * Real.sqrt (1 - ⟪u j, p⟫_ℝ ^ 2) :=
        mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr h1j)
      have hnum_pos : 0 < 1 / 2 - ⟪u j, p⟫_ℝ * Real.sqrt (3 / 8) := by
        have := mul_pos hMpos hden
        rwa [div_mul_cancel₀ _ hden.ne'] at this
      have hge : 1 / 5 * (5 / 8 * (1 - ⟪u j, p⟫_ℝ ^ 2)) ≤ (1 / 2 - ⟪u j, p⟫_ℝ * Real.sqrt (3 / 8)) ^ 2 := by
        have hsq : 1 / 5 * (Real.sqrt (5 / 8) * Real.sqrt (1 - ⟪u j, p⟫_ℝ ^ 2)) ^ 2 ≤
            M ^ 2 * (Real.sqrt (5 / 8) * Real.sqrt (1 - ⟪u j, p⟫_ℝ ^ 2)) ^ 2 :=
          mul_le_mul_of_nonneg_right hMsq (sq_nonneg _)
        rw [← mul_pow, div_mul_cancel₀ _ hden.ne', mul_pow, Real.sq_sqrt (by norm_num),
          Real.sq_sqrt h1j.le] at hsq
        exact hsq
      have hsqrt_rel : Real.sqrt (3 / 8) = Real.sqrt 6 / 4 := by
        have h1 : (Real.sqrt 6 / 4) ^ 2 = 3 / 8 := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        rw [← h1, Real.sqrt_sq (by positivity)]
      rw [hsqrt_rel] at hge
      have hquad : 0 ≤ 4 * ⟪u j, p⟫_ℝ ^ 2 - 2 * Real.sqrt 6 * ⟪u j, p⟫_ℝ + 1 := by
        have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
        nlinarith
      have hfac : 4 * ⟪u j, p⟫_ℝ ^ 2 - 2 * Real.sqrt 6 * ⟪u j, p⟫_ℝ + 1 =
          4 * (⟪u j, p⟫_ℝ - (Real.sqrt 6 - Real.sqrt 2) / 4) *
            (⟪u j, p⟫_ℝ - (Real.sqrt 6 + Real.sqrt 2) / 4) := by
        have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
        have h2' : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith
      have hupper : ⟪u j, p⟫_ℝ < (Real.sqrt 6 + Real.sqrt 2) / 4 := by
        rw [hsqrt_rel] at hzj_lt
        have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        linarith
      rw [hfac] at hquad
      nlinarith
    have hsum_eq : ∀ {α : Type} [AddCommMonoid α] (F : Fin 73 → α),
        ∑ i ∈ C, F i = ∑ a : Fin 16, F (e a).val := by
      intro α _ F
      rw [← Finset.sum_attach C F]
      exact (Fintype.sum_equiv e (fun a => F (e a).val) (fun x => F x.val) (fun _ => rfl)).symm
    refine ⟨hr2, hheights, hband, x, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have h1 := hx_unit h2 i hi
      rw [real_inner_self_eq_norm_sq] at h1
      have hnn := norm_nonneg (x i)
      nlinarith
    · intro i hi j hj hij
      let a := e.symm ⟨i, hi⟩
      let b := e.symm ⟨j, hj⟩
      have hab : a ≠ b := fun eq => hij (by
        have := congrArg (fun k => (e k).val) eq
        simpa [a, b] using this)
      have h := hpair a b hab
      rw [hdotw] at h
      simpa [a, b] using h
    · have h0 : (∑ i ∈ C, x i).ofLp = 0 := zero_of_dot_self _ (by
        rw [show (∑ i ∈ C, x i).ofLp ⬝ᵥ (∑ i ∈ C, x i).ofLp = ⟪∑ i ∈ C, x i, ∑ i ∈ C, x i⟫_ℝ by
          rw [EuclideanSpace.inner_eq_star_dotProduct]; simp]
        rw [sum_inner]
        simp_rw [inner_sum, hsum_eq]
        have hrew : (∑ a : Fin 16, ∑ b : Fin 16, ⟪x (e a).val, x (e b).val⟫_ℝ) =
            ∑ a : Fin 16, ∑ b : Fin 16, w a ⬝ᵥ w b := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => (hdotw a b).symm
        rw [hrew]
        exact hK1 (by norm_num))
      ext k
      exact congrFun h0 k
    · intro v
      by_cases hv0 : v = 0
      · subst hv0; simp
      · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        let v1 : EuclideanSpace ℝ (Fin 5) := (‖v‖⁻¹) • v
        have hv1 : v1.ofLp ⬝ᵥ v1.ofLp = 1 := by
          have : ⟪v1, v1⟫_ℝ = 1 := by
            dsimp [v1]
            rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
            field_simp [hvn.ne']
          rw [EuclideanSpace.inner_eq_star_dotProduct] at this
          simpa using this
        have hd2 := hdes2 v1.ofLp hv1
        rw [hsum_eq]
        have hterm : ∀ a : Fin 16, ⟪v, x (e a).val⟫_ℝ ^ 2 = ‖v‖ ^ 2 * (w a ⬝ᵥ v1.ofLp) ^ 2 := by
          intro a
          have h1 : w a ⬝ᵥ v1.ofLp = ‖v‖⁻¹ * ⟪v, x (e a).val⟫_ℝ := by
            have h2' : ⟪v1, x (e a).val⟫_ℝ = w a ⬝ᵥ v1.ofLp := by
              rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [w]
            rw [← h2']
            dsimp [v1]
            rw [real_inner_smul_left]
          rw [h1, mul_pow, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hvn.ne'), one_mul]
        simp_rw [hterm, ← Finset.mul_sum, hd2]
        ring
    · intro v
      by_cases hv0 : v = 0
      · subst hv0; simp
      · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        let v1 : EuclideanSpace ℝ (Fin 5) := (‖v‖⁻¹) • v
        have hv1 : v1.ofLp ⬝ᵥ v1.ofLp = 1 := by
          have : ⟪v1, v1⟫_ℝ = 1 := by
            dsimp [v1]
            rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
            field_simp [hvn.ne']
          rw [EuclideanSpace.inner_eq_star_dotProduct] at this
          simpa using this
        have hd3 := hdes3 v1.ofLp hv1
        rw [hsum_eq]
        have hterm : ∀ a : Fin 16, ⟪v, x (e a).val⟫_ℝ ^ 3 = ‖v‖ ^ 3 * (w a ⬝ᵥ v1.ofLp) ^ 3 := by
          intro a
          have h1 : w a ⬝ᵥ v1.ofLp = ‖v‖⁻¹ * ⟪v, x (e a).val⟫_ℝ := by
            have h2' : ⟪v1, x (e a).val⟫_ℝ = w a ⬝ᵥ v1.ofLp := by
              rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [w]
            rw [← h2']
            dsimp [v1]
            rw [real_inner_smul_left]
          rw [h1, mul_pow, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hvn.ne'), one_mul]
        simp_rw [hterm, ← Finset.mul_sum, hd3, mul_zero]
    · intro i hi j hj
      let a := e.symm ⟨i, hi⟩
      let b := e.symm ⟨j, hj⟩
      have hzi : ⟪u i, p⟫_ℝ = Real.sqrt (3 / 8) := by
        have := (htight_all a).2; simpa [a] using this
      have hzj : ⟪u j, p⟫_ℝ = Real.sqrt (3 / 8) := by
        have := (htight_all b).2; simpa [b] using this
      have hxy := hx_dot i j
      rw [hzi, hzj, Real.sq_sqrt (by norm_num)] at hxy
      have h58 : Real.sqrt (1 - 3 / 8) * Real.sqrt (1 - 3 / 8) = 5 / 8 := by
        rw [← sq, Real.sq_sqrt (by norm_num)]; norm_num
      rw [h58] at hxy
      have h38 : Real.sqrt (3 / 8) * Real.sqrt (3 / 8) = 3 / 8 := by
        rw [← sq, Real.sq_sqrt (by norm_num)]
      rw [h38] at hxy
      have huy : ⟪u i, u j⟫_ℝ = ⟪y i, y j⟫_ℝ / 4 := by
        dsimp [u]; rw [real_inner_smul_left, real_inner_smul_right]; ring
      rw [huy] at hxy
      linarith
  refine ⟨hle16, ?_, h16_struct⟩
  intro hgt2
  by_contra hnot
  have h16 : C.card = 16 := by omega
  have hr2 := (h16_struct h16).1
  linarith

set_option maxHeartbeats 1600000 in
/-- 10-point 5-orthoplex cap theorem:
(a) Every cap <y_i, p> >= sqrt(2) has size at most 10, collapsing to at most 6 when 2 < r.
(b) At size 10, necessarily r = 2, all 10 points lie at exact height sqrt(2), their projections
    form an exact centered 5-orthoplex in p^perp, and every other center satisfies
    <y_j, p> <= (5*sqrt(2) - sqrt(14))/6. -/
private lemma cap10_orthoplex {r : ℝ} (hr : 2 ≤ r)
    (y : Fin 73 → EuclideanSpace ℝ (Fin 6)) (hy : ∀ i, ‖y i‖ = 2)
    (hsep : ∀ i j, i ≠ j → r ≤ dist (y i) (y j))
    (p : EuclideanSpace ℝ (Fin 6)) (hp : ‖p‖ = 1) :
    let C := Finset.univ.filter fun i : Fin 73 => Real.sqrt 2 ≤ ⟪y i, p⟫_ℝ
    C.card ≤ 10 ∧ (2 < r → C.card ≤ 6) ∧
    (C.card = 10 →
      r = 2 ∧
      (∀ i ∈ C, ⟪y i, p⟫_ℝ = Real.sqrt 2) ∧
      (∀ j ∉ C, ⟪y j, p⟫_ℝ ≤ (5 * Real.sqrt 2 - Real.sqrt 14) / 6) ∧
      ∃ x : Fin 73 → EuclideanSpace ℝ (Fin 5),
        (∀ i ∈ C, ‖x i‖ = 1) ∧
        (∀ i ∈ C, ∀ j ∈ C, i ≠ j → ⟪x i, x j⟫_ℝ = 0 ∨ ⟪x i, x j⟫_ℝ = -1) ∧
        (∀ i ∈ C, ∃ i' ∈ C, x i' = -x i) ∧
        (∑ i ∈ C, x i = 0) ∧
        (∀ v : EuclideanSpace ℝ (Fin 5), ∑ i ∈ C, ⟪v, x i⟫_ℝ ^ 2 = 2 * ‖v‖ ^ 2) ∧
        (∀ i ∈ C, ∀ j ∈ C, ⟪y i, y j⟫_ℝ = 2 + 2 * ⟪x i, x j⟫_ℝ)) := by
  intro C
  let u (i : Fin 73) := (1 / 2 : ℝ) • y i
  let s : ℝ := 1 - r ^ 2 / 8
  have hs : s ≤ 1 / 2 := by dsimp [s]; nlinarith
  have hdot (i j : Fin 73) : ⟪u i, u j⟫_ℝ = 1 - dist (y i) (y j) ^ 2 / 8 := by
    dsimp [u]
    rw [real_inner_smul_left, real_inner_smul_right, dist_eq_norm, norm_sub_sq_real, hy, hy]
    ring
  have hu1 (i : Fin 73) : ⟪u i, u i⟫_ℝ = 1 := by rw [hdot]; simp
  have husep (i j : Fin 73) (hij : i ≠ j) : ⟪u i, u j⟫_ℝ ≤ s := by
    rw [hdot]; dsimp [s]; nlinarith [hsep i j hij]
  have hz_eq (i : Fin 73) : ⟪u i, p⟫_ℝ = ⟪y i, p⟫_ℝ / 2 := by
    dsimp [u]; rw [real_inner_smul_left]; ring
  have hsqrt_half : Real.sqrt 2 / 2 = Real.sqrt (1 / 2) := by
    rw [show (1 / 2 : ℝ) = 2 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hmem_z (i : Fin 73) (hi : i ∈ C) : Real.sqrt (1 / 2) ≤ ⟪u i, p⟫_ℝ := by
    rw [hz_eq, ← hsqrt_half]
    exact div_le_div_of_nonneg_right (Finset.mem_filter.mp hi).2 (by norm_num)
  have hproj_lt_one (hcard : 2 ≤ C.card) (i : Fin 73) (hi : i ∈ C) : ⟪u i, p⟫_ℝ < 1 := by
    have hle1 : ⟪u i, p⟫_ℝ ≤ 1 := by
      have hsq : 0 ≤ ‖u i - p‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, hu1, hp] at hsq
      linarith
    apply lt_of_le_of_ne hle1
    intro heq
    have huip : u i = p := by
      have h0 : ‖u i - p‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, hu1, hp, heq]; norm_num
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
    obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne (by omega : 1 < C.card) i
    have h1 := hmem_z j hj
    have h2 : ⟪u j, p⟫_ℝ ≤ 1 / 2 := by rw [← huip]; exact (husep j i hji).trans hs
    have h3 : (Real.sqrt (1 / 2)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (h1.trans h2) 2
    rw [Real.sq_sqrt (by norm_num)] at h3
    norm_num at h3
  obtain ⟨T, hT⟩ := pole_orth_proj p hp
  let x (i : Fin 73) : EuclideanSpace ℝ (Fin 5) :=
    (Real.sqrt (1 - ⟪u i, p⟫_ℝ ^ 2))⁻¹ • T (u i)
  have hx_unit (hcard : 2 ≤ C.card) (i : Fin 73) (hi : i ∈ C) : ⟪x i, x i⟫_ℝ = 1 := by
    have hlt := hproj_lt_one hcard i hi
    have hge := hmem_z i hi
    have hpos : 0 < 1 - ⟪u i, p⟫_ℝ ^ 2 := by
      have : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
      nlinarith
    dsimp [x]
    rw [real_inner_smul_left, real_inner_smul_right, hT, hu1, ← mul_assoc, ← sq, ← sq, inv_pow,
      Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  have hx_dot (i j : Fin 73) :
      ⟪x i, x j⟫_ℝ = (⟪u i, u j⟫_ℝ - ⟪u i, p⟫_ℝ * ⟪u j, p⟫_ℝ) /
        (Real.sqrt (1 - ⟪u i, p⟫_ℝ ^ 2) * Real.sqrt (1 - ⟪u j, p⟫_ℝ ^ 2)) := by
    dsimp [x]
    rw [real_inner_smul_left, real_inner_smul_right, hT]
    ring
  have hx_nonpos (hcard : 2 ≤ C.card) (i j : Fin 73) (hi : i ∈ C) (hj : j ∈ C) (hij : i ≠ j) :
      ⟪x i, x j⟫_ℝ ≤ 0 := by
    rw [hx_dot]
    have hgei := hmem_z i hi
    have hgej := hmem_z j hj
    have h0 : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
    have hprod : 1 / 2 ≤ ⟪u i, p⟫_ℝ * ⟪u j, p⟫_ℝ := by
      have hsq : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 := by
        rw [← sq, Real.sq_sqrt (by norm_num)]
      nlinarith
    have hnum : ⟪u i, u j⟫_ℝ - ⟪u i, p⟫_ℝ * ⟪u j, p⟫_ℝ ≤ 0 := by
      linarith [husep i j hij]
    exact div_nonpos_of_nonpos_of_nonneg hnum (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hle10 : C.card ≤ 10 := by
    by_contra hgt
    push Not at hgt
    have h2 : 2 ≤ C.card := by omega
    have hforbid : ∀ w : Fin 11 → Fin 5 → ℝ, (∀ i, w i ⬝ᵥ w i = 1) →
        (∀ i j, i ≠ j → -1 ≤ w i ⬝ᵥ w j ∧ w i ⬝ᵥ w j ≤ 0) → False := by
      intro w hw hws
      let f (z : ℝ) := 5 * z * (z + 1)
      have hf : ∀ i j, i ≠ j → f (w i ⬝ᵥ w j) ≤ 0 := by
        intro i j hij
        obtain ⟨hl, hh⟩ := hws i j hij
        have heq' : f (w i ⬝ᵥ w j) = (w i ⬝ᵥ w j) * (5 * (w i ⬝ᵥ w j + 1)) := by
          dsimp [f]; ring
        rw [heq']
        exact mul_nonpos_of_nonpos_of_nonneg hh (by linarith)
      have hc := code_bound (by decide : 0 < 5) (by decide : 0 < 11) w hw f hf
        1 5 1 0 0 0 0
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by intro z; dsimp [f]; ring)
      norm_num [f] at hc
    have hle := link_size hforbid x C (fun i hi => hx_unit h2 i hi)
      (fun i hi j hj hij => hx_nonpos h2 i j hi hj hij)
    omega
  have hstrict : 2 < r → C.card ≤ 6 := by
    intro hgt2
    by_contra hgt
    push Not at hgt
    have h2 : 2 ≤ C.card := by omega
    have hs_lt : s < 1 / 2 := by dsimp [s]; nlinarith
    let e : Fin 7 → { i : Fin 73 // i ∈ C } := fun k => C.equivFin.symm (Fin.castLE hgt k)
    have he : ∀ a b : Fin 7, a ≠ b → (e a).val ≠ (e b).val := by
      intro a b hab eq
      exact hab (Fin.castLE_injective hgt (C.equivFin.symm.injective (Subtype.ext eq)))
    refine rankin_strict_neg 5 (fun a => x (e a).val) ?_ ?_
    · intro a h0
      have h1 := hx_unit h2 _ (e a).property
      rw [h0, inner_zero_left] at h1
      norm_num at h1
    · intro a b hab
      rw [hx_dot]
      have hgei := hmem_z _ (e a).property
      have hgej := hmem_z _ (e b).property
      have hlti := hproj_lt_one h2 _ (e a).property
      have hltj := hproj_lt_one h2 _ (e b).property
      have h0 : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
      have hprod : 1 / 2 ≤ ⟪u (e a).val, p⟫_ℝ * ⟪u (e b).val, p⟫_ℝ := by
        have hsq : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 := by
          rw [← sq, Real.sq_sqrt (by norm_num)]
        nlinarith
      have hnum : ⟪u (e a).val, u (e b).val⟫_ℝ - ⟪u (e a).val, p⟫_ℝ * ⟪u (e b).val, p⟫_ℝ < 0 := by
        linarith [husep _ _ (he a b hab)]
      have hden : 0 < Real.sqrt (1 - ⟪u (e a).val, p⟫_ℝ ^ 2) * Real.sqrt (1 - ⟪u (e b).val, p⟫_ℝ ^ 2) :=
        mul_pos (Real.sqrt_pos.mpr (by nlinarith)) (Real.sqrt_pos.mpr (by nlinarith))
      exact div_neg_of_neg_of_pos hnum hden
  refine ⟨hle10, hstrict, ?_⟩
  intro h10
  have h2 : 2 ≤ C.card := by omega
  have hr2 : r = 2 := by
    by_contra hne
    have hgt2 : 2 < r := lt_of_le_of_ne hr (Ne.symm hne)
    have := hstrict hgt2
    omega
  have hs2 : s = 1 / 2 := by dsimp [s]; rw [hr2]; norm_num
  let e : Fin 10 ≃ { i : Fin 73 // i ∈ C } := (Fin.castOrderIso h10.symm).toEquiv.trans C.equivFin.symm
  let w (a : Fin 10) : Fin 5 → ℝ := (x (e a).val).ofLp
  have hdotw (a b : Fin 10) : w a ⬝ᵥ w b = ⟪x (e a).val, x (e b).val⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, w]
    exact dotProduct_comm _ _
  have hw1 (a : Fin 10) : w a ⬝ᵥ w a = 1 := by rw [hdotw]; exact hx_unit h2 _ (e a).property
  let f (z : ℝ) := 5 * z * (z + 1)
  have hwf : ∀ a b : Fin 10, a ≠ b → f (w a ⬝ᵥ w b) ≤ 0 := by
    intro a b hab
    have hne : (e a).val ≠ (e b).val := fun eq => hab (e.injective (Subtype.ext eq))
    have hle := hx_nonpos h2 _ _ (e a).property (e b).property hne
    rw [← hdotw] at hle
    have hlo : -1 ≤ w a ⬝ᵥ w b := by
      have hsq : 0 ≤ (w a + w b) ⬝ᵥ (w a + w b) := Finset.sum_nonneg fun k _ => mul_self_nonneg _
      rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (w b) (w a), hw1 a, hw1 b] at hsq
      linarith
    have heq' : f (w a ⬝ᵥ w b) = (w a ⬝ᵥ w b) * (5 * (w a ⬝ᵥ w b + 1)) := by dsimp [f]; ring
    rw [heq']
    exact mul_nonpos_of_nonpos_of_nonneg hle (by linarith)
  obtain ⟨hroots, hK1, hK2, _⟩ := tight_code_deg5 (by decide : 0 < 5) w hw1 f hwf
    1 5 1 0 0 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro z; dsimp [f]; ring)
    (by norm_num [f])
  have hpair : ∀ a b : Fin 10, a ≠ b → w a ⬝ᵥ w b = 0 ∨ w a ⬝ᵥ w b = -1 := by
    intro a b hab
    have hr0 := hroots a b hab
    dsimp [f] at hr0
    rcases mul_eq_zero.mp hr0 with h1 | h2'
    · rcases mul_eq_zero.mp h1 with h5 | hz
      · norm_num at h5
      · left; exact hz
    · right; linarith
  have hdes1 : ∀ v : Fin 5 → ℝ, v ⬝ᵥ v = 1 → ∑ a : Fin 10, w a ⬝ᵥ v = 0 :=
    design_of_kernel_zero (fun _ z => z) (kernel1 (by decide : 0 < 5)) w hw1 (hK1 (by norm_num))
  have hdes2 : ∀ v : Fin 5 → ℝ, v ⬝ᵥ v = 1 → ∑ a : Fin 10, (w a ⬝ᵥ v) ^ 2 = 2 := by
    intro v hv
    have hz := design_of_kernel_zero (fun u z => (5 : ℝ) * z ^ 2 - u)
      (kernel2 (by decide : 0 < 5)) w hw1 (by simpa using hK2 (by norm_num)) v hv
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hz
    norm_num at hz
    linarith
  have hantip : ∀ a : Fin 10, ∃ b : Fin 10, a ≠ b ∧ w a ⬝ᵥ w b = -1 := by
    intro a
    by_contra hall
    push Not at hall
    have hsum : ∑ b : Fin 10, w b ⬝ᵥ w a = 0 := hdes1 (w a) (hw1 a)
    have hval : ∀ b : Fin 10, w b ⬝ᵥ w a = if b = a then 1 else 0 := by
      intro b
      by_cases hba : b = a
      · subst b; simp [hw1]
      · rw [if_neg hba, dotProduct_comm]
        rcases hpair a b (Ne.symm hba) with h0 | hm
        · exact h0
        · exact False.elim (hall b (Ne.symm hba) hm)
    simp_rw [hval] at hsum
    simp at hsum
  have horth_exists : ∀ a : Fin 10, ∃ b : Fin 10, a ≠ b ∧ w a ⬝ᵥ w b = 0 := by
    intro a
    by_contra hall
    push Not at hall
    have hsum : ∑ b : Fin 10, w b ⬝ᵥ w a = 0 := hdes1 (w a) (hw1 a)
    have hval : ∀ b : Fin 10, w b ⬝ᵥ w a = if b = a then 1 else -1 := by
      intro b
      by_cases hba : b = a
      · subst b; simp [hw1]
      · rw [if_neg hba, dotProduct_comm]
        rcases hpair a b (Ne.symm hba) with h0 | hm
        · exact False.elim (hall b (Ne.symm hba) h0)
        · exact hm
    simp_rw [hval] at hsum
    have hcalc : (∑ b : Fin 10, if b = a then (1 : ℝ) else -1) = -8 := by
      rw [Finset.sum_ite, Finset.filter_eq', if_pos (Finset.mem_univ a),
        Finset.sum_singleton, Finset.sum_const, Finset.filter_ne',
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
      norm_num
    linarith
  have hheights_u : ∀ a : Fin 10, ⟪u (e a).val, p⟫_ℝ = Real.sqrt (1 / 2) := by
    intro a
    obtain ⟨b, hab, hwb⟩ := horth_exists a
    have hne : (e a).val ≠ (e b).val := fun eq => hab (e.injective (Subtype.ext eq))
    have hdotab : ⟪x (e a).val, x (e b).val⟫_ℝ = 0 := by rwa [← hdotw]
    rw [hx_dot] at hdotab
    have hlti := hproj_lt_one h2 _ (e a).property
    have hltj := hproj_lt_one h2 _ (e b).property
    have hgei := hmem_z _ (e a).property
    have hgej := hmem_z _ (e b).property
    have h0 : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
    have hden : 0 < Real.sqrt (1 - ⟪u (e a).val, p⟫_ℝ ^ 2) * Real.sqrt (1 - ⟪u (e b).val, p⟫_ℝ ^ 2) :=
      mul_pos (Real.sqrt_pos.mpr (by nlinarith)) (Real.sqrt_pos.mpr (by nlinarith))
    have hnum0 : ⟪u (e a).val, u (e b).val⟫_ℝ = ⟪u (e a).val, p⟫_ℝ * ⟪u (e b).val, p⟫_ℝ := by
      have := (div_eq_zero_iff.mp hdotab).resolve_right hden.ne'
      linarith
    have hlehalf : ⟪u (e a).val, p⟫_ℝ * ⟪u (e b).val, p⟫_ℝ ≤ 1 / 2 := by
      rw [← hnum0, ← hs2]; exact husep _ _ hne
    have hsq : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 := by
      rw [← sq, Real.sq_sqrt (by norm_num)]
    nlinarith
  have hheights : ∀ i ∈ C, ⟪y i, p⟫_ℝ = Real.sqrt 2 := by
    intro i hi
    let a := e.symm ⟨i, hi⟩
    have hea : (e a).val = i := by simp [a]
    have hz := hheights_u a
    rw [hea, hz_eq, ← hsqrt_half] at hz
    linarith
  have hneg_w : ∀ a : Fin 10, ∃ b : Fin 10, w b = -w a := by
    intro a
    obtain ⟨b, _, hwb⟩ := hantip a
    refine ⟨b, ?_⟩
    have h0 : (w b + w a) ⬝ᵥ (w b + w a) = 0 := by
      rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (w b) (w a),
        hw1 a, hw1 b, hwb]
      norm_num
    have hadd := zero_of_dot_self _ h0
    ext k
    have := congrFun hadd k
    simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply] at this ⊢
    linarith
  have hband : ∀ j ∉ C, ⟪y j, p⟫_ℝ ≤ (5 * Real.sqrt 2 - Real.sqrt 14) / 6 := by
    intro j hj
    by_contra! hgt
    have hzj_gt : (5 * Real.sqrt 2 - Real.sqrt 14) / 12 < ⟪u j, p⟫_ℝ := by
      rw [hz_eq]; linarith
    have hzj_lt : ⟪u j, p⟫_ℝ < Real.sqrt (1 / 2) := by
      have hnot : ¬ Real.sqrt 2 ≤ ⟪y j, p⟫_ℝ := by
        intro hle; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩)
      push Not at hnot
      rw [hz_eq, ← hsqrt_half]
      linarith
    have h5s2 : Real.sqrt 14 < 5 * Real.sqrt 2 := by
      have h14 : (Real.sqrt 14) ^ 2 = 14 := Real.sq_sqrt (by norm_num)
      have h50 : (5 * Real.sqrt 2) ^ 2 = 50 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 14, Real.sqrt_nonneg 2]
    have hzj_pos : 0 < ⟪u j, p⟫_ℝ := by linarith
    have hzj_lt1 : ⟪u j, p⟫_ℝ < 1 := by
      have : Real.sqrt (1 / 2) < 1 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have h1j : 0 < 1 - ⟪u j, p⟫_ℝ ^ 2 := by nlinarith
    let v : Fin 5 → ℝ := (x j).ofLp
    have hv1 : v ⬝ᵥ v = 1 := by
      have hxj : ⟪x j, x j⟫_ℝ = 1 := by
        dsimp [x]
        rw [real_inner_smul_left, real_inner_smul_right, hT, hu1, ← mul_assoc, ← sq, ← sq, inv_pow,
          Real.sq_sqrt h1j.le, inv_mul_cancel₀ h1j.ne']
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hxj
      simpa [v] using hxj
    let M : ℝ := (Real.sqrt (1 / 2) - ⟪u j, p⟫_ℝ) / Real.sqrt (1 - ⟪u j, p⟫_ℝ ^ 2)
    have hMpos : 0 < M := div_pos (by linarith) (Real.sqrt_pos.mpr h1j)
    have hbound : ∀ a : Fin 10, w a ⬝ᵥ v ≤ M := by
      intro a
      have hne : (e a).val ≠ j := fun eq => hj (eq ▸ (e a).property)
      have hdot' : w a ⬝ᵥ v = ⟪x (e a).val, x j⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, w, v]
        exact dotProduct_comm _ _
      rw [hdot', hx_dot, hheights_u a, Real.sq_sqrt (by norm_num)]
      have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [hhalf]
      have hden : 0 < Real.sqrt (1 / 2) * Real.sqrt (1 - ⟪u j, p⟫_ℝ ^ 2) :=
        mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr h1j)
      have hstep : (⟪u (e a).val, u j⟫_ℝ - Real.sqrt (1 / 2) * ⟪u j, p⟫_ℝ) /
          (Real.sqrt (1 / 2) * Real.sqrt (1 - ⟪u j, p⟫_ℝ ^ 2)) ≤
          (1 / 2 - Real.sqrt (1 / 2) * ⟪u j, p⟫_ℝ) /
          (Real.sqrt (1 / 2) * Real.sqrt (1 - ⟪u j, p⟫_ℝ ^ 2)) := by
        apply div_le_div_of_nonneg_right _ hden.le
        have := husep (e a).val j hne
        linarith
      apply hstep.trans_eq
      have hsq : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 := by
        rw [← sq, Real.sq_sqrt (by norm_num)]
      have hs0 : Real.sqrt (1 / 2) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hj0 : Real.sqrt (1 - ⟪u j, p⟫_ℝ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1j).ne'
      dsimp [M]
      field_simp
      linarith
    have hsq_bound : ∀ a : Fin 10, (w a ⬝ᵥ v) ^ 2 ≤ M ^ 2 := by
      intro a
      obtain ⟨b, hwb⟩ := hneg_w a
      have h1 := hbound a
      have h2' : -(w a ⬝ᵥ v) ≤ M := by
        have := hbound b
        rwa [hwb, neg_dotProduct] at this
      nlinarith
    have hMsq : 1 / 5 ≤ M ^ 2 := by
      have hsum := hdes2 v hv1
      have hle : ∑ a : Fin 10, (w a ⬝ᵥ v) ^ 2 ≤ ∑ _a : Fin 10, M ^ 2 :=
        Finset.sum_le_sum fun a _ => hsq_bound a
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
      norm_num at hle
      linarith
    have hge : 1 - ⟪u j, p⟫_ℝ ^ 2 ≤ 5 * (Real.sqrt (1 / 2) - ⟪u j, p⟫_ℝ) ^ 2 := by
      have hsq : M ^ 2 = (Real.sqrt (1 / 2) - ⟪u j, p⟫_ℝ) ^ 2 / (1 - ⟪u j, p⟫_ℝ ^ 2) := by
        dsimp [M]; rw [div_pow, Real.sq_sqrt h1j.le]
      rw [hsq, le_div_iff₀ h1j] at hMsq
      linarith
    have hquad : 0 ≤ 12 * ⟪u j, p⟫_ℝ ^ 2 - 10 * Real.sqrt 2 * ⟪u j, p⟫_ℝ + 3 := by
      rw [← hsqrt_half] at hge
      have h2' : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hfac : 12 * (12 * ⟪u j, p⟫_ℝ ^ 2 - 10 * Real.sqrt 2 * ⟪u j, p⟫_ℝ + 3) =
        (12 * ⟪u j, p⟫_ℝ - (5 * Real.sqrt 2 - Real.sqrt 14)) *
        (12 * ⟪u j, p⟫_ℝ - (5 * Real.sqrt 2 + Real.sqrt 14)) := by
      have h2' : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h14 : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hupper : 12 * ⟪u j, p⟫_ℝ < 5 * Real.sqrt 2 + Real.sqrt 14 := by
      rw [← hsqrt_half] at hzj_lt
      have h2' : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h14 : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2),
        Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 14)]
    nlinarith
  have hsum_eq : ∀ {α : Type} [AddCommMonoid α] (F : Fin 73 → α),
      ∑ i ∈ C, F i = ∑ a : Fin 10, F (e a).val := by
    intro α _ F
    rw [← Finset.sum_attach C F]
    exact (Fintype.sum_equiv e (fun a => F (e a).val) (fun x => F x.val) (fun _ => rfl)).symm
  refine ⟨hr2, hheights, hband, x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h1 := hx_unit h2 i hi
    rw [real_inner_self_eq_norm_sq] at h1
    nlinarith [norm_nonneg (x i)]
  · intro i hi j hj hij
    let a := e.symm ⟨i, hi⟩
    let b := e.symm ⟨j, hj⟩
    have hab : a ≠ b := fun eq => hij (by
      have := congrArg (fun k => (e k).val) eq
      simpa [a, b] using this)
    have h := hpair a b hab
    rw [hdotw] at h
    simpa [a, b] using h
  · intro i hi
    let a := e.symm ⟨i, hi⟩
    obtain ⟨b, hwb⟩ := hneg_w a
    refine ⟨(e b).val, (e b).property, ?_⟩
    ext k
    have hk := congrFun hwb k
    have hea : (e a).val = i := by simp [a]
    simpa [w, hea] using hk
  · have h0 : (∑ i ∈ C, x i).ofLp = 0 := zero_of_dot_self _ (by
      rw [show (∑ i ∈ C, x i).ofLp ⬝ᵥ (∑ i ∈ C, x i).ofLp = ⟪∑ i ∈ C, x i, ∑ i ∈ C, x i⟫_ℝ by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp]
      rw [sum_inner]
      simp_rw [inner_sum, hsum_eq]
      have hrew : (∑ a : Fin 10, ∑ b : Fin 10, ⟪x (e a).val, x (e b).val⟫_ℝ) =
          ∑ a : Fin 10, ∑ b : Fin 10, w a ⬝ᵥ w b := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => (hdotw a b).symm
      rw [hrew]
      exact hK1 (by norm_num))
    ext k
    exact congrFun h0 k
  · intro v
    by_cases hv0 : v = 0
    · subst hv0; simp
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let v1 : EuclideanSpace ℝ (Fin 5) := (‖v‖⁻¹) • v
      have hv1 : v1.ofLp ⬝ᵥ v1.ofLp = 1 := by
        have : ⟪v1, v1⟫_ℝ = 1 := by
          dsimp [v1]
          rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp [hvn.ne']
        rw [EuclideanSpace.inner_eq_star_dotProduct] at this
        simpa using this
      have hd2 := hdes2 v1.ofLp hv1
      rw [hsum_eq]
      have hterm : ∀ a : Fin 10, ⟪v, x (e a).val⟫_ℝ ^ 2 = ‖v‖ ^ 2 * (w a ⬝ᵥ v1.ofLp) ^ 2 := by
        intro a
        have h1 : w a ⬝ᵥ v1.ofLp = ‖v‖⁻¹ * ⟪v, x (e a).val⟫_ℝ := by
          have h2' : ⟪v1, x (e a).val⟫_ℝ = w a ⬝ᵥ v1.ofLp := by
            rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [w]
          rw [← h2']
          dsimp [v1]
          rw [real_inner_smul_left]
        rw [h1, mul_pow, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hvn.ne'), one_mul]
      simp_rw [hterm, ← Finset.mul_sum, hd2]
      ring
  · intro i hi j hj
    let a := e.symm ⟨i, hi⟩
    let b := e.symm ⟨j, hj⟩
    have hzi : ⟪u i, p⟫_ℝ = Real.sqrt (1 / 2) := by
      have := hheights_u a; simpa [a] using this
    have hzj : ⟪u j, p⟫_ℝ = Real.sqrt (1 / 2) := by
      have := hheights_u b; simpa [b] using this
    have hxy := hx_dot i j
    rw [hzi, hzj, Real.sq_sqrt (by norm_num)] at hxy
    have h12 : Real.sqrt (1 - 1 / 2) * Real.sqrt (1 - 1 / 2) = 1 / 2 := by
      rw [← sq, Real.sq_sqrt (by norm_num)]; norm_num
    rw [h12] at hxy
    have h12' : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 := by
      rw [← sq, Real.sq_sqrt (by norm_num)]
    rw [h12'] at hxy
    have huy : ⟪u i, u j⟫_ℝ = ⟪y i, y j⟫_ℝ / 4 := by
      dsimp [u]; rw [real_inner_smul_left, real_inner_smul_right]; ring
    rw [huy] at hxy
    linarith

end CapRigidity

/-- Branch 1 (Saturated 16-point E_6-demicube cap): rule out 73-point configurations with r = 2
possessing a 16-point spherical 3-design cap at exact height sqrt(3/2) and empty belt
((sqrt(6) - sqrt(2))/2, sqrt(3/2)), along with all upgraded harmonic, clique, and cap bounds. -/
def H1 : Prop :=
  ¬ ∃ (y : Fin 73 → EuclideanSpace ℝ (Fin 6)),
    (∀ i, ‖y i‖ = 2) ∧ (∀ i j, i ≠ j → 2 ≤ dist (y i) (y j)) ∧
    (∀ x : EuclideanSpace ℝ (Fin 6), ‖x‖ = 1 →
      (∃ i, ⟪y i, x⟫_ℝ < -1 / 4) ∧
      8 ≤ (Finset.univ.filter fun i => 0 < ⟪y i, x⟫_ℝ).card ∧
      (∃ i, 11 / 20 < |⟪y i, x⟫_ℝ|) ∧
      (Finset.univ.filter fun i => ⟪y i, x⟫_ℝ = 0).card ≤ 47) ∧
    (∀ i, ∀ S : Finset (Fin 73), (∀ j ∈ S, dist (y i) (y j) = 2) → S.card ≤ 24) ∧
    (∀ i j, dist (y i) (y j) = 2 → ∀ S : Finset (Fin 73),
      (∀ a ∈ S, dist (y i) (y a) = 2 ∧ dist (y j) (y a) = 2) → S.card ≤ 12) ∧
    (∀ T : Finset (Fin 73), (∀ a ∈ T, ∀ b ∈ T, a ≠ b → dist (y a) (y b) = 2) → T.card ≤ 6) ∧
    ∃ (p : EuclideanSpace ℝ (Fin 6)) (C : Finset (Fin 73)) (x : Fin 73 → EuclideanSpace ℝ (Fin 5)),
      ‖p‖ = 1 ∧ C.card = 16 ∧
      (∀ i ∈ C, ⟪y i, p⟫_ℝ = Real.sqrt (3 / 2)) ∧
      (∀ j ∉ C, ⟪y j, p⟫_ℝ ≤ (Real.sqrt 6 - Real.sqrt 2) / 2) ∧
      (∀ i ∈ C, ‖x i‖ = 1) ∧
      (∀ i ∈ C, ∀ j ∈ C, i ≠ j → ⟪x i, x j⟫_ℝ = 1 / 5 ∨ ⟪x i, x j⟫_ℝ = -3 / 5) ∧
      (∑ i ∈ C, x i = 0) ∧
      (∀ v : EuclideanSpace ℝ (Fin 5), ∑ i ∈ C, ⟪v, x i⟫_ℝ ^ 2 = (16 / 5 : ℝ) * ‖v‖ ^ 2) ∧
      (∀ v : EuclideanSpace ℝ (Fin 5), ∑ i ∈ C, ⟪v, x i⟫_ℝ ^ 3 = 0) ∧
      (∀ i ∈ C, ∀ j ∈ C, ⟪y i, y j⟫_ℝ = 3 / 2 + (5 / 2) * ⟪x i, x j⟫_ℝ)

/-- Branch 2 (Saturated 10-point 5-orthoplex cap, no 16-cap): rule out 73-point configurations
with r = 2 having at most 15 points in every sqrt(3/2)-cap and possessing a 10-point centered
5-orthoplex cap at exact height sqrt(2) with empty belt ((5*sqrt(2) - sqrt(14))/6, sqrt(2)). -/
def H2 : Prop :=
  ¬ ∃ (y : Fin 73 → EuclideanSpace ℝ (Fin 6)),
    (∀ i, ‖y i‖ = 2) ∧ (∀ i j, i ≠ j → 2 ≤ dist (y i) (y j)) ∧
    (∀ x : EuclideanSpace ℝ (Fin 6), ‖x‖ = 1 →
      (∃ i, ⟪y i, x⟫_ℝ < -1 / 4) ∧
      8 ≤ (Finset.univ.filter fun i => 0 < ⟪y i, x⟫_ℝ).card ∧
      (∃ i, 11 / 20 < |⟪y i, x⟫_ℝ|) ∧
      (Finset.univ.filter fun i => ⟪y i, x⟫_ℝ = 0).card ≤ 47 ∧
      (Finset.univ.filter fun i => Real.sqrt (3 / 2) ≤ ⟪y i, x⟫_ℝ).card ≤ 15) ∧
    (∀ i, ∀ S : Finset (Fin 73), (∀ j ∈ S, dist (y i) (y j) = 2) → S.card ≤ 24) ∧
    (∀ i j, dist (y i) (y j) = 2 → ∀ S : Finset (Fin 73),
      (∀ a ∈ S, dist (y i) (y a) = 2 ∧ dist (y j) (y a) = 2) → S.card ≤ 12) ∧
    (∀ T : Finset (Fin 73), (∀ a ∈ T, ∀ b ∈ T, a ≠ b → dist (y a) (y b) = 2) → T.card ≤ 6) ∧
    ∃ (p : EuclideanSpace ℝ (Fin 6)) (C : Finset (Fin 73)) (x : Fin 73 → EuclideanSpace ℝ (Fin 5)),
      ‖p‖ = 1 ∧ C.card = 10 ∧
      (∀ i ∈ C, ⟪y i, p⟫_ℝ = Real.sqrt 2) ∧
      (∀ j ∉ C, ⟪y j, p⟫_ℝ ≤ (5 * Real.sqrt 2 - Real.sqrt 14) / 6) ∧
      (∀ i ∈ C, ‖x i‖ = 1) ∧
      (∀ i ∈ C, ∀ j ∈ C, i ≠ j → ⟪x i, x j⟫_ℝ = 0 ∨ ⟪x i, x j⟫_ℝ = -1) ∧
      (∀ i ∈ C, ∃ i' ∈ C, x i' = -x i) ∧
      (∑ i ∈ C, x i = 0) ∧
      (∀ v : EuclideanSpace ℝ (Fin 5), ∑ i ∈ C, ⟪v, x i⟫_ℝ ^ 2 = 2 * ‖v‖ ^ 2) ∧
      (∀ i ∈ C, ∀ j ∈ C, ⟪y i, y j⟫_ℝ = 2 + 2 * ⟪x i, x j⟫_ℝ)

/-- Branch 3 (Sub-saturated cap-free core): rule out 73-point configurations in which every
sqrt(3/2)-cap has at most 15 centers and every sqrt(2)-cap has at most 9 centers (at most 6
when 2 < r), together with upgraded harmonic, clique-link, and balanced-stress invariants. -/
def H3 : Prop :=
  ¬ ∃ (r : ℝ) (y : Fin 73 → EuclideanSpace ℝ (Fin 6)),
    2 ≤ r ∧ r ^ 2 < 526 / 125 ∧
    (∀ i, ‖y i‖ = 2) ∧ (∀ i j, i ≠ j → r ≤ dist (y i) (y j)) ∧
    (∀ x : EuclideanSpace ℝ (Fin 6), ‖x‖ = 1 →
      (∃ i, ⟪y i, x⟫_ℝ < -1 / 4) ∧
      8 ≤ (Finset.univ.filter fun i => 0 < ⟪y i, x⟫_ℝ).card ∧
      (∃ i, 11 / 20 < |⟪y i, x⟫_ℝ|) ∧
      (Finset.univ.filter fun i => ⟪y i, x⟫_ℝ = 0).card ≤ 47 ∧
      (Finset.univ.filter fun i => Real.sqrt (3 / 2) ≤ ⟪y i, x⟫_ℝ).card ≤ 15 ∧
      (Finset.univ.filter fun i => Real.sqrt 2 ≤ ⟪y i, x⟫_ℝ).card ≤ 9 ∧
      (2 < r → (Finset.univ.filter fun i => Real.sqrt 2 ≤ ⟪y i, x⟫_ℝ).card ≤ 6)) ∧
    (∀ i, ∀ S : Finset (Fin 73), (∀ j ∈ S, dist (y i) (y j) = r) → S.card ≤ 24) ∧
    (∀ i j, dist (y i) (y j) = r → ∀ S : Finset (Fin 73),
      (∀ a ∈ S, dist (y i) (y a) = r ∧ dist (y j) (y a) = r) → S.card ≤ 12) ∧
    (∀ i j k, dist (y i) (y j) = r → dist (y i) (y k) = r → dist (y j) (y k) = r →
      ∀ S : Finset (Fin 73),
        (∀ a ∈ S, dist (y i) (y a) = r ∧ dist (y j) (y a) = r ∧ dist (y k) (y a) = r) →
        S.card ≤ 7) ∧
    (∀ i j k l, dist (y i) (y j) = r → dist (y i) (y k) = r → dist (y i) (y l) = r →
      dist (y j) (y k) = r → dist (y j) (y l) = r → dist (y k) (y l) = r →
      ∀ S : Finset (Fin 73),
        (∀ a ∈ S, dist (y i) (y a) = r ∧ dist (y j) (y a) = r ∧
          dist (y k) (y a) = r ∧ dist (y l) (y a) = r) →
        S.card ≤ 4) ∧
    (∀ T : Finset (Fin 73), (∀ a ∈ T, ∀ b ∈ T, a ≠ b → dist (y a) (y b) = r) → T.card ≤ 6) ∧
    ∃ (S : Finset (Fin 73)) (w : Fin 73 → Fin 73 → ℝ),
      10 ≤ S.card ∧
      (∀ i j, 0 ≤ w i j) ∧ (∀ i j, w i j = w j i) ∧
      (∀ i j, i ∉ S → w i j = 0) ∧ (∀ i j, dist (y i) (y j) ≠ r → w i j = 0) ∧
      (∑ i, ∑ j, w i j) = 2 ∧
      (∀ i, (∑ j, w i j • (y j - (1 - r ^ 2 / 8) • y i)) = 0) ∧
      (∑ i, (∑ j, w i j) • y i) = 0

theorem main : H1 → H2 → H3 →
    OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R3.H2 := by
  intro h1 h2 h3
  rintro ⟨r, y, hr, hr2, _hpole, hdeg, htri, hy, hsep, _hconn, _hcut,
    S, _hSne, hScard, _hSdir, _hSdeg, _hScomp, _hScap, w, hw0, hwsym, hwS, hwdist, hwsum, hweq⟩
  have hsep2 : ∀ i j, i ≠ j → 2 ≤ dist (y i) (y j) := fun i j hij => hr.trans (hsep i j hij)
  have hr8 : r ^ 2 < 8 := by linarith
  obtain ⟨hK4, hK5⟩ := higher_link_bounds hr hr8 y hy hsep
  have hdeep := pole6_deep y hy hsep2
  have hhemi := open_hemisphere_ge_8 y hy hsep2
  have hband := equatorial_band_exclusion y hy hsep2
  have hhyp := hyperplane_le_47 y hy hsep2
  have hK7 := contact_clique_le_6 (by linarith) hr8 y hy
  have hcom := stress_center_of_mass (by linarith) y w hwsym hweq
  have hcaps : ∀ p : EuclideanSpace ℝ (Fin 6), ‖p‖ = 1 →
      (Finset.univ.filter fun i => Real.sqrt (3 / 2) ≤ ⟪y i, p⟫_ℝ).card ≤ 16 ∧
      (2 < r → (Finset.univ.filter fun i => Real.sqrt (3 / 2) ≤ ⟪y i, p⟫_ℝ).card ≤ 15) ∧
      (Finset.univ.filter fun i => Real.sqrt 2 ≤ ⟪y i, p⟫_ℝ).card ≤ 10 ∧
      (2 < r → (Finset.univ.filter fun i => Real.sqrt 2 ≤ ⟪y i, p⟫_ℝ).card ≤ 6) := by
    intro p hp
    have c16 := cap16_demicube hr y hy hsep p hp
    have c10 := cap10_orthoplex hr y hy hsep p hp
    exact ⟨c16.1, c16.2.1, c10.1, c10.2.1⟩
  by_cases h16 : ∃ p : EuclideanSpace ℝ (Fin 6), ‖p‖ = 1 ∧
      (Finset.univ.filter fun i => Real.sqrt (3 / 2) ≤ ⟪y i, p⟫_ℝ).card = 16
  · obtain ⟨p, hp, hcard⟩ := h16
    obtain ⟨hr_eq, hht, hcapband, x, hx1, hxpair, hxsum, hx2, hx3, hxy⟩ :=
      (cap16_demicube hr y hy hsep p hp).2.2 hcard
    subst hr_eq
    exact h1 ⟨y, hy, hsep,
      fun q hq => ⟨hdeep q hq, hhemi q hq, hband q hq, hhyp q hq⟩,
      hdeg, htri, hK7,
      p, Finset.univ.filter fun i => Real.sqrt (3 / 2) ≤ ⟪y i, p⟫_ℝ,
      x, hp, hcard, hht, hcapband, hx1, hxpair, hxsum, hx2, hx3, hxy⟩
  · have hno16 : ∀ q : EuclideanSpace ℝ (Fin 6), ‖q‖ = 1 →
        (Finset.univ.filter fun i => Real.sqrt (3 / 2) ≤ ⟪y i, q⟫_ℝ).card ≤ 15 := by
      intro q hq
      have hle := (hcaps q hq).1
      have hne : (Finset.univ.filter fun i => Real.sqrt (3 / 2) ≤ ⟪y i, q⟫_ℝ).card ≠ 16 :=
        fun eq => h16 ⟨q, hq, eq⟩
      omega
    by_cases h10 : ∃ p : EuclideanSpace ℝ (Fin 6), ‖p‖ = 1 ∧
        (Finset.univ.filter fun i => Real.sqrt 2 ≤ ⟪y i, p⟫_ℝ).card = 10
    · obtain ⟨p, hp, hcard⟩ := h10
      obtain ⟨hr_eq, hht, hcapband, x, hx1, hxpair, hxantip, hxsum, hx2, hxy⟩ :=
        (cap10_orthoplex hr y hy hsep p hp).2.2 hcard
      subst hr_eq
      exact h2 ⟨y, hy, hsep,
        fun q hq => ⟨hdeep q hq, hhemi q hq, hband q hq, hhyp q hq, hno16 q hq⟩,
        hdeg, htri, hK7,
        p, Finset.univ.filter fun i => Real.sqrt 2 ≤ ⟪y i, p⟫_ℝ,
        x, hp, hcard, hht, hcapband, hx1, hxpair, hxantip, hxsum, hx2, hxy⟩
    · refine h3 ⟨r, y, hr, hr2, hy, hsep,
        fun p hp => ⟨hdeep p hp, hhemi p hp, hband p hp, hhyp p hp, hno16 p hp, ?_, (hcaps p hp).2.2.2⟩,
        hdeg, htri, hK4, hK5, hK7,
        S, w, by omega, hw0, hwsym, hwS, hwdist, hwsum, hweq, hcom⟩
      have hle := (hcaps p hp).2.2.1
      have hne : (Finset.univ.filter fun i => Real.sqrt 2 ≤ ⟪y i, p⟫_ℝ).card ≠ 10 :=
        fun eq => h10 ⟨p, hp, eq⟩
      omega

end

end OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R3_H2_R1
