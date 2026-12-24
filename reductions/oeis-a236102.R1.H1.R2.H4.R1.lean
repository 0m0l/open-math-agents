import OMAReductions.R_oeis_a236102_R1_H1_R2
import Mathlib

/-!
Credit: @Zihanbubu
Source: OEIS A236102
Use the explicit comparison proposed by @winsid96 in the parent.
Pass from all discrete comparisons to the two rounding errors of
one real crossing per pair. Only the explicit approximation occurs.
-/
namespace OMA.R_oeis_a236102_R1_H1_R2_H4_R1
open Real

def H1 : Prop :=
  let S := fun t : ℝ => Real.sqrt (24*t-1)
  let A := fun t : ℝ =>
    let u := Real.pi * S t / 6
    Real.exp u * (1-1/u) / (4 * Real.sqrt 3 * (t-1/24))
  (∀ t : ℝ, 2 ≤ t → 0 < A t) ∧ ∀ s t : ℝ, 2000 ≤ s → s ≤ t →
    A s * (1+(S t-S s)/5)^2 ≤ A t

def H2 : Prop :=
  let S := fun t : ℝ => Real.sqrt (24*t-1)
  let A := fun t : ℝ =>
    let u := Real.pi * S t / 6
    Real.exp u * (1-1/u) / (4 * Real.sqrt 3 * (t-1/24))
  ∀ i j : ℕ, 2 ≤ i → i ≤ j → 2000 ≤ j → A j ≤ 16*(A i)^3 →
    ∃ t : ℝ, j ≤ t ∧ A t = A i * A j ∧
      450 < A i * (S t - S ⌊t⌋)^2 ∧ 450 < A i * (S ((⌊t⌋:ℝ)+1) - S t)^2

lemma exp_bound {x y : ℝ} (hx : 200 ≤ x) (hy : x ≤ y) :
    exp (π*x/6) * y^2 * (1+(y-x)/5)^2 ≤ exp (π*y/6) * x^2 := by
  let d := y-x
  have hd : 0 ≤ d := by unfold d;linarith
  have h1 : y ≤ x * exp (d/200) := by
    have h := add_one_le_exp (d/200)
    unfold d at *
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ x by linarith)]
  have h2 : 1+d/5 ≤ exp (d/5) := by linarith [add_one_le_exp (d/5)]
  calc
    _ ≤ exp (π*x/6) * (x*exp (d/200))^2 * (exp (d/5))^2 := by
      change exp (π*x/6) * y^2 * (1+d/5)^2 ≤ _
      gcongr
      linarith
    _ = exp (π*x/6+d/200+d/200+d/5+d/5)*x^2 := by
      simp only [exp_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [exp_le_exp]
      have := mul_le_mul_of_nonneg_right pi_gt_three.le hd
      unfold d at *
      linarith

lemma analytic : H1 := by
  let S := fun t : ℝ => Real.sqrt (24*t-1)
  have big {x t : ℝ} (hx : 0 ≤ x) (h : x^2 ≤ 24*t-1) : x ≤ S t :=
    Real.le_sqrt hx (by nlinarith) |>.mpr h
  have coeff (t : ℝ) (h : 2 ≤ t) : 1 < π * S t / 6 := by
    have b : 3 ≤ S t := big (by norm_num) (by linarith)
    nlinarith [pi_gt_three]
  constructor
  · intro t h
    have e : 0 < 1-1/(π*S t/6) := by
      rw [sub_pos,div_lt_iff₀ (by linarith [coeff t h]),one_mul]
      exact coeff t h
    have d : 0 < t-1/24 := by linarith
    exact div_pos (mul_pos (exp_pos _) e) (by positivity)
  intro s t hs st
  have h : S s ≤ S t := sqrt_le_sqrt (by linarith)
  have he := exp_bound (x := S s) (y := S t) (big (by norm_num) (by linarith)) h
  have hx := coeff s (by linarith)
  have hy : π*S s/6 ≤ π*S t/6 := by gcongr
  have le : 1-1/(π*S s/6) ≤ 1-1/(π*S t/6) :=
    sub_le_sub_left (one_div_le_one_div_of_le (by linarith) hy) _
  have pos : 0 < 1-1/(π*S s/6) := by
    rw [sub_pos,div_lt_iff₀ (by linarith),one_mul]
    exact hx
  have hsq (u : ℝ) (hu : 2000 ≤ u) : (S u)^2 = 24*u-1 :=
    sq_sqrt (by linarith)
  rw [hsq s hs,hsq t (by linarith)] at he
  change exp (π*S s/6) * (1-1/(π*S s/6)) / (4*√3*(s-1/24)) * (1+(S t-S s)/5)^2 ≤
    exp (π*S t/6) * (1-1/(π*S t/6)) / (4*√3*(t-1/24))
  have ds : 0 < s-1/24 := by linarith
  have dt : 0 < t-1/24 := by linarith
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have r := mul_le_mul he le pos.le (mul_nonneg (exp_pos _).le (by linarith))
  linarith only [mul_le_mul_of_nonneg_right r (sqrt_nonneg 3)]

lemma transfer {x y d : ℝ} (xp : 0 < x) (dp : 0 ≤ d)
    (e : x*(1+d/5)^2 ≤ y) : x*y*d^2 ≤ 25*(y-x)^2 := by
  have q : 5*x*d ≤ 25*(y-x)-x*d^2 := by
    nlinarith [mul_nonneg xp.le dp]
  have r : x*d ≤ 5*(y-x) := by nlinarith [mul_nonneg xp.le (sq_nonneg d)]
  have a := mul_le_mul r q (mul_nonneg (by positivity) dp) (by nlinarith [mul_nonneg xp.le dp])
  nlinarith

theorem main : H1 → H2 → OMA.R_oeis_a236102_R1_H1_R2.H4 := by
  rintro ⟨pos,grow⟩ gap i j k hi ij hj jk ratio
  let S := fun t : ℝ => Real.sqrt (24*t-1)
  let A := fun t : ℝ =>
    let u := Real.pi * S t / 6
    Real.exp u * (1-1/u) / (4 * Real.sqrt 3 * (t-1/24))
  obtain ⟨t,jt,cross,lo,up⟩ := gap i j hi ij hj ratio
  have ip : 0 < A i := pos _ (by exact_mod_cast hi)
  have jp : 0 < A j := pos _ (by exact_mod_cast (show 2 ≤ j by omega))
  have kp : 0 < A k := pos _ (by exact_mod_cast (show 2 ≤ k by omega))
  change A t = A i * A j at cross
  have tp : 0 < A t := by rw [cross]; positivity
  have base : (2000:ℝ) ≤ j := by exact_mod_cast hj
  have kj : (j:ℝ) < k := by exact_mod_cast jk
  have ht := Int.floor_le t
  have ht' := Int.lt_floor_add_one t
  have mono : Monotone S := fun s t h => sqrt_le_sqrt (by linarith)
  have sq_sub_comm (a b : ℝ) : (a-b)^2 = (b-a)^2 := by ring
  have low : 450 < A i * (S (k:ℝ)-S t)^2 := by
    by_cases h : (k:ℤ) ≤ ⌊t⌋
    · have kk : (k:ℝ) ≤ ⌊t⌋ := by exact_mod_cast h
      apply lt_of_lt_of_le lo
      apply mul_le_mul_of_nonneg_left _ ip.le
      rw [sq_sub_comm (S (k:ℝ)) (S t)]
      exact pow_le_pow_left₀ (sub_nonneg.mpr (mono ht)) (sub_le_sub_left (mono kk) _) _
    have kk : (⌊t⌋:ℝ)+1 ≤ k := by exact_mod_cast (show ⌊t⌋+1 ≤ (k:ℤ) by omega)
    exact up.trans_le (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr (mono ht'.le))
        (sub_le_sub_right (mono kk) _) _) ip.le)
  have bd : A t * A k * (S (k:ℝ)-S t)^2 ≤ 25*(A k-A t)^2 := by
    rcases le_total t (k:ℝ) with h|h
    · exact transfer tp (sub_nonneg.mpr (mono h)) (grow _ _ (base.trans jt) h)
    rw [mul_comm (A t),sq_sub_comm (S (k:ℝ)),sq_sub_comm (A k)]
    exact transfer kp (sub_nonneg.mpr (mono h)) (grow _ _ (base.trans kj.le) h)
  rw [cross] at bd
  change 18*A k*A j < (A k-A i*A j)^2
  linarith only [mul_lt_mul_of_pos_right low (mul_pos jp kp),bd]

end OMA.R_oeis_a236102_R1_H1_R2_H4_R1
