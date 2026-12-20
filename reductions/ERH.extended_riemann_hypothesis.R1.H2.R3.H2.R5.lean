import OMAReductions.R_ERH_extended_riemann_hypothesis_R1_H2_R3
import Mathlib.Tactic

/-!
# Sparse returns and a one-sided bound on adjacent minors

Write uₙ for the modulus of the normalized reciprocal coefficient at a
real center, multiplied by the nth power of a test radius. The first
input only asks that uₙ return to a bounded interval at arbitrarily
late orders. The second bounds uₙ² - uₙ₋₁ uₙ₊₁ from above. It allows
arbitrary geometric growth, while the return condition alone allows
arbitrarily high intervening peaks.

A rise larger than D, where D² dominates the defect, forces the next
rise to exceed D as well. A bounded return rules out such a run. This
gives a linear envelope at the finer precision. A change of radius
then absorbs the linear factor without any uniformity in the center.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R3_H2_R5

open NumberField

/-- At arbitrarily distant centers, some bounded interval is revisited
at unbounded orders. No upper bound on the gaps is required. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (j L : ℕ), ∃ m ≥ L, ∃ B : ℝ,
    ∀ N : ℕ, ∃ n ≥ N,
      let A : ℂ := ((2 + (2 : ℝ) ^ m : ℝ) : ℂ)
      let F := fun z : ℂ => ((z - 1) * dedekindZeta K z)⁻¹
      ‖iteratedDeriv n F A / n.factorial‖ *
        ((2 : ℝ) ^ m + 3 / 2 - 1 / (j + 1 : ℝ)) ^ n ≤ B

/-- At sufficiently distant centers only the negative side of the
adjacent two by two determinants of the moduli needs control. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (j : ℕ), ∃ L : ℕ, ∀ m ≥ L,
    ∃ C : ℝ, ∀ n : ℕ,
      let A : ℂ := ((2 + (2 : ℝ) ^ m : ℝ) : ℂ)
      let F := fun z : ℂ => ((z - 1) * dedekindZeta K z)⁻¹
      let u := fun k : ℕ => ‖iteratedDeriv k F A / k.factorial‖ *
        ((2 : ℝ) ^ m + 3 / 2 - 1 / (j + 1 : ℝ)) ^ k
      u (n+1) ^ 2 - u n * u (n+2) ≤ C

/-- A large forward difference propagates, even if the preceding
coefficient vanishes. -/
lemma next_rise {a b c C D : ℝ} (ha : 0 ≤ a) (hd : 0 < D)
    (hC : C < D^2) (h : b^2 - a*c ≤ C) (hr : a + D < b) :
    b + D < c := by
  by_contra! hc
  have hprod : a*c ≤ (b-D)*(b+D) :=
    (mul_le_mul_of_nonneg_left hc ha).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  nlinarith

lemma linear_envelope (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n)
    (B C : ℝ) (hret : ∀ N : ℕ, ∃ n ≥ N, u n ≤ B)
    (hdef : ∀ n : ℕ, u (n+1)^2 - u n * u (n+2) ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, u n ≤ u 0 + n * D := by
  let D := |C| + |B| + 1
  have hd : 0 < D := by unfold D; positivity
  have hb : B < D := by unfold D; linarith [le_abs_self B, abs_nonneg C]
  have hc : C < D^2 := by
    have h : C < D := by unfold D; linarith [le_abs_self C, abs_nonneg B]
    have h1 : 1 ≤ D := by unfold D; linarith [abs_nonneg C, abs_nonneg B]
    nlinarith
  have step (k : ℕ) : u (k+1) ≤ u k + D := by
    by_contra! hk
    have run (l : ℕ) (hl : k ≤ l) : u l + D < u (l+1) := by
      induction l, hl using Nat.le_induction with
      | base => exact hk
      | succ n _ ih => exact next_rise (hu n) hd hc (hdef n) ih
    obtain ⟨n, hn, hnB⟩ := hret (k+1)
    cases n with
    | zero => omega
    | succ l => linarith [run l (by omega), hu l]
  refine ⟨D, hd, ?_⟩
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    linarith [step n]

/-- Absorb linear growth using the first two terms of the binomial expansion. -/
lemma shrink_radius (a : ℕ → ℝ) {r R D : ℝ} (hr : 0 < r) (hlt : r < R)
    (ha : 0 ≤ a 0) (hd : 0 < D)
    (h : ∀ n : ℕ, a n * R^n ≤ a 0 + n * D) :
    ∃ C : ℝ, ∀ n : ℕ, a n * r^n ≤ C := by
  let x := R / r - 1
  have hx : 0 < x := sub_pos.mpr ((one_lt_div hr).mpr hlt)
  let C := a 0 + D / x
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨C, fun n => ?_⟩
  have hpow : 1 + (n : ℝ) * x ≤ (R/r)^n := by
    simpa only [x, add_sub_cancel] using
      (one_add_mul_le_pow (show -2 ≤ x by linarith) n)
  have hcx : D ≤ C * x := by
    unfold C
    rw [add_mul, div_mul_cancel₀ _ hx.ne']
    exact le_add_of_nonneg_left (mul_nonneg ha hx.le)
  have hlin : a 0 + (n : ℝ) * D ≤ C * (1 + n * x) := by
    have h0 : a 0 ≤ C := le_add_of_nonneg_right (div_nonneg hd.le hx.le)
    nlinarith [mul_le_mul_of_nonneg_left hcx (Nat.cast_nonneg (α := ℝ) n)]
  have bound := (h n).trans (hlin.trans (mul_le_mul_of_nonneg_left hpow hc))
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hr n)] at bound
  apply le_of_mul_le_mul_right _ (pow_pos (hr.trans hlt) n)
  calc
    _ = a n * R^n * r^n := by ring
    _ ≤ C * R^n := bound

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R3.H2 := by
  intro hret hdef K _ _ j
  obtain ⟨L, hL⟩ := hdef K (j+1)
  obtain ⟨m, hm, B, hB⟩ := hret K (j+1) (max j L)
  obtain ⟨C, hC⟩ := hL m (le_trans (le_max_right _ _) hm)
  refine ⟨m, le_trans (le_max_left _ _) hm, ?_⟩
  let A : ℂ := ((2 + (2 : ℝ) ^ m : ℝ) : ℂ)
  let F := fun z : ℂ => ((z - 1) * dedekindZeta K z)⁻¹
  let a := fun k : ℕ => ‖iteratedDeriv k F A / k.factorial‖
  let rad := fun i : ℕ => (2 : ℝ)^m + 3 / 2 - 1 / (i + 1 : ℝ)
  have hr : 0 < rad j := by
    have h : 1 / ((j : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by simp)
    unfold rad
    linarith [show 0 < (2 : ℝ)^m by positivity]
  have hlt : rad j < rad (j+1) := by
    apply sub_lt_sub_left
    apply one_div_lt_one_div_of_lt (by positivity)
    push_cast
    linarith
  have hR := hr.trans hlt
  obtain ⟨D, hd, h⟩ := linear_envelope (fun n => a n * rad (j+1)^n)
    (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hR.le n)) B C hB hC
  apply shrink_radius a hr hlt (norm_nonneg _) hd
  simpa only [pow_zero, mul_one] using h

end OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R3_H2_R5
