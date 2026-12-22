import OMAStatements.S_mo_353602
import Mathlib

/-!
Proof for MathOverflow 353602 (statement filed by another account, unchanged).

Idea. Put c = 1/2 + 1/k, so the second parameter is c + 1/2, and z = (1-w)/(1+w) in (0,1).
Let b_n be the coefficients of B = 2F1(1/2, c+1/2; c; z) and a_n those of
A = 2F1(3/2, c+1/2; c; z). Then a_n = (2n+1) b_n, all coefficients are positive, and
4 (n+1) b_(n+1) = a_n (2 + 1/(c+n)). Shifting the index of the series of 2 a_n - 2 b_n = 4 n b_n
gives 2A - 2B = z * sum a_n (2 + 1/(c+n)) z^n, hence 2A - 2B is at most z (2 + 1/c) A.
The strong inequality of the question is equivalent to
A (2 z (1-z) - kappa (1+z)^2) < 2 z B with kappa = k/(1-k), and this follows because
1/c < kappa and A > 0.
-/

namespace OMA.P_mo_353602

open Nat

/-- coefficient of the Gauss series -/
noncomputable def cf (a b c : ℝ) (n : ℕ) : ℝ :=
  (n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
    ((ascPochhammer ℝ n).eval c)⁻¹

lemma series_facts (a b c z : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hz0 : 0 < z)
    (hz1 : z < 1) :
    Summable (fun n : ℕ => cf a b c n * z ^ n) ∧
      ordinaryHypergeometric a b c z = ∑' n : ℕ, cf a b c n * z ^ n := by
  have hr := ordinaryHypergeometricSeries_radius_eq_one ℝ a b c (fun kn => by
    have h0 : (0 : ℝ) ≤ kn := Nat.cast_nonneg kn
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> linarith)
  have hs := (ordinaryHypergeometricSeries ℝ a b c).summable (x := z) (by
    rw [hr, Metric.mem_eball, edist_zero_right]
    have : ‖z‖ₑ = ENNReal.ofReal z := by
      rw [← Real.enorm_of_nonneg hz0.le]
    rw [this]
    exact (ENNReal.ofReal_lt_one).2 hz1)
  simp only [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul] at hs
  refine ⟨hs, ?_⟩
  rw [ordinaryHypergeometric_eq_tsum]
  simp only [smul_eq_mul]
  rfl

lemma cf_nonneg (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (n : ℕ) :
    0 < cf a b c n := by
  unfold cf
  have h1 := ascPochhammer_pos n a ha
  have h2 := ascPochhammer_pos n b hb
  have h3 := ascPochhammer_pos n c hc
  positivity

lemma poch_three_half (n : ℕ) :
    (ascPochhammer ℝ n).eval (3 / 2 : ℝ) = (2 * n + 1) * (ascPochhammer ℝ n).eval (1 / 2 : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
    push_cast
    ring

lemma cf_three_half (b c : ℝ) (n : ℕ) :
    cf (3 / 2) b c n = (2 * n + 1) * cf (1 / 2) b c n := by
  unfold cf
  rw [poch_three_half]
  ring

lemma cf_succ (c : ℝ) (hc : 0 < c) (n : ℕ) :
    cf (1 / 2) (c + 1 / 2) c (n + 1) * ((n + 1) * (c + n)) =
      cf (1 / 2) (c + 1 / 2) c n * ((n + 1 / 2) * (c + 1 / 2 + n)) := by
  unfold cf
  have h3 := (ascPochhammer_pos n c hc).ne'
  have h4 : (n ! : ℝ) ≠ 0 := by positivity
  have h5 : c + (n : ℝ) ≠ 0 := by positivity
  rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
    Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- the key inequality `2A - 2B ≤ z (2 + 1/c) A` -/
lemma key (c z : ℝ) (hc : 0 < c) (hz0 : 0 < z) (hz1 : z < 1) :
    2 * (∑' n : ℕ, cf (3 / 2) (c + 1 / 2) c n * z ^ n) -
        2 * (∑' n : ℕ, cf (1 / 2) (c + 1 / 2) c n * z ^ n) ≤
      z * (2 + 1 / c) * (∑' n : ℕ, cf (3 / 2) (c + 1 / 2) c n * z ^ n) := by
  have hA := (series_facts (3 / 2) (c + 1 / 2) c z (by norm_num) (by positivity) hc hz0 hz1).1
  have hB := (series_facts (1 / 2) (c + 1 / 2) c z (by norm_num) (by positivity) hc hz0 hz1).1
  set fa : ℕ → ℝ := fun n => cf (3 / 2) (c + 1 / 2) c n * z ^ n with hfa
  set fb : ℕ → ℝ := fun n => cf (1 / 2) (c + 1 / 2) c n * z ^ n with hfb
  have hu : Summable (fun n => 2 * fa n - 2 * fb n) := (hA.mul_left 2).sub (hB.mul_left 2)
  have e1 : 2 * (∑' n, fa n) - 2 * (∑' n, fb n) = ∑' n, (2 * fa n - 2 * fb n) := by
    rw [(hA.mul_left 2).tsum_sub (hB.mul_left 2), tsum_mul_left, tsum_mul_left]
  have e2 : ∑' n, (2 * fa n - 2 * fb n) = ∑' n, (2 * fa (n + 1) - 2 * fb (n + 1)) := by
    rw [hu.tsum_eq_zero_add]
    simp [hfa, hfb, cf]
  have e3 : z * (2 + 1 / c) * (∑' n, fa n) = ∑' n, z * (2 + 1 / c) * fa n := by
    rw [tsum_mul_left]
  rw [e1, e2, e3]
  refine Summable.tsum_le_tsum ?_ ((summable_nat_add_iff 1).2 hu) (hA.mul_left _)
  intro n
  simp only [hfa, hfb]
  rw [cf_three_half, cf_three_half]
  have hs := cf_succ c hc n
  have hpos := cf_nonneg (1 / 2) (c + 1 / 2) c (by norm_num) (by positivity) hc n
  have hzn : 0 < z ^ n := pow_pos hz0 n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hcn : 0 < c + (n : ℝ) := by positivity
  -- cf (n+1) = cf n * (n+1/2)(c+1/2+n) / ((n+1)(c+n))
  have hval : cf (1 / 2) (c + 1 / 2) c (n + 1) =
      cf (1 / 2) (c + 1 / 2) c n * ((n + 1 / 2) * (c + 1 / 2 + n)) / ((n + 1) * (c + n)) := by
    rw [eq_div_iff (by positivity)]
    exact hs
  rw [hval]
  push_cast
  have e : 2 * ((2 * ((n : ℝ) + 1) + 1) *
        (cf (1 / 2) (c + 1 / 2) c n * ((n + 1 / 2) * (c + 1 / 2 + n)) / ((n + 1) * (c + n))) *
          z ^ (n + 1)) -
      2 * (cf (1 / 2) (c + 1 / 2) c n * ((n + 1 / 2) * (c + 1 / 2 + n)) / ((n + 1) * (c + n)) *
          z ^ (n + 1)) =
      z * (2 + 1 / (c + n)) * ((2 * n + 1) * cf (1 / 2) (c + 1 / 2) c n * z ^ n) := by
    field_simp
    ring
  rw [e]
  have hle : 1 / (c + (n : ℝ)) ≤ 1 / c := one_div_le_one_div_of_le hc (by linarith)
  have hX : 0 ≤ (2 * (n : ℝ) + 1) * cf (1 / 2) (c + 1 / 2) c n * z ^ n := by positivity
  have := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_left hle 2) hz0.le) hX
  linarith

lemma core (k z : ℝ) (hk0 : 0 < k) (hk1 : k < 1 / 5) (hz0 : 0 < z) (hz1 : z < 1) :
    ordinaryHypergeometric (3 / 2 : ℝ) (1 + 1 / k) (1 / 2 + 1 / k) z /
        ordinaryHypergeometric (1 / 2 : ℝ) (1 + 1 / k) (1 / 2 + 1 / k) z *
      ((1 + z) / 2 * (k / (k - 1) + (1 - z) / (1 + z) * (1 - (1 - z) / (1 + z)))) <
      z / (1 + z) := by
  set c : ℝ := 1 / 2 + 1 / k with hcdef
  have hc : 0 < c := by positivity
  have hb : (1 : ℝ) + 1 / k = c + 1 / 2 := by rw [hcdef]; ring
  rw [hb]
  obtain ⟨hAs, hAe⟩ :=
    series_facts (3 / 2) (c + 1 / 2) c z (by norm_num) (by positivity) hc hz0 hz1
  obtain ⟨hBs, hBe⟩ :=
    series_facts (1 / 2) (c + 1 / 2) c z (by norm_num) (by positivity) hc hz0 hz1
  have hkey := key c z hc hz0 hz1
  rw [hAe, hBe]
  set A : ℝ := ∑' n : ℕ, cf (3 / 2) (c + 1 / 2) c n * z ^ n with hAdef
  set B : ℝ := ∑' n : ℕ, cf (1 / 2) (c + 1 / 2) c n * z ^ n with hBdef
  have hA : 0 < A := by
    refine hAs.tsum_pos (fun n => ?_) 0 ?_
    · exact mul_nonneg (cf_nonneg _ _ _ (by norm_num) (by positivity) hc n).le
        (pow_pos hz0 n).le
    · exact mul_pos (cf_nonneg _ _ _ (by norm_num) (by positivity) hc 0) (pow_pos hz0 0)
  have hB : 0 < B := by
    refine hBs.tsum_pos (fun n => ?_) 0 ?_
    · exact mul_nonneg (cf_nonneg _ _ _ (by norm_num) (by positivity) hc n).le
        (pow_pos hz0 n).le
    · exact mul_pos (cf_nonneg _ _ _ (by norm_num) (by positivity) hc 0) (pow_pos hz0 0)
  set κ : ℝ := k / (1 - k) with hκdef
  set q : ℝ := 1 / c with hqdef
  have hk1' : 0 < 1 - k := by linarith
  have hκ : 0 < κ := by positivity
  have hq : q < κ := by
    have e : q = 2 * k / (k + 2) := by
      rw [hqdef, hcdef]; field_simp
    rw [e, hκdef, div_lt_div_iff₀ (by positivity) hk1']
    nlinarith
  -- the polynomial inequality
  have K : 0 < 2 * z * B - A * (2 * z * (1 - z) - κ * (1 + z) ^ 2) := by
    have t1 : 0 ≤ z * (z * (2 + q) * A - (2 * A - 2 * B)) :=
      mul_nonneg hz0.le (by linarith)
    have t2 : 0 < A * (κ - q) * z ^ 2 := by
      have := sub_pos.2 hq
      positivity
    have t3 : 0 < A * κ := by positivity
    have t4 : 0 < A * κ * z := by positivity
    nlinarith
  have e : (1 + z) / 2 * (k / (k - 1) + (1 - z) / (1 + z) * (1 - (1 - z) / (1 + z))) =
      (2 * z * (1 - z) - κ * (1 + z) ^ 2) / (2 * (1 + z)) := by
    have h1 : k - 1 ≠ 0 := by linarith
    have h2 : 1 - k ≠ 0 := hk1'.ne'
    have h3 : 1 + z ≠ 0 := by positivity
    have e' : k / (k - 1) = -κ := by
      rw [hκdef]; field_simp; ring
    rw [e']
    field_simp
    ring
  rw [e, ← sub_pos]
  have e2 : z / (1 + z) - A / B * ((2 * z * (1 - z) - κ * (1 + z) ^ 2) / (2 * (1 + z))) =
      (2 * z * B - A * (2 * z * (1 - z) - κ * (1 + z) ^ 2)) / (2 * (1 + z) * B) := by
    field_simp
  rw [e2]
  positivity

end OMA.P_mo_353602

theorem OMA.solution : type_of% @OMA.S_mo_353602.main := by
  intro w hw k hk
  obtain ⟨hw0, hw1⟩ := hw
  obtain ⟨hk0, hk1⟩ := hk
  have hz0 : 0 < (1 - w) / (1 + w) := by
    have : 0 < 1 - w := by linarith
    positivity
  have hz1 : (1 - w) / (1 + w) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hc := OMA.P_mo_353602.core k ((1 - w) / (1 + w)) hk0 hk1 hz0 hz1
  have hw' : 1 + w ≠ 0 := by positivity
  have e1 : (1 + (1 - w) / (1 + w)) / 2 = 1 / (1 + w) := by
    field_simp; ring
  have e2 : (1 - (1 - w) / (1 + w)) / (1 + (1 - w) / (1 + w)) = w := by
    field_simp; ring
  have e3 : (1 - w) / (1 + w) / (1 + (1 - w) / (1 + w)) = (1 - w) / 2 := by
    field_simp; ring
  rw [e1, e2, e3] at hc
  have h2 : OMA.S_mo_353602.h k w + 1 < (1 - w) / 2 := by
    unfold OMA.S_mo_353602.h
    linarith
  refine ⟨by linarith, h2, by linarith⟩
