import OMAReductions.R_wp_generalized_riemann_hypothesis_for_selberg_class_R1_H2_R1
import Mathlib

/-!
# The reciprocal of a Selberg class function is an absolutely convergent Dirichlet series

Only the Euler product clause is used: `F s = exp (LSeries β s)` with `LSeries β` absolutely
convergent for `1 < re s`. Let `f` be the arithmetic function `n ↦ -β n` and let
`b n = ∑' k, (f ^ k) n / k!` be its Dirichlet exponential (powers are convolution powers).

* `tsum_norm_term_convolution_le`: the sum of the norms of the terms of a convolution is at most
  the product of the two sums of norms.
* `pow_LSeries`: `f ^ k` has L-series `(LSeries f z) ^ k`, with sum of norms at most `M ^ k`,
  where `M` is the sum of the norms of the terms of `f`.
* `exp_LSeries`: the family `term (f ^ k) z n / k!` is summable on `ℕ × ℕ` (its norms are
  dominated by `M ^ k / k!`), so the two iterated sums agree. This gives the summability of the
  L-series of `b` and the value `exp (LSeries f z) = exp (-LSeries β z)`.

Hence `F z * LSeries b z = exp (LSeries β z) * exp (-LSeries β z) = 1` for `1 < re z`.
-/

namespace OMA.SelbergReciprocalSeries

/-- Norm bound for the terms of the L-series of a Dirichlet convolution: the sum of the norms
is at most the product of the two sums of norms. -/
lemma tsum_norm_term_convolution_le {f g : ℕ → ℂ} {s : ℂ}
    (hf : LSeriesSummable f s) (hg : LSeriesSummable g s) :
    ∑' n, ‖LSeries.term (LSeries.convolution f g) s n‖ ≤
      (∑' n, ‖LSeries.term f s n‖) * (∑' n, ‖LSeries.term g s n‖) := by
  have hu : Summable (fun n => ‖LSeries.term f s n‖) := Summable.norm hf
  have hv : Summable (fun n => ‖LSeries.term g s n‖) := Summable.norm hg
  have hsum : Summable (fun p : ℕ × ℕ => ‖LSeries.term f s p.1‖ * ‖LSeries.term g s p.2‖) :=
    hu.mul_of_nonneg hv (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hprod := (hu.hasSum.mul hv.hasSum hsum).tsum_fiberwise (fun p : ℕ × ℕ => p.1 * p.2)
  rw [← hprod.tsum_eq]
  refine Summable.tsum_le_tsum (fun n => ?_) (Summable.norm (hf.convolution hg)) hprod.summable
  rw [congrFun (LSeries.term_convolution' f g s) n]
  refine (norm_tsum_le_tsum_norm ?_).trans_eq ?_
  · have h := hsum.subtype ((fun p : ℕ × ℕ => p.1 * p.2) ⁻¹' {n})
    simp only [norm_mul]
    exact h
  · simp only [norm_mul]

/-- The L-series of the convolution powers of an arithmetic function. -/
lemma pow_LSeries (f : ArithmeticFunction ℂ) (z : ℂ) (hf : LSeriesSummable (fun n => f n) z)
    (k : ℕ) :
    LSeriesSummable (fun n => (f ^ k) n) z ∧
      LSeries (fun n => (f ^ k) n) z = LSeries (fun n => f n) z ^ k ∧
      ∑' n, ‖LSeries.term (fun n => (f ^ k) n) z n‖ ≤
        (∑' n, ‖LSeries.term (fun n => f n) z n‖) ^ k := by
  induction k with
  | zero =>
    have hterm : LSeries.term (fun n => (f ^ 0) n) z = fun n => if n = 1 then 1 else 0 := by
      funext n
      rw [pow_zero, ArithmeticFunction.one_eq_delta, LSeries.term_delta]
    refine ⟨?_, ?_, ?_⟩
    · rw [LSeriesSummable, hterm]
      exact (hasSum_ite_eq 1 (1 : ℂ)).summable
    · rw [LSeries, hterm, pow_zero]
      exact (hasSum_ite_eq 1 (1 : ℂ)).tsum_eq
    · rw [hterm, pow_zero]
      have h2 : (fun n : ℕ => ‖(if n = 1 then (1 : ℂ) else 0)‖) =
          fun n : ℕ => if n = 1 then (1 : ℝ) else 0 := by
        funext n
        split_ifs <;> simp
      rw [h2]
      exact (hasSum_ite_eq 1 (1 : ℝ)).tsum_eq.le
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hmul : (fun n => (f ^ (k + 1)) n) =
        LSeries.convolution (fun n => (f ^ k) n) (fun n => f n) := by
      rw [pow_succ]
      exact (ArithmeticFunction.coe_mul (f ^ k) f).symm
    refine ⟨?_, ?_, ?_⟩
    · rw [hmul]
      exact h1.convolution hf
    · rw [hmul, LSeries_convolution' h1 hf, h2, pow_succ]
    · rw [hmul, pow_succ]
      refine (tsum_norm_term_convolution_le h1 hf).trans ?_
      exact mul_le_mul_of_nonneg_right h3 (tsum_nonneg fun n => norm_nonneg _)

/-- The Dirichlet exponential: its L-series converges absolutely wherever the L-series of `f`
does, and equals the exponential of the L-series of `f`. -/
lemma exp_LSeries (f : ArithmeticFunction ℂ) (z : ℂ) (hf : LSeriesSummable (fun n => f n) z) :
    LSeriesSummable (fun n => ∑' k : ℕ, (f ^ k) n / (k.factorial : ℂ)) z ∧
      LSeries (fun n => ∑' k : ℕ, (f ^ k) n / (k.factorial : ℂ)) z =
        Complex.exp (LSeries (fun n => f n) z) := by
  have hterm : ∀ n : ℕ,
      LSeries.term (fun n => ∑' k : ℕ, (f ^ k) n / (k.factorial : ℂ)) z n =
        ∑' k : ℕ, LSeries.term (fun n => (f ^ k) n) z n / (k.factorial : ℂ) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [LSeries.term_of_ne_zero hn]
      rw [← tsum_div_const]
      exact tsum_congr fun k => div_right_comm _ _ _
  have hnorm : Summable (fun p : ℕ × ℕ =>
      ‖LSeries.term (fun n => (f ^ p.1) n) z p.2 / (p.1.factorial : ℂ)‖) := by
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun k => ?_, ?_⟩
    · show Summable (fun n => ‖LSeries.term (fun n => (f ^ k) n) z n / (k.factorial : ℂ)‖)
      have h1 : Summable (LSeries.term (fun n => (f ^ k) n) z) := (pow_LSeries f z hf k).1
      have h2 : Summable (fun n => LSeries.term (fun n => (f ^ k) n) z n / (k.factorial : ℂ)) :=
        h1.div_const _
      exact h2.norm
    · show Summable (fun k : ℕ =>
        ∑' n : ℕ, ‖LSeries.term (fun n => (f ^ k) n) z n / (k.factorial : ℂ)‖)
      have hle : ∀ k : ℕ,
          ∑' n : ℕ, ‖LSeries.term (fun n => (f ^ k) n) z n / (k.factorial : ℂ)‖ ≤
            (∑' n, ‖LSeries.term (fun n => f n) z n‖) ^ k / (k.factorial : ℝ) := by
        intro k
        simp only [norm_div, Complex.norm_natCast]
        rw [tsum_div_const]
        exact div_le_div_of_nonneg_right (pow_LSeries f z hf k).2.2 (Nat.cast_nonneg _)
      exact Summable.of_nonneg_of_le (fun k => tsum_nonneg fun n => norm_nonneg _) hle
        (Real.summable_pow_div_factorial (∑' n, ‖LSeries.term (fun n => f n) z n‖))
  have hsum : Summable (Function.uncurry fun (k n : ℕ) =>
      LSeries.term (fun n => (f ^ k) n) z n / (k.factorial : ℂ)) := Summable.of_norm hnorm
  refine ⟨?_, ?_⟩
  · rw [LSeriesSummable]
    exact (hsum.prod_symm.prod).congr (fun n => (hterm n).symm)
  · rw [LSeries, tsum_congr hterm, hsum.tsum_comm]
    have hk : ∀ k : ℕ, ∑' n : ℕ, LSeries.term (fun n => (f ^ k) n) z n / (k.factorial : ℂ) =
        LSeries (fun n => f n) z ^ k / (k.factorial : ℂ) := by
      intro k
      rw [tsum_div_const, ← (pow_LSeries f z hf k).2.1, LSeries]
    rw [tsum_congr hk, Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (LSeries (fun n => f n) z)).tsum_eq

end OMA.SelbergReciprocalSeries

theorem OMA.solution : OMA.R_wp_generalized_riemann_hypothesis_for_selberg_class_R1_H2_R1.H1 := by
  intro a F hF
  obtain ⟨β, θ, -, -, -, hβ⟩ := hF.2.2.2.2.2
  refine ⟨fun n => ∑' k : ℕ,
    ((toArithmeticFunction (fun n => -β n)) ^ k) n / (k.factorial : ℂ), fun z hz => ?_⟩
  obtain ⟨hs, hFz⟩ := hβ z (by linarith)
  have hcongr : ∀ {n : ℕ}, n ≠ 0 →
      (fun n => (toArithmeticFunction (fun n => -β n)) n) n = (-β) n := by
    intro n hn
    simp [toArithmeticFunction, hn]
  have hfs : LSeriesSummable (fun n => (toArithmeticFunction (fun n => -β n)) n) z :=
    (LSeriesSummable_congr z hcongr).mpr hs.neg
  have hL : LSeries (fun n => (toArithmeticFunction (fun n => -β n)) n) z = -LSeries β z := by
    rw [LSeries_congr hcongr z, LSeries_neg]
  obtain ⟨h1, h2⟩ := OMA.SelbergReciprocalSeries.exp_LSeries _ z hfs
  refine ⟨h1, ?_⟩
  rw [h2, hL, hFz, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
