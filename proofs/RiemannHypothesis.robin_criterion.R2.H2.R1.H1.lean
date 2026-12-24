import OMAReductions.R_RiemannHypothesis_robin_criterion_R2_H2_R1
import Mathlib

-- Proof of step H1 of reduction RiemannHypothesis.robin_criterion.R2.H2.R1
-- Credit: @lee-pedri
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7a1b5f10131167148e58866a13e9dff838ec803c/proofs/RiemannHypothesis.robin_criterion.R1.H1.R3.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7a1b5f10131167148e58866a13e9dff838ec803c/proofs/RiemannHypothesis.robin_criterion.R1.H1.R3.H2.R2.H3.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7a1b5f10131167148e58866a13e9dff838ec803c/proofs/RiemannHypothesis.lagarias_criterion.R1.H2.R1.H1.R1.H2.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7a1b5f10131167148e58866a13e9dff838ec803c/reductions/RiemannHypothesis.lagarias_criterion.R1.H2.R1.H1.R1.lean (via LTS Wiki)

section PartFinite

/-!
# Finite Robin inequality certificate for Robin criterion

Proves `OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R3.H1`:
for every natural number `n > 5040` with `log n < 74500`,
`sigma 1 n < exp eulerMascheroniConstant * n * log (log n)`.

The proof splits into two ranges:
1. For `5040 < n < 7560`, a binary-halving kernel certificate checks `10 * sigma 1 n <= 37 * n`
   using divisor-pair summation up to `86 < sqrt 7560`, combined with analytic lower bounds
   `exp eulerMascheroniConstant >= 178 / 100` and `log (log 5041) >= 214 / 100`.
2. For `7560 <= n` with `log n < 74500`, analytic `atanh` rational logarithm bounds,
   monotonicity of `H_m - log m - 1 / (2 * m)` at `m = 200`, complete multiplicativity of
   `sigma 1`, and a single-pass wheel-30 kernel certificate verify 29 colossally abundant
   tangent witnesses covering `[89 / 10, 74500]`, propagated by concavity of `log (log t)`.
-/

namespace RobinFiniteCert

open Real Finset
open scoped ArithmeticFunction.sigma

private def S : ℕ := 1000000000

private lemma S_pos_nat : 0 < S := by decide

private lemma S_pos : (0 : ℝ) < (S : ℝ) := by
  exact_mod_cast S_pos_nat

private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl

/- ### Section 1: Analytic bounds -/

private noncomputable def atanhPoly (m : ℕ) (u : ℝ) : ℝ :=
  2 * ∑ k ∈ Finset.range m, u ^ (2 * k + 1) / (2 * (k : ℝ) + 1)

private lemma atanhPoly_zero_arg (m : ℕ) : atanhPoly m 0 = 0 := by
  unfold atanhPoly
  have h : ∑ k ∈ Finset.range m, (0 : ℝ) ^ (2 * k + 1) / (2 * (k : ℝ) + 1) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    simp [zero_pow (Nat.succ_ne_zero (2 * k))]
  rw [h, mul_zero]

private lemma hasDerivAt_atanhPoly (m : ℕ) (u : ℝ) :
    HasDerivAt (atanhPoly m) (2 * ∑ k ∈ Finset.range m, u ^ (2 * k)) u := by
  unfold atanhPoly
  apply HasDerivAt.const_mul
  have hterm : ∀ k ∈ Finset.range m,
      HasDerivAt (fun x : ℝ => x ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) (u ^ (2 * k)) u := by
    intro k _
    have hpow : HasDerivAt (fun x : ℝ => x ^ (2 * k + 1)) (((2 * k + 1 : ℕ) : ℝ) * u ^ (2 * k)) u := by
      simpa using hasDerivAt_pow (2 * k + 1) u
    have hdiv := hpow.div_const (2 * (k : ℝ) + 1)
    have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have heq : ((2 * k + 1 : ℕ) : ℝ) * u ^ (2 * k) / (2 * (k : ℝ) + 1) = u ^ (2 * k) := by
      push_cast
      rw [div_eq_iff hne]
      ring
    rwa [heq] at hdiv
  simpa using HasDerivAt.fun_sum hterm

private lemma atanhPoly_deriv_eq (m : ℕ) {u : ℝ} (hu : u ^ 2 ≠ 1) :
    2 * ∑ k ∈ Finset.range m, u ^ (2 * k) = 2 * (1 - u ^ (2 * m)) / (1 - u ^ 2) := by
  have hsum : (∑ k ∈ Finset.range m, u ^ (2 * k)) * (u ^ 2 - 1) = u ^ (2 * m) - 1 := by
    have hg := geom_sum_mul (u ^ 2) m
    simpa [pow_mul] using hg
  have h1 : 1 - u ^ 2 ≠ 0 := sub_ne_zero.mpr hu.symm
  rw [eq_div_iff h1]
  linarith

private lemma atanhPoly_le_log_ratio (m : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    atanhPoly m u ≤ Real.log ((1 + u) / (1 - u)) := by
  let f : ℝ → ℝ := fun x => Real.log (1 + x) - Real.log (1 - x) - atanhPoly m x
  have hcont : ContinuousOn f (Set.Ico 0 1) := by
    intro x hx
    have h1 : 1 + x ≠ 0 := by linarith [hx.1]
    have h2 : 1 - x ≠ 0 := by linarith [hx.2]
    have hc1 : ContinuousAt (fun t : ℝ => Real.log (1 + t)) x :=
      (continuousAt_const.add continuousAt_id).log h1
    have hc2 : ContinuousAt (fun t : ℝ => Real.log (1 - t)) x :=
      (continuousAt_const.sub continuousAt_id).log h2
    have hc3 : ContinuousAt (atanhPoly m) x := (hasDerivAt_atanhPoly m x).continuousAt
    exact ((hc1.sub hc2).sub hc3).continuousWithinAt
  have hderiv : ∀ x ∈ interior (Set.Ico (0 : ℝ) 1),
      HasDerivWithinAt f (2 * x ^ (2 * m) / (1 - x ^ 2)) (interior (Set.Ico (0 : ℝ) 1)) x := by
    intro x hx
    rw [interior_Ico] at hx
    have h1 : 1 + x ≠ 0 := by linarith [hx.1]
    have h2 : 1 - x ≠ 0 := by linarith [hx.2]
    have hsq : x ^ 2 ≠ 1 := by nlinarith [hx.1, hx.2]
    have hd1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log h1
    have hd2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((-1) / (1 - x)) x := by
      simpa using ((hasDerivAt_id x).const_sub 1).log h2
    have hd3 := hasDerivAt_atanhPoly m x
    have hdf := (hd1.sub hd2).sub hd3
    have heq : 1 / (1 + x) - (-1) / (1 - x) - 2 * ∑ k ∈ Finset.range m, x ^ (2 * k) =
        2 * x ^ (2 * m) / (1 - x ^ 2) := by
      rw [atanhPoly_deriv_eq m hsq]
      have h12 : 1 - x ^ 2 ≠ 0 := sub_ne_zero.mpr hsq.symm
      field_simp [h1, h2, h12]
      ring
    rw [heq] at hdf
    exact hdf.hasDerivWithinAt
  have hnonneg : ∀ x ∈ interior (Set.Ico (0 : ℝ) 1), 0 ≤ 2 * x ^ (2 * m) / (1 - x ^ 2) := by
    intro x hx
    rw [interior_Ico] at hx
    have hx0 : 0 ≤ x := hx.1.le
    have hden : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hnum : 0 ≤ 2 * x ^ (2 * m) := by positivity
    exact div_nonneg hnum hden.le
  have hmono : MonotoneOn f (Set.Ico 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1) hcont hderiv hnonneg
  have h0u : f 0 ≤ f u := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  have hf0 : f 0 = 0 := by
    simp [f, atanhPoly_zero_arg]
  have hlog : Real.log ((1 + u) / (1 - u)) = Real.log (1 + u) - Real.log (1 - u) :=
    Real.log_div (by linarith) (by linarith)
  rw [hlog]
  dsimp [f] at h0u hf0
  linarith

private lemma log_ratio_le_atanhPoly (m : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) ≤
      atanhPoly m u + 2 * u ^ (2 * m + 1) / ((2 * (m : ℝ) + 1) * (1 - u ^ 2)) := by
  let g : ℝ → ℝ := fun x =>
    atanhPoly m x + 2 * x ^ (2 * m + 1) / ((2 * (m : ℝ) + 1) * (1 - x ^ 2)) -
      (Real.log (1 + x) - Real.log (1 - x))
  have hcont : ContinuousOn g (Set.Ico 0 1) := by
    intro x hx
    have h1 : 1 + x ≠ 0 := by linarith [hx.1]
    have h2 : 1 - x ≠ 0 := by linarith [hx.2]
    have hden : (2 * (m : ℝ) + 1) * (1 - x ^ 2) ≠ 0 := by
      have hsq : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      positivity
    have hc1 : ContinuousAt (atanhPoly m) x := (hasDerivAt_atanhPoly m x).continuousAt
    have hc2 : ContinuousAt (fun t : ℝ => 2 * t ^ (2 * m + 1) / ((2 * (m : ℝ) + 1) * (1 - t ^ 2))) x := by
      refine ContinuousAt.div ?_ ?_ hden
      · exact continuousAt_const.mul (continuousAt_id.pow _)
      · exact continuousAt_const.mul (continuousAt_const.sub (continuousAt_id.pow 2))
    have hc3 : ContinuousAt (fun t : ℝ => Real.log (1 + t)) x :=
      (continuousAt_const.add continuousAt_id).log h1
    have hc4 : ContinuousAt (fun t : ℝ => Real.log (1 - t)) x :=
      (continuousAt_const.sub continuousAt_id).log h2
    exact ((hc1.add hc2).sub (hc3.sub hc4)).continuousWithinAt
  have hderiv : ∀ x ∈ interior (Set.Ico (0 : ℝ) 1),
      HasDerivWithinAt g (4 * x ^ (2 * m + 2) / ((2 * (m : ℝ) + 1) * (1 - x ^ 2) ^ 2))
        (interior (Set.Ico (0 : ℝ) 1)) x := by
    intro x hx
    rw [interior_Ico] at hx
    have h1 : 1 + x ≠ 0 := by linarith [hx.1]
    have h2 : 1 - x ≠ 0 := by linarith [hx.2]
    have hsq : x ^ 2 ≠ 1 := by nlinarith [hx.1, hx.2]
    have h12 : 1 - x ^ 2 ≠ 0 := sub_ne_zero.mpr hsq.symm
    have hmne : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    have hden : (2 * (m : ℝ) + 1) * (1 - x ^ 2) ≠ 0 := mul_ne_zero hmne h12
    have hd1 := hasDerivAt_atanhPoly m x
    have hnum : HasDerivAt (fun t : ℝ => 2 * t ^ (2 * m + 1))
        (2 * (((2 * m + 1 : ℕ) : ℝ) * x ^ (2 * m))) x := by
      simpa using (hasDerivAt_pow (2 * m + 1) x).const_mul 2
    have hdenom : HasDerivAt (fun t : ℝ => (2 * (m : ℝ) + 1) * (1 - t ^ 2))
        ((2 * (m : ℝ) + 1) * (-(2 * x))) x := by
      have hp2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have hsub : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * x)) x := by
        simpa using hp2.const_sub 1
      exact hsub.const_mul (2 * (m : ℝ) + 1)
    have hd2 := hnum.div hdenom hden
    have hd3 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log h1
    have hd4 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((-1) / (1 - x)) x := by
      simpa using ((hasDerivAt_id x).const_sub 1).log h2
    have hdg := (hd1.add hd2).sub (hd3.sub hd4)
    have heq : 2 * ∑ k ∈ Finset.range m, x ^ (2 * k) +
        (2 * (((2 * m + 1 : ℕ) : ℝ) * x ^ (2 * m)) * ((2 * (m : ℝ) + 1) * (1 - x ^ 2)) -
          2 * x ^ (2 * m + 1) * ((2 * (m : ℝ) + 1) * -(2 * x))) /
          ((2 * (m : ℝ) + 1) * (1 - x ^ 2)) ^ 2 -
        (1 / (1 + x) - (-1) / (1 - x)) =
        4 * x ^ (2 * m + 2) / ((2 * (m : ℝ) + 1) * (1 - x ^ 2) ^ 2) := by
      rw [atanhPoly_deriv_eq m hsq]
      push_cast
      field_simp [h1, h2, h12, hmne]
      ring
    rw [heq] at hdg
    exact hdg.hasDerivWithinAt
  have hnonneg : ∀ x ∈ interior (Set.Ico (0 : ℝ) 1),
      0 ≤ 4 * x ^ (2 * m + 2) / ((2 * (m : ℝ) + 1) * (1 - x ^ 2) ^ 2) := by
    intro x hx
    rw [interior_Ico] at hx
    have hx0 : 0 ≤ x := hx.1.le
    have hden : 0 < (2 * (m : ℝ) + 1) * (1 - x ^ 2) ^ 2 := by
      have hsq : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      positivity
    have hnum : 0 ≤ 4 * x ^ (2 * m + 2) := by positivity
    exact div_nonneg hnum hden.le
  have hmono : MonotoneOn g (Set.Ico 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1) hcont hderiv hnonneg
  have h0u : g 0 ≤ g u := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  have hg0 : g 0 = 0 := by
    simp [g, atanhPoly_zero_arg, zero_pow (Nat.succ_ne_zero (2 * m))]
  have hlog : Real.log ((1 + u) / (1 - u)) = Real.log (1 + u) - Real.log (1 - u) :=
    Real.log_div (by linarith) (by linarith)
  rw [hlog]
  dsimp [g] at h0u hg0
  linarith

private lemma log_one_add_ge_poly2 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  let f : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2)
  have hcont : ContinuousOn f (Set.Ici 0) := by
    intro t ht
    have h1 : 1 + t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have hc1 : ContinuousAt (fun y : ℝ => Real.log (1 + y)) t :=
      (continuousAt_const.add continuousAt_id).log h1
    have hc2 : ContinuousAt (fun y : ℝ => y - y ^ 2 / 2) t := by fun_prop
    exact (hc1.sub hc2).continuousWithinAt
  have hderiv : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt f (t ^ 2 / (1 + t)) (interior (Set.Ici (0 : ℝ))) t := by
    intro t ht
    rw [interior_Ici] at ht
    have h1 : 1 + t ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
    have hd1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log h1
    have hp2_raw := (hasDerivAt_pow 2 t).div_const 2
    have hp2_eq : ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 = t := by norm_num
    have hp2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) t t := by rwa [hp2_eq] at hp2_raw
    have hd2 : HasDerivAt (fun y : ℝ => y - y ^ 2 / 2) (1 - t) t :=
      (hasDerivAt_id t).sub hp2
    have hdf := hd1.sub hd2
    have heq : 1 / (1 + t) - (1 - t) = t ^ 2 / (1 + t) := by
      field_simp [h1]; ring
    rw [heq] at hdf
    exact hdf.hasDerivWithinAt
  have hnonneg : ∀ t ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ t ^ 2 / (1 + t) := by
    intro t ht
    rw [interior_Ici] at ht
    have h1 : 0 < 1 + t := by linarith [Set.mem_Ioi.mp ht]
    positivity
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont hderiv hnonneg
  have h0x : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  have hf0 : f 0 = 0 := by norm_num [f]
  dsimp [f] at h0x hf0
  linarith

private lemma log_one_add_le_poly3 {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  let g : ℝ → ℝ := fun t => (t - t ^ 2 / 2 + t ^ 3 / 3) - Real.log (1 + t)
  have hcont : ContinuousOn g (Set.Ici 0) := by
    intro t ht
    have h1 : 1 + t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have hc1 : ContinuousAt (fun y : ℝ => y - y ^ 2 / 2 + y ^ 3 / 3) t := by fun_prop
    have hc2 : ContinuousAt (fun y : ℝ => Real.log (1 + y)) t :=
      (continuousAt_const.add continuousAt_id).log h1
    exact (hc1.sub hc2).continuousWithinAt
  have hderiv : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt g (t ^ 3 / (1 + t)) (interior (Set.Ici (0 : ℝ))) t := by
    intro t ht
    rw [interior_Ici] at ht
    have h1 : 1 + t ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
    have hp2_raw := (hasDerivAt_pow 2 t).div_const 2
    have hp2_eq : ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 = t := by norm_num
    have hp2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) t t := by rwa [hp2_eq] at hp2_raw
    have hp3_raw := (hasDerivAt_pow 3 t).div_const 3
    have hp3_eq : ((3 : ℕ) : ℝ) * t ^ (3 - 1) / 3 = t ^ 2 := by norm_num
    have hp3 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (t ^ 2) t := by rwa [hp3_eq] at hp3_raw
    have hd1 : HasDerivAt (fun y : ℝ => y - y ^ 2 / 2 + y ^ 3 / 3) (1 - t + t ^ 2) t :=
      ((hasDerivAt_id t).sub hp2).add hp3
    have hd2 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log h1
    have hdg := hd1.sub hd2
    have heq : 1 - t + t ^ 2 - 1 / (1 + t) = t ^ 3 / (1 + t) := by
      field_simp [h1]; ring
    rw [heq] at hdg
    exact hdg.hasDerivWithinAt
  have hnonneg : ∀ t ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ t ^ 3 / (1 + t) := by
    intro t ht
    rw [interior_Ici] at ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    positivity
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont hderiv hnonneg
  have h0x : g 0 ≤ g x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  have hg0 : g 0 = 0 := by norm_num [g]
  dsimp [g] at h0x hg0
  linarith

private lemma harmonic_sub_log_sub_half_le_gamma (n : ℕ) :
    (harmonic (n + 1) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) - 1 / (2 * ((n + 1 : ℕ) : ℝ)) ≤
      Real.eulerMascheroniConstant := by
  let v : ℕ → ℝ := fun k =>
    (harmonic (k + 1) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) - 1 / (2 * ((k + 1 : ℕ) : ℝ))
  have hv_mono : Monotone v := by
    refine monotone_nat_of_le_succ fun k => ?_
    dsimp [v]
    have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have h3 : (0 : ℝ) < 2 * (k : ℝ) + 3 := by positivity
    let u : ℝ := 1 / (2 * (k : ℝ) + 3)
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u < 1 := by
      dsimp [u]
      rw [div_lt_one h3]
      linarith
    have hbound := log_ratio_le_atanhPoly 0 hu0 hu1
    simp only [atanhPoly, Finset.range_zero, Finset.sum_empty, mul_zero, zero_add,
      Nat.cast_zero, pow_one] at hbound
    have h1u : 1 + u = (2 * ((k : ℝ) + 2)) / (2 * (k : ℝ) + 3) := by
      dsimp [u]; field_simp [h3.ne']; ring
    have h1mu : 1 - u = (2 * ((k : ℝ) + 1)) / (2 * (k : ℝ) + 3) := by
      dsimp [u]; field_simp [h3.ne']; ring
    have hrat : (1 + u) / (1 - u) = ((k : ℝ) + 2) / ((k : ℝ) + 1) := by
      rw [h1u, h1mu]
      field_simp [h1.ne', h3.ne']
    have h1mu2 : 1 - u ^ 2 = (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) / (2 * (k : ℝ) + 3) ^ 2 := by
      have hsq : 1 - u ^ 2 = (1 + u) * (1 - u) := by ring
      rw [hsq, h1u, h1mu]
      field_simp [h3.ne']
      ring
    have hrhs : 2 * u / (1 * (1 - u ^ 2)) =
        1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 2)) := by
      rw [h1mu2]
      dsimp [u]
      field_simp [h1.ne', h2.ne', h3.ne']
      ring
    rw [hrat, hrhs] at hbound
    rw [harmonic_succ (k + 1)]
    push_cast
    have hlogdiv : Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) =
        Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1) :=
      Real.log_div h2.ne' h1.ne'
    have hk2 : ((k : ℝ) + 1 + 1) = (k : ℝ) + 2 := by ring
    rw [hk2]
    have hstep : ((k : ℝ) + 2)⁻¹ - 1 / (2 * ((k : ℝ) + 2)) + 1 / (2 * ((k : ℝ) + 1)) =
        1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 2)) := by
      field_simp [h1.ne', h2.ne']
      ring
    linarith [hbound, hlogdiv, hstep]
  have hv_tendsto : Filter.Tendsto v Filter.atTop (nhds Real.eulerMascheroniConstant) := by
    have ht1 : Filter.Tendsto (fun k : ℕ => (harmonic (k + 1) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ))
        Filter.atTop (nhds Real.eulerMascheroniConstant) :=
      Real.tendsto_harmonic_sub_log.comp (Filter.tendsto_add_atTop_nat 1)
    have ht2 : Filter.Tendsto (fun k : ℕ => 1 / (2 * ((k + 1 : ℕ) : ℝ))) Filter.atTop (nhds 0) := by
      have hnat : Filter.Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)
      have hmul : Filter.Tendsto (fun k : ℕ => 2 * ((k + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num) hnat
      have hfun : (fun k : ℕ => 1 / (2 * ((k + 1 : ℕ) : ℝ))) =
          (fun r : ℝ => r⁻¹) ∘ (fun k : ℕ => 2 * ((k + 1 : ℕ) : ℝ)) := by
        ext k; simp [one_div]
      rw [hfun]
      exact tendsto_inv_atTop_zero.comp hmul
    simpa [v] using ht1.sub ht2
  exact hv_mono.ge_of_tendsto hv_tendsto n

private lemma log_log_linear_bound {L R C D γ t : ℝ}
    (hL : 1 < L) (htL : L ≤ t) (htR : t ≤ R)
    (hL_ok : C + L / D < γ + Real.log (Real.log L))
    (hR_ok : C + R / D < γ + Real.log (Real.log R)) :
    C + t / D < γ + Real.log (Real.log t) := by
  rcases eq_or_lt_of_le (htL.trans htR) with rfl | hLR
  · have hteq : t = L := le_antisymm htR htL
    simpa [hteq] using hL_ok
  · have hdiff : 0 < R - L := sub_pos.mpr hLR
    let a : ℝ := (R - t) / (R - L)
    let b : ℝ := (t - L) / (R - L)
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr htR) hdiff.le
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr htL) hdiff.le
    have hab : a + b = 1 := by
      dsimp [a, b]
      field_simp [hdiff.ne']
      ring
    have ht_eq : a * L + b * R = t := by
      dsimp [a, b]
      field_simp [hdiff.ne']
      ring
    have hL0 : (0 : ℝ) < L := by linarith
    have hR0 : (0 : ℝ) < R := by linarith
    have hlogL : 0 < Real.log L := Real.log_pos hL
    have hlogR : 0 < Real.log R := Real.log_pos (hL.trans hLR)
    have hc1 : a * Real.log L + b * Real.log R ≤ Real.log t := by
      have h := strictConcaveOn_log_Ioi.concaveOn.2 hL0 hR0 ha hb hab
      simpa [smul_eq_mul, ht_eq] using h
    have hcomb_pos : 0 < a * Real.log L + b * Real.log R := by
      rcases eq_or_lt_of_le ha with ha0 | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [← ha0, hb1]
        linarith
      · nlinarith
    have hc2 : a * Real.log (Real.log L) + b * Real.log (Real.log R) ≤
        Real.log (a * Real.log L + b * Real.log R) := by
      have h := strictConcaveOn_log_Ioi.concaveOn.2 hlogL hlogR ha hb hab
      simpa [smul_eq_mul] using h
    have hc3 : Real.log (a * Real.log L + b * Real.log R) ≤ Real.log (Real.log t) :=
      Real.log_le_log hcomb_pos hc1
    have hlin : C + t / D = a * (C + L / D) + b * (C + R / D) := by
      have h1 : a * (C + L / D) + b * (C + R / D) = (a + b) * C + (a * L + b * R) / D := by
        ring
      rw [h1, hab, one_mul, ht_eq]
    have hstrict : a * (C + L / D) + b * (C + R / D) <
        a * (γ + Real.log (Real.log L)) + b * (γ + Real.log (Real.log R)) := by
      rcases eq_or_lt_of_le ha with ha0 | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [← ha0, hb1]
        linarith
      · have h1 := mul_lt_mul_of_pos_left hL_ok ha_pos
        have h2 := mul_le_mul_of_nonneg_left hR_ok.le hb
        linarith
    have hrhs : a * (γ + Real.log (Real.log L)) + b * (γ + Real.log (Real.log R)) =
        γ + (a * Real.log (Real.log L) + b * Real.log (Real.log R)) := by
      calc a * (γ + Real.log (Real.log L)) + b * (γ + Real.log (Real.log R))
          = (a + b) * γ + (a * Real.log (Real.log L) + b * Real.log (Real.log R)) := by ring
        _ = γ + (a * Real.log (Real.log L) + b * Real.log (Real.log R)) := by rw [hab, one_mul]
    linarith

/- ### Section 2: Computable natural-number bounds -/

private lemma nat_div_cast_le (x d : ℕ) (hd : 0 < d) :
    ((x / d : ℕ) : ℝ) ≤ (x : ℝ) / (d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [le_div_iff₀ hdR]
  exact_mod_cast Nat.div_mul_le_self x d

private lemma div_le_nat_div_add_one (x d : ℕ) (hd : 0 < d) :
    (x : ℝ) / (d : ℝ) ≤ ((x / d + 1 : ℕ) : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [div_le_iff₀ hdR]
  have hlt : x < (x / d + 1) * d := by
    have h1 := Nat.lt_div_mul_add hd (a := x)
    linarith [Nat.add_mul (x / d) 1 d]
  exact_mod_cast hlt.le

private def logFracLoAux (num den : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      let e := Nat.add (Nat.mul 2 k) 1
      Nat.add (logFracLoAux num den k)
        (Nat.div (Nat.mul (Nat.mul 2 S) (Nat.pow num e)) (Nat.mul e (Nat.pow den e)))

private def logFracLo (a b m : ℕ) : ℕ :=
  logFracLoAux (Nat.sub a b) (Nat.add a b) m

private lemma logFracLoAux_le (num den m : ℕ) (hden : 0 < den) :
    ((logFracLoAux num den m : ℕ) : ℝ) / (S : ℝ) ≤
      atanhPoly m ((num : ℝ) / (den : ℝ)) := by
  induction m with
  | zero =>
      simp [logFracLoAux, atanhPoly]
  | succ k ih =>
      unfold logFracLoAux atanhPoly
      change (((logFracLoAux num den k +
        (2 * S * num ^ (2 * k + 1)) / ((2 * k + 1) * den ^ (2 * k + 1)) : ℕ) : ℝ) / (S : ℝ)) ≤ _
      rw [Nat.cast_add, add_div, Finset.sum_range_succ, mul_add]
      have hterm : (((2 * S * num ^ (2 * k + 1)) / ((2 * k + 1) * den ^ (2 * k + 1)) : ℕ) : ℝ) / (S : ℝ) ≤
          2 * (((num : ℝ) / (den : ℝ)) ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) := by
        have hd_pos : 0 < (2 * k + 1) * den ^ (2 * k + 1) := by positivity
        have h1 := nat_div_cast_le (2 * S * num ^ (2 * k + 1)) ((2 * k + 1) * den ^ (2 * k + 1)) hd_pos
        have h2 := div_le_div_of_nonneg_right h1 S_pos.le
        refine h2.trans_eq ?_
        have hS : (S : ℝ) ≠ 0 := S_pos.ne'
        have hdenr : (den : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
        have hk : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
        push_cast
        rw [div_pow]
        field_simp [hS, hdenr, hk]
      have ih1 : ((logFracLoAux num den k : ℕ) : ℝ) / (S : ℝ) ≤
          2 * ∑ i ∈ Finset.range k, ((num : ℝ) / (den : ℝ)) ^ (2 * i + 1) / (2 * (i : ℝ) + 1) := ih
      linarith

private lemma logFracLo_le (a b m : ℕ) (hb : 0 < b) (hba : b ≤ a) :
    ((logFracLo a b m : ℕ) : ℝ) / (S : ℝ) ≤ Real.log ((a : ℝ) / (b : ℝ)) := by
  unfold logFracLo
  have hden : 0 < a + b := by omega
  have h1 := logFracLoAux_le (a - b) (a + b) m hden
  have ha : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (lt_of_lt_of_le hb hba)
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hsub : ((a - b : ℕ) : ℝ) = (a : ℝ) - (b : ℝ) := Nat.cast_sub hba
  have hadd : ((a + b : ℕ) : ℝ) = (a : ℝ) + (b : ℝ) := by push_cast; rfl
  let u : ℝ := ((a - b : ℕ) : ℝ) / ((a + b : ℕ) : ℝ)
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u < 1 := by
    dsimp [u]
    rw [hsub, hadd, div_lt_one (by linarith)]
    linarith
  have h2 := atanhPoly_le_log_ratio m hu0 hu1
  have hrat : (1 + u) / (1 - u) = (a : ℝ) / (b : ℝ) := by
    dsimp [u]
    rw [hsub, hadd]
    have hab : (a : ℝ) + (b : ℝ) ≠ 0 := by linarith
    field_simp [hab, hbR.ne']
    ring
  rw [hrat] at h2
  exact h1.trans h2

private def logFracHiAux (num den : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      let e := Nat.add (Nat.mul 2 k) 1
      Nat.add (logFracHiAux num den k)
        (Nat.add (Nat.div (Nat.mul (Nat.mul 2 S) (Nat.pow num e)) (Nat.mul e (Nat.pow den e))) 1)

private def logFracHi (a b m : ℕ) : ℕ :=
  let num := Nat.sub a b
  let den := Nat.add a b
  let e1 := Nat.add (Nat.mul 2 m) 1
  let e2 := Nat.sub (Nat.mul 2 m) 1
  Nat.add (logFracHiAux num den m)
    (Nat.add (Nat.div (Nat.mul S (Nat.pow num e1))
      (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 e1) a) b) (Nat.pow den e2))) 1)

private lemma atanhPoly_le_logFracHiAux (num den m : ℕ) (hden : 0 < den) :
    atanhPoly m ((num : ℝ) / (den : ℝ)) ≤
      ((logFracHiAux num den m : ℕ) : ℝ) / (S : ℝ) := by
  induction m with
  | zero =>
      simp [logFracHiAux, atanhPoly]
  | succ k ih =>
      unfold logFracHiAux atanhPoly
      change _ ≤ (((logFracHiAux num den k +
        ((2 * S * num ^ (2 * k + 1)) / ((2 * k + 1) * den ^ (2 * k + 1)) + 1) : ℕ) : ℝ) / (S : ℝ))
      rw [Nat.cast_add, add_div, Finset.sum_range_succ, mul_add]
      have hterm : 2 * (((num : ℝ) / (den : ℝ)) ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) ≤
          (((2 * S * num ^ (2 * k + 1)) / ((2 * k + 1) * den ^ (2 * k + 1)) + 1 : ℕ) : ℝ) / (S : ℝ) := by
        have hd_pos : 0 < (2 * k + 1) * den ^ (2 * k + 1) := by positivity
        have h1 := div_le_nat_div_add_one (2 * S * num ^ (2 * k + 1)) ((2 * k + 1) * den ^ (2 * k + 1)) hd_pos
        have h2 := div_le_div_of_nonneg_right h1 S_pos.le
        refine le_trans ?_ h2
        apply le_of_eq
        have hS : (S : ℝ) ≠ 0 := S_pos.ne'
        have hdenr : (den : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
        have hk : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
        push_cast
        rw [div_pow]
        field_simp [hS, hdenr, hk]
      have ih1 : 2 * ∑ i ∈ Finset.range k, ((num : ℝ) / (den : ℝ)) ^ (2 * i + 1) / (2 * (i : ℝ) + 1) ≤
          ((logFracHiAux num den k : ℕ) : ℝ) / (S : ℝ) := ih
      linarith

private lemma log_le_logFracHi (a b m : ℕ) (hb : 0 < b) (hba : b ≤ a) (hm : 1 ≤ m) :
    Real.log ((a : ℝ) / (b : ℝ)) ≤ ((logFracHi a b m : ℕ) : ℝ) / (S : ℝ) := by
  unfold logFracHi
  change Real.log ((a : ℝ) / (b : ℝ)) ≤
    (((logFracHiAux (a - b) (a + b) m +
      ((S * (a - b) ^ (2 * m + 1)) / (2 * (2 * m + 1) * a * b * (a + b) ^ (2 * m - 1)) + 1) : ℕ) : ℝ) / (S : ℝ))
  have hden : 0 < a + b := by omega
  have ha_nat : 0 < a := lt_of_lt_of_le hb hba
  have ha : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_nat
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hsub : ((a - b : ℕ) : ℝ) = (a : ℝ) - (b : ℝ) := Nat.cast_sub hba
  have hadd : ((a + b : ℕ) : ℝ) = (a : ℝ) + (b : ℝ) := by push_cast; rfl
  let u : ℝ := ((a - b : ℕ) : ℝ) / ((a + b : ℕ) : ℝ)
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u < 1 := by
    dsimp [u]
    rw [hsub, hadd, div_lt_one (by linarith)]
    linarith
  have h1 := log_ratio_le_atanhPoly m hu0 hu1
  have hrat : (1 + u) / (1 - u) = (a : ℝ) / (b : ℝ) := by
    dsimp [u]
    rw [hsub, hadd]
    have hab : (a : ℝ) + (b : ℝ) ≠ 0 := by linarith
    field_simp [hab, hbR.ne']
    ring
  rw [hrat] at h1
  have h2 := atanhPoly_le_logFracHiAux (a - b) (a + b) m hden
  have hrem : 2 * u ^ (2 * m + 1) / ((2 * (m : ℝ) + 1) * (1 - u ^ 2)) ≤
      (((S * (a - b) ^ (2 * m + 1)) / (2 * (2 * m + 1) * a * b * (a + b) ^ (2 * m - 1)) + 1 : ℕ) : ℝ) / (S : ℝ) := by
    have hd_pos : 0 < 2 * (2 * m + 1) * a * b * (a + b) ^ (2 * m - 1) := by positivity
    have h3 := div_le_nat_div_add_one (S * (a - b) ^ (2 * m + 1))
      (2 * (2 * m + 1) * a * b * (a + b) ^ (2 * m - 1)) hd_pos
    have h4 := div_le_div_of_nonneg_right h3 S_pos.le
    refine le_trans ?_ h4
    apply le_of_eq
    have hS : (S : ℝ) ≠ 0 := S_pos.ne'
    have hdenr : ((a + b : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
    have hmr : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    have hpow_eq : ((a + b : ℕ) : ℝ) ^ (2 * m + 1) =
        ((a + b : ℕ) : ℝ) ^ (2 * m - 1) * ((a + b : ℕ) : ℝ) ^ 2 := by
      rw [← pow_add]
      congr 1
      omega
    have h1u_eq : 1 - u ^ 2 = 4 * (a : ℝ) * (b : ℝ) / ((a + b : ℕ) : ℝ) ^ 2 := by
      dsimp [u]
      rw [hsub, hadd]
      have hab : (a : ℝ) + (b : ℝ) ≠ 0 := by linarith
      field_simp [hab]
      ring
    dsimp [u]
    rw [h1u_eq, div_pow, hpow_eq]
    push_cast
    field_simp [hS, hdenr, hmr, ha.ne', hbR.ne']
    ring
  rw [Nat.cast_add, add_div]
  linarith

private def log2Lo : ℕ := 693147177
private def log2Hi : ℕ := 693147188
private def gammaLo : ℕ := 577213429

private lemma log2Lo_eq : log2Lo = logFracLo 2 1 10 := by decide +kernel
private lemma log2Hi_eq : log2Hi = logFracHi 2 1 10 := by decide +kernel

private lemma log2Lo_le : (log2Lo : ℝ) / (S : ℝ) ≤ Real.log 2 := by
  rw [log2Lo_eq]
  simpa using logFracLo_le 2 1 10 (by decide) (by decide)

private lemma log2_le_log2Hi : Real.log 2 ≤ (log2Hi : ℝ) / (S : ℝ) := by
  rw [log2Hi_eq]
  simpa using log_le_logFracHi 2 1 10 (by decide) (by decide) (by decide)

private def harmonicLoAux : ℕ → ℕ
  | 0 => 0
  | k + 1 => Nat.add (harmonicLoAux k) (Nat.div S (Nat.add k 1))

private lemma harmonicLoAux_le (n : ℕ) :
    ((harmonicLoAux n : ℕ) : ℝ) / (S : ℝ) ≤ (harmonic n : ℝ) := by
  induction n with
  | zero =>
      simp [harmonicLoAux, harmonic_zero]
  | succ k ih =>
      unfold harmonicLoAux
      change (((harmonicLoAux k + S / (k + 1) : ℕ) : ℝ) / (S : ℝ)) ≤ _
      rw [Nat.cast_add, add_div, harmonic_succ]
      push_cast
      have hterm : ((S / (k + 1) : ℕ) : ℝ) / (S : ℝ) ≤ ((k : ℝ) + 1)⁻¹ := by
        have h1 := nat_div_cast_le S (k + 1) (Nat.succ_pos k)
        have h2 := div_le_div_of_nonneg_right h1 S_pos.le
        refine h2.trans_eq ?_
        have hS : (S : ℝ) ≠ 0 := S_pos.ne'
        have hk : (k : ℝ) + 1 ≠ 0 := by positivity
        push_cast
        field_simp [hS, hk]
      linarith

private lemma gammaLo_le : (gammaLo : ℝ) / (S : ℝ) ≤ Real.eulerMascheroniConstant := by
  have h1 := harmonic_sub_log_sub_half_le_gamma 199
  have h2 := harmonicLoAux_le 200
  have hlog200 : Real.log (200 : ℝ) = 7 * Real.log 2 + Real.log ((25 : ℝ) / (16 : ℝ)) := by
    have hmul : (200 : ℝ) = (2 : ℝ) ^ (7 : ℕ) * ((25 : ℝ) / 16) := by norm_num
    rw [hmul, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  have h25 : Real.log ((25 : ℝ) / (16 : ℝ)) ≤ ((logFracHi 25 16 10 : ℕ) : ℝ) / (S : ℝ) :=
    log_le_logFracHi 25 16 10 (by decide) (by decide) (by decide)
  have h200_le : Real.log (200 : ℝ) ≤ ((7 * log2Hi + logFracHi 25 16 10 : ℕ) : ℝ) / (S : ℝ) := by
    rw [hlog200]
    push_cast
    rw [add_div, mul_div_assoc]
    linarith [log2_le_log2Hi, h25]
  have h400 : (1 : ℝ) / (2 * (200 : ℝ)) = ((S / 400 : ℕ) : ℝ) / (S : ℝ) := by
    have hdiv : S / 400 = 2500000 := by decide
    rw [hdiv]
    norm_num [S]
  have hnum : gammaLo + (7 * log2Hi + logFracHi 25 16 10) + S / 400 = harmonicLoAux 200 := by
    decide +kernel
  have hnumR : (gammaLo : ℝ) / (S : ℝ) =
      ((harmonicLoAux 200 : ℕ) : ℝ) / (S : ℝ) -
      ((7 * log2Hi + logFracHi 25 16 10 : ℕ) : ℝ) / (S : ℝ) -
      ((S / 400 : ℕ) : ℝ) / (S : ℝ) := by
    have hcast : (gammaLo : ℝ) + ((7 * log2Hi + logFracHi 25 16 10 : ℕ) : ℝ) +
        ((S / 400 : ℕ) : ℝ) = ((harmonicLoAux 200 : ℕ) : ℝ) := by
      exact_mod_cast hnum
    have hS : (S : ℝ) ≠ 0 := S_pos.ne'
    field_simp [hS]
    linarith
  have h200eq : ((199 + 1 : ℕ) : ℝ) = (200 : ℝ) := by norm_num
  have h1c : (harmonic 200 : ℝ) - Real.log (200 : ℝ) - 1 / (2 * (200 : ℝ)) ≤
      Real.eulerMascheroniConstant := by
    rw [h200eq] at h1
    exact h1
  linarith

private def anchorLo : ℕ → ℕ
  | 0 => 0
  | 1 => 60624620
  | 2 => 117783033
  | 3 => 171850255
  | 4 => 223143549
  | 5 => 271933714
  | 6 => 318453729
  | 7 => 362905490
  | 8 => 405465106
  | 9 => 446287098
  | 10 => 485507813
  | 11 => 523248139
  | 12 => 559615785
  | 13 => 594707104
  | 14 => 628608656
  | 15 => 661398477
  | _ => 0

private lemma anchorLo_le (j : ℕ) (hj : j < 16) :
    ((anchorLo j : ℕ) : ℝ) / (S : ℝ) ≤ Real.log (((16 + j : ℕ) : ℝ) / (16 : ℝ)) := by
  have heq : anchorLo j = logFracLo (16 + j) 16 8 := by
    interval_cases j <;> decide +kernel
  rw [heq]
  exact logFracLo_le (16 + j) 16 8 (by decide) (by omega)

private def log2Fast (n : ℕ) : ℕ :=
  let p1 := if Nat.ble 65536 n then (Nat.div n 65536, 16) else (n, 0)
  let p2 := if Nat.ble 256 p1.1 then (Nat.div p1.1 256, Nat.add p1.2 8) else p1
  let p3 := if Nat.ble 16 p2.1 then (Nat.div p2.1 16, Nat.add p2.2 4) else p2
  let p4 := if Nat.ble 4 p3.1 then (Nat.div p3.1 4, Nat.add p3.2 2) else p3
  if Nat.ble 2 p4.1 then Nat.add p4.2 1 else p4.2

private lemma log2Step {n x k p : ℕ}
    (hx1 : 1 ≤ x) (hx2 : x < 2 ^ (2 * p))
    (hlo : 2 ^ k * x ≤ n) (hhi : n < 2 ^ k * (x + 1)) :
    let q := if Nat.ble (2 ^ p) x then (Nat.div x (2 ^ p), Nat.add k p) else (x, k)
    1 ≤ q.1 ∧ q.1 < 2 ^ p ∧ 2 ^ q.2 * q.1 ≤ n ∧ n < 2 ^ q.2 * (q.1 + 1) := by
  dsimp only
  split_ifs with h
  · have hle : 2 ^ p ≤ x := Nat.ble_eq.mp h
    have hp : 0 < 2 ^ p := by positivity
    have hq1 : 1 ≤ x / 2 ^ p := (Nat.le_div_iff_mul_le hp).mpr (by simpa using hle)
    have hq2 : x / 2 ^ p < 2 ^ p := by
      rw [Nat.div_lt_iff_lt_mul hp, ← pow_add, ← two_mul]
      exact hx2
    have hdiv_le : 2 ^ p * (x / 2 ^ p) ≤ x := by
      simpa [mul_comm] using Nat.div_mul_le_self x (2 ^ p)
    have hlt_div : x < 2 ^ p * (x / 2 ^ p + 1) := by
      have h1 := Nat.lt_div_mul_add hp (a := x)
      nlinarith
    have hlo1 : 2 ^ (k + p) * (x / 2 ^ p) ≤ n := by
      calc 2 ^ (k + p) * (x / 2 ^ p)
          = 2 ^ k * (2 ^ p * (x / 2 ^ p)) := by rw [pow_add, mul_assoc]
        _ ≤ 2 ^ k * x := Nat.mul_le_mul_left _ hdiv_le
        _ ≤ n := hlo
    have hhi1 : n < 2 ^ (k + p) * (x / 2 ^ p + 1) := by
      calc n < 2 ^ k * (x + 1) := hhi
        _ ≤ 2 ^ k * (2 ^ p * (x / 2 ^ p + 1)) := Nat.mul_le_mul_left _ hlt_div
        _ = 2 ^ (k + p) * (x / 2 ^ p + 1) := by rw [pow_add, mul_assoc]
    exact ⟨hq1, hq2, hlo1, hhi1⟩
  · have hlt : x < 2 ^ p := by
      by_contra hge
      exact h (Nat.ble_eq.mpr (Nat.le_of_not_lt hge))
    exact ⟨hx1, hlt, hlo, hhi⟩

private lemma log2Fast_spec {n : ℕ} (h1 : 1 ≤ n) (h2 : n < 2 ^ 32) :
    2 ^ log2Fast n ≤ n ∧ n < 2 ^ (log2Fast n + 1) := by
  unfold log2Fast
  have s1 := log2Step (n := n) (x := n) (k := 0) (p := 16) h1 (by simpa using h2)
    (by simp) (by simp)
  dsimp only at s1
  set p1 := if Nat.ble 65536 n then (Nat.div n 65536, 16) else (n, 0)
  have s1a : 1 ≤ p1.1 ∧ p1.1 < 2 ^ 16 ∧ 2 ^ p1.2 * p1.1 ≤ n ∧ n < 2 ^ p1.2 * (p1.1 + 1) := by
    simpa [p1] using s1
  have s2 := log2Step (n := n) (x := p1.1) (k := p1.2) (p := 8) s1a.1 s1a.2.1 s1a.2.2.1 s1a.2.2.2
  dsimp only at s2
  set p2 := if Nat.ble 256 p1.1 then (Nat.div p1.1 256, Nat.add p1.2 8) else p1
  have s2a : 1 ≤ p2.1 ∧ p2.1 < 2 ^ 8 ∧ 2 ^ p2.2 * p2.1 ≤ n ∧ n < 2 ^ p2.2 * (p2.1 + 1) := by
    simpa [p2] using s2
  have s3 := log2Step (n := n) (x := p2.1) (k := p2.2) (p := 4) s2a.1 s2a.2.1 s2a.2.2.1 s2a.2.2.2
  dsimp only at s3
  set p3 := if Nat.ble 16 p2.1 then (Nat.div p2.1 16, Nat.add p2.2 4) else p2
  have s3a : 1 ≤ p3.1 ∧ p3.1 < 2 ^ 4 ∧ 2 ^ p3.2 * p3.1 ≤ n ∧ n < 2 ^ p3.2 * (p3.1 + 1) := by
    simpa [p3] using s3
  have s4 := log2Step (n := n) (x := p3.1) (k := p3.2) (p := 2) s3a.1 s3a.2.1 s3a.2.2.1 s3a.2.2.2
  dsimp only at s4
  set p4 := if Nat.ble 4 p3.1 then (Nat.div p3.1 4, Nat.add p3.2 2) else p3
  have s4a : 1 ≤ p4.1 ∧ p4.1 < 2 ^ 2 ∧ 2 ^ p4.2 * p4.1 ≤ n ∧ n < 2 ^ p4.2 * (p4.1 + 1) := by
    simpa [p4] using s4
  have s5 := log2Step (n := n) (x := p4.1) (k := p4.2) (p := 1) s4a.1 s4a.2.1 s4a.2.2.1 s4a.2.2.2
  dsimp only at s5
  change 1 ≤ (if Nat.ble 2 p4.1 = true then (p4.1 / 2, p4.2 + 1) else (p4.1, p4.2)).1 ∧
    (if Nat.ble 2 p4.1 = true then (p4.1 / 2, p4.2 + 1) else (p4.1, p4.2)).1 < 2 ∧
    2 ^ (if Nat.ble 2 p4.1 = true then (p4.1 / 2, p4.2 + 1) else (p4.1, p4.2)).2 *
      (if Nat.ble 2 p4.1 = true then (p4.1 / 2, p4.2 + 1) else (p4.1, p4.2)).1 ≤ n ∧
    n < 2 ^ (if Nat.ble 2 p4.1 = true then (p4.1 / 2, p4.2 + 1) else (p4.1, p4.2)).2 *
      ((if Nat.ble 2 p4.1 = true then (p4.1 / 2, p4.2 + 1) else (p4.1, p4.2)).1 + 1) at s5
  change 2 ^ (if Nat.ble 2 p4.1 = true then p4.2 + 1 else p4.2) ≤ n ∧
    n < 2 ^ ((if Nat.ble 2 p4.1 = true then p4.2 + 1 else p4.2) + 1)
  by_cases h : Nat.ble 2 p4.1 = true
  · have hle : 2 ≤ p4.1 := Nat.ble_eq.mp h
    have h5 : p4.1 / 2 = 1 := by omega
    rw [if_pos h] at s5 ⊢
    dsimp only at s5
    rw [h5] at s5
    exact ⟨by simpa using s5.2.2.1, by simpa [pow_succ] using s5.2.2.2⟩
  · have hlt : p4.1 < 2 := by
      by_contra hge
      exact h (Nat.ble_eq.mpr (Nat.le_of_not_lt hge))
    have h5 : p4.1 = 1 := by omega
    rw [if_neg h] at s5 ⊢
    dsimp only at s5
    rw [h5] at s5
    exact ⟨by simpa using s5.2.2.1, by simpa [pow_succ] using s5.2.2.2⟩

private def logLoBig (n : ℕ) : ℕ :=
  let k := log2Fast n
  let s := Nat.sub k 4
  let p2s := Nat.pow 2 s
  let m := Nat.div n p2s
  let j := Nat.sub m 16
  let a := Nat.mul m p2s
  let r := Nat.sub n a
  Nat.add (Nat.add (Nat.mul k log2Lo) (anchorLo j))
    (Nat.div (Nat.mul (Nat.mul S r) (Nat.sub (Nat.mul 2 a) r)) (Nat.mul (Nat.mul 2 a) a))

private def logLo (n : ℕ) : ℕ :=
  if Nat.ble 16 n then logLoBig n
  else
    let k := log2Fast n
    Nat.add (Nat.mul k log2Lo) (logFracLo n (Nat.pow 2 k) 8)

private lemma logLoBig_le {n : ℕ} (h16 : 16 ≤ n) (h2 : n < 2 ^ 32) :
    ((logLoBig n : ℕ) : ℝ) / (S : ℝ) ≤ Real.log (n : ℝ) := by
  have h1 : 1 ≤ n := by omega
  have hk := log2Fast_spec h1 h2
  set k := log2Fast n
  have hk4 : 4 ≤ k := by
    by_contra hlt
    have hle : k + 1 ≤ 4 := by omega
    have hpow : 2 ^ (k + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hle
    omega
  set s := k - 4
  set p2s := 2 ^ s
  set m := n / p2s
  set j := m - 16
  set a := m * p2s
  set r := n - a
  have hdef : logLoBig n = k * log2Lo + anchorLo j + (S * r * (2 * a - r)) / (2 * a * a) := rfl
  have hp2s_pos : 0 < p2s := by positivity
  have hk_eq : k = s + 4 := by omega
  have h2k : 2 ^ k = 16 * p2s := by
    rw [hk_eq, pow_add]
    ring
  have h2k1 : 2 ^ (k + 1) = 32 * p2s := by
    rw [pow_succ, h2k]
    ring
  have hm16 : 16 ≤ m := by
    rw [Nat.le_div_iff_mul_le hp2s_pos]
    simpa [h2k] using hk.1
  have hm32 : m < 32 := by
    rw [Nat.div_lt_iff_lt_mul hp2s_pos]
    simpa [h2k1] using hk.2
  have hj16 : j < 16 := by omega
  have hm_eq : m = 16 + j := by omega
  have ha_le : a ≤ n := Nat.div_mul_le_self n p2s
  have ha_pos : 0 < a := by
    have : 0 < m := by omega
    positivity
  have hr_lt : r < p2s := by
    have h := Nat.lt_div_mul_add hp2s_pos (a := n)
    change n < a + p2s at h
    omega
  have hr_le_a : r ≤ a := by
    have : p2s ≤ a := by
      calc p2s = 1 * p2s := by ring
        _ ≤ m * p2s := Nat.mul_le_mul_right p2s (by omega)
    omega
  have haR_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have hlogn : Real.log (n : ℝ) =
      (k : ℝ) * Real.log 2 + Real.log (((16 + j : ℕ) : ℝ) / 16) +
        Real.log (1 + (r : ℝ) / (a : ℝ)) := by
    have hn_eq : (n : ℝ) = (a : ℝ) * (1 + (r : ℝ) / (a : ℝ)) := by
      have hnat : a + r = n := Nat.add_sub_of_le ha_le
      have hreal : (a : ℝ) + (r : ℝ) = (n : ℝ) := by exact_mod_cast hnat
      field_simp [haR_pos.ne']
      linarith
    have ha_eq : (a : ℝ) = (2 : ℝ) ^ k * (((16 + j : ℕ) : ℝ) / 16) := by
      have h16e : (a : ℝ) * 16 = ((2 ^ k : ℕ) : ℝ) * ((16 + j : ℕ) : ℝ) := by
        have hnat : a * 16 = 2 ^ k * (16 + j) := by
          dsimp [a]
          rw [hm_eq, h2k]
          ring
        exact_mod_cast hnat
      rw [Nat.cast_pow, Nat.cast_ofNat] at h16e
      linarith
    rw [hn_eq, Real.log_mul haR_pos.ne' (by positivity), ha_eq,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have ht1 : ((S * r * (2 * a - r) / (2 * a * a) : ℕ) : ℝ) / (S : ℝ) ≤
      (r : ℝ) / (a : ℝ) - ((r : ℝ) / (a : ℝ)) ^ 2 / 2 := by
    have hd : 0 < 2 * a * a := by positivity
    have hdiv := nat_div_cast_le (S * r * (2 * a - r)) (2 * a * a) hd
    have hdiv2 := div_le_div_of_nonneg_right hdiv S_pos.le
    refine hdiv2.trans_eq ?_
    have hsub : ((2 * a - r : ℕ) : ℝ) = 2 * (a : ℝ) - (r : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      rfl
    have hS : (S : ℝ) ≠ 0 := S_pos.ne'
    push_cast
    rw [hsub]
    field_simp [hS, haR_pos.ne']
  have hpoly := log_one_add_ge_poly2 (x := (r : ℝ) / (a : ℝ))
    (div_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg a))
  have hanch := anchorLo_le j hj16
  have hk2 : (k : ℝ) * ((log2Lo : ℝ) / (S : ℝ)) ≤ (k : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left log2Lo_le (Nat.cast_nonneg k)
  rw [hdef]
  simp only [Nat.cast_add, add_div, Nat.cast_mul, mul_div_assoc]
  linarith

private lemma logLo_le {n : ℕ} (h1 : 1 ≤ n) (h2 : n < 2 ^ 32) :
    ((logLo n : ℕ) : ℝ) / (S : ℝ) ≤ Real.log (n : ℝ) := by
  unfold logLo
  split_ifs with hn16
  · exact logLoBig_le (Nat.ble_eq.mp hn16) h2
  · have hk := log2Fast_spec h1 h2
    set k := log2Fast n
    have hpow_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
    have hlogn : Real.log (n : ℝ) = (k : ℝ) * Real.log 2 + Real.log ((n : ℝ) / ((2 ^ k : ℕ) : ℝ)) := by
      have hn_eq : (n : ℝ) = ((2 ^ k : ℕ) : ℝ) * ((n : ℝ) / ((2 ^ k : ℕ) : ℝ)) := by
        field_simp [hpow_pos.ne']
      conv_lhs => rw [hn_eq]
      rw [Real.log_mul hpow_pos.ne' (by positivity)]
      push_cast
      rw [Real.log_pow]
    have hf := logFracLo_le n (2 ^ k) 8 (by positivity) hk.1
    change (((k * log2Lo + logFracLo n (2 ^ k) 8 : ℕ) : ℝ) / (S : ℝ)) ≤ _
    rw [Nat.cast_add, add_div, Nat.cast_mul, mul_div_assoc, hlogn]
    have hk2 : (k : ℝ) * ((log2Lo : ℝ) / (S : ℝ)) ≤ (k : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left log2Lo_le (Nat.cast_nonneg k)
    linarith

private def log1pInvHi (p : ℕ) : ℕ :=
  Nat.add (Nat.div (Nat.mul S (Nat.add (Nat.sub (Nat.mul (Nat.mul 6 p) p) (Nat.mul 3 p)) 2))
    (Nat.mul (Nat.mul (Nat.mul 6 p) p) p)) 1

private lemma log_one_add_inv_le {p : ℕ} (hp : 1 ≤ p) :
    Real.log (1 + 1 / (p : ℝ)) ≤ ((log1pInvHi p : ℕ) : ℝ) / (S : ℝ) := by
  unfold log1pInvHi
  change Real.log (1 + 1 / (p : ℝ)) ≤
    (((S * (6 * p * p - 3 * p + 2)) / (6 * p * p * p) + 1 : ℕ) : ℝ) / (S : ℝ)
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have h1 := log_one_add_le_poly3 (x := 1 / (p : ℝ)) (by positivity)
  have hd : 0 < 6 * p * p * p := by positivity
  have h2 := div_le_nat_div_add_one (S * (6 * p * p - 3 * p + 2)) (6 * p * p * p) hd
  have h3 := div_le_div_of_nonneg_right h2 S_pos.le
  refine h1.trans (le_trans (le_of_eq ?_) h3)
  have hsub : ((6 * p * p - 3 * p : ℕ) : ℝ) = 6 * (p : ℝ) * (p : ℝ) - 3 * (p : ℝ) := by
    have hle : 3 * p ≤ 6 * p * p := by nlinarith
    rw [Nat.cast_sub hle]
    push_cast
    rfl
  have hS : (S : ℝ) ≠ 0 := S_pos.ne'
  push_cast
  rw [hsub]
  field_simp [hS, hpR.ne']
  ring

private def logRatLo (num den : ℕ) : ℕ :=
  let k := log2Fast (Nat.div num den)
  Nat.add (Nat.mul k log2Lo) (logFracLo num (Nat.mul den (Nat.pow 2 k)) 9)

private lemma logRatLo_le {num den : ℕ} (hd : 0 < den) (hle : den ≤ num) (hlt : num / den < 2 ^ 32) :
    ((logRatLo num den : ℕ) : ℝ) / (S : ℝ) ≤ Real.log ((num : ℝ) / (den : ℝ)) := by
  unfold logRatLo
  have hq1 : 1 ≤ num / den := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hle)
  have hk := log2Fast_spec hq1 hlt
  set k := log2Fast (num / den)
  have hden2 : den * 2 ^ k ≤ num := by
    have h := (Nat.le_div_iff_mul_le hd).mp hk.1
    simpa [mul_comm] using h
  have hden2_pos : 0 < den * 2 ^ k := by positivity
  have hf := logFracLo_le num (den * 2 ^ k) 9 hden2_pos hden2
  have hnum_pos : (0 : ℝ) < (num : ℝ) := by exact_mod_cast (lt_of_lt_of_le hd hle)
  have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hd
  have hlog : Real.log ((num : ℝ) / (den : ℝ)) =
      (k : ℝ) * Real.log 2 + Real.log ((num : ℝ) / ((den * 2 ^ k : ℕ) : ℝ)) := by
    have heq : (num : ℝ) / (den : ℝ) = (2 : ℝ) ^ k * ((num : ℝ) / ((den * 2 ^ k : ℕ) : ℝ)) := by
      push_cast
      field_simp [hden_pos.ne']
    rw [heq, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  change (((k * log2Lo + logFracLo num (den * 2 ^ k) 9 : ℕ) : ℝ) / (S : ℝ)) ≤ _
  rw [Nat.cast_add, add_div, Nat.cast_mul, mul_div_assoc, hlog]
  have hk2 : (k : ℝ) * ((log2Lo : ℝ) / (S : ℝ)) ≤ (k : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left log2Lo_le (Nat.cast_nonneg k)
  linarith

private def logLogRatLo (num den : ℕ) : ℕ :=
  logRatLo (logRatLo num den) S

private lemma logLogRatLo_le {num den : ℕ}
    (hd : 0 < den) (hle : den ≤ num) (hlt : num / den < 2 ^ 32)
    (hL1 : S ≤ logRatLo num den) (hL2 : logRatLo num den / S < 2 ^ 32) :
    ((logLogRatLo num den : ℕ) : ℝ) / (S : ℝ) ≤ Real.log (Real.log ((num : ℝ) / (den : ℝ))) := by
  unfold logLogRatLo
  have h1 := logRatLo_le S_pos_nat hL1 hL2
  have h2 := logRatLo_le hd hle hlt
  have hpos : (0 : ℝ) < ((logRatLo num den : ℕ) : ℝ) / (S : ℝ) := by
    have hS1 : (1 : ℝ) ≤ ((logRatLo num den : ℕ) : ℝ) / (S : ℝ) := by
      rw [one_le_div S_pos]
      exact_mod_cast hL1
    linarith
  exact h1.trans (Real.log_le_log hpos h2)

/- ### Section 3: Fast primality superset and prime-power score bounds -/

private def isPrimeBig1 (n : ℕ) : Bool :=
  if Nat.beq (Nat.mod n 7) 0 then false else
  if Nat.beq (Nat.mod n 11) 0 then false else
  if Nat.beq (Nat.mod n 13) 0 then false else
  if Nat.beq (Nat.mod n 17) 0 then false else
  if Nat.beq (Nat.mod n 19) 0 then false else
  if Nat.ble (Nat.add n 1) 529 then true else if Nat.beq (Nat.mod n 23) 0 then false else
  if Nat.ble (Nat.add n 1) 841 then true else if Nat.beq (Nat.mod n 29) 0 then false else
  if Nat.ble (Nat.add n 1) 961 then true else if Nat.beq (Nat.mod n 31) 0 then false else
  if Nat.ble (Nat.add n 1) 1369 then true else if Nat.beq (Nat.mod n 37) 0 then false else
  if Nat.ble (Nat.add n 1) 1681 then true else if Nat.beq (Nat.mod n 41) 0 then false else
  if Nat.ble (Nat.add n 1) 1849 then true else if Nat.beq (Nat.mod n 43) 0 then false else
  if Nat.ble (Nat.add n 1) 2209 then true else if Nat.beq (Nat.mod n 47) 0 then false else
  if Nat.ble (Nat.add n 1) 2809 then true else if Nat.beq (Nat.mod n 53) 0 then false else
  if Nat.ble (Nat.add n 1) 3481 then true else if Nat.beq (Nat.mod n 59) 0 then false else
  true

private def isPrimeBig2 (n : ℕ) : Bool :=
  if Nat.ble (Nat.add n 1) 3721 then true else if Nat.beq (Nat.mod n 61) 0 then false else
  if Nat.ble (Nat.add n 1) 4489 then true else if Nat.beq (Nat.mod n 67) 0 then false else
  if Nat.ble (Nat.add n 1) 5041 then true else if Nat.beq (Nat.mod n 71) 0 then false else
  if Nat.ble (Nat.add n 1) 5329 then true else if Nat.beq (Nat.mod n 73) 0 then false else
  if Nat.ble (Nat.add n 1) 6241 then true else if Nat.beq (Nat.mod n 79) 0 then false else
  if Nat.ble (Nat.add n 1) 6889 then true else if Nat.beq (Nat.mod n 83) 0 then false else
  if Nat.ble (Nat.add n 1) 7921 then true else if Nat.beq (Nat.mod n 89) 0 then false else
  if Nat.ble (Nat.add n 1) 9409 then true else if Nat.beq (Nat.mod n 97) 0 then false else
  if Nat.ble (Nat.add n 1) 10201 then true else if Nat.beq (Nat.mod n 101) 0 then false else
  if Nat.ble (Nat.add n 1) 10609 then true else if Nat.beq (Nat.mod n 103) 0 then false else
  if Nat.ble (Nat.add n 1) 11449 then true else if Nat.beq (Nat.mod n 107) 0 then false else
  if Nat.ble (Nat.add n 1) 11881 then true else if Nat.beq (Nat.mod n 109) 0 then false else
  if Nat.ble (Nat.add n 1) 12769 then true else if Nat.beq (Nat.mod n 113) 0 then false else
  if Nat.ble (Nat.add n 1) 16129 then true else if Nat.beq (Nat.mod n 127) 0 then false else
  true

private def isPrimeBig3 (n : ℕ) : Bool :=
  if Nat.ble (Nat.add n 1) 17161 then true else if Nat.beq (Nat.mod n 131) 0 then false else
  if Nat.ble (Nat.add n 1) 18769 then true else if Nat.beq (Nat.mod n 137) 0 then false else
  if Nat.ble (Nat.add n 1) 19321 then true else if Nat.beq (Nat.mod n 139) 0 then false else
  if Nat.ble (Nat.add n 1) 22201 then true else if Nat.beq (Nat.mod n 149) 0 then false else
  if Nat.ble (Nat.add n 1) 22801 then true else if Nat.beq (Nat.mod n 151) 0 then false else
  if Nat.ble (Nat.add n 1) 24649 then true else if Nat.beq (Nat.mod n 157) 0 then false else
  if Nat.ble (Nat.add n 1) 26569 then true else if Nat.beq (Nat.mod n 163) 0 then false else
  if Nat.ble (Nat.add n 1) 27889 then true else if Nat.beq (Nat.mod n 167) 0 then false else
  if Nat.ble (Nat.add n 1) 29929 then true else if Nat.beq (Nat.mod n 173) 0 then false else
  if Nat.ble (Nat.add n 1) 32041 then true else if Nat.beq (Nat.mod n 179) 0 then false else
  if Nat.ble (Nat.add n 1) 32761 then true else if Nat.beq (Nat.mod n 181) 0 then false else
  if Nat.ble (Nat.add n 1) 36481 then true else if Nat.beq (Nat.mod n 191) 0 then false else
  if Nat.ble (Nat.add n 1) 37249 then true else if Nat.beq (Nat.mod n 193) 0 then false else
  if Nat.ble (Nat.add n 1) 38809 then true else if Nat.beq (Nat.mod n 197) 0 then false else
  true

private def isPrimeBig4 (n : ℕ) : Bool :=
  if Nat.ble (Nat.add n 1) 39601 then true else if Nat.beq (Nat.mod n 199) 0 then false else
  if Nat.ble (Nat.add n 1) 44521 then true else if Nat.beq (Nat.mod n 211) 0 then false else
  if Nat.ble (Nat.add n 1) 49729 then true else if Nat.beq (Nat.mod n 223) 0 then false else
  if Nat.ble (Nat.add n 1) 51529 then true else if Nat.beq (Nat.mod n 227) 0 then false else
  if Nat.ble (Nat.add n 1) 52441 then true else if Nat.beq (Nat.mod n 229) 0 then false else
  if Nat.ble (Nat.add n 1) 54289 then true else if Nat.beq (Nat.mod n 233) 0 then false else
  if Nat.ble (Nat.add n 1) 57121 then true else if Nat.beq (Nat.mod n 239) 0 then false else
  if Nat.ble (Nat.add n 1) 58081 then true else if Nat.beq (Nat.mod n 241) 0 then false else
  if Nat.ble (Nat.add n 1) 63001 then true else if Nat.beq (Nat.mod n 251) 0 then false else
  if Nat.ble (Nat.add n 1) 66049 then true else if Nat.beq (Nat.mod n 257) 0 then false else
  if Nat.ble (Nat.add n 1) 69169 then true else if Nat.beq (Nat.mod n 263) 0 then false else
  if Nat.ble (Nat.add n 1) 72361 then true else if Nat.beq (Nat.mod n 269) 0 then false else
  if Nat.ble (Nat.add n 1) 73441 then true else if Nat.beq (Nat.mod n 271) 0 then false else
  if Nat.ble (Nat.add n 1) 76729 then true else if Nat.beq (Nat.mod n 277) 0 then false else
  true

private def isPrimeBig (n : ℕ) : Bool :=
  isPrimeBig1 n && isPrimeBig2 n && isPrimeBig3 n && isPrimeBig4 n

private lemma prime_check0 {p d : ℕ} {b : Bool} (hp : p.Prime) (hd : 2 ≤ d) (hdp : d < p)
    (hb : b = true) : (if Nat.beq (Nat.mod p d) 0 then false else b) = true := by
  have hne : p % d ≠ 0 := by
    intro h0
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
  have hbeq : Nat.beq (Nat.mod p d) 0 = false := by
    cases hc : Nat.beq (Nat.mod p d) 0
    · rfl
    · exact absurd (Nat.beq_eq.mp hc) hne
  rw [hbeq]
  exact hb

private lemma prime_check1 {p d d2 : ℕ} {b : Bool} (hp : p.Prime) (hd : 2 ≤ d)
    (hd2 : d * d = d2) (hb : b = true) :
    (if Nat.ble (Nat.add p 1) d2 then true else if Nat.beq (Nat.mod p d) 0 then false else b) = true := by
  by_cases hlt : Nat.ble (Nat.add p 1) d2 = true
  · rw [if_pos hlt]
  · rw [if_neg hlt]
    have hge : d2 ≤ p := by
      by_contra h1
      exact hlt (Nat.ble_eq.mpr (show Nat.add p 1 ≤ d2 by simp only [nat_add_eq]; omega))
    have hdp : d < p := by nlinarith
    exact prime_check0 hp hd hdp hb

private lemma prime_imp_isPrimeBig1 {p : ℕ} (hp : p.Prime) (hp420 : 420 ≤ p) :
    isPrimeBig1 p = true := by
  unfold isPrimeBig1
  apply prime_check0 hp (by decide : 2 ≤ 7) (by omega)
  apply prime_check0 hp (by decide : 2 ≤ 11) (by omega)
  apply prime_check0 hp (by decide : 2 ≤ 13) (by omega)
  apply prime_check0 hp (by decide : 2 ≤ 17) (by omega)
  apply prime_check0 hp (by decide : 2 ≤ 19) (by omega)
  apply prime_check1 hp (d := 23) (by decide) (by decide)
  apply prime_check1 hp (d := 29) (by decide) (by decide)
  apply prime_check1 hp (d := 31) (by decide) (by decide)
  apply prime_check1 hp (d := 37) (by decide) (by decide)
  apply prime_check1 hp (d := 41) (by decide) (by decide)
  apply prime_check1 hp (d := 43) (by decide) (by decide)
  apply prime_check1 hp (d := 47) (by decide) (by decide)
  apply prime_check1 hp (d := 53) (by decide) (by decide)
  apply prime_check1 hp (d := 59) (by decide) (by decide)
  rfl

private lemma prime_imp_isPrimeBig2 {p : ℕ} (hp : p.Prime) (_hp420 : 420 ≤ p) :
    isPrimeBig2 p = true := by
  unfold isPrimeBig2
  apply prime_check1 hp (d := 61) (by decide) (by decide)
  apply prime_check1 hp (d := 67) (by decide) (by decide)
  apply prime_check1 hp (d := 71) (by decide) (by decide)
  apply prime_check1 hp (d := 73) (by decide) (by decide)
  apply prime_check1 hp (d := 79) (by decide) (by decide)
  apply prime_check1 hp (d := 83) (by decide) (by decide)
  apply prime_check1 hp (d := 89) (by decide) (by decide)
  apply prime_check1 hp (d := 97) (by decide) (by decide)
  apply prime_check1 hp (d := 101) (by decide) (by decide)
  apply prime_check1 hp (d := 103) (by decide) (by decide)
  apply prime_check1 hp (d := 107) (by decide) (by decide)
  apply prime_check1 hp (d := 109) (by decide) (by decide)
  apply prime_check1 hp (d := 113) (by decide) (by decide)
  apply prime_check1 hp (d := 127) (by decide) (by decide)
  rfl

private lemma prime_imp_isPrimeBig3 {p : ℕ} (hp : p.Prime) (_hp420 : 420 ≤ p) :
    isPrimeBig3 p = true := by
  unfold isPrimeBig3
  apply prime_check1 hp (d := 131) (by decide) (by decide)
  apply prime_check1 hp (d := 137) (by decide) (by decide)
  apply prime_check1 hp (d := 139) (by decide) (by decide)
  apply prime_check1 hp (d := 149) (by decide) (by decide)
  apply prime_check1 hp (d := 151) (by decide) (by decide)
  apply prime_check1 hp (d := 157) (by decide) (by decide)
  apply prime_check1 hp (d := 163) (by decide) (by decide)
  apply prime_check1 hp (d := 167) (by decide) (by decide)
  apply prime_check1 hp (d := 173) (by decide) (by decide)
  apply prime_check1 hp (d := 179) (by decide) (by decide)
  apply prime_check1 hp (d := 181) (by decide) (by decide)
  apply prime_check1 hp (d := 191) (by decide) (by decide)
  apply prime_check1 hp (d := 193) (by decide) (by decide)
  apply prime_check1 hp (d := 197) (by decide) (by decide)
  rfl

private lemma prime_imp_isPrimeBig4 {p : ℕ} (hp : p.Prime) (_hp420 : 420 ≤ p) :
    isPrimeBig4 p = true := by
  unfold isPrimeBig4
  apply prime_check1 hp (d := 199) (by decide) (by decide)
  apply prime_check1 hp (d := 211) (by decide) (by decide)
  apply prime_check1 hp (d := 223) (by decide) (by decide)
  apply prime_check1 hp (d := 227) (by decide) (by decide)
  apply prime_check1 hp (d := 229) (by decide) (by decide)
  apply prime_check1 hp (d := 233) (by decide) (by decide)
  apply prime_check1 hp (d := 239) (by decide) (by decide)
  apply prime_check1 hp (d := 241) (by decide) (by decide)
  apply prime_check1 hp (d := 251) (by decide) (by decide)
  apply prime_check1 hp (d := 257) (by decide) (by decide)
  apply prime_check1 hp (d := 263) (by decide) (by decide)
  apply prime_check1 hp (d := 269) (by decide) (by decide)
  apply prime_check1 hp (d := 271) (by decide) (by decide)
  apply prime_check1 hp (d := 277) (by decide) (by decide)
  rfl

private lemma prime_imp_isPrimeBig {p : ℕ} (hp : p.Prime) (hp420 : 420 ≤ p) :
    isPrimeBig p = true := by
  unfold isPrimeBig
  simp [prime_imp_isPrimeBig1 hp hp420, prime_imp_isPrimeBig2 hp hp420,
    prime_imp_isPrimeBig3 hp hp420, prime_imp_isPrimeBig4 hp hp420]

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419]

private lemma smallPrimes_nodup : smallPrimes.Nodup := by decide +kernel

private def isPrimeSmall (n : ℕ) : Bool :=
  if Nat.ble n 1 then false
  else if Nat.beq n 2 || Nat.beq n 3 || Nat.beq n 5 || Nat.beq n 7 ||
          Nat.beq n 11 || Nat.beq n 13 || Nat.beq n 17 || Nat.beq n 19 then true
  else
    !Nat.beq (Nat.mod n 2) 0 && !Nat.beq (Nat.mod n 3) 0 &&
    !Nat.beq (Nat.mod n 5) 0 && !Nat.beq (Nat.mod n 7) 0 &&
    !Nat.beq (Nat.mod n 11) 0 && !Nat.beq (Nat.mod n 13) 0 &&
    !Nat.beq (Nat.mod n 17) 0 && !Nat.beq (Nat.mod n 19) 0

private lemma prime_imp_isPrimeSmall {p : ℕ} (hp : p.Prime) : isPrimeSmall p = true := by
  unfold isPrimeSmall
  have h2 : Nat.ble p 1 = false := by
    cases hc : Nat.ble p 1
    · rfl
    · have := Nat.ble_eq.mp hc; have := hp.two_le; omega
  rw [h2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hs : (Nat.beq p 2 || Nat.beq p 3 || Nat.beq p 5 || Nat.beq p 7 ||
                 Nat.beq p 11 || Nat.beq p 13 || Nat.beq p 17 || Nat.beq p 19) = true
  · rw [if_pos hs]
  · rw [if_neg hs]
    have hnot : ∀ d : ℕ, 2 ≤ d → d ≠ p → (!Nat.beq (Nat.mod p d) 0) = true := by
      intro d hd1 hd2
      have hne : p % d ≠ 0 := by
        intro h0
        rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with rfl | rfl <;> omega
      cases hc : Nat.beq (Nat.mod p d) 0
      · rfl
      · exact absurd (Nat.beq_eq.mp hc) hne
    have hneq : ∀ d : ℕ, (Nat.beq p d = true → False) → d ≠ p := by
      intro d hd hEq; subst hEq; exact hd (Nat.beq_eq.mpr rfl)
    have h2n : 2 ≠ p := hneq 2 (fun h => hs (by simp [h]))
    have h3n : 3 ≠ p := hneq 3 (fun h => hs (by simp [h]))
    have h5n : 5 ≠ p := hneq 5 (fun h => hs (by simp [h]))
    have h7n : 7 ≠ p := hneq 7 (fun h => hs (by simp [h]))
    have h11n : 11 ≠ p := hneq 11 (fun h => hs (by simp [h]))
    have h13n : 13 ≠ p := hneq 13 (fun h => hs (by simp [h]))
    have h17n : 17 ≠ p := hneq 17 (fun h => hs (by simp [h]))
    have h19n : 19 ≠ p := hneq 19 (fun h => hs (by simp [h]))
    simp [hnot 2 (by omega) h2n, hnot 3 (by omega) h3n, hnot 5 (by omega) h5n,
      hnot 7 (by omega) h7n, hnot 11 (by omega) h11n, hnot 13 (by omega) h13n,
      hnot 17 (by omega) h17n, hnot 19 (by omega) h19n]

private def memNatList (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => Nat.beq x y || memNatList x ys

private lemma memNatList_spec (x : ℕ) (xs : List ℕ) (h : memNatList x xs = true) : x ∈ xs := by
  induction xs with
  | nil => simp [memNatList] at h
  | cons y ys ih =>
      simp only [memNatList, Bool.or_eq_true] at h
      rcases h with heq | htail
      · rw [Nat.beq_eq.mp heq]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih htail)

private def checkSmallCover : ℕ → Bool
  | 0 => true
  | n + 1 => (!isPrimeSmall n || memNatList n smallPrimes) && checkSmallCover n

private lemma checkSmallCover_true : checkSmallCover 420 = true := by decide +kernel

private lemma checkSmallCover_spec (N p : ℕ) (h : checkSmallCover N = true) (hp : p < N)
    (hs : isPrimeSmall p = true) : p ∈ smallPrimes := by
  induction N with
  | zero => omega
  | succ k ih =>
      simp only [checkSmallCover, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | rfl
      · exact ih h.2 hlt
      · rcases h.1 with hbad | hmem
        · exact absurd hs (by simp [hbad])
        · exact memNatList_spec _ _ hmem

private lemma smallPrimes_cover {p : ℕ} (hp : p.Prime) (hp420 : p < 420) : p ∈ smallPrimes :=
  checkSmallCover_spec 420 p checkSmallCover_true hp420 (prime_imp_isPrimeSmall hp)

private noncomputable def primeScore (D p a : ℕ) : ℝ :=
  Real.log ((σ 1 (p ^ a) : ℝ) / ((p ^ a : ℕ) : ℝ)) - (a : ℝ) * Real.log (p : ℝ) / (D : ℝ)

private lemma primeScore_zero (D p : ℕ) : primeScore D p 0 = 0 := by
  simp [primeScore]

private lemma sigma_prime_pow_div_eq {p a : ℕ} (hp : p.Prime) :
    (σ 1 (p ^ a) : ℝ) / ((p ^ a : ℕ) : ℝ) =
      ((p : ℝ) ^ (a + 1) - 1) / ((p : ℝ) ^ a * ((p : ℝ) - 1)) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  push_cast
  have hp1 : (p : ℝ) ≠ 1 := by exact_mod_cast hp.one_lt.ne'
  rw [geom_sum_eq hp1 (a + 1)]
  have hsub : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hp1
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp [hsub, hp0]

private lemma sigma_prime_pow_pos {p a : ℕ} (hp : p.Prime) :
    0 < (σ 1 (p ^ a) : ℝ) / ((p ^ a : ℕ) : ℝ) := by
  rw [sigma_prime_pow_div_eq hp]
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hpow : (1 : ℝ) < (p : ℝ) ^ (a + 1) := one_lt_pow₀ hp1 (Nat.succ_ne_zero a)
  have hnum : 0 < (p : ℝ) ^ (a + 1) - 1 := by linarith
  have hden : 0 < (p : ℝ) ^ a * ((p : ℝ) - 1) := by
    have : 0 < (p : ℝ) - 1 := by linarith
    positivity
  exact div_pos hnum hden

private lemma primeScore_one {D p : ℕ} (hp : p.Prime) :
    primeScore D p 1 = Real.log (1 + 1 / (p : ℝ)) - Real.log (p : ℝ) / (D : ℝ) := by
  unfold primeScore
  rw [sigma_prime_pow_div_eq hp]
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hsub : (p : ℝ) - 1 ≠ 0 := by linarith
  have heq : ((p : ℝ) ^ 2 - 1) / ((p : ℝ) ^ 1 * ((p : ℝ) - 1)) = 1 + 1 / (p : ℝ) := by
    field_simp [hp0, hsub]
    ring
  simp only [Nat.cast_one, one_mul]
  rw [heq]

private lemma primeScore_step_le {D p a : ℕ} (hp : p.Prime)
    (hstep : ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) ^ (a + 1) - 1)) ≤ Real.log (p : ℝ) / (D : ℝ)) :
    primeScore D p (a + 1) ≤ primeScore D p a := by
  unfold primeScore
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hsub : (p : ℝ) - 1 ≠ 0 := by linarith
  have hpow1 : (1 : ℝ) < (p : ℝ) ^ (a + 1) := one_lt_pow₀ hp1 (Nat.succ_ne_zero a)
  have hpow1_sub : 0 < (p : ℝ) ^ (a + 1) - 1 := by linarith
  have hpos_a := sigma_prime_pow_pos (a := a) hp
  have hpos_a1 := sigma_prime_pow_pos (a := a + 1) hp
  have hratio : ((σ 1 (p ^ (a + 1)) : ℝ) / ((p ^ (a + 1) : ℕ) : ℝ)) /
      ((σ 1 (p ^ a) : ℝ) / ((p ^ a : ℕ) : ℝ)) =
      1 + ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) ^ (a + 1) - 1)) := by
    rw [sigma_prime_pow_div_eq hp, sigma_prime_pow_div_eq hp]
    field_simp [hp0, hsub, hpow1_sub.ne']
    ring
  have hlog_sub : Real.log ((σ 1 (p ^ (a + 1)) : ℝ) / ((p ^ (a + 1) : ℕ) : ℝ)) -
      Real.log ((σ 1 (p ^ a) : ℝ) / ((p ^ a : ℕ) : ℝ)) ≤
      ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) ^ (a + 1) - 1)) := by
    rw [← Real.log_div hpos_a1.ne' hpos_a.ne', hratio]
    have hpos_r : 0 < 1 + ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) ^ (a + 1) - 1)) := by
      have : 0 < ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) ^ (a + 1) - 1)) := by positivity
      linarith
    have hle := Real.log_le_sub_one_of_pos hpos_r
    linarith
  have hlin : ((a : ℝ) + 1) * Real.log (p : ℝ) / (D : ℝ) - (a : ℝ) * Real.log (p : ℝ) / (D : ℝ) =
      Real.log (p : ℝ) / (D : ℝ) := by ring
  push_cast at hlog_sub ⊢
  linarith

private lemma primeScore_le_of_step {D p a0 a : ℕ} (hp : p.Prime) (ha : a0 ≤ a)
    (hstep : ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) ^ (a0 + 1) - 1)) ≤ Real.log (p : ℝ) / (D : ℝ)) :
    primeScore D p a ≤ primeScore D p a0 := by
  induction a, ha using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
      refine (primeScore_step_le hp ?_).trans ih
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
      have hpow_le : (p : ℝ) ^ (a0 + 1) ≤ (p : ℝ) ^ (k + 1) :=
        pow_le_pow_right₀ hp1.le (Nat.add_le_add_right hk 1)
      have hden0 : 0 < (p : ℝ) * ((p : ℝ) ^ (a0 + 1) - 1) := by
        have hlt : (1 : ℝ) < (p : ℝ) ^ (a0 + 1) := one_lt_pow₀ hp1 (Nat.succ_ne_zero a0)
        nlinarith
      have hden_le : (p : ℝ) * ((p : ℝ) ^ (a0 + 1) - 1) ≤ (p : ℝ) * ((p : ℝ) ^ (k + 1) - 1) := by
        nlinarith
      have hfrac := div_le_div_of_nonneg_left (by linarith : (0 : ℝ) ≤ (p : ℝ) - 1) hden0 hden_le
      exact hfrac.trans hstep

private lemma log_sigma_div_sub_log_div (n D : ℕ) (hn : 0 < n) :
    Real.log ((σ 1 n : ℝ) / (n : ℝ)) - Real.log (n : ℝ) / (D : ℝ) =
      ∑ p ∈ n.primeFactors, primeScore D p (n.factorization p) := by
  have hn0 : n ≠ 0 := hn.ne'
  have hs := ArithmeticFunction.isMultiplicative_sigma.multiplicative_factorization (σ 1) hn0
  have hm := Nat.prod_factorization_pow_eq_self hn0
  rw [Finsupp.prod, Nat.support_factorization] at hs hm
  have hdiv : (σ 1 n : ℝ) / (n : ℝ) =
      ∏ p ∈ n.primeFactors, ((σ 1 (p ^ n.factorization p) : ℝ) / ((p ^ n.factorization p : ℕ) : ℝ)) := by
    conv_lhs => rw [hs]; arg 2; rw [← hm]
    push_cast
    rw [← Finset.prod_div_distrib]
  have hlog_prod : Real.log ((σ 1 n : ℝ) / (n : ℝ)) =
      ∑ p ∈ n.primeFactors, Real.log ((σ 1 (p ^ n.factorization p) : ℝ) /
        ((p ^ n.factorization p : ℕ) : ℝ)) := by
    rw [hdiv]
    apply Real.log_prod
    intro p hp
    exact (sigma_prime_pow_pos (Nat.prime_of_mem_primeFactors hp)).ne'
  have hlog_n : Real.log (n : ℝ) =
      ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  rw [hlog_prod, hlog_n, Finset.sum_div, ← Finset.sum_sub_distrib]
  rfl

private lemma big_prime_score_le_one {D p a : ℕ} (hp : p.Prime)
    (hp420 : 420 ≤ p) (hD0 : 0 < D) (hDmax : D ≤ 784533) (ha : 1 ≤ a) :
    primeScore D p a ≤ primeScore D p 1 := by
  apply primeScore_le_of_step hp ha
  have hcheck : 784533 * S ≤ 420 * 421 * logLoBig 420 := by decide +kernel
  have hlog420 : ((logLoBig 420 : ℕ) : ℝ) / (S : ℝ) ≤ Real.log (420 : ℝ) :=
    logLoBig_le (by decide) (by decide)
  have hlogp : Real.log (420 : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hp420)
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
  have hDle : (D : ℝ) ≤ 784533 := by exact_mod_cast hDmax
  have hcheckR : (784533 : ℝ) * (S : ℝ) ≤ (420 : ℝ) * 421 * ((logLoBig 420 : ℕ) : ℝ) := by
    exact_mod_cast hcheck
  have h420_le : (420 : ℝ) * 421 ≤ (p : ℝ) * ((p : ℝ) + 1) := by
    have hpR : (420 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp420
    nlinarith
  have hsimp : ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) ^ 2 - 1)) = 1 / ((p : ℝ) * ((p : ℝ) + 1)) := by
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hsub : (p : ℝ) - 1 ≠ 0 := by linarith
    have hadd : (p : ℝ) + 1 ≠ 0 := by linarith
    have hsq : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp [hp0, hsub, hadd, hsq]
    ring
  rw [hsimp, div_le_div_iff₀ (by positivity) hDpos, one_mul]
  have h1 : (D : ℝ) ≤ (420 : ℝ) * 421 * (((logLoBig 420 : ℕ) : ℝ) / (S : ℝ)) := by
    have hS : (0 : ℝ) < (S : ℝ) := S_pos
    have : (784533 : ℝ) ≤ (420 : ℝ) * 421 * (((logLoBig 420 : ℕ) : ℝ) / (S : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ hS]
      linarith
    linarith
  have h2 : (420 : ℝ) * 421 * (((logLoBig 420 : ℕ) : ℝ) / (S : ℝ)) ≤ (420 : ℝ) * 421 * Real.log (p : ℝ) :=
    mul_le_mul_of_nonneg_left (hlog420.trans hlogp) (by positivity)
  have h3 : (420 : ℝ) * 421 * Real.log (p : ℝ) ≤ (p : ℝ) * ((p : ℝ) + 1) * Real.log (p : ℝ) :=
    mul_le_mul_of_nonneg_right h420_le (Real.log_nonneg hp1.le)
  linarith

private lemma big_prime_cutoff_nonpos {D P p a : ℕ} (hp : p.Prime)
    (hP420 : 420 ≤ P) (hPmax : P < 2 ^ 32) (hpP : P ≤ p)
    (hD0 : 0 < D) (hDmax : D ≤ 784533)
    (hcut : log1pInvHi P * D ≤ logLoBig P) :
    primeScore D p a ≤ 0 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [primeScore_zero]
  · refine (big_prime_score_le_one hp (hP420.trans hpP) hD0 hDmax ha).trans ?_
    rw [primeScore_one hp]
    have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 420) hP420)
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have h1 : Real.log (1 + 1 / (p : ℝ)) ≤ Real.log (1 + 1 / (P : ℝ)) := by
      apply Real.log_le_log (by positivity)
      have hinv : 1 / (p : ℝ) ≤ 1 / (P : ℝ) :=
        one_div_le_one_div_of_le hPpos (by exact_mod_cast hpP)
      linarith
    have h2 : Real.log (1 + 1 / (P : ℝ)) ≤ ((log1pInvHi P : ℕ) : ℝ) / (S : ℝ) :=
      log_one_add_inv_le (by omega)
    have h3 : ((logLoBig P : ℕ) : ℝ) / (S : ℝ) ≤ Real.log (P : ℝ) :=
      logLoBig_le (by omega) hPmax
    have h4 : Real.log (P : ℝ) ≤ Real.log (p : ℝ) :=
      Real.log_le_log hPpos (by exact_mod_cast hpP)
    have hcutR : ((log1pInvHi P : ℕ) : ℝ) * (D : ℝ) ≤ ((logLoBig P : ℕ) : ℝ) := by
      exact_mod_cast hcut
    have h5 : ((log1pInvHi P : ℕ) : ℝ) / (S : ℝ) ≤ ((logLoBig P : ℕ) : ℝ) / ((S : ℝ) * (D : ℝ)) := by
      rw [div_le_div_iff₀ S_pos (mul_pos S_pos hDpos)]
      nlinarith [S_pos]
    have h6 : ((logLoBig P : ℕ) : ℝ) / ((S : ℝ) * (D : ℝ)) ≤ Real.log (p : ℝ) / (D : ℝ) := by
      rw [div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right (h3.trans h4) hDpos.le
    linarith

private lemma big_prime_mid_le {D p a : ℕ} (hp : p.Prime)
    (hp420 : 420 ≤ p) (hpmax : p < 2 ^ 32)
    (hD0 : 0 < D) (hDmax : D ≤ 784533)
    (hpos_term : logLoBig p ≤ log1pInvHi p * D) :
    primeScore D p a ≤ ((log1pInvHi p : ℕ) : ℝ) / (S : ℝ) - ((logLoBig p : ℕ) : ℝ) / ((S : ℝ) * (D : ℝ)) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [primeScore_zero]
    have hposR : ((logLoBig p : ℕ) : ℝ) ≤ ((log1pInvHi p : ℕ) : ℝ) * (D : ℝ) := by
      exact_mod_cast hpos_term
    have hle : ((logLoBig p : ℕ) : ℝ) / ((S : ℝ) * (D : ℝ)) ≤ ((log1pInvHi p : ℕ) : ℝ) / (S : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos S_pos hDpos) S_pos]
      nlinarith [S_pos]
    linarith
  · refine (big_prime_score_le_one hp hp420 hD0 hDmax ha).trans ?_
    rw [primeScore_one hp]
    have h1 := log_one_add_inv_le (p := p) (by omega)
    have h2 := logLoBig_le (n := p) (by omega) hpmax
    have h3 : ((logLoBig p : ℕ) : ℝ) / ((S : ℝ) * (D : ℝ)) ≤ Real.log (p : ℝ) / (D : ℝ) := by
      rw [div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right h2 hDpos.le
    linarith

private lemma big_prime_bdry_le {D p a : ℕ} (hp : p.Prime)
    (hp420 : 420 ≤ p) (hpmax : p < 2 ^ 32)
    (hD0 : 0 < D) (hDmax : D ≤ 784533) :
    primeScore D p a ≤ ((log1pInvHi p - logLoBig p / D : ℕ) : ℝ) / (S : ℝ) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [primeScore_zero]
    positivity
  · refine (big_prime_score_le_one hp hp420 hD0 hDmax ha).trans ?_
    rw [primeScore_one hp]
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have h1 := log_one_add_inv_le (p := p) (by omega)
    have h2 := logLoBig_le (n := p) (by omega) hpmax
    have h3 : ((logLoBig p / D : ℕ) : ℝ) / (S : ℝ) ≤ Real.log (p : ℝ) / (D : ℝ) := by
      have hd := nat_div_cast_le (logLoBig p) D hD0
      have hd2 := div_le_div_of_nonneg_right hd S_pos.le
      have hdiv : ((logLoBig p : ℕ) : ℝ) / (D : ℝ) / (S : ℝ) =
          (((logLoBig p : ℕ) : ℝ) / (S : ℝ)) / (D : ℝ) := by ring
      rw [hdiv] at hd2
      exact hd2.trans (div_le_div_of_nonneg_right h2 hDpos.le)
    have hsub : ((log1pInvHi p : ℕ) : ℝ) - ((logLoBig p / D : ℕ) : ℝ) ≤
        ((log1pInvHi p - logLoBig p / D : ℕ) : ℝ) := by
      by_cases hle : logLoBig p / D ≤ log1pInvHi p
      · rw [Nat.cast_sub hle]
      · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hle), Nat.cast_zero]
        have hlt : (log1pInvHi p : ℝ) < ((logLoBig p / D : ℕ) : ℝ) := by
          exact_mod_cast Nat.lt_of_not_ge hle
        linarith
    have hdiv := div_le_div_of_nonneg_right hsub S_pos.le
    rw [sub_div] at hdiv
    linarith

private def logSigmaRatioHi (p a : ℕ) : ℕ :=
  if Nat.beq a 0 then 0
  else
    let m := if Nat.ble 5 p then (if Nat.ble 20 p then 2 else 4) else 8
    logFracHi (Nat.sub (Nat.pow p (Nat.add a 1)) 1) (Nat.mul (Nat.pow p a) (Nat.sub p 1)) m

private lemma log_sigma_div_le_hi {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    Real.log ((σ 1 (p ^ a) : ℝ) / ((p ^ a : ℕ) : ℝ)) ≤ ((logSigmaRatioHi p a : ℕ) : ℝ) / (S : ℝ) := by
  unfold logSigmaRatioHi
  have ha0 : Nat.beq a 0 = false := by
    cases hc : Nat.beq a 0
    · rfl
    · have := Nat.beq_eq.mp hc; omega
  rw [ha0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  set m := if Nat.ble 5 p then (if Nat.ble 20 p then 2 else 4) else 8
  have hm : 1 ≤ m := by
    dsimp [m]
    split_ifs <;> omega
  have hp2 : 2 ≤ p := hp.two_le
  have hb : 0 < p ^ a * (p - 1) := by
    have : 0 < p - 1 := by omega
    positivity
  have hba : p ^ a * (p - 1) ≤ p ^ (a + 1) - 1 := by
    have h1 : p ^ a * (p - 1) + p ^ a = p ^ (a + 1) := by
      rw [pow_succ]
      have : p - 1 + 1 = p := by omega
      calc p ^ a * (p - 1) + p ^ a = p ^ a * ((p - 1) + 1) := by ring
        _ = p ^ a * p := by rw [this]
    have hpa : 1 ≤ p ^ a := Nat.one_le_pow a p (by omega)
    omega
  have hf := log_le_logFracHi (p ^ (a + 1) - 1) (p ^ a * (p - 1)) m hb hba hm
  rw [sigma_prime_pow_div_eq hp]
  have hnum : ((p ^ (a + 1) - 1 : ℕ) : ℝ) = (p : ℝ) ^ (a + 1) - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow (a + 1) p (by omega))]
    push_cast
    rfl
  have hden : ((p ^ a * (p - 1) : ℕ) : ℝ) = (p : ℝ) ^ a * ((p : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega)]
    push_cast
    rfl
  rw [hnum, hden] at hf
  exact hf

private def smallPrimeBoundAux (p D lp : ℕ) : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _, _ => none
  | fuel + 1, a, pa, best =>
      let best1 :=
        if Nat.beq a 0 then best
        else
          let sc := Nat.sub (logSigmaRatioHi p a) (Nat.div (Nat.mul a lp) D)
          if Nat.ble best sc then sc else best
      if Nat.ble (Nat.mul (Nat.mul D (Nat.sub p 1)) S)
                 (Nat.mul (Nat.mul p (Nat.sub (Nat.mul pa p) 1)) lp) then
        some best1
      else
        smallPrimeBoundAux p D lp fuel (Nat.add a 1) (Nat.mul pa p) best1

private def smallPrimeBound (fuel p D : ℕ) : Option ℕ :=
  smallPrimeBoundAux p D (logLo p) fuel 0 1 0

private lemma smallPrimeBoundAux_spec (p D lp fuel a pa best v : ℕ)
    (hp : p.Prime) (hD : 0 < D) (hpa : pa = p ^ a)
    (hlp : (lp : ℝ) / (S : ℝ) ≤ Real.log (p : ℝ))
    (hprev : ∀ b < a, primeScore D p b ≤ (best : ℝ) / (S : ℝ))
    (hok : smallPrimeBoundAux p D lp fuel a pa best = some v) :
    ∀ b : ℕ, primeScore D p b ≤ (v : ℝ) / (S : ℝ) := by
  induction fuel generalizing a pa best with
  | zero =>
      simp [smallPrimeBoundAux] at hok
  | succ f ih =>
      unfold smallPrimeBoundAux at hok
      dsimp only at hok
      set sc := Nat.sub (logSigmaRatioHi p a) (Nat.div (Nat.mul a lp) D)
      set best1 := if Nat.beq a 0 then best else if Nat.ble best sc then sc else best
      have hbest_le : best ≤ best1 := by
        dsimp [best1]
        split_ifs with h0 hle
        · exact le_rfl
        · exact Nat.ble_eq.mp hle
        · exact le_rfl
      have ha_ok : primeScore D p a ≤ (best1 : ℝ) / (S : ℝ) := by
        rcases Nat.eq_zero_or_pos a with rfl | ha_pos
        · rw [primeScore_zero]
          positivity
        · have ha_ne : Nat.beq a 0 = false := by
            cases hc : Nat.beq a 0
            · rfl
            · have := Nat.beq_eq.mp hc; omega
          have hsc_le_best1 : sc ≤ best1 := by
            dsimp [best1]
            rw [ha_ne]
            simp only [Bool.false_eq_true, ↓reduceIte]
            split_ifs with hle
            · exact le_rfl
            · by_contra hgt
              exact hle (Nat.ble_eq.mpr (by omega))
          have h1 := log_sigma_div_le_hi hp ha_pos
          have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
          have h2 : (((a * lp) / D : ℕ) : ℝ) / (S : ℝ) ≤ (a : ℝ) * Real.log (p : ℝ) / (D : ℝ) := by
            have hd := nat_div_cast_le (a * lp) D hD
            have hd2 := div_le_div_of_nonneg_right hd S_pos.le
            have h3 : ((a * lp : ℕ) : ℝ) / (D : ℝ) / (S : ℝ) =
                (a : ℝ) * ((lp : ℝ) / (S : ℝ)) / (D : ℝ) := by
              push_cast; ring
            rw [h3] at hd2
            have h4 : (a : ℝ) * ((lp : ℝ) / (S : ℝ)) / (D : ℝ) ≤ (a : ℝ) * Real.log (p : ℝ) / (D : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlp (Nat.cast_nonneg a)) hDpos.le
            exact hd2.trans h4
          have hsub_le : ((logSigmaRatioHi p a : ℕ) : ℝ) - (((a * lp) / D : ℕ) : ℝ) ≤ (sc : ℝ) := by
            dsimp [sc]
            change ((logSigmaRatioHi p a : ℕ) : ℝ) - (((a * lp) / D : ℕ) : ℝ) ≤
              ((logSigmaRatioHi p a - (a * lp) / D : ℕ) : ℝ)
            by_cases hle : (a * lp) / D ≤ logSigmaRatioHi p a
            · rw [Nat.cast_sub hle]
            · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hle), Nat.cast_zero]
              have hlt : (logSigmaRatioHi p a : ℝ) < (((a * lp) / D : ℕ) : ℝ) := by
                exact_mod_cast Nat.lt_of_not_ge hle
              linarith
          have hsc : primeScore D p a ≤ (sc : ℝ) / (S : ℝ) := by
            unfold primeScore
            have hdiv := div_le_div_of_nonneg_right hsub_le S_pos.le
            rw [sub_div] at hdiv
            linarith
          have hmax : (sc : ℝ) / (S : ℝ) ≤ (best1 : ℝ) / (S : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hsc_le_best1) S_pos.le
          exact hsc.trans hmax
      split_ifs at hok with hstop
      · have hv : best1 = v := Option.some.inj hok
        subst hv
        have hstop_le : D * (p - 1) * S ≤ p * (pa * p - 1) * lp := Nat.ble_eq.mp hstop
        intro b
        rcases lt_or_ge b a with hlt | hge
        · have h1 := hprev b hlt
          have h2 : (best : ℝ) / (S : ℝ) ≤ (best1 : ℝ) / (S : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hbest_le) S_pos.le
          exact h1.trans h2
        · refine (primeScore_le_of_step hp hge ?_).trans ha_ok
          have hp2 : 2 ≤ p := hp.two_le
          have hpow : pa * p = p ^ (a + 1) := by rw [hpa, pow_succ]
          rw [hpow] at hstop_le
          have hstopR : (D : ℝ) * ((p : ℝ) - 1) * (S : ℝ) ≤
              (p : ℝ) * ((p : ℝ) ^ (a + 1) - 1) * (lp : ℝ) := by
            have h1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
            have h2 : ((p ^ (a + 1) - 1 : ℕ) : ℝ) = (p : ℝ) ^ (a + 1) - 1 := by
              rw [Nat.cast_sub (Nat.one_le_pow (a + 1) p (by omega))]
              push_cast
              rfl
            have hcast : ((D * (p - 1) * S : ℕ) : ℝ) ≤ ((p * (p ^ (a + 1) - 1) * lp : ℕ) : ℝ) := by
              exact_mod_cast hstop_le
            push_cast at hcast
            rw [h1, h2] at hcast
            exact hcast
          have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
          have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
          have hden_pos : 0 < (p : ℝ) * ((p : ℝ) ^ (a + 1) - 1) := by
            have : (1 : ℝ) < (p : ℝ) ^ (a + 1) := one_lt_pow₀ hp1 (Nat.succ_ne_zero a)
            nlinarith
          rw [div_le_div_iff₀ hden_pos hDpos]
          have hstep1 : ((p : ℝ) - 1) * (D : ℝ) ≤ (p : ℝ) * ((p : ℝ) ^ (a + 1) - 1) * ((lp : ℝ) / (S : ℝ)) := by
            rw [← mul_div_assoc, le_div_iff₀ S_pos]
            linarith
          have hstep2 : (p : ℝ) * ((p : ℝ) ^ (a + 1) - 1) * ((lp : ℝ) / (S : ℝ)) ≤
              (p : ℝ) * ((p : ℝ) ^ (a + 1) - 1) * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_left hlp hden_pos.le
          linarith
      · apply ih (a + 1) (pa * p) best1 (by rw [hpa, pow_succ])
        · intro b hb
          rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
          · have h1 := hprev b hlt
            have h2 : (best : ℝ) / (S : ℝ) ≤ (best1 : ℝ) / (S : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hbest_le) S_pos.le
            exact h1.trans h2
          · exact ha_ok
        · exact hok

private def smallPrimesSum (fuel D : ℕ) : List ℕ → Option ℕ
  | [] => some 0
  | p :: ps =>
      match smallPrimeBound fuel p D with
      | none => none
      | some v =>
          match smallPrimesSum fuel D ps with
          | none => none
          | some r => some (Nat.add v r)

private lemma smallPrimesSum_spec (fuel D : ℕ) (ps : List ℕ) (sm : ℕ)
    (hD : 0 < D) (hnodup : ps.Nodup) (hbound : ∀ p ∈ ps, p < 420)
    (hok : smallPrimesSum fuel D ps = some sm) :
    ∀ F : Finset ℕ, (∀ p ∈ F, p.Prime ∧ p ∈ ps) → ∀ f : ℕ → ℕ,
      ∑ p ∈ F, primeScore D p (f p) ≤ (sm : ℝ) / (S : ℝ) := by
  induction ps generalizing sm with
  | nil =>
      simp only [smallPrimesSum, Option.some.injEq] at hok
      subst hok
      intro F hF f
      have hF0 : F = ∅ := by
        ext p
        simp only [Finset.notMem_empty, iff_false]
        intro hp
        exact (List.not_mem_nil (a := p)) (hF p hp).2
      rw [hF0]
      simp
  | cons p ps ih =>
      dsimp only [smallPrimesSum] at hok
      cases hb : smallPrimeBound fuel p D with
      | none => rw [hb] at hok; simp at hok
      | some v =>
          rw [hb] at hok
          cases hr : smallPrimesSum fuel D ps with
          | none => rw [hr] at hok; simp at hok
          | some r =>
              rw [hr] at hok
              have hsm : v + r = sm := Option.some.inj hok
              have hnd := List.nodup_cons.mp hnodup
              intro F hF f
              let Fp := F.erase p
              have hFp_mem : ∀ q ∈ Fp, q.Prime ∧ q ∈ ps := by
                intro q hq
                have hne : q ≠ p := (Finset.mem_erase.mp hq).1
                have hqF := hF q (Finset.mem_erase.mp hq).2
                rcases List.mem_cons.mp hqF.2 with rfl | hmem
                · exact absurd rfl hne
                · exact ⟨hqF.1, hmem⟩
              have ihr := ih r hnd.2 (fun q hq => hbound q (List.mem_cons_of_mem _ hq)) hr Fp hFp_mem f
              rw [← hsm, Nat.cast_add, add_div]
              by_cases hpF : p ∈ F
              · have hsplit : ∑ q ∈ F, primeScore D q (f q) =
                    primeScore D p (f p) + ∑ q ∈ Fp, primeScore D q (f q) := by
                  rw [← Finset.add_sum_erase F _ hpF]
                rw [hsplit]
                have hp_pr : p.Prime := (hF p hpF).1
                have hp420 : p < 420 := hbound p List.mem_cons_self
                have hv := smallPrimeBoundAux_spec p D (logLo p) fuel 0 1 0 v hp_pr hD rfl
                  (logLo_le hp_pr.one_le (by omega)) (fun b hb => by omega) hb (f p)
                linarith
              · have hFp_eq : Fp = F := Finset.erase_eq_of_notMem hpF
                rw [hFp_eq] at ihr
                have hv0 : (0 : ℝ) ≤ (v : ℝ) / (S : ℝ) := by positivity
                linarith

/- ### Section 4: Wheel-30 single-pass range checker and witness certificate -/

private def block30Set (b : ℕ) : Finset ℕ :=
  {30 * b + 1, 30 * b + 7, 30 * b + 11, 30 * b + 13, 30 * b + 17, 30 * b + 19, 30 * b + 23, 30 * b + 29}

private lemma block30_primes_subset {b p : ℕ} (hb : 1 ≤ b) (hp : p.Prime)
    (hlo : 30 * b ≤ p) (hhi : p < 30 * (b + 1)) : p ∈ block30Set b := by
  have hnot : ∀ d : ℕ, 2 ≤ d → d < 30 → p % d ≠ 0 := by
    intro d hd1 hd2 h0
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
  have h2 := hnot 2 (by omega) (by omega)
  have h3 := hnot 3 (by omega) (by omega)
  have h5 := hnot 5 (by omega) (by omega)
  have hcases : p = 30 * b + 1 ∨ p = 30 * b + 7 ∨ p = 30 * b + 11 ∨ p = 30 * b + 13 ∨
      p = 30 * b + 17 ∨ p = 30 * b + 19 ∨ p = 30 * b + 23 ∨ p = 30 * b + 29 := by
    have hr : p - 30 * b < 30 := by omega
    have hpeq : p = 30 * b + (p - 30 * b) := by omega
    set r := p - 30 * b
    interval_cases r <;> omega
  simp only [block30Set, Finset.mem_insert, Finset.mem_singleton]
  exact hcases

private def wheelSet (b1 b2 : ℕ) : Finset ℕ :=
  (Finset.Ico b1 b2).biUnion (fun b => (block30Set b).filter (fun p => isPrimeBig p))

private lemma wheelSet_disjoint_blocks {b1 b2 : ℕ} (h : b1 ≠ b2) :
    Disjoint (block30Set b1) (block30Set b2) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  simp only [block30Set, Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
  omega

private lemma wheelSet_mem_bounds {b1 b2 p : ℕ} (hp : p ∈ wheelSet b1 b2) :
    30 * b1 ≤ p ∧ p < 30 * b2 ∧ isPrimeBig p = true := by
  simp only [wheelSet, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter, block30Set,
    Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with ⟨b, ⟨hb1, hb2⟩, hres, hpr⟩
  refine ⟨?_, ?_, hpr⟩ <;> omega

private lemma wheelSet_union {b1 b2 b3 : ℕ} (h1 : b1 ≤ b2) (h2 : b2 ≤ b3) :
    wheelSet b1 b3 = wheelSet b1 b2 ∪ wheelSet b2 b3 := by
  unfold wheelSet
  rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, Finset.union_biUnion]

private lemma wheelSet_disjoint {b1 b2 b3 : ℕ} :
    Disjoint (wheelSet b1 b2) (wheelSet b2 b3) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  have h1 := wheelSet_mem_bounds hp1
  have h2 := wheelSet_mem_bounds hp2
  omega

private def stepCandCore (isPr : Bool) (l1 lp D accA accB : ℕ) : Option (ℕ × ℕ) :=
  match isPr with
  | false => some (accA, accB)
  | true =>
      match Nat.ble lp (Nat.mul l1 D) with
      | false => none
      | true => some (Nat.add accA l1, Nat.add accB lp)

private lemma stepCandCore_spec (isPr : Bool) (l1 lp D accA accB a1 b1 : ℕ)
    (hok : stepCandCore isPr l1 lp D accA accB = some (a1, b1)) :
    (isPr = true → lp ≤ l1 * D) ∧
    a1 = accA + (if isPr = true then l1 else 0) ∧
    b1 = accB + (if isPr = true then lp else 0) := by
  cases isPr
  · dsimp only [stepCandCore] at hok
    simp only [Option.some.injEq, Prod.mk.injEq] at hok
    rcases hok with ⟨rfl, rfl⟩
    simp
  · dsimp only [stepCandCore] at hok
    cases hle : Nat.ble lp (Nat.mul l1 D)
    · rw [hle] at hok; simp at hok
    · rw [hle] at hok
      simp only [Option.some.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨rfl, rfl⟩
      exact ⟨fun _ => Nat.ble_eq.mp hle, by simp, by simp⟩

private def stepCand (p D accA accB : ℕ) : Option (ℕ × ℕ) :=
  stepCandCore (isPrimeBig p) (log1pInvHi p) (logLoBig p) D accA accB

private lemma stepCand_spec (p D accA accB a1 b1 : ℕ)
    (hok : stepCand p D accA accB = some (a1, b1)) :
    (isPrimeBig p = true → logLoBig p ≤ log1pInvHi p * D) ∧
    a1 = accA + (if isPrimeBig p = true then log1pInvHi p else 0) ∧
    b1 = accB + (if isPrimeBig p = true then logLoBig p else 0) :=
  stepCandCore_spec (isPrimeBig p) (log1pInvHi p) (logLoBig p) D accA accB a1 b1 hok

private def stepBlock30 (b D accA accB : ℕ) : Option (ℕ × ℕ) :=
  let base := Nat.mul 30 b
  match stepCand (Nat.add base 1) D accA accB with
  | none => none
  | some (a, c) =>
  match stepCand (Nat.add base 7) D a c with
  | none => none
  | some (a, c) =>
  match stepCand (Nat.add base 11) D a c with
  | none => none
  | some (a, c) =>
  match stepCand (Nat.add base 13) D a c with
  | none => none
  | some (a, c) =>
  match stepCand (Nat.add base 17) D a c with
  | none => none
  | some (a, c) =>
  match stepCand (Nat.add base 19) D a c with
  | none => none
  | some (a, c) =>
  match stepCand (Nat.add base 23) D a c with
  | none => none
  | some (a, c) =>
  stepCand (Nat.add base 29) D a c

private lemma sum_filter_block30Set (b : ℕ) (f : ℕ → ℕ) :
    ∑ q ∈ (block30Set b).filter (fun p => isPrimeBig p), f q =
      (if isPrimeBig (30 * b + 1) = true then f (30 * b + 1) else 0) +
      (if isPrimeBig (30 * b + 7) = true then f (30 * b + 7) else 0) +
      (if isPrimeBig (30 * b + 11) = true then f (30 * b + 11) else 0) +
      (if isPrimeBig (30 * b + 13) = true then f (30 * b + 13) else 0) +
      (if isPrimeBig (30 * b + 17) = true then f (30 * b + 17) else 0) +
      (if isPrimeBig (30 * b + 19) = true then f (30 * b + 19) else 0) +
      (if isPrimeBig (30 * b + 23) = true then f (30 * b + 23) else 0) +
      (if isPrimeBig (30 * b + 29) = true then f (30 * b + 29) else 0) := by
  rw [Finset.sum_filter]
  unfold block30Set
  rw [Finset.sum_insert (by simp)]
  rw [Finset.sum_insert (by simp)]
  rw [Finset.sum_insert (by simp)]
  rw [Finset.sum_insert (by simp)]
  rw [Finset.sum_insert (by simp)]
  rw [Finset.sum_insert (by simp)]
  rw [Finset.sum_insert (by simp)]
  rw [Finset.sum_singleton]
  ring

private lemma stepBlock30_spec (b D a1 b1 : ℕ)
    (hok : stepBlock30 b D 0 0 = some (a1, b1)) :
    (∀ q ∈ wheelSet b (b + 1), logLoBig q ≤ log1pInvHi q * D) ∧
    a1 = ∑ q ∈ wheelSet b (b + 1), log1pInvHi q ∧
    b1 = ∑ q ∈ wheelSet b (b + 1), logLoBig q := by
  dsimp only [stepBlock30] at hok
  simp only [nat_add_eq, nat_mul_eq] at hok
  cases h1 : stepCand (30 * b + 1) D 0 0 with
  | none => rw [h1] at hok; simp at hok
  | some p1 =>
  rcases p1 with ⟨x1, y1⟩; rw [h1] at hok; dsimp only at hok
  cases h2 : stepCand (30 * b + 7) D x1 y1 with
  | none => rw [h2] at hok; simp at hok
  | some p2 =>
  rcases p2 with ⟨x2, y2⟩; rw [h2] at hok; dsimp only at hok
  cases h3 : stepCand (30 * b + 11) D x2 y2 with
  | none => rw [h3] at hok; simp at hok
  | some p3 =>
  rcases p3 with ⟨x3, y3⟩; rw [h3] at hok; dsimp only at hok
  cases h4 : stepCand (30 * b + 13) D x3 y3 with
  | none => rw [h4] at hok; simp at hok
  | some p4 =>
  rcases p4 with ⟨x4, y4⟩; rw [h4] at hok; dsimp only at hok
  cases h5 : stepCand (30 * b + 17) D x4 y4 with
  | none => rw [h5] at hok; simp at hok
  | some p5 =>
  rcases p5 with ⟨x5, y5⟩; rw [h5] at hok; dsimp only at hok
  cases h6 : stepCand (30 * b + 19) D x5 y5 with
  | none => rw [h6] at hok; simp at hok
  | some p6 =>
  rcases p6 with ⟨x6, y6⟩; rw [h6] at hok; dsimp only at hok
  cases h7 : stepCand (30 * b + 23) D x6 y6 with
  | none => rw [h7] at hok; simp at hok
  | some p7 =>
  rcases p7 with ⟨x7, y7⟩; rw [h7] at hok; dsimp only at hok
  have s1 := stepCand_spec _ D _ _ _ _ h1
  have s2 := stepCand_spec _ D _ _ _ _ h2
  have s3 := stepCand_spec _ D _ _ _ _ h3
  have s4 := stepCand_spec _ D _ _ _ _ h4
  have s5 := stepCand_spec _ D _ _ _ _ h5
  have s6 := stepCand_spec _ D _ _ _ _ h6
  have s7 := stepCand_spec _ D _ _ _ _ h7
  have s8 := stepCand_spec _ D _ _ _ _ hok
  have hw_eq : wheelSet b (b + 1) = (block30Set b).filter (fun p => isPrimeBig p) := by
    unfold wheelSet
    rw [Nat.Ico_succ_singleton, Finset.singleton_biUnion]
  rw [hw_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    simp only [Finset.mem_filter, block30Set, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with ⟨hres, hpr⟩
    rcases hres with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s1.1 hpr
    · exact s2.1 hpr
    · exact s3.1 hpr
    · exact s4.1 hpr
    · exact s5.1 hpr
    · exact s6.1 hpr
    · exact s7.1 hpr
    · exact s8.1 hpr
  · rw [sum_filter_block30Set]
    omega
  · rw [sum_filter_block30Set]
    omega

private def blockRange : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, _, _ => none
  | fuel + 1, b, len, D =>
      match Nat.beq len 0 with
      | true => some (0, 0)
      | false =>
      match Nat.beq len 1 with
      | true => stepBlock30 b D 0 0
      | false =>
        let h := Nat.div len 2
        match blockRange fuel b h D with
        | none => none
        | some (a1, b1) =>
          match blockRange fuel (Nat.add b h) (Nat.sub len h) D with
          | none => none
          | some (a2, b2) => some (Nat.add a1 a2, Nat.add b1 b2)

private lemma blockRange_spec (fuel b len D a1 b1 : ℕ)
    (hok : blockRange fuel b len D = some (a1, b1)) :
    (∀ q ∈ wheelSet b (b + len), logLoBig q ≤ log1pInvHi q * D) ∧
    a1 = ∑ q ∈ wheelSet b (b + len), log1pInvHi q ∧
    b1 = ∑ q ∈ wheelSet b (b + len), logLoBig q := by
  induction fuel generalizing b len a1 b1 with
  | zero => simp [blockRange] at hok
  | succ f ih =>
      dsimp only [blockRange] at hok
      simp only [nat_add_eq, nat_sub_eq, nat_div_eq] at hok
      cases h0 : Nat.beq len 0
      · rw [h0] at hok; dsimp only at hok
        cases h1 : Nat.beq len 1
        · rw [h1] at hok; dsimp only at hok
          set h := len / 2
          cases r1 : blockRange f b h D with
          | none => rw [r1] at hok; simp at hok
          | some p1 =>
              rcases p1 with ⟨x1, y1⟩
              rw [r1] at hok; dsimp only at hok
              cases r2 : blockRange f (b + h) (len - h) D with
              | none => rw [r2] at hok; simp at hok
              | some p2 =>
                  rcases p2 with ⟨x2, y2⟩
                  rw [r2] at hok
                  simp only [Option.some.injEq, Prod.mk.injEq] at hok
                  rcases hok with ⟨rfl, rfl⟩
                  have ih1 := ih b h x1 y1 r1
                  have ih2 := ih (b + h) (len - h) x2 y2 r2
                  have hle : h ≤ len := Nat.div_le_self len 2
                  have heq : b + h + (len - h) = b + len := by omega
                  rw [heq] at ih2
                  have hunion := wheelSet_union (Nat.le_add_right b h) (Nat.add_le_add_left hle b)
                  have hdisj := wheelSet_disjoint (b1 := b) (b2 := b + h) (b3 := b + len)
                  rw [hunion]
                  refine ⟨?_, ?_, ?_⟩
                  · intro q hq
                    rcases Finset.mem_union.mp hq with hq1 | hq2
                    · exact ih1.1 q hq1
                    · exact ih2.1 q hq2
                  · rw [Finset.sum_union hdisj, ← ih1.2.1, ← ih2.2.1]
                  · rw [Finset.sum_union hdisj, ← ih1.2.2, ← ih2.2.2]
        · have hlen1 : len = 1 := Nat.beq_eq.mp h1
          subst hlen1
          rw [h1] at hok; dsimp only at hok
          exact stepBlock30_spec b D a1 b1 hok
      · have hlen0 : len = 0 := Nat.beq_eq.mp h0
        subst hlen0
        rw [h0] at hok
        simp only [Option.some.injEq, Prod.mk.injEq] at hok
        rcases hok with ⟨rfl, rfl⟩
        simp [wheelSet]

private def bdryCand (p D : ℕ) : ℕ :=
  match isPrimeBig p with
  | false => 0
  | true => Nat.sub (log1pInvHi p) (Nat.div (logLoBig p) D)

private def boundaryBlockSum (b D : ℕ) : ℕ :=
  let base := Nat.mul 30 b
  Nat.add (bdryCand (Nat.add base 1) D)
  (Nat.add (bdryCand (Nat.add base 7) D)
  (Nat.add (bdryCand (Nat.add base 11) D)
  (Nat.add (bdryCand (Nat.add base 13) D)
  (Nat.add (bdryCand (Nat.add base 17) D)
  (Nat.add (bdryCand (Nat.add base 19) D)
  (Nat.add (bdryCand (Nat.add base 23) D)
           (bdryCand (Nat.add base 29) D)))))))

private lemma boundaryBlockSum_eq (b D : ℕ) :
    boundaryBlockSum b D =
      ∑ q ∈ (block30Set b).filter (fun p => isPrimeBig p), (log1pInvHi q - logLoBig q / D) := by
  rw [sum_filter_block30Set]
  unfold boundaryBlockSum bdryCand
  change
    (match isPrimeBig (30 * b + 1) with | false => 0 | true => log1pInvHi (30 * b + 1) - logLoBig (30 * b + 1) / D) +
    ((match isPrimeBig (30 * b + 7) with | false => 0 | true => log1pInvHi (30 * b + 7) - logLoBig (30 * b + 7) / D) +
    ((match isPrimeBig (30 * b + 11) with | false => 0 | true => log1pInvHi (30 * b + 11) - logLoBig (30 * b + 11) / D) +
    ((match isPrimeBig (30 * b + 13) with | false => 0 | true => log1pInvHi (30 * b + 13) - logLoBig (30 * b + 13) / D) +
    ((match isPrimeBig (30 * b + 17) with | false => 0 | true => log1pInvHi (30 * b + 17) - logLoBig (30 * b + 17) / D) +
    ((match isPrimeBig (30 * b + 19) with | false => 0 | true => log1pInvHi (30 * b + 19) - logLoBig (30 * b + 19) / D) +
    ((match isPrimeBig (30 * b + 23) with | false => 0 | true => log1pInvHi (30 * b + 23) - logLoBig (30 * b + 23) / D) +
     (match isPrimeBig (30 * b + 29) with | false => 0 | true => log1pInvHi (30 * b + 29) - logLoBig (30 * b + 29) / D))))))) = _
  have hbm : ∀ x y : ℕ, (match isPrimeBig x with | false => 0 | true => y) =
      (if isPrimeBig x = true then y else 0) := by
    intro x y
    cases isPrimeBig x <;> rfl
  simp only [hbm]
  ring

private lemma global_envelope_bound {n D B sm accA accB fuelS : ℕ} {ps : List ℕ}
    (hn : 0 < n) (hD0 : 0 < D) (hDmax : D ≤ 784533)
    (hB14 : 14 ≤ B) (hPmax : 30 * (B + 1) < 2 ^ 32)
    (hcut : log1pInvHi (30 * (B + 1)) * D ≤ logLoBig (30 * (B + 1)))
    (hnodup : ps.Nodup) (hsb : ∀ q ∈ ps, q < 420)
    (hcov : ∀ p, p.Prime → p < 420 → p ∈ ps)
    (hsm : smallPrimesSum fuelS D ps = some sm)
    (hbig_ok : ∀ q ∈ wheelSet 14 B, logLoBig q ≤ log1pInvHi q * D)
    (hbigA : accA = ∑ q ∈ wheelSet 14 B, log1pInvHi q)
    (hbigB : accB = ∑ q ∈ wheelSet 14 B, logLoBig q)
    (hsub : accB / D ≤ accA) :
    Real.log ((σ 1 n : ℝ) / (n : ℝ)) - Real.log (n : ℝ) / (D : ℝ) ≤
      ((sm + boundaryBlockSum B D + accA - accB / D : ℕ) : ℝ) / (S : ℝ) := by
  rw [log_sigma_div_sub_log_div n D hn]
  let Pmid := 30 * B
  let Pcut := 30 * (B + 1)
  let F1 := n.primeFactors.filter (fun p => p < 420)
  let F2 := n.primeFactors.filter (fun p => 420 ≤ p ∧ p < Pmid)
  let F3 := n.primeFactors.filter (fun p => Pmid ≤ p ∧ p < Pcut)
  let F4 := n.primeFactors.filter (fun p => Pcut ≤ p)
  have hPmid420 : 420 ≤ Pmid := by omega
  have hPmid_le : Pmid ≤ Pcut := by omega
  have hpart : ∑ p ∈ n.primeFactors, primeScore D p (n.factorization p) =
      (∑ p ∈ F1, primeScore D p (n.factorization p)) +
      (∑ p ∈ F2, primeScore D p (n.factorization p)) +
      (∑ p ∈ F3, primeScore D p (n.factorization p)) +
      (∑ p ∈ F4, primeScore D p (n.factorization p)) := by
    have h12 : n.primeFactors.filter (fun p => p < Pmid) = F1 ∪ F2 := by
      ext p; simp only [F1, F2, Finset.mem_union, Finset.mem_filter]; constructor
      · intro ⟨hp, hlt⟩
        rcases lt_or_ge p 420 with h | h
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, h, hlt⟩
      · rintro (⟨hp, h⟩ | ⟨hp, _, hlt⟩)
        · exact ⟨hp, lt_of_lt_of_le h hPmid420⟩
        · exact ⟨hp, hlt⟩
    have hd12 : Disjoint F1 F2 := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [F1, F2, Finset.mem_filter] at hp1 hp2; omega
    have h123 : n.primeFactors.filter (fun p => p < Pcut) = n.primeFactors.filter (fun p => p < Pmid) ∪ F3 := by
      ext p; simp only [F3, Finset.mem_union, Finset.mem_filter]; constructor
      · intro ⟨hp, hlt⟩
        rcases lt_or_ge p Pmid with h | h
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, h, hlt⟩
      · rintro (⟨hp, h⟩ | ⟨hp, _, hlt⟩)
        · exact ⟨hp, lt_of_lt_of_le h hPmid_le⟩
        · exact ⟨hp, hlt⟩
    have hd3 : Disjoint (n.primeFactors.filter (fun p => p < Pmid)) F3 := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [F3, Finset.mem_filter] at hp1 hp2; omega
    have hall : n.primeFactors = n.primeFactors.filter (fun p => p < Pcut) ∪ F4 := by
      ext p; simp only [F4, Finset.mem_union, Finset.mem_filter]; constructor
      · intro hp
        rcases lt_or_ge p Pcut with h | h
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, h⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hd4 : Disjoint (n.primeFactors.filter (fun p => p < Pcut)) F4 := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [F4, Finset.mem_filter] at hp1 hp2; omega
    conv_lhs => rw [hall]
    rw [Finset.sum_union hd4, h123, Finset.sum_union hd3, h12, Finset.sum_union hd12]
  rw [hpart]
  have hF4 : ∑ p ∈ F4, primeScore D p (n.factorization p) ≤ 0 := by
    apply Finset.sum_nonpos
    intro p hp
    simp only [F4, Finset.mem_filter] at hp
    exact big_prime_cutoff_nonpos (Nat.prime_of_mem_primeFactors hp.1) (by omega) hPmax hp.2 hD0 hDmax hcut
  have hF1 : ∑ p ∈ F1, primeScore D p (n.factorization p) ≤ (sm : ℝ) / (S : ℝ) := by
    apply smallPrimesSum_spec fuelS D ps sm hD0 hnodup hsb hsm F1
    intro p hp
    simp only [F1, Finset.mem_filter] at hp
    have hpr := Nat.prime_of_mem_primeFactors hp.1
    exact ⟨hpr, hcov p hpr hp.2⟩
  have hF2 : ∑ p ∈ F2, primeScore D p (n.factorization p) ≤
      (accA : ℝ) / (S : ℝ) - (accB : ℝ) / ((S : ℝ) * (D : ℝ)) := by
    have hsub2 : F2 ⊆ wheelSet 14 B := by
      intro p hp
      simp only [F2, Finset.mem_filter] at hp
      have hpr := Nat.prime_of_mem_primeFactors hp.1
      have hblk : p / 30 ∈ Finset.Ico 14 B := by
        rw [Finset.mem_Ico]
        omega
      have hlo : 30 * (p / 30) ≤ p := by omega
      have hhi : p < 30 * (p / 30 + 1) := by omega
      have hmem := block30_primes_subset (by omega) hpr hlo hhi
      simp only [wheelSet, Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨p / 30, hblk, hmem, prime_imp_isPrimeBig hpr hp.2.1⟩
    have h1 : ∑ p ∈ F2, primeScore D p (n.factorization p) ≤
        ∑ p ∈ F2, (((log1pInvHi p : ℕ) : ℝ) / (S : ℝ) - ((logLoBig p : ℕ) : ℝ) / ((S : ℝ) * (D : ℝ))) := by
      apply Finset.sum_le_sum
      intro p hp
      have hmem := hsub2 hp
      simp only [F2, Finset.mem_filter] at hp
      have hpr := Nat.prime_of_mem_primeFactors hp.1
      exact big_prime_mid_le hpr hp.2.1 (by omega) hD0 hDmax (hbig_ok p hmem)
    have h2 : ∑ p ∈ F2, (((log1pInvHi p : ℕ) : ℝ) / (S : ℝ) - ((logLoBig p : ℕ) : ℝ) / ((S : ℝ) * (D : ℝ))) ≤
        ∑ p ∈ wheelSet 14 B, (((log1pInvHi p : ℕ) : ℝ) / (S : ℝ) - ((logLoBig p : ℕ) : ℝ) / ((S : ℝ) * (D : ℝ))) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub2
      intro q hq _
      have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hleR : ((logLoBig q : ℕ) : ℝ) ≤ ((log1pInvHi q : ℕ) : ℝ) * (D : ℝ) := by
        exact_mod_cast hbig_ok q hq
      have hdiv : ((logLoBig q : ℕ) : ℝ) / ((S : ℝ) * (D : ℝ)) ≤ ((log1pInvHi q : ℕ) : ℝ) / (S : ℝ) := by
        rw [div_le_div_iff₀ (mul_pos S_pos hDpos) S_pos]
        nlinarith [S_pos]
      linarith
    have h3 : ∑ p ∈ wheelSet 14 B, (((log1pInvHi p : ℕ) : ℝ) / (S : ℝ) - ((logLoBig p : ℕ) : ℝ) / ((S : ℝ) * (D : ℝ))) =
        (accA : ℝ) / (S : ℝ) - (accB : ℝ) / ((S : ℝ) * (D : ℝ)) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, hbigA, hbigB]
      push_cast
      rfl
    linarith
  have hF3 : ∑ p ∈ F3, primeScore D p (n.factorization p) ≤ (boundaryBlockSum B D : ℝ) / (S : ℝ) := by
    let Sb := (block30Set B).filter (fun p => isPrimeBig p)
    have hsub3 : F3 ⊆ Sb := by
      intro p hp
      simp only [F3, Sb, Finset.mem_filter] at hp ⊢
      have hpr := Nat.prime_of_mem_primeFactors hp.1
      exact ⟨block30_primes_subset (by omega) hpr hp.2.1 hp.2.2, prime_imp_isPrimeBig hpr (by omega)⟩
    have h1 : ∑ p ∈ F3, primeScore D p (n.factorization p) ≤
        ∑ p ∈ F3, ((log1pInvHi p - logLoBig p / D : ℕ) : ℝ) / (S : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      simp only [F3, Finset.mem_filter] at hp
      exact big_prime_bdry_le (Nat.prime_of_mem_primeFactors hp.1) (by omega) (by omega) hD0 hDmax
    have h2 : ∑ p ∈ F3, ((log1pInvHi p - logLoBig p / D : ℕ) : ℝ) / (S : ℝ) ≤
        ∑ p ∈ Sb, ((log1pInvHi p - logLoBig p / D : ℕ) : ℝ) / (S : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub3 (fun _ _ _ => by positivity)
    have h3 : ∑ p ∈ Sb, ((log1pInvHi p - logLoBig p / D : ℕ) : ℝ) / (S : ℝ) =
        (boundaryBlockSum B D : ℝ) / (S : ℝ) := by
      rw [← Finset.sum_div, boundaryBlockSum_eq]
      push_cast
      rfl
    linarith
  have hdiv_le : ((accB / D : ℕ) : ℝ) / (S : ℝ) ≤ (accB : ℝ) / ((S : ℝ) * (D : ℝ)) := by
    have h := nat_div_cast_le accB D hD0
    have h2 := div_le_div_of_nonneg_right h S_pos.le
    simpa [div_div, mul_comm] using h2
  have hcast : ((sm + boundaryBlockSum B D + accA - accB / D : ℕ) : ℝ) / (S : ℝ) =
      (sm : ℝ) / (S : ℝ) + (boundaryBlockSum B D : ℝ) / (S : ℝ) +
      (accA : ℝ) / (S : ℝ) - ((accB / D : ℕ) : ℝ) / (S : ℝ) := by
    have hle : accB / D ≤ sm + boundaryBlockSum B D + accA := by omega
    rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_add, sub_div, add_div, add_div]
  linarith

private abbrev Witness := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private def checkWitnesses (fuelB fuelS : ℕ) (ps : List ℕ) (prevD prevB accA accB : ℕ) : List Witness → Bool
  | [] => true
  | (D, B, ln, ld, rn, rd) :: rest =>
      let Pcut := Nat.mul 30 (Nat.add B 1)
      if Nat.ble prevD D && Nat.ble 1 D && Nat.ble D 784533 &&
         Nat.ble 14 prevB && Nat.ble prevB B && Nat.ble Pcut 1000000 &&
         Nat.ble 1 ld && Nat.ble (Nat.add ld 1) ln && Nat.ble (Nat.div ln ld) 1000000 &&
         Nat.ble 1 rd && Nat.ble (Nat.add rd 1) rn && Nat.ble (Nat.div rn rd) 1000000 &&
         Nat.ble (Nat.mul (log1pInvHi Pcut) D) (logLoBig Pcut) then
        match blockRange fuelB prevB (Nat.sub B prevB) D with
        | none => false
        | some (segA, segB) =>
          let accA1 := Nat.add accA segA
          let accB1 := Nat.add accB segB
          match smallPrimesSum fuelS D ps with
          | none => false
          | some sm =>
            let bdry := boundaryBlockSum B D
            if Nat.ble (Nat.div accB1 D) accA1 then
              let C := Nat.sub (Nat.add (Nat.add sm bdry) accA1) (Nat.div accB1 D)
              let lL := logRatLo ln ld
              let lR := logRatLo rn rd
              if Nat.ble S lL && Nat.ble (Nat.div lL S) 1000000 &&
                 Nat.ble S lR && Nat.ble (Nat.div lR S) 1000000 &&
                 Nat.ble (Nat.add (Nat.add (Nat.add C (Nat.div (Nat.mul ln S) (Nat.mul ld D))) 1) 1)
                         (Nat.add gammaLo (logLogRatLo ln ld)) &&
                 Nat.ble (Nat.add (Nat.add (Nat.add C (Nat.div (Nat.mul rn S) (Nat.mul rd D))) 1) 1)
                         (Nat.add gammaLo (logLogRatLo rn rd)) then
                checkWitnesses fuelB fuelS ps D B accA1 accB1 rest
              else false
            else false
      else false

private lemma checkWitnesses_sound (fuelB fuelS : ℕ) (ps : List ℕ)
    (hnodup : ps.Nodup) (hsb : ∀ q ∈ ps, q < 420) (hcov : ∀ p, p.Prime → p < 420 → p ∈ ps)
    (prevD prevB accA accB : ℕ) (ws : List Witness)
    (hprevB14 : 14 ≤ prevB)
    (hprev_ok : ∀ q ∈ wheelSet 14 prevB, logLoBig q ≤ log1pInvHi q * prevD)
    (hprevA : accA = ∑ q ∈ wheelSet 14 prevB, log1pInvHi q)
    (hprevB : accB = ∑ q ∈ wheelSet 14 prevB, logLoBig q)
    (hcert : checkWitnesses fuelB fuelS ps prevD prevB accA accB ws = true) :
    ∀ w ∈ ws, ∀ n : ℕ, 0 < n →
      (w.2.2.1 : ℝ) / (w.2.2.2.1 : ℝ) ≤ Real.log (n : ℝ) →
      Real.log (n : ℝ) ≤ (w.2.2.2.2.1 : ℝ) / (w.2.2.2.2.2 : ℝ) →
      Real.log ((σ 1 n : ℝ) / (n : ℝ)) < Real.eulerMascheroniConstant + Real.log (Real.log (Real.log (n : ℝ))) := by
  induction ws generalizing prevD prevB accA accB with
  | nil =>
      intro w hw; simp at hw
  | cons w rest ih =>
      rcases w with ⟨D, B, ln, ld, rn, rd⟩
      dsimp only [checkWitnesses] at hcert
      simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq] at hcert
      split_ifs at hcert with hcond
      · cases hseg : blockRange fuelB prevB (B - prevB) D with
        | none => rw [hseg] at hcert; simp at hcert
        | some seg =>
          rcases seg with ⟨segA, segB⟩
          rw [hseg] at hcert; dsimp only at hcert
          cases hsm : smallPrimesSum fuelS D ps with
          | none => rw [hsm] at hcert; simp at hcert
          | some sm =>
            rw [hsm] at hcert; dsimp only at hcert
            split_ifs at hcert with hsub hcheck
            · simp only [Bool.and_eq_true, Nat.ble_eq] at hcond hcheck
              have hprevD_le : prevD ≤ D := hcond.1.1.1.1.1.1.1.1.1.1.1.1
              have hD0 : 0 < D := by have := hcond.1.1.1.1.1.1.1.1.1.1.1.2; omega
              have hDmax : D ≤ 784533 := hcond.1.1.1.1.1.1.1.1.1.1.2
              have hprevB_le : prevB ≤ B := hcond.1.1.1.1.1.1.1.1.2
              have hPmax : 30 * (B + 1) < 2 ^ 32 := by have := hcond.1.1.1.1.1.1.1.2; omega
              have hld0 : 0 < ld := by have := hcond.1.1.1.1.1.1.2; omega
              have hld_lt : ld < ln := by have := hcond.1.1.1.1.1.2; omega
              have hln_lt : ln / ld < 2 ^ 32 := by have := hcond.1.1.1.1.2; omega
              have hrd0 : 0 < rd := by have := hcond.1.1.1.2; omega
              have hrd_lt : rd < rn := by have := hcond.1.1.2; omega
              have hrn_lt : rn / rd < 2 ^ 32 := by have := hcond.1.2; omega
              have hcut : log1pInvHi (30 * (B + 1)) * D ≤ logLoBig (30 * (B + 1)) := hcond.2
              have hsub_le : (accB + segB) / D ≤ accA + segA := Nat.ble_eq.mp hsub
              have hsegS := blockRange_spec fuelB prevB (B - prevB) D segA segB hseg
              have hB_eq : prevB + (B - prevB) = B := Nat.add_sub_of_le hprevB_le
              rw [hB_eq] at hsegS
              have hB14 : 14 ≤ B := hprevB14.trans hprevB_le
              have hunion := wheelSet_union hprevB14 hprevB_le
              have hdisj := wheelSet_disjoint (b1 := 14) (b2 := prevB) (b3 := B)
              have hbig_ok : ∀ q ∈ wheelSet 14 B, logLoBig q ≤ log1pInvHi q * D := by
                intro q hq
                rw [hunion] at hq
                rcases Finset.mem_union.mp hq with hq1 | hq2
                · exact (hprev_ok q hq1).trans (Nat.mul_le_mul_left _ hprevD_le)
                · exact hsegS.1 q hq2
              have haccA1 : accA + segA = ∑ q ∈ wheelSet 14 B, log1pInvHi q := by
                rw [hunion, Finset.sum_union hdisj, hprevA, hsegS.2.1]
              have haccB1 : accB + segB = ∑ q ∈ wheelSet 14 B, logLoBig q := by
                rw [hunion, Finset.sum_union hdisj, hprevB, hsegS.2.2]
              intro w1 hw1
              rw [List.mem_cons] at hw1
              rcases hw1 with rfl | hrest
              · intro n hn htL htR
                dsimp only at htL htR
                set accA1 := accA + segA
                set accB1 := accB + segB
                set C := sm + boundaryBlockSum B D + accA1 - accB1 / D
                have henv := global_envelope_bound hn hD0 hDmax hB14 hPmax hcut hnodup hsb hcov hsm hbig_ok
                  haccA1 haccB1 hsub_le
                have hSL : S ≤ logRatLo ln ld := hcheck.1.1.1.1.1
                have hLlt : logRatLo ln ld / S < 2 ^ 32 := by have := hcheck.1.1.1.1.2; omega
                have hSR : S ≤ logRatLo rn rd := hcheck.1.1.1.2
                have hRlt : logRatLo rn rd / S < 2 ^ 32 := by have := hcheck.1.1.2; omega
                have hL_nat : C + (ln * S) / (ld * D) + 1 < gammaLo + logLogRatLo ln ld := by
                  have := hcheck.1.2; omega
                have hR_nat : C + (rn * S) / (rd * D) + 1 < gammaLo + logLogRatLo rn rd := by
                  have := hcheck.2; omega
                have hL_gt1 : (1 : ℝ) < (ln : ℝ) / (ld : ℝ) := by
                  rw [one_lt_div (by exact_mod_cast hld0)]
                  exact_mod_cast hld_lt
                have hL_ok : (C : ℝ) / (S : ℝ) + ((ln : ℝ) / (ld : ℝ)) / (D : ℝ) <
                    Real.eulerMascheroniConstant + Real.log (Real.log ((ln : ℝ) / (ld : ℝ))) := by
                  have hceil : ((ln : ℝ) / (ld : ℝ)) / (D : ℝ) ≤ (((ln * S) / (ld * D) + 1 : ℕ) : ℝ) / (S : ℝ) := by
                    have hd := div_le_nat_div_add_one (ln * S) (ld * D) (mul_pos hld0 hD0)
                    have hd2 := div_le_div_of_nonneg_right hd S_pos.le
                    refine le_trans (le_of_eq ?_) hd2
                    have hS : (S : ℝ) ≠ 0 := S_pos.ne'
                    have hldR : (ld : ℝ) ≠ 0 := by exact_mod_cast hld0.ne'
                    have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD0.ne'
                    push_cast
                    field_simp [hS, hldR, hDR]
                  have hll := logLogRatLo_le hld0 hld_lt.le hln_lt hSL hLlt
                  have hnatR : ((C + (ln * S) / (ld * D) + 1 : ℕ) : ℝ) / (S : ℝ) <
                      ((gammaLo + logLogRatLo ln ld : ℕ) : ℝ) / (S : ℝ) :=
                    div_lt_div_of_pos_right (by exact_mod_cast hL_nat) S_pos
                  have hsplit1 : ((C + (ln * S) / (ld * D) + 1 : ℕ) : ℝ) / (S : ℝ) =
                      (C : ℝ) / (S : ℝ) + (((ln * S) / (ld * D) + 1 : ℕ) : ℝ) / (S : ℝ) := by
                    push_cast; ring
                  have hsplit2 : ((gammaLo + logLogRatLo ln ld : ℕ) : ℝ) / (S : ℝ) =
                      (gammaLo : ℝ) / (S : ℝ) + ((logLogRatLo ln ld : ℕ) : ℝ) / (S : ℝ) := by
                    push_cast; ring
                  linarith [gammaLo_le, hll, hceil, hnatR, hsplit1, hsplit2]
                have hR_ok : (C : ℝ) / (S : ℝ) + ((rn : ℝ) / (rd : ℝ)) / (D : ℝ) <
                    Real.eulerMascheroniConstant + Real.log (Real.log ((rn : ℝ) / (rd : ℝ))) := by
                  have hceil : ((rn : ℝ) / (rd : ℝ)) / (D : ℝ) ≤ (((rn * S) / (rd * D) + 1 : ℕ) : ℝ) / (S : ℝ) := by
                    have hd := div_le_nat_div_add_one (rn * S) (rd * D) (mul_pos hrd0 hD0)
                    have hd2 := div_le_div_of_nonneg_right hd S_pos.le
                    refine le_trans (le_of_eq ?_) hd2
                    have hS : (S : ℝ) ≠ 0 := S_pos.ne'
                    have hrdR : (rd : ℝ) ≠ 0 := by exact_mod_cast hrd0.ne'
                    have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD0.ne'
                    push_cast
                    field_simp [hS, hrdR, hDR]
                  have hll := logLogRatLo_le hrd0 hrd_lt.le hrn_lt hSR hRlt
                  have hnatR : ((C + (rn * S) / (rd * D) + 1 : ℕ) : ℝ) / (S : ℝ) <
                      ((gammaLo + logLogRatLo rn rd : ℕ) : ℝ) / (S : ℝ) :=
                    div_lt_div_of_pos_right (by exact_mod_cast hR_nat) S_pos
                  have hsplit1 : ((C + (rn * S) / (rd * D) + 1 : ℕ) : ℝ) / (S : ℝ) =
                      (C : ℝ) / (S : ℝ) + (((rn * S) / (rd * D) + 1 : ℕ) : ℝ) / (S : ℝ) := by
                    push_cast; ring
                  have hsplit2 : ((gammaLo + logLogRatLo rn rd : ℕ) : ℝ) / (S : ℝ) =
                      (gammaLo : ℝ) / (S : ℝ) + ((logLogRatLo rn rd : ℕ) : ℝ) / (S : ℝ) := by
                    push_cast; ring
                  linarith [gammaLo_le, hll, hceil, hnatR, hsplit1, hsplit2]
                have hlin := log_log_linear_bound hL_gt1 htL htR hL_ok hR_ok
                linarith
              · exact ih D B (accA + segA) (accB + segB) hB14 hbig_ok haccA1 haccB1 hcert w1 hrest

private def witnesses : List Witness := [
  (27, 14, 89, 10, 139, 10),
  (58, 14, 139, 10, 28, 1),
  (151, 14, 28, 1, 58, 1),
  (373, 14, 58, 1, 119, 1),
  (847, 14, 119, 1, 226, 1),
  (1680, 14, 226, 1, 385, 1),
  (3056, 16, 385, 1, 629, 1),
  (5261, 26, 629, 1, 987, 1),
  (8597, 40, 987, 1, 1480, 1),
  (13286, 59, 1480, 1, 2125, 1),
  (19490, 83, 2125, 1, 2944, 1),
  (28149, 115, 2944, 1, 4033, 1),
  (39020, 154, 4033, 1, 5329, 1),
  (53287, 203, 5329, 1, 6978, 1),
  (70064, 260, 6978, 1, 8829, 1),
  (91006, 329, 8829, 1, 11102, 1),
  (114215, 404, 11102, 1, 13536, 1),
  (142219, 493, 13536, 1, 16419, 1),
  (176011, 598, 16419, 1, 19781, 1),
  (216121, 721, 19781, 1, 23744, 1),
  (257213, 845, 23744, 1, 27648, 1),
  (304000, 984, 27648, 1, 32063, 1),
  (357300, 1140, 32063, 1, 37047, 1),
  (422606, 1329, 37047, 1, 42973, 1),
  (493168, 1531, 42973, 1, 49245, 1),
  (570516, 1749, 49245, 1, 56135, 1),
  (653297, 1981, 56135, 1, 63307, 1),
  (742350, 2227, 63307, 1, 70903, 1),
  (784533, 2343, 70903, 1, 74500, 1)
]

private def checkChain (curN curD : ℕ) : List Witness → Bool
  | [] => curN == 74500 && curD == 1
  | (_, _, ln, ld, rn, rd) :: rest =>
      curN * ld == curD * ln && 0 < ld && 0 < rd && checkChain rn rd rest

private lemma checkChain_cover_lt (curN curD : ℕ) (hcurD : 0 < curD) (ws : List Witness)
    (hc : checkChain curN curD ws = true) (t : ℝ)
    (htL : (curN : ℝ) / (curD : ℝ) ≤ t) (htR : t < 74500) :
    ∃ w ∈ ws, (w.2.2.1 : ℝ) / (w.2.2.2.1 : ℝ) ≤ t ∧
      t ≤ (w.2.2.2.2.1 : ℝ) / (w.2.2.2.2.2 : ℝ) := by
  induction ws generalizing curN curD with
  | nil =>
      simp only [checkChain, Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨rfl, rfl⟩
      norm_num at htL
      linarith
  | cons w rest ih =>
      rcases w with ⟨D, B, ln, ld, rn, rd⟩
      simp only [checkChain, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨⟨heq, hld0⟩, hrd0⟩, hrest⟩
      have hcur_eq : (curN : ℝ) / (curD : ℝ) = (ln : ℝ) / (ld : ℝ) := by
        have hcurDR : (curD : ℝ) ≠ 0 := by exact_mod_cast hcurD.ne'
        have hldR : (ld : ℝ) ≠ 0 := by exact_mod_cast hld0.ne'
        rw [div_eq_div_iff hcurDR hldR]
        have hcast : ((curN * ld : ℕ) : ℝ) = ((curD * ln : ℕ) : ℝ) := by exact_mod_cast heq
        push_cast at hcast
        linarith
      rw [hcur_eq] at htL
      rcases le_or_gt t ((rn : ℝ) / (rd : ℝ)) with hle | hgt
      · exact ⟨(D, B, ln, ld, rn, rd), List.mem_cons_self, htL, hle⟩
      · obtain ⟨w1, hw1, h1, h2⟩ := ih rn rd hrd0 hrest hgt.le
        exact ⟨w1, List.mem_cons_of_mem _ hw1, h1, h2⟩

private lemma witnesses_cert : checkWitnesses 14 25 smallPrimes 0 14 0 0 witnesses = true := by
  decide +kernel

private lemma witnesses_chain : checkChain 89 10 witnesses = true := by
  decide +kernel

private lemma log_7560_ge : (89 : ℝ) / 10 ≤ Real.log (7560 : ℝ) := by
  have h1 := logRatLo_le (num := 7560) (den := 1) (by decide) (by decide) (by decide)
  have h2 : 89 * (S / 10) ≤ logRatLo 7560 1 := by decide +kernel
  have h3 : (89 : ℝ) / 10 = ((89 * (S / 10) : ℕ) : ℝ) / (S : ℝ) := by
    have hdiv : S / 10 = 100000000 := by decide
    rw [hdiv]
    norm_num [S]
  have h4 : ((89 * (S / 10) : ℕ) : ℝ) / (S : ℝ) ≤ ((logRatLo 7560 1 : ℕ) : ℝ) / (S : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast h2) S_pos.le
  simp only [Nat.cast_one, div_one] at h1
  linarith

private lemma main_bound_ge_7560 (n : ℕ) (hn7560 : 7560 ≤ n) (hlog_lt : Real.log (n : ℝ) < 74500) :
    (σ 1 n : ℝ) < Real.exp eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
  have hn_pos : 0 < n := lt_of_lt_of_le (by decide : 0 < 7560) hn7560
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hlog_ge : (89 : ℝ) / 10 ≤ Real.log (n : ℝ) :=
    log_7560_ge.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn7560))
  obtain ⟨w, hw, htL, htR⟩ :=
    checkChain_cover_lt 89 10 (by decide) witnesses witnesses_chain (Real.log (n : ℝ)) hlog_ge hlog_lt
  have hsb : ∀ q ∈ smallPrimes, q < 420 := by decide +kernel
  have hsound := checkWitnesses_sound 14 25 smallPrimes smallPrimes_nodup hsb
    (fun p hp hlt => smallPrimes_cover hp hlt) 0 14 0 0 witnesses le_rfl
    (fun q hq => by simp [wheelSet] at hq) (by simp [wheelSet]) (by simp [wheelSet]) witnesses_cert
  have hlt := hsound w hw n hn_pos htL htR
  have hσ_pos : (0 : ℝ) < (σ 1 n : ℝ) := by
    have hpos : 0 < σ 1 n := by
      rw [ArithmeticFunction.sigma_apply]
      exact Finset.sum_pos (fun i hi => pow_pos (Nat.pos_of_mem_divisors hi) _)
        ⟨1, Nat.one_mem_divisors.mpr hn_pos.ne'⟩
    exact_mod_cast hpos
  have hloglog_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos (by linarith)
  rw [mul_right_comm, ← div_lt_iff₀ hnR_pos]
  apply (Real.log_lt_log_iff (div_pos hσ_pos hnR_pos) (mul_pos (Real.exp_pos _) hloglog_pos)).mp
  rwa [Real.log_mul (Real.exp_pos _).ne' hloglog_pos.ne', Real.log_exp]

/- ### Section 6: Finite range 5040 < n < 7560 -/

private def sumDivAux (n : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | d + 1, acc =>
      let d' := Nat.add d 1
      let acc' :=
        if Nat.beq (Nat.mod n d') 0 then
          let q := Nat.div n d'
          if Nat.blt d' q then Nat.add acc (Nat.add d' q)
          else if Nat.beq d' q then Nat.add acc d'
          else acc
        else acc
      sumDivAux n d acc'

private def divPairTerm (n d : ℕ) : ℕ :=
  if d ∣ n then
    if d < n / d then d + n / d else if d = n / d then d else 0
  else 0

private lemma sumDivAux_eq (n k acc : ℕ) :
    sumDivAux n k acc = acc + ∑ d ∈ Finset.Icc 1 k, divPairTerm n d := by
  induction k generalizing acc with
  | zero =>
      simp [sumDivAux]
  | succ k ih =>
      rw [sumDivAux, ih]
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hIcc, Finset.sum_insert hnot]
      have hterm : (if Nat.beq (Nat.mod n (Nat.add k 1)) 0 then
          let q := Nat.div n (Nat.add k 1)
          if Nat.blt (Nat.add k 1) q then Nat.add acc (Nat.add (Nat.add k 1) q)
          else if Nat.beq (Nat.add k 1) q then Nat.add acc (Nat.add k 1)
          else acc
        else acc) = acc + divPairTerm n (k + 1) := by
        have hdvd : (Nat.beq (Nat.mod n (Nat.add k 1)) 0 = true) ↔ (k + 1 ∣ n) := by
          change (Nat.beq (n % (k + 1)) 0 = true) ↔ (k + 1 ∣ n)
          rw [Nat.beq_eq, Nat.dvd_iff_mod_eq_zero]
        unfold divPairTerm
        by_cases h1 : k + 1 ∣ n
        · have h1b : Nat.beq (Nat.mod n (Nat.add k 1)) 0 = true := hdvd.mpr h1
          rw [if_pos h1b, if_pos h1]
          dsimp only
          by_cases h2 : k + 1 < n / (k + 1)
          · have h2b : Nat.blt (Nat.add k 1) (Nat.div n (Nat.add k 1)) = true := by
              change Nat.blt (k + 1) (n / (k + 1)) = true
              exact Nat.blt_eq.mpr h2
            rw [if_pos h2b, if_pos h2]
            rfl
          · have h2b : Nat.blt (Nat.add k 1) (Nat.div n (Nat.add k 1)) = false := by
              change Nat.blt (k + 1) (n / (k + 1)) = false
              exact Bool.eq_false_iff.mpr (mt Nat.blt_eq.mp h2)
            rw [if_neg (by rw [h2b]; decide), if_neg h2]
            by_cases h3 : k + 1 = n / (k + 1)
            · have h3b : Nat.beq (Nat.add k 1) (Nat.div n (Nat.add k 1)) = true := by
                change Nat.beq (k + 1) (n / (k + 1)) = true
                exact Nat.beq_eq.mpr h3
              rw [if_pos h3b, if_pos h3]
              rfl
            · have h3b : Nat.beq (Nat.add k 1) (Nat.div n (Nat.add k 1)) = false := by
                change Nat.beq (k + 1) (n / (k + 1)) = false
                exact Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp h3)
              rw [if_neg (by rw [h3b]; decide), if_neg h3, add_zero]
        · have h1b : Nat.beq (Nat.mod n (Nat.add k 1)) 0 = false := by
            rw [Bool.eq_false_iff]
            exact mt hdvd.mp h1
          rw [if_neg (by rw [h1b]; decide), if_neg h1, add_zero]
      rw [hterm]
      omega

private lemma sumDivAux_eq_sigma (n k : ℕ) (hn : 0 < n) (hk : n < (k + 1) ^ 2) :
    sumDivAux n k 0 = σ 1 n := by
  rw [sumDivAux_eq, zero_add, ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  set D := n.divisors
  set Dlt := D.filter (fun d => d < n / d)
  set Dge := D.filter (fun d => ¬ (d < n / d))
  set Deq := Dge.filter (fun d => d = n / d)
  set Dgt := Dge.filter (fun d => ¬ (d = n / d))
  have hsplit1 : ∑ d ∈ Dlt, d + ∑ d ∈ Dge, d = ∑ d ∈ D, d :=
    Finset.sum_filter_add_sum_filter_not D (fun d => d < n / d) (fun d => d)
  have hsplit2 : ∑ d ∈ Deq, d + ∑ d ∈ Dgt, d = ∑ d ∈ Dge, d :=
    Finset.sum_filter_add_sum_filter_not Dge (fun d => d = n / d) (fun d => d)
  have hbij : ∑ d ∈ Dlt, (n / d) = ∑ d ∈ Dgt, d := by
    refine Finset.sum_bij (fun d _ => n / d) ?_ ?_ ?_ ?_
    · intro d hd
      have hd' := Finset.mem_filter.mp hd
      have hdD := Nat.mem_divisors.mp hd'.1
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdD.1 hn
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdD.1
      have hq_pos : 0 < n / d := lt_trans hd_pos hd'.2
      have hq_dvd : n / d ∣ n := ⟨d, by linarith⟩
      have hnq : n / (n / d) = d :=
        calc n / (n / d) = (d * (n / d)) / (n / d) := by rw [hmul]
          _ = d := Nat.mul_div_cancel d hq_pos
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hq_dvd, hn.ne'⟩, ?_⟩, ?_⟩
      · rw [hnq]; omega
      · rw [hnq]; omega
    · intro d1 hd1 d2 hd2 heq
      have h1 := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd1).1).1
      have h2 := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd2).1).1
      have hm1 : d1 * (n / d1) = n := Nat.mul_div_cancel' h1
      have hm2 : d2 * (n / d2) = n := Nat.mul_div_cancel' h2
      have hq1_pos : 0 < n / d1 :=
        lt_trans (Nat.pos_of_dvd_of_pos h1 hn) (Finset.mem_filter.mp hd1).2
      have hmul_eq : d1 * (n / d1) = d2 * (n / d1) :=
        calc d1 * (n / d1) = n := hm1
          _ = d2 * (n / d2) := hm2.symm
          _ = d2 * (n / d1) := by rw [heq]
      exact Nat.eq_of_mul_eq_mul_right hq1_pos hmul_eq
    · intro q hq
      have hq1 := Finset.mem_filter.mp hq
      have hq2 := Finset.mem_filter.mp hq1.1
      have hqD := Nat.mem_divisors.mp hq2.1
      have hq_pos : 0 < q := Nat.pos_of_dvd_of_pos hqD.1 hn
      have hmul : q * (n / q) = n := Nat.mul_div_cancel' hqD.1
      have hd_pos : 0 < n / q := by
        rcases Nat.eq_zero_or_pos (n / q) with h0 | hp
        · rw [h0, mul_zero] at hmul; omega
        · exact hp
      have hd_dvd : n / q ∣ n := ⟨q, by linarith⟩
      have hnd : n / (n / q) = q :=
        calc n / (n / q) = (q * (n / q)) / (n / q) := by rw [hmul]
          _ = q := Nat.mul_div_cancel q hd_pos
      refine ⟨n / q, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd, hn.ne'⟩, ?_⟩, hnd⟩
      rw [hnd]
      have hne : q ≠ n / q := hq1.2
      have hnlt : ¬ (q < n / q) := hq2.2
      omega
    · intro d _; rfl
  have hsumD : ∑ d ∈ D, d = (∑ d ∈ Dlt, (d + n / d)) + ∑ d ∈ Deq, d := by
    rw [Finset.sum_add_distrib, hbij]
    omega
  rw [hsumD]
  have hIcc_split :
      ∑ d ∈ Finset.Icc 1 k, divPairTerm n d =
        (∑ d ∈ (Finset.Icc 1 k).filter (fun d => d ∣ n ∧ d < n / d), (d + n / d)) +
        (∑ d ∈ (Finset.Icc 1 k).filter (fun d => d ∣ n ∧ d = n / d), d) := by
    have hpt : ∀ d ∈ Finset.Icc 1 k,
        divPairTerm n d =
          (if d ∣ n ∧ d < n / d then d + n / d else 0) +
          (if d ∣ n ∧ d = n / d then d else 0) := by
      intro d _
      unfold divPairTerm
      by_cases h1 : d ∣ n
      · by_cases h2 : d < n / d
        · have h3 : d ≠ n / d := ne_of_lt h2
          rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, if_neg (fun h => h3 h.2), add_zero]
        · by_cases h3 : d = n / d
          · rw [if_pos h1, if_neg h2, if_pos h3, if_neg (fun h => h2 h.2), if_pos ⟨h1, h3⟩, zero_add]
          · rw [if_pos h1, if_neg h2, if_neg h3, if_neg (fun h => h2 h.2), if_neg (fun h => h3 h.2), add_zero]
      · rw [if_neg h1, if_neg (fun h => h1 h.1), if_neg (fun h => h1 h.1), add_zero]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite]
    simp
  rw [hIcc_split]
  have hDlt_eq : (Finset.Icc 1 k).filter (fun d => d ∣ n ∧ d < n / d) = Dlt := by
    ext d
    simp only [Dlt, D, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hdvd, hlt⟩
      exact ⟨⟨hdvd, hn.ne'⟩, hlt⟩
    · rintro ⟨⟨hdvd, _⟩, hlt⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      have hsq : d * d ≤ n := by nlinarith
      have hdk : d ≤ k := by nlinarith
      exact ⟨⟨hd_pos, hdk⟩, hdvd, hlt⟩
  have hDeq_eq : (Finset.Icc 1 k).filter (fun d => d ∣ n ∧ d = n / d) = Deq := by
    ext d
    simp only [Deq, Dge, D, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hdvd, heq⟩
      exact ⟨⟨⟨hdvd, hn.ne'⟩, by omega⟩, heq⟩
    · rintro ⟨⟨⟨hdvd, _⟩, _⟩, heq⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      have hsq : d * d = n := by rw [← heq] at hmul; exact hmul
      have hdk : d ≤ k := by nlinarith
      exact ⟨⟨hd_pos, hdk⟩, hdvd, heq⟩
  rw [hDlt_eq, hDeq_eq]

private def checkSmallRange (k : ℕ) (lo len : ℕ) : Bool :=
  match len with
  | 0 => true
  | 1 => Nat.ble (Nat.mul 10 (sumDivAux lo k 0)) (Nat.mul 37 lo)
  | m + 2 =>
      let total := Nat.add m 2
      let half := Nat.div total 2
      checkSmallRange k lo half && checkSmallRange k (Nat.add lo half) (Nat.sub total half)
termination_by len
decreasing_by
  · change (m + 2) / 2 < m + 2; omega
  · change (m + 2) - (m + 2) / 2 < m + 2; omega

private lemma checkSmallRange_sound (k : ℕ) :
    ∀ (len lo : ℕ), checkSmallRange k lo len = true →
      ∀ n : ℕ, lo ≤ n → n < lo + len → 10 * sumDivAux n k 0 ≤ 37 * n := by
  intro len
  induction len using Nat.strong_induction_on with
  | h len ih =>
      intro lo hok n hlo hhi
      match len with
      | 0 => omega
      | 1 =>
          have hn : n = lo := by omega
          subst hn
          unfold checkSmallRange at hok
          simpa [Nat.ble_eq] using hok
      | m + 2 =>
          unfold checkSmallRange at hok
          simp only [Bool.and_eq_true] at hok
          set half := (m + 2) / 2
          have h1 : half < m + 2 := by omega
          have h2 : (m + 2) - half < m + 2 := by omega
          by_cases hlt : n < lo + half
          · exact ih half h1 lo hok.1 n hlo hlt
          · exact ih ((m + 2) - half) h2 (lo + half) hok.2 n (by omega) (by omega)

private lemma small_range_cert : checkSmallRange 86 5041 2519 = true := by
  decide +kernel

private lemma exp_gamma_ge_small : (178 : ℝ) / 100 ≤ Real.exp eulerMascheroniConstant := by
  have hg1 : (577 : ℝ) / 1000 ≤ eulerMascheroniConstant := by
    have h1 := gammaLo_le
    have h2 : (577 : ℝ) / 1000 ≤ (gammaLo : ℝ) / (S : ℝ) := by
      norm_num [gammaLo, S]
    linarith
  have hexp1 : Real.exp ((577 : ℝ) / 1000) ≤ Real.exp eulerMascheroniConstant :=
    Real.exp_le_exp.mpr hg1
  have hsum := Real.sum_le_exp_of_nonneg (x := (577 : ℝ) / 1000) (by norm_num) 5
  have hnum : (178 : ℝ) / 100 ≤ ∑ k ∈ Finset.range 5, ((577 : ℝ) / 1000) ^ k / (k.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

private lemma log_5041_ge : (8525 : ℝ) / 1000 ≤ Real.log (5041 : ℝ) := by
  have h1 := logRatLo_le (num := 5041) (den := 1) (by decide) (by decide) (by decide)
  have h2 : 8525 * (S / 1000) ≤ logRatLo 5041 1 := by decide +kernel
  have h3 : (8525 : ℝ) / 1000 = ((8525 * (S / 1000) : ℕ) : ℝ) / (S : ℝ) := by
    have hdiv : S / 1000 = 1000000 := by decide
    rw [hdiv]
    norm_num [S]
  have h4 : ((8525 * (S / 1000) : ℕ) : ℝ) / (S : ℝ) ≤ ((logRatLo 5041 1 : ℕ) : ℝ) / (S : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast h2) S_pos.le
  simp only [Nat.cast_one, div_one] at h1
  linarith

private lemma log_log_5041_ge : (214 : ℝ) / 100 ≤ Real.log (Real.log (5041 : ℝ)) := by
  have h1 := logRatLo_le (num := 8525) (den := 1000) (by decide) (by decide) (by decide)
  have h2 : 214 * (S / 100) ≤ logRatLo 8525 1000 := by decide +kernel
  have h3 : (214 : ℝ) / 100 = ((214 * (S / 100) : ℕ) : ℝ) / (S : ℝ) := by
    have hdiv : S / 100 = 10000000 := by decide
    rw [hdiv]
    norm_num [S]
  have h4 : ((214 * (S / 100) : ℕ) : ℝ) / (S : ℝ) ≤ ((logRatLo 8525 1000 : ℕ) : ℝ) / (S : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast h2) S_pos.le
  have hmono : Real.log ((8525 : ℝ) / 1000) ≤ Real.log (Real.log (5041 : ℝ)) :=
    Real.log_le_log (by norm_num) log_5041_ge
  have hcast : ((8525 : ℕ) : ℝ) / ((1000 : ℕ) : ℝ) = (8525 : ℝ) / 1000 := by norm_num
  rw [hcast] at h1
  linarith

private lemma main_bound_lt_7560 (n : ℕ) (hlo : 5040 < n) (hhi : n < 7560) :
    (σ 1 n : ℝ) < Real.exp eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
  have hnat : 10 * sumDivAux n 86 0 ≤ 37 * n :=
    checkSmallRange_sound 86 2519 5041 small_range_cert n (by omega) (by omega)
  rw [sumDivAux_eq_sigma n 86 (by omega) (by omega)] at hnat
  have hsig : 10 * (σ 1 n : ℝ) ≤ 37 * (n : ℝ) := by exact_mod_cast hnat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog_ge : Real.log (5041 : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (show 5041 ≤ n by omega))
  have hll_ge : (214 : ℝ) / 100 ≤ Real.log (Real.log (n : ℝ)) :=
    log_log_5041_ge.trans (Real.log_le_log (by linarith [log_5041_ge]) hlog_ge)
  have he_ge : (178 : ℝ) / 100 ≤ Real.exp eulerMascheroniConstant := exp_gamma_ge_small
  have hprod : (37 : ℝ) / 10 < Real.exp eulerMascheroniConstant * Real.log (Real.log (n : ℝ)) := by
    nlinarith
  nlinarith

theorem main_bound : ∀ n : ℕ, 5040 < n → Real.log n < 74500 → (σ 1 n : ℝ) < (Real.exp eulerMascheroniConstant) * n * Real.log (Real.log n) := by
  intro n hlo hlog_lt
  by_cases h7560 : 7560 ≤ n
  · exact main_bound_ge_7560 n h7560 hlog_lt
  · exact main_bound_lt_7560 n hlo (by omega)

end RobinFiniteCert

end PartFinite

section PartCompare
-- Problem: Robin's criterion for the Riemann hypothesis, step R1.H1.R3.H2.R2.H3
-- The same statement and proof as step R1.H1.R2.H4.R1.H2.R1.H4 of Lagarias' criterion, filed by the same author.
-- Credit: @gearashi
-- Source: https://github.com/kimihiro64/Robin1984/tree/acab1a31f31e0499518a4416b63281e0b4838f9c/Robin1984
-- Source: https://github.com/kimihiro64/PrimeNumberTheoremAnd/blob/f8f58c749d6cde8a641348fcd5e4702993651cd6/PrimeNumberTheoremAnd/Mathlib/Analysis/SpecialFunctions/Gamma/DigammaSeries.lean
/-!
# Robin's weighted comparison from the two premises of this step

This is a port, in one file, of the part of the public Lean proof of Robin's criterion by Jonas Whidden and contributors
(Robin1984, first source above) that compares the abundancy of n with the budget (113/50) / (sqrt H * log H) for
H = log n at least 74500. The digamma series comes from the second source.
Copyright (c) 2026 Jonas Whidden, Copyright (c) 2026 Robby Sneiderman. Apache License 2.0.
The comment before each section names the module it comes from.

Changes: the original takes the Riemann hypothesis and reads the zeros of the completed zeta function, their moments and
the Meissel-Mertens constant from imported developments. Here these facts are exactly the two premises of the step. They
are packaged in the class `Robin1984.Premises`, every lemma that needs them takes that class in place of the Riemann
hypothesis, and the last theorem builds an instance from the premises. The modules are joined, unused lemmas are removed,
and the final statement is reshaped to match the step.

Outline.
* The abundancy of n is compared with the product over the primes up to H, with a truncated cost for the prime squares.
* The first premise turns the sum of the reciprocals of the primes into a weighted integral of theta - t. Prime powers
  are split off, which leaves the same integral for psi - t.
* The second premise gives the explicit formula for that integral: a sum over the zeros on the critical line, the pole
  term and the digamma term. The zero sum is bounded by the second moment gamma + 2 - log (4 pi).
* All numerical comparisons are proved with rational bounds by `norm_num`.

Mathematics: G. Robin, Grandes valeurs de la fonction somme des diviseurs et hypothèse de Riemann, J. Math. Pures Appl.
63 (1984), 187-213; J.-L. Nicolas, Petites valeurs de la fonction d'Euler, J. Number Theory 17 (1983), 375-388.
-/
-- Module Robin1984.NicolasLandau.ZeroConstantBound
section
namespace Robin1984
theorem robin_log_two_lower : (69314 / 100000 : Real) <= Real.log 2 := by
  have h := Real.sum_range_le_log_div (x := (1 / 3 : Real)) (by norm_num) (by norm_num) 5
  norm_num [Finset.sum_range_succ] at h
  linarith
theorem robin_log_four_pi_lower : (253 / 100 : Real) <= Real.log (4 * Real.pi) := by
  have hSmall := Real.sum_range_le_log_div (x := (57 / 257 : Real)) (by norm_num) (by norm_num) 2
  norm_num [Finset.sum_range_succ] at hSmall
  have hArg : (8 : Real) * (157 / 100) <= 4 * Real.pi := by linarith [Real.pi_gt_d2]
  have hLog := Real.log_le_log (by norm_num : (0 : Real) < 8 * (157 / 100)) hArg
  rw [Real.log_mul (by norm_num : Not ((8 : Real) = 0))
    (by norm_num : Not ((157 / 100 : Real) = 0))] at hLog
  have hEight : Real.log (8 : Real) = 3 * Real.log 2 := by
    rw [show (8 : Real) = 2^3 by norm_num, Real.log_pow]
    norm_num
  rw [hEight] at hLog
  linarith [robin_log_two_lower]
set_option maxRecDepth 2048 in
theorem robin_harmonic_256_upper : (harmonic 256 : Real) <= (15311 / 2500 : Real) := by
  have hRat : harmonic 256 <= (15311 / 2500 : Rat) := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hCast : (harmonic 256 : Real) <= ((15311 / 2500 : Rat) : Real) :=
    Rat.cast_mono hRat
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hCast
  exact hCast
theorem robin_zero_constant_le_one_twentieth :
    Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi) <= (1 / 20 : Real) := by
  have hGamma := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 256
  change Real.eulerMascheroniConstant < (harmonic 256 : Real) - Real.log (256 : Real) at hGamma
  have hLog256 : Real.log (256 : Real) = 8 * Real.log 2 := by
    rw [show (256 : Real) = 2^8 by norm_num, Real.log_pow]
    norm_num
  rw [hLog256] at hGamma
  linarith [robin_harmonic_256_upper, robin_log_two_lower, robin_log_four_pi_lower]
end Robin1984
end
-- Module Robin1984.Equivalence.ExplicitLogBounds
section
namespace Robin1984
theorem robin_log_two_upper : Real.log 2 <= (69315 / 100000 : Real) := by
  have h := Real.log_div_le_sum_range_add (x := (1 / 3 : Real)) (by norm_num) (by norm_num) 6
  norm_num [Finset.sum_range_succ] at h
  linarith
theorem robin_log_ten_bounds :
    And ((23 / 10 : Real) <= Real.log 10) (Real.log 10 <= (288 / 125 : Real)) := by
  have hLow := Real.sum_range_le_log_div (x := (1 / 9 : Real)) (by norm_num) (by norm_num) 2
  have hHigh := Real.log_div_le_sum_range_add (x := (1 / 9 : Real)) (by norm_num) (by norm_num) 2
  norm_num [Finset.sum_range_succ] at hLow hHigh
  have hTen : Real.log (10 : Real) = 3 * Real.log 2 + Real.log (5 / 4) := by
    rw [show (10 : Real) = 2^3 * (5 / 4) by norm_num,
      Real.log_mul (by norm_num : Not ((2 : Real)^3 = 0))
        (by norm_num : Not ((5 / 4 : Real) = 0)), Real.log_pow]
    norm_num
  constructor <;> linarith [robin_log_two_lower, robin_log_two_upper]
theorem robin_log_149_div_20_bounds :
    And ((2 : Real) <= Real.log (149 / 20 : Real))
      (Real.log (149 / 20 : Real) <= (201 / 100 : Real)) := by
  have hLow := Real.sum_range_le_log_div
    (x := (129 / 169 : Real)) (by norm_num) (by norm_num) 15
  have hHigh := Real.log_div_le_sum_range_add
    (x := (129 / 169 : Real)) (by norm_num) (by norm_num) 15
  norm_num [Finset.sum_range_succ] at hLow hHigh
  constructor <;> linarith
theorem robin_log_74500_bounds :
    And ((56 / 5 : Real) <= Real.log 74500)
      (Real.log 74500 <= (1123 / 100 : Real)) := by
  have hEq : Real.log (74500 : Real) =
      4 * Real.log 10 + Real.log (149 / 20 : Real) := by
    rw [show (74500 : Real) = 10^4 * (149 / 20) by norm_num,
      Real.log_mul (by norm_num : Not ((10 : Real)^4 = 0))
        (by norm_num : Not ((149 / 20 : Real) = 0)), Real.log_pow]
    norm_num
  rw [hEq]
  constructor
  . linarith [robin_log_ten_bounds.1, robin_log_149_div_20_bounds.1]
  . linarith [robin_log_ten_bounds.2, robin_log_149_div_20_bounds.2]
theorem robin_log_two_pi_upper :
    Real.log (2 * Real.pi) <= (46 / 25 : Real) := by
  have hSeries := Real.log_div_le_sum_range_add
    (x := (1651 / 2276 : Real)) (by norm_num) (by norm_num) 12
  norm_num [Finset.sum_range_succ] at hSeries
  have hArg : 2 * Real.pi <= (3927 / 625 : Real) := by
    linarith [Real.pi_lt_d4]
  have hLog := Real.log_le_log
    (mul_pos (by norm_num : (0 : Real) < 2) Real.pi_pos) hArg
  linarith
end Robin1984
end
-- Module Robin1984.NicolasLandau.XiZeroConstant
section
namespace Robin1984
open MeasureTheory Set
/-- The two premises of the step, packaged as data: the exact partial summation for prime
reciprocals and the critical-line expansion, with zeros counted with multiplicity. -/
class Premises where
  M : ℝ
  lower : ∀ S : Finset ℕ, M - Real.eulerMascheroniConstant ≤
    ∑ p ∈ S, if p.Prime then Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) else 0
  recip : ∀ x : ℝ, 2 ≤ x →
    IntegrableOn (fun t : ℝ => (Chebyshev.theta t - t) *
      ((1 / Real.log t + 1 / (Real.log t)^2) / t^2)) (Ioi x) ∧
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / (p : ℝ)) =
      Real.log (Real.log x) + M + (Chebyshev.theta x - x) / (x * Real.log x) -
        ∫ t in Ioi x, (Chebyshev.theta t - t) * ((1 / Real.log t + 1 / (Real.log t)^2) / t^2)
  I : Type
  z : I → ℂ
  c : ℂ
  ne : ∀ p, z p ≠ 0
  re : ∀ p, (z p).re = 1/2
  s32 : Summable (fun p => (‖z p‖⁻¹) ^ (3/2 : ℝ))
  s2 : Summable (fun p => (‖z p‖⁻¹) ^ (2 : ℕ))
  sum : (∑' p, (‖z p‖⁻¹) ^ (2 : ℕ)) = Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)
  hc : (-2 : ℂ) * c = (Real.eulerMascheroniConstant : ℂ) + 2 - (Real.log (4 * Real.pi) : ℂ)
  ex : ∀ s : ℂ, 1 < s.re → -deriv riemannZeta s / riemannZeta s =
      -c - (∑' p, (1 / (s - z p) + 1 / z p)) +
      1 / (s - 1) - (1/2 : ℂ) * Real.log Real.pi + (1/2 : ℂ) * Complex.digamma (s / 2 + 1)
noncomputable section
variable [D : Premises]
abbrev RiemannXiDivisorZeroIndex : Type := D.I
abbrev riemannXiDivisorZeroValue : RiemannXiDivisorZeroIndex → ℂ := D.z
theorem riemannXiDivisorZeroValue_ne_zero (p : RiemannXiDivisorZeroIndex) :
    riemannXiDivisorZeroValue p ≠ 0 := D.ne p
theorem riemannXiDivisorZeroValue_re_eq_half_of_riemannHypothesis (p : RiemannXiDivisorZeroIndex) :
    (riemannXiDivisorZeroValue p).re = (1 / 2 : Real) := D.re p
theorem summable_riemannXiDivisorZero_norm_inv_sq :
    Summable (fun p : RiemannXiDivisorZeroIndex =>
      (Inv.inv (norm (riemannXiDivisorZeroValue p))) ^ (2 : Nat)) := D.s2
theorem summable_robinXiZeroWeight :
    Summable (fun p : RiemannXiDivisorZeroIndex =>
      (Inv.inv (norm (riemannXiDivisorZeroValue p))) ^ (2 : Nat)) := D.s2
theorem robinXiZeroConstant_eq_of_riemannHypothesis :
    tsum (fun p : RiemannXiDivisorZeroIndex =>
        (Inv.inv (norm (riemannXiDivisorZeroValue p))) ^ (2 : Nat)) =
      Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi) := D.sum
end
end Robin1984
end
-- Module Robin1984.NicolasLandau.RobinWeightedIntegral
section
namespace Robin1984
noncomputable section
variable [D : Premises]
open Complex MeasureTheory Set
open scoped BigOperators
/-- The complex zero kernel in Robin 1984, Lemma 1. -/
def robinZeroKernel (n : Nat) (rho : Complex) (x : Real) : Complex :=
  integral (volume.restrict (Ioi x)) (fun t : Real =>
    (t : Complex) ^ (rho - (n : Complex) - 1) *
      (((n : Real) * Real.log t + 1) /
        (Real.log t) ^ (2 : Nat) : Real))
/-- A negative complex power remains integrable after division by a fixed
positive power of `log` on a tail beginning above one. -/
theorem integrableOn_cpow_div_log_pow
    {a : Complex} {x : Real} (hx : 1 < x) (ha : a.re < -1)
    (k : Nat) :
    IntegrableOn (fun t : Real =>
      (t : Complex) ^ a *
        (((Inv.inv ((Real.log t) ^ k) : Real) : Complex))) (Ioi x) := by
  have hxPos : 0 < x := lt_trans Real.zero_lt_one hx
  have hBase :
      IntegrableOn (fun t : Real => (t : Complex) ^ a) (Ioi x) :=
    integrableOn_Ioi_cpow_of_lt ha hxPos
  have hLogPos : 0 < Real.log x := Real.log_pos hx
  apply hBase.mul_bdd (c := Inv.inv ((Real.log x) ^ k))
  . have hMeasReal :
        Measurable (fun t : Real => Inv.inv ((Real.log t) ^ k)) :=
      (Measurable.pow_const Real.measurable_log k).inv
    exact
      (Complex.continuous_ofReal.measurable.comp hMeasReal).aestronglyMeasurable
  . filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hxt : x <= t := ht.le
    have hLog : Real.log x <= Real.log t := Real.log_le_log hxPos hxt
    have hLogTPos : 0 < Real.log t := lt_of_lt_of_le hLogPos hLog
    have hPow : (Real.log x) ^ k <= (Real.log t) ^ k := by
      induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ, pow_succ]
          exact mul_le_mul ih hLog hLogPos.le
            (pow_nonneg hLogTPos.le k)
    have hPowPos : 0 < (Real.log t) ^ k := pow_pos hLogTPos k
    have hPowXPos : 0 < (Real.log x) ^ k := pow_pos hLogPos k
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hPowPos)]
    simpa [one_div] using one_div_le_one_div_of_le hPowXPos hPow
/-- The logarithmically weighted complex-power tail. -/
def robinCpowLogTail (a : Complex) (k : Nat) (x : Real) : Complex :=
  integral (volume.restrict (Ioi x)) (fun t : Real =>
    (t : Complex) ^ (a - 1) *
      (((Inv.inv ((Real.log t) ^ k) : Real) : Complex)))
/-- The twice-integrated remainder in Robin 1984, Lemma 1. -/
def robinZeroKernelRemainder
    (n : Nat) (rho : Complex) (x : Real) : Complex :=
  rho / (rho - (n : Complex)) ^ (2 : Nat) *
    (-((x : Complex) ^ (rho - (n : Complex))) /
        ((Real.log x : Real) : Complex) ^ (2 : Nat) +
      2 * robinCpowLogTail (rho - (n : Complex)) 3 x)
/-- Dividing Robin's remainder by the zero removes its numerator exactly. -/
theorem robinZeroKernelRemainder_div_rho
    {n : Nat} {rho : Complex} {x : Real} (hRho : Not (rho = 0)) :
    robinZeroKernelRemainder n rho x / rho =
      Inv.inv ((rho - (n : Complex)) ^ (2 : Nat)) *
        (-((x : Complex) ^ (rho - (n : Complex))) /
            ((Real.log x : Real) : Complex) ^ (2 : Nat) +
          2 * robinCpowLogTail (rho - (n : Complex)) 3 x) := by
  unfold robinZeroKernelRemainder
  simp only [div_eq_mul_inv]
  calc
    rho * Inv.inv ((rho - (n : Complex)) ^ (2 : Nat)) *
          (-((x : Complex) ^ (rho - (n : Complex))) *
              Inv.inv (((Real.log x : Real) : Complex) ^ (2 : Nat)) +
            2 * robinCpowLogTail (rho - (n : Complex)) 3 x) *
        Inv.inv rho =
        (rho * Inv.inv rho) *
          (Inv.inv ((rho - (n : Complex)) ^ (2 : Nat)) *
            (-((x : Complex) ^ (rho - (n : Complex))) *
                Inv.inv (((Real.log x : Real) : Complex) ^ (2 : Nat)) +
              2 * robinCpowLogTail (rho - (n : Complex)) 3 x)) := by
      ring
    _ = _ := by
      simp [hRho]
/-- On the critical line, translating a zero left by a positive integer does
not decrease its norm. -/
theorem norm_le_norm_sub_nat_of_re_eq_half
    {n : Nat} (hn : 1 <= n) {rho : Complex}
    (hRe : rho.re = (1 / 2 : Real)) :
    norm rho <= norm (rho - (n : Complex)) := by
  apply le_of_sq_le_sq
  case h =>
    rw [Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.natCast_re, Complex.natCast_im, sub_zero, hRe]
    have hnReal : (1 : Real) <= (n : Real) := by
      exact_mod_cast hn
    nlinarith
  case hb => exact norm_nonneg _
/-- The leading critical-line coefficient has the same inverse-square zero
majorant as the remainder. -/
theorem norm_nat_div_sub_div_le_robinXiZeroWeight
    {n : Nat} (hn : 1 <= n) {rho : Complex}
    (hRho : Not (rho = 0)) (hRe : rho.re = (1 / 2 : Real)) :
    norm (((n : Complex) / ((n : Complex) - rho)) / rho) <=
      (n : Real) * (Inv.inv (norm rho)) ^ (2 : Nat) := by
  have hNormLe : norm rho <= norm (rho - (n : Complex)) :=
    norm_le_norm_sub_nat_of_re_eq_half hn hRe
  have hOppNorm :
      norm ((n : Complex) - rho) = norm (rho - (n : Complex)) := by
    rw [show (n : Complex) - rho = -(rho - (n : Complex)) by ring,
      norm_neg]
  have hNormPos : 0 < norm rho := norm_pos_iff.mpr hRho
  have hInvLe :
      Inv.inv (norm ((n : Complex) - rho)) <= Inv.inv (norm rho) := by
    rw [hOppNorm]
    simpa [one_div] using one_div_le_one_div_of_le hNormPos hNormLe
  rw [norm_div, norm_div, Complex.norm_natCast]
  calc
    (n : Real) / norm ((n : Complex) - rho) / norm rho =
        (n : Real) * Inv.inv (norm ((n : Complex) - rho)) *
          Inv.inv (norm rho) := by ring
    _ <= (n : Real) * Inv.inv (norm rho) * Inv.inv (norm rho) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hInvLe (Nat.cast_nonneg n))
        (inv_nonneg.mpr (norm_nonneg rho))
    _ = (n : Real) * (Inv.inv (norm rho)) ^ (2 : Nat) := by
      ring
/-- A primitive used in the integration-by-parts recurrence for
`robinCpowLogTail`. -/
def robinCpowLogPrimitive (a : Complex) (k : Nat) (t : Real) : Complex :=
  Inv.inv a * (t : Complex) ^ a *
    (((Inv.inv ((Real.log t) ^ k) : Real) : Complex))
theorem hasDerivAt_robinCpowLogPrimitive
    {a : Complex} (ha : Not (a = 0)) (k : Nat)
    {t : Real} (ht : 1 < t) :
    HasDerivAt (robinCpowLogPrimitive a k)
      ((t : Complex) ^ (a - 1) *
          (((Inv.inv ((Real.log t) ^ k) : Real) : Complex)) -
        ((k : Complex) * Inv.inv a) *
          (t : Complex) ^ (a - 1) *
          (((Inv.inv ((Real.log t) ^ (k + 1)) : Real) : Complex))) t := by
  have htZero : Not (t = 0) := ne_of_gt (lt_trans Real.zero_lt_one ht)
  have htOne : Not (t = 1) := ne_of_gt ht
  have hLogZero : Not (Real.log t = 0) :=
    Real.log_ne_zero_of_pos_of_ne_one
      (lt_trans Real.zero_lt_one ht) htOne
  have hPower := hasDerivAt_ofReal_cpow_const htZero ha
  cases k with
  | zero =>
      have hFunction :
          robinCpowLogPrimitive a 0 =
            (fun y : Real => Inv.inv a * (y : Complex) ^ a) := by
        funext y
        simp [robinCpowLogPrimitive]
      rw [hFunction]
      simpa [ha] using hPower.const_mul (Inv.inv a)
  | succ k =>
      have hLogPower := (Real.hasDerivAt_log htZero).pow (k + 1)
      have hLogPowerZero :
          Not ((Real.log t) ^ (k + 1) = 0) :=
        pow_ne_zero (k + 1) hLogZero
      have hInverse := (hLogPower.inv hLogPowerZero).ofReal_comp
      have hRaw := (hPower.mul hInverse).const_mul (Inv.inv a)
      have hFunction :
          robinCpowLogPrimitive a (k + 1) =
            (fun y : Real => Inv.inv a *
              ((fun z : Real => (z : Complex) ^ a) y *
                (fun z : Real =>
                  (((Inv.inv ((Real.log z) ^ (k + 1)) : Real) : Complex))) y)) := by
        funext y
        simp [robinCpowLogPrimitive, mul_assoc]
      have hCoefficient :
          Inv.inv a *
              (a * (t : Complex) ^ (a - 1) *
                  (((Inv.inv ((Real.log t) ^ (k + 1)) : Real) : Complex)) +
                (t : Complex) ^ a *
                  (((-( (k + 1 : Real) * (Real.log t) ^ k * Inv.inv t) /
                    ((Real.log t) ^ (k + 1)) ^ (2 : Nat) : Real) : Complex))) =
            (t : Complex) ^ (a - 1) *
                (((Inv.inv ((Real.log t) ^ (k + 1)) : Real) : Complex)) -
              (((k + 1 : Nat) : Complex) * Inv.inv a) *
                (t : Complex) ^ (a - 1) *
                (((Inv.inv ((Real.log t) ^ (k + 2)) : Real) : Complex)) := by
        rw [Complex.cpow_sub a 1 (Complex.ofReal_ne_zero.mpr htZero),
          Complex.cpow_one]
        push_cast
        field_simp [ha, hLogZero, htZero]
        ring
      rw [hFunction]
      have hNormalized := hRaw
      simp only [Pi.pow_apply, Pi.inv_apply, Nat.cast_add, Nat.cast_one,
        add_tsub_cancel_right] at hNormalized
      rw [hCoefficient] at hNormalized
      simpa [Nat.add_assoc] using hNormalized
theorem tendsto_robinCpowLogPrimitive_atTop
    {a : Complex} (ha : a.re < 0) (k : Nat) :
    Filter.Tendsto (robinCpowLogPrimitive a k) Filter.atTop (nhds 0) := by
  have haZero : Not (a = 0) := by
    intro h
    rw [h] at ha
    norm_num at ha
  have hRpow :
      Filter.Tendsto (fun t : Real => t ^ a.re) Filter.atTop (nhds 0) := by
    have hNeg : 0 < -a.re := neg_pos.mpr ha
    simpa [neg_neg] using tendsto_rpow_neg_atTop hNeg
  have hCpowNorm :
      Filter.Tendsto (fun t : Real => norm ((t : Complex) ^ a))
        Filter.atTop (nhds 0) :=
    (Filter.tendsto_congr' (norm_ofReal_cpow_eventually_eq_atTop a)).mpr hRpow
  have hMajor :
      Filter.Tendsto
        (fun t : Real => norm (Inv.inv a) * norm ((t : Complex) ^ a))
        Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hCpowNorm)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun t => norm_nonneg _) ?_ hMajor
  filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with t ht
  have htPos : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) ht
  have hLogOne : 1 <= Real.log t := by
    rw [<- Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) ht
  have hPowOne : 1 <= (Real.log t) ^ k := by
    induction k with
    | zero => simp
      | succ k ih =>
        rw [pow_succ]
        simpa using mul_le_mul ih hLogOne zero_le_one
          (pow_nonneg (le_trans zero_le_one hLogOne) k)
  have hPowPos : 0 < (Real.log t) ^ k := lt_of_lt_of_le zero_lt_one hPowOne
  have hInvLe : Inv.inv ((Real.log t) ^ k) <= 1 := by
    simpa [one_div] using one_div_le_one_div_of_le zero_lt_one hPowOne
  rw [robinCpowLogPrimitive, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hPowPos)]
  simpa using mul_le_mul_of_nonneg_left hInvLe
    (mul_nonneg (norm_nonneg (Inv.inv a))
      (norm_nonneg ((t : Complex) ^ a)))
/-- Exact integration-by-parts recurrence for the logarithmically weighted
complex-power tail. -/
theorem robinCpowLogTail_recurrence
    {a : Complex} {x : Real} (hx : 1 < x) (ha : a.re < 0)
    (k : Nat) :
    robinCpowLogTail a k x =
      -Inv.inv a * (x : Complex) ^ a *
          (((Inv.inv ((Real.log x) ^ k) : Real) : Complex)) +
        ((k : Complex) * Inv.inv a) * robinCpowLogTail a (k + 1) x := by
  have haZero : Not (a = 0) := by
    intro h
    rw [h] at ha
    norm_num at ha
  have hExponent : (a - 1).re < -1 := by
    simp
    linarith
  have hFirst :
      IntegrableOn (fun t : Real =>
        (t : Complex) ^ (a - 1) *
          (((Inv.inv ((Real.log t) ^ k) : Real) : Complex))) (Ioi x) :=
    integrableOn_cpow_div_log_pow hx hExponent k
  have hNext :
      IntegrableOn (fun t : Real =>
        (t : Complex) ^ (a - 1) *
          (((Inv.inv ((Real.log t) ^ (k + 1)) : Real) : Complex))) (Ioi x) :=
    integrableOn_cpow_div_log_pow hx hExponent (k + 1)
  have hScaledNext :
      IntegrableOn (fun t : Real =>
        ((k : Complex) * Inv.inv a) *
          ((t : Complex) ^ (a - 1) *
            (((Inv.inv ((Real.log t) ^ (k + 1)) : Real) : Complex))))
        (Ioi x) :=
    hNext.const_mul ((k : Complex) * Inv.inv a)
  have hDifference :
      IntegrableOn (fun t : Real =>
        (t : Complex) ^ (a - 1) *
            (((Inv.inv ((Real.log t) ^ k) : Real) : Complex)) -
          ((k : Complex) * Inv.inv a) *
            ((t : Complex) ^ (a - 1) *
              (((Inv.inv ((Real.log t) ^ (k + 1)) : Real) : Complex))))
        (Ioi x) :=
    hFirst.sub hScaledNext
  have hIntegral :=
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      (f := robinCpowLogPrimitive a k)
      (f' := fun t : Real =>
        (t : Complex) ^ (a - 1) *
            (((Inv.inv ((Real.log t) ^ k) : Real) : Complex)) -
          ((k : Complex) * Inv.inv a) *
            ((t : Complex) ^ (a - 1) *
              (((Inv.inv ((Real.log t) ^ (k + 1)) : Real) : Complex))))
      (fun t ht => by
        simpa [mul_assoc] using
          hasDerivAt_robinCpowLogPrimitive haZero k
            (lt_of_lt_of_le hx ht))
      hDifference (tendsto_robinCpowLogPrimitive_atTop ha k)
  have hSplit :
      integral (volume.restrict (Ioi x)) (fun t : Real =>
          (t : Complex) ^ (a - 1) *
              (((Inv.inv ((Real.log t) ^ k) : Real) : Complex)) -
            ((k : Complex) * Inv.inv a) *
              ((t : Complex) ^ (a - 1) *
                (((Inv.inv ((Real.log t) ^ (k + 1)) : Real) : Complex)))) =
        robinCpowLogTail a k x -
          ((k : Complex) * Inv.inv a) * robinCpowLogTail a (k + 1) x := by
    rw [integral_sub hFirst hScaledNext, integral_const_mul]
    rfl
  rw [hSplit] at hIntegral
  unfold robinCpowLogPrimitive at hIntegral
  linear_combination hIntegral
/-- The logarithmic denominator can be frozen at the left endpoint of the
tail.  This is the quantitative estimate used in Robin 1984, Lemma 1. -/
theorem norm_robinCpowLogTail_le
    {a : Complex} {x : Real} (hx : 1 < x) (ha : a.re < 0)
    (k : Nat) :
    norm (robinCpowLogTail a k x) <=
      (-x ^ a.re / a.re) * Inv.inv ((Real.log x) ^ k) := by
  have hxPos : 0 < x := lt_trans Real.zero_lt_one hx
  have hLogXPos : 0 < Real.log x := Real.log_pos hx
  have hExponent : a.re - 1 < -1 := by
    linarith
  have hBase :
      IntegrableOn (fun t : Real => t ^ (a.re - 1)) (Ioi x) :=
    integrableOn_Ioi_rpow_of_lt hExponent hxPos
  have hMajor :
      IntegrableOn (fun t : Real =>
        t ^ (a.re - 1) * Inv.inv ((Real.log x) ^ k)) (Ioi x) :=
    hBase.mul_const _
  unfold robinCpowLogTail
  calc
    norm (integral (volume.restrict (Ioi x)) (fun t : Real =>
        (t : Complex) ^ (a - 1) *
          (((Inv.inv ((Real.log t) ^ k) : Real) : Complex)))) <=
        integral (volume.restrict (Ioi x)) (fun t : Real =>
          t ^ (a.re - 1) * Inv.inv ((Real.log x) ^ k)) := by
      apply norm_integral_le_of_norm_le hMajor
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hxt : x <= t := ht.le
      have htPos : 0 < t := lt_of_lt_of_le hxPos hxt
      have hLogLe : Real.log x <= Real.log t :=
        Real.log_le_log hxPos hxt
      have hLogTPos : 0 < Real.log t :=
        lt_of_lt_of_le hLogXPos hLogLe
      have hPowLe : (Real.log x) ^ k <= (Real.log t) ^ k := by
        clear hMajor
        induction k with
        | zero => simp
        | succ k ih =>
            rw [pow_succ, pow_succ]
            exact mul_le_mul ih hLogLe hLogXPos.le
              (pow_nonneg hLogTPos.le k)
      have hPowXPos : 0 < (Real.log x) ^ k := pow_pos hLogXPos k
      have hPowTPos : 0 < (Real.log t) ^ k := pow_pos hLogTPos k
      have hInvLe :
          Inv.inv ((Real.log t) ^ k) <=
            Inv.inv ((Real.log x) ^ k) := by
        simpa [one_div] using one_div_le_one_div_of_le hPowXPos hPowLe
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htPos,
        Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hPowTPos)]
      simp only [Complex.sub_re, Complex.one_re]
      exact mul_le_mul_of_nonneg_left hInvLe
        (Real.rpow_nonneg htPos.le _)
    _ = (-x ^ a.re / a.re) * Inv.inv ((Real.log x) ^ k) := by
      rw [integral_mul_const,
        integral_Ioi_rpow_of_lt hExponent hxPos]
      ring_nf
/-- Critical-line bound for the bracket in Robin's zero-kernel remainder. -/
theorem norm_robinZeroKernelRemainder_bracket_le
    {n : Nat} (hn : 1 <= n) {rho : Complex}
    (hRe : rho.re = (1 / 2 : Real)) {x : Real} (hx : 1 < x) :
    norm
        (-((x : Complex) ^ (rho - (n : Complex))) /
            ((Real.log x : Real) : Complex) ^ (2 : Nat) +
          2 * robinCpowLogTail (rho - (n : Complex)) 3 x) <=
      x ^ ((1 / 2 : Real) - (n : Real)) *
          Inv.inv ((Real.log x) ^ (2 : Nat)) +
        2 *
          ((-x ^ ((1 / 2 : Real) - (n : Real)) /
                ((1 / 2 : Real) - (n : Real))) *
            Inv.inv ((Real.log x) ^ (3 : Nat))) := by
  have hxPos : 0 < x := lt_trans Real.zero_lt_one hx
  have hLogPos : 0 < Real.log x := Real.log_pos hx
  have haRe : (rho - (n : Complex)).re < 0 := by
    rw [Complex.sub_re, Complex.natCast_re, hRe]
    have hnReal : (1 : Real) <= (n : Real) := by
      exact_mod_cast hn
    linarith
  have hMainNorm :
      norm
          (-((x : Complex) ^ (rho - (n : Complex))) /
            ((Real.log x : Real) : Complex) ^ (2 : Nat)) =
        x ^ ((1 / 2 : Real) - (n : Real)) *
          Inv.inv ((Real.log x) ^ (2 : Nat)) := by
    rw [norm_div, norm_neg,
      Complex.norm_cpow_eq_rpow_re_of_pos hxPos, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLogPos]
    simp only [Complex.sub_re, Complex.natCast_re, hRe]
    rw [div_eq_mul_inv]
  have hTail := norm_robinCpowLogTail_le hx haRe 3
  have hTailExact :
      norm (robinCpowLogTail (rho - (n : Complex)) 3 x) <=
        (-x ^ ((1 / 2 : Real) - (n : Real)) /
            ((1 / 2 : Real) - (n : Real))) *
          Inv.inv ((Real.log x) ^ (3 : Nat)) := by
    simpa only [Complex.sub_re, Complex.natCast_re, hRe] using hTail
  calc
    norm
        (-((x : Complex) ^ (rho - (n : Complex))) /
            ((Real.log x : Real) : Complex) ^ (2 : Nat) +
          2 * robinCpowLogTail (rho - (n : Complex)) 3 x) <=
        norm
            (-((x : Complex) ^ (rho - (n : Complex))) /
              ((Real.log x : Real) : Complex) ^ (2 : Nat)) +
          norm (2 * robinCpowLogTail (rho - (n : Complex)) 3 x) :=
      norm_add_le _ _
    _ = x ^ ((1 / 2 : Real) - (n : Real)) *
          Inv.inv ((Real.log x) ^ (2 : Nat)) +
        2 * norm (robinCpowLogTail (rho - (n : Complex)) 3 x) := by
      rw [hMainNorm, norm_mul]
      norm_num
    _ <= x ^ ((1 / 2 : Real) - (n : Real)) *
          Inv.inv ((Real.log x) ^ (2 : Nat)) +
        2 *
          ((-x ^ ((1 / 2 : Real) - (n : Real)) /
                ((1 / 2 : Real) - (n : Real))) *
            Inv.inv ((Real.log x) ^ (3 : Nat))) := by
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hTailExact zero_le_two)
/-- Robin 1984, Lemma 1 remainder bound in the form needed for summing over
the multiplicity-carrying xi divisor. -/
theorem norm_robinZeroKernelRemainder_div_rho_le
    {n : Nat} (hn : 1 <= n) {rho : Complex}
    (hRho : Not (rho = 0)) (hRe : rho.re = (1 / 2 : Real))
    {x : Real} (hx : 1 < x) :
    norm (robinZeroKernelRemainder n rho x / rho) <=
      (Inv.inv (norm rho)) ^ (2 : Nat) *
        (x ^ ((1 / 2 : Real) - (n : Real)) *
            Inv.inv ((Real.log x) ^ (2 : Nat)) +
          2 *
            ((-x ^ ((1 / 2 : Real) - (n : Real)) /
                  ((1 / 2 : Real) - (n : Real))) *
              Inv.inv ((Real.log x) ^ (3 : Nat)))) := by
  have hNormLe : norm rho <= norm (rho - (n : Complex)) :=
    norm_le_norm_sub_nat_of_re_eq_half hn hRe
  have hNormPos : 0 < norm rho := norm_pos_iff.mpr hRho
  have hNormSqPos : 0 < (norm rho) ^ (2 : Nat) :=
    pow_pos hNormPos 2
  have hNormSqLe :
      (norm rho) ^ (2 : Nat) <=
        (norm (rho - (n : Complex))) ^ (2 : Nat) := by
    nlinarith [norm_nonneg (rho - (n : Complex))]
  have hInvNormLe :
      norm (Inv.inv ((rho - (n : Complex)) ^ (2 : Nat))) <=
        (Inv.inv (norm rho)) ^ (2 : Nat) := by
    rw [norm_inv, norm_pow]
    simpa [one_div, inv_pow] using
      one_div_le_one_div_of_le hNormSqPos hNormSqLe
  have hBracket :=
    norm_robinZeroKernelRemainder_bracket_le hn hRe hx
  rw [robinZeroKernelRemainder_div_rho hRho, norm_mul]
  exact mul_le_mul hInvNormLe hBracket (norm_nonneg _)
    (pow_nonneg (inv_nonneg.mpr (norm_nonneg rho)) 2)
/-- Split Robin's kernel into its two logarithmic complex-power tails. -/
theorem robinZeroKernel_eq_nat_mul_tail_one_add_tail_two
    {n : Nat} {rho : Complex} {x : Real} (hx : 1 < x)
    (hRe : rho.re < n) :
    robinZeroKernel n rho x =
      (n : Complex) * robinCpowLogTail (rho - (n : Complex)) 1 x +
        robinCpowLogTail (rho - (n : Complex)) 2 x := by
  let a : Complex := rho - (n : Complex)
  have hExponent : (a - 1).re < -1 := by
    dsimp [a]
    linarith
  have hOne :
      IntegrableOn (fun t : Real =>
        (t : Complex) ^ (a - 1) *
          (((Inv.inv (Real.log t) : Real) : Complex))) (Ioi x) := by
    simpa using integrableOn_cpow_div_log_pow hx hExponent 1
  have hTwo :
      IntegrableOn (fun t : Real =>
        (t : Complex) ^ (a - 1) *
          (((Inv.inv ((Real.log t) ^ (2 : Nat)) : Real) : Complex)))
        (Ioi x) :=
    integrableOn_cpow_div_log_pow hx hExponent 2
  change robinZeroKernel n rho x =
    (n : Complex) * robinCpowLogTail a 1 x +
      robinCpowLogTail a 2 x
  unfold robinZeroKernel robinCpowLogTail
  have hFunctions :
      (fun t : Real =>
        (t : Complex) ^ (rho - (n : Complex) - 1) *
          (((n : Real) * Real.log t + 1) /
            (Real.log t) ^ (2 : Nat) : Real)) =
        (fun t : Real =>
          (n : Complex) *
              ((t : Complex) ^ (a - 1) *
                (((Inv.inv (Real.log t) : Real) : Complex))) +
            (t : Complex) ^ (a - 1) *
              (((Inv.inv ((Real.log t) ^ (2 : Nat)) : Real) : Complex))) := by
    funext t
    dsimp [a]
    rw [show rho - (n : Complex) - 1 =
        (rho - (n : Complex)) - 1 by ring]
    push_cast
    by_cases hLog : Real.log t = 0
    case pos => simp [hLog]
    case neg => field_simp [hLog]
  rw [hFunctions, integral_add (hOne.const_mul (n : Complex)) hTwo,
    integral_const_mul]
  simp only [pow_one]
/-- One integration by parts exposes the exact atom-matching form: the
boundary atom plus `rho` times the first logarithmic tail. -/
theorem robinZeroKernel_eq_boundary_add_rho_mul_tail_one
    {n : Nat} {rho : Complex} {x : Real} (hx : 1 < x)
    (hRe : rho.re < n) :
    robinZeroKernel n rho x =
      (x : Complex) ^ (rho - (n : Complex)) *
          (((Inv.inv (Real.log x) : Real) : Complex)) +
        rho * robinCpowLogTail (rho - (n : Complex)) 1 x := by
  let a : Complex := rho - (n : Complex)
  have haRe : a.re < 0 := by
    dsimp [a]
    simp
    exact hRe
  have haZero : Not (a = 0) := by
    intro h
    have hReal := congrArg Complex.re h
    rw [Complex.zero_re] at hReal
    linarith
  rw [robinZeroKernel_eq_nat_mul_tail_one_add_tail_two hx hRe]
  have hRecOne := robinCpowLogTail_recurrence hx haRe 1
  have hRecScaled :
      a * robinCpowLogTail a 1 x =
        -(x : Complex) ^ a *
            (((Inv.inv (Real.log x) : Real) : Complex)) +
          robinCpowLogTail a 2 x := by
    rw [hRecOne]
    push_cast
    field_simp [haZero]
  have hRho : rho = (n : Complex) + a := by
    dsimp [a]
    ring
  have hTailTwo :
      robinCpowLogTail a 2 x =
        a * robinCpowLogTail a 1 x +
          (x : Complex) ^ a *
            (((Inv.inv (Real.log x) : Real) : Complex)) := by
    clear hRho
    linear_combination -hRecScaled
  change (n : Complex) * robinCpowLogTail a 1 x +
      robinCpowLogTail a 2 x =
    (x : Complex) ^ a *
        (((Inv.inv (Real.log x) : Real) : Complex)) +
      rho * robinCpowLogTail a 1 x
  rw [hTailTwo, hRho]
  ring
/-- Dividing the atom-matching identity by `rho` gives exactly the Mellin
transform split into the lower constant block and the upper logarithmic tail. -/
theorem robinZeroKernel_div_rho_eq_boundary_div_add_tail_one
    {n : Nat} {rho : Complex} (hRho : Not (rho = 0))
    {x : Real} (hx : 1 < x) (hRe : rho.re < n) :
    robinZeroKernel n rho x / rho =
      (x : Complex) ^ (rho - (n : Complex)) /
          (rho * ((Real.log x : Real) : Complex)) +
        robinCpowLogTail (rho - (n : Complex)) 1 x := by
  rw [robinZeroKernel_eq_boundary_add_rho_mul_tail_one hx hRe]
  push_cast
  field_simp [hRho]
/-- Robin 1984, Lemma 1: the zero kernel is its leading term plus the
twice-integrated remainder. -/
theorem robinZeroKernel_eq_main_add_remainder
    {n : Nat} (hn : 1 <= n) {rho : Complex} {x : Real}
    (hx : 1 < x) (hRe : rho.re < n) :
    robinZeroKernel n rho x =
      ((n : Complex) / ((n : Complex) - rho)) *
          (x : Complex) ^ (rho - (n : Complex)) *
          (((Inv.inv (Real.log x) : Real) : Complex)) +
        robinZeroKernelRemainder n rho x := by
  let a : Complex := rho - (n : Complex)
  have haRe : a.re < 0 := by
    dsimp [a]
    simp
    exact hRe
  have haZero : Not (a = 0) := by
    intro h
    have hReal := congrArg Complex.re h
    rw [Complex.zero_re] at hReal
    linarith
  have hExponent : (a - 1).re < -1 := by
    simp
    linarith
  have hOne :
      IntegrableOn (fun t : Real =>
        (t : Complex) ^ (a - 1) *
          (((Inv.inv (Real.log t) : Real) : Complex))) (Ioi x) := by
    simpa using integrableOn_cpow_div_log_pow hx hExponent 1
  have hTwo :
      IntegrableOn (fun t : Real =>
        (t : Complex) ^ (a - 1) *
          (((Inv.inv ((Real.log t) ^ (2 : Nat)) : Real) : Complex)))
        (Ioi x) :=
    integrableOn_cpow_div_log_pow hx hExponent 2
  have hKernelSplit :
      robinZeroKernel n rho x =
        (n : Complex) * robinCpowLogTail a 1 x +
          robinCpowLogTail a 2 x := by
    unfold robinZeroKernel robinCpowLogTail
    have hFunctions :
        (fun t : Real =>
          (t : Complex) ^ (rho - (n : Complex) - 1) *
            (((n : Real) * Real.log t + 1) /
              (Real.log t) ^ (2 : Nat) : Real)) =
          (fun t : Real =>
            (n : Complex) *
                ((t : Complex) ^ (a - 1) *
                  (((Inv.inv (Real.log t) : Real) : Complex))) +
              (t : Complex) ^ (a - 1) *
                (((Inv.inv ((Real.log t) ^ (2 : Nat)) : Real) : Complex))) := by
      funext t
      dsimp [a]
      rw [show rho - (n : Complex) - 1 =
          (rho - (n : Complex)) - 1 by ring]
      push_cast
      by_cases hLog : Real.log t = 0
      case pos => simp [hLog]
      case neg =>
        field_simp [hLog]
    rw [hFunctions, integral_add (hOne.const_mul (n : Complex)) hTwo,
      integral_const_mul]
    simp only [pow_one]
  have hRecOne := robinCpowLogTail_recurrence hx haRe 1
  have hRecTwo := robinCpowLogTail_recurrence hx haRe 2
  rw [hKernelSplit, hRecOne, hRecTwo]
  unfold robinZeroKernelRemainder
  have hLog : Not (Real.log x = 0) := ne_of_gt (Real.log_pos hx)
  have hOpp : (n : Complex) - rho = -a := by
    dsimp [a]
    ring
  have hDiff : rho - (n : Complex) = a := by
    rfl
  rw [hOpp, hDiff]
  push_cast
  field_simp [haZero, hLog]
  ring
/-- Complete critical-line majorant for one multiplicity-carrying zero atom. -/
theorem norm_robinZeroKernel_div_rho_le_robinXiZeroWeight
    {n : Nat} (hn : 1 <= n) {rho : Complex}
    (hRho : Not (rho = 0)) (hRe : rho.re = (1 / 2 : Real))
    {x : Real} (hx : 1 < x) :
    norm (robinZeroKernel n rho x / rho) <=
      (Inv.inv (norm rho)) ^ (2 : Nat) *
        ((n : Real) * x ^ ((1 / 2 : Real) - (n : Real)) *
            Inv.inv (Real.log x) +
          (x ^ ((1 / 2 : Real) - (n : Real)) *
              Inv.inv ((Real.log x) ^ (2 : Nat)) +
            2 *
              ((-x ^ ((1 / 2 : Real) - (n : Real)) /
                    ((1 / 2 : Real) - (n : Real))) *
                Inv.inv ((Real.log x) ^ (3 : Nat))))) := by
  have hReLt : rho.re < (n : Real) := by
    have hnReal : (1 : Real) <= (n : Real) := by
      exact_mod_cast hn
    rw [hRe]
    linarith
  have hLogPos : 0 < Real.log x := Real.log_pos hx
  have hCoefficient :=
    norm_nat_div_sub_div_le_robinXiZeroWeight hn hRho hRe
  have hFactorNorm :
      norm
          ((x : Complex) ^ (rho - (n : Complex)) *
            (((Inv.inv (Real.log x) : Real) : Complex))) =
        x ^ ((1 / 2 : Real) - (n : Real)) * Inv.inv (Real.log x) := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos
      (lt_trans Real.zero_lt_one hx), Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hLogPos)]
    simp only [Complex.sub_re, Complex.natCast_re, hRe]
  have hMain :
      norm
          ((((n : Complex) / ((n : Complex) - rho)) *
              (x : Complex) ^ (rho - (n : Complex)) *
              (((Inv.inv (Real.log x) : Real) : Complex))) / rho) <=
        (Inv.inv (norm rho)) ^ (2 : Nat) *
          ((n : Real) * x ^ ((1 / 2 : Real) - (n : Real)) *
            Inv.inv (Real.log x)) := by
    have hRewrite :
        (((n : Complex) / ((n : Complex) - rho)) *
              (x : Complex) ^ (rho - (n : Complex)) *
              (((Inv.inv (Real.log x) : Real) : Complex))) / rho =
          (((n : Complex) / ((n : Complex) - rho)) / rho) *
            ((x : Complex) ^ (rho - (n : Complex)) *
              (((Inv.inv (Real.log x) : Real) : Complex))) := by
      ring
    rw [hRewrite, norm_mul, hFactorNorm]
    have hFactorNonneg :
        0 <= x ^ ((1 / 2 : Real) - (n : Real)) * Inv.inv (Real.log x) :=
      mul_nonneg (Real.rpow_nonneg (le_of_lt (lt_trans Real.zero_lt_one hx)) _)
        (inv_nonneg.mpr hLogPos.le)
    calc
      norm (((n : Complex) / ((n : Complex) - rho)) / rho) *
          (x ^ ((1 / 2 : Real) - (n : Real)) * Inv.inv (Real.log x)) <=
        ((n : Real) * (Inv.inv (norm rho)) ^ (2 : Nat)) *
          (x ^ ((1 / 2 : Real) - (n : Real)) * Inv.inv (Real.log x)) :=
        mul_le_mul_of_nonneg_right hCoefficient hFactorNonneg
      _ = (Inv.inv (norm rho)) ^ (2 : Nat) *
          ((n : Real) * x ^ ((1 / 2 : Real) - (n : Real)) *
            Inv.inv (Real.log x)) := by ring
  have hRemainder :=
    norm_robinZeroKernelRemainder_div_rho_le hn hRho hRe hx
  rw [robinZeroKernel_eq_main_add_remainder hn hx hReLt, add_div]
  calc
    norm
        ((((n : Complex) / ((n : Complex) - rho)) *
              (x : Complex) ^ (rho - (n : Complex)) *
              (((Inv.inv (Real.log x) : Real) : Complex))) / rho +
          robinZeroKernelRemainder n rho x / rho) <=
        norm
            ((((n : Complex) / ((n : Complex) - rho)) *
                (x : Complex) ^ (rho - (n : Complex)) *
                (((Inv.inv (Real.log x) : Real) : Complex))) / rho) +
          norm (robinZeroKernelRemainder n rho x / rho) :=
      norm_add_le _ _
    _ <= (Inv.inv (norm rho)) ^ (2 : Nat) *
          ((n : Real) * x ^ ((1 / 2 : Real) - (n : Real)) *
            Inv.inv (Real.log x)) +
        (Inv.inv (norm rho)) ^ (2 : Nat) *
          (x ^ ((1 / 2 : Real) - (n : Real)) *
              Inv.inv ((Real.log x) ^ (2 : Nat)) +
            2 *
              ((-x ^ ((1 / 2 : Real) - (n : Real)) /
                    ((1 / 2 : Real) - (n : Real))) *
                Inv.inv ((Real.log x) ^ (3 : Nat)))) :=
      add_le_add hMain hRemainder
    _ = _ := by ring
/-- The complete multiplicity-counted Robin zero-kernel series is absolutely
summable under RH. -/
theorem summable_robinZeroKernel_div_rho
    {n : Nat} (hn : 1 <= n)
    {x : Real} (hx : 1 < x) :
    Summable (fun p : RiemannXiDivisorZeroIndex =>
      robinZeroKernel n (riemannXiDivisorZeroValue p) x /
        riemannXiDivisorZeroValue p) := by
  let C : Real :=
    (n : Real) * x ^ ((1 / 2 : Real) - (n : Real)) *
        Inv.inv (Real.log x) +
      (x ^ ((1 / 2 : Real) - (n : Real)) *
          Inv.inv ((Real.log x) ^ (2 : Nat)) +
        2 *
          ((-x ^ ((1 / 2 : Real) - (n : Real)) /
                ((1 / 2 : Real) - (n : Real))) *
            Inv.inv ((Real.log x) ^ (3 : Nat))))
  have hMajor :
      Summable (fun p : RiemannXiDivisorZeroIndex =>
        (Inv.inv (norm (riemannXiDivisorZeroValue p))) ^ (2 : Nat) * C) :=
    summable_robinXiZeroWeight.mul_right C
  apply hMajor.of_norm_bounded
  intro p
  dsimp [C]
  exact norm_robinZeroKernel_div_rho_le_robinXiZeroWeight hn
    (riemannXiDivisorZeroValue_ne_zero p)
    (riemannXiDivisorZeroValue_re_eq_half_of_riemannHypothesis p) hx
/-- Robin's exact xi zero constant controls the complete zero-kernel sum. -/
theorem norm_tsum_robinZeroKernel_div_rho_le
    {n : Nat} (hn : 1 <= n)
    {x : Real} (hx : 1 < x) :
    norm (tsum (fun p : RiemannXiDivisorZeroIndex =>
        robinZeroKernel n (riemannXiDivisorZeroValue p) x /
          riemannXiDivisorZeroValue p)) <=
      (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
        ((n : Real) * x ^ ((1 / 2 : Real) - (n : Real)) *
            Inv.inv (Real.log x) +
          (x ^ ((1 / 2 : Real) - (n : Real)) *
              Inv.inv ((Real.log x) ^ (2 : Nat)) +
            2 *
              ((-x ^ ((1 / 2 : Real) - (n : Real)) /
                    ((1 / 2 : Real) - (n : Real))) *
                Inv.inv ((Real.log x) ^ (3 : Nat))))) := by
  let C : Real :=
    (n : Real) * x ^ ((1 / 2 : Real) - (n : Real)) *
        Inv.inv (Real.log x) +
      (x ^ ((1 / 2 : Real) - (n : Real)) *
          Inv.inv ((Real.log x) ^ (2 : Nat)) +
        2 *
          ((-x ^ ((1 / 2 : Real) - (n : Real)) /
                ((1 / 2 : Real) - (n : Real))) *
            Inv.inv ((Real.log x) ^ (3 : Nat))))
  have hSeries := summable_robinZeroKernel_div_rho hn hx
  have hNormSeries := hSeries.norm
  have hMajor :
      Summable (fun p : RiemannXiDivisorZeroIndex =>
        (Inv.inv (norm (riemannXiDivisorZeroValue p))) ^ (2 : Nat) * C) :=
    summable_robinXiZeroWeight.mul_right C
  have hPointwise : forall p : RiemannXiDivisorZeroIndex,
      norm (robinZeroKernel n (riemannXiDivisorZeroValue p) x /
        riemannXiDivisorZeroValue p) <=
      (Inv.inv (norm (riemannXiDivisorZeroValue p))) ^ (2 : Nat) * C := by
    intro p
    dsimp [C]
    exact norm_robinZeroKernel_div_rho_le_robinXiZeroWeight hn
      (riemannXiDivisorZeroValue_ne_zero p)
      (riemannXiDivisorZeroValue_re_eq_half_of_riemannHypothesis p) hx
  calc
    norm (tsum (fun p : RiemannXiDivisorZeroIndex =>
        robinZeroKernel n (riemannXiDivisorZeroValue p) x /
          riemannXiDivisorZeroValue p)) <=
        tsum (fun p : RiemannXiDivisorZeroIndex =>
          norm (robinZeroKernel n (riemannXiDivisorZeroValue p) x /
            riemannXiDivisorZeroValue p)) :=
      norm_tsum_le_tsum_norm hNormSeries
    _ <= tsum (fun p : RiemannXiDivisorZeroIndex =>
        (Inv.inv (norm (riemannXiDivisorZeroValue p))) ^ (2 : Nat) * C) :=
      hNormSeries.tsum_le_tsum hPointwise hMajor
    _ = (tsum (fun p : RiemannXiDivisorZeroIndex =>
          (Inv.inv (norm (riemannXiDivisorZeroValue p))) ^ (2 : Nat))) * C := by
      rw [tsum_mul_right]
    _ = (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) * C := by
      rw [robinXiZeroConstant_eq_of_riemannHypothesis ]
    _ = _ := by rfl
/-- The scalar obtained from the leading zero atom and the twice-integrated
remainder is exactly Robin's printed Lemma 2 scalar. -/
theorem robinCriticalLineKernelScalar_eq_paper
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 1 < x) :
    (n : Real) * x ^ ((1 / 2 : Real) - (n : Real)) *
          Inv.inv (Real.log x) +
        (x ^ ((1 / 2 : Real) - (n : Real)) *
            Inv.inv ((Real.log x) ^ (2 : Nat)) +
          2 *
            ((-x ^ ((1 / 2 : Real) - (n : Real)) /
                  ((1 / 2 : Real) - (n : Real))) *
              Inv.inv ((Real.log x) ^ (3 : Nat)))) =
      x ^ ((1 / 2 : Real) - (n : Real)) * Inv.inv (Real.log x) *
        ((n : Real) + Inv.inv (Real.log x) +
          4 * Inv.inv (((2 * n - 1 : Nat) : Real) *
            (Real.log x) ^ (2 : Nat))) := by
  have hLog : Not (Real.log x = 0) := ne_of_gt (Real.log_pos hx)
  have hOddNat : Not (2 * n - 1 = 0) := by
    omega
  have hOddReal : Not ((((2 * n - 1 : Nat) : Real)) = 0) := by
    exact_mod_cast hOddNat
  have hOneLeTwoN : 1 <= 2 * n := by
    omega
  have hOddCast :
      (((2 * n - 1 : Nat) : Real)) = 2 * (n : Real) - 1 := by
    rw [Nat.cast_sub hOneLeTwoN]
    push_cast
    rfl
  have hExponentEq :
      (1 / 2 : Real) - (n : Real) =
        -(((2 * n - 1 : Nat) : Real)) / 2 := by
    rw [hOddCast]
    ring
  have hInvSq :
      Inv.inv ((Real.log x) ^ (2 : Nat)) =
        Inv.inv (Real.log x) * Inv.inv (Real.log x) := by
    rw [<- inv_pow]
    ring
  have hThird :
      2 *
          ((-x ^ ((1 / 2 : Real) - (n : Real)) /
                ((1 / 2 : Real) - (n : Real))) *
            Inv.inv ((Real.log x) ^ (3 : Nat))) =
        x ^ ((1 / 2 : Real) - (n : Real)) * Inv.inv (Real.log x) *
          (4 * Inv.inv ((((2 * n - 1 : Nat) : Real)) *
            (Real.log x) ^ (2 : Nat))) := by
    rw [hExponentEq]
    field_simp [hLog, hOddReal]
    ring
  rw [hThird, hInvSq]
  ring
/-- Robin 1984, Lemma 2: the complete nontrivial-zero contribution in the
printed scalar normalization. -/
theorem norm_tsum_robinZeroKernel_div_rho_le_paper
    {n : Nat} (hn : 1 <= n)
    {x : Real} (hx : 1 < x) :
    norm (tsum (fun p : RiemannXiDivisorZeroIndex =>
        robinZeroKernel n (riemannXiDivisorZeroValue p) x /
          riemannXiDivisorZeroValue p)) <=
      (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
        (x ^ ((1 / 2 : Real) - (n : Real)) * Inv.inv (Real.log x) *
          ((n : Real) + Inv.inv (Real.log x) +
            4 * Inv.inv (((2 * n - 1 : Nat) : Real) *
              (Real.log x) ^ (2 : Nat)))) := by
  have hBound := norm_tsum_robinZeroKernel_div_rho_le hn hx
  rw [robinCriticalLineKernelScalar_eq_paper hn hx] at hBound
  exact hBound
/-- The positive real weight in Robin 1984, Lemma 2. -/
def robinRealWeight (n : Nat) (t : Real) : Real :=
  t ^ (-(n : Real) - 1) *
    (((n : Real) * Real.log t + 1) /
      (Real.log t) ^ (2 : Nat))
/-- A primitive whose derivative is Robin's positive real weight. -/
def robinRealWeightPrimitive (n : Nat) (t : Real) : Real :=
  -(t ^ (-(n : Real)) * Inv.inv (Real.log t))
theorem hasDerivAt_robinRealWeightPrimitive
    (n : Nat) {t : Real} (ht : 1 < t) :
    HasDerivAt (robinRealWeightPrimitive n)
      (robinRealWeight n t) t := by
  have htZero : Not (t = 0) :=
    ne_of_gt (lt_trans Real.zero_lt_one ht)
  have hLogZero : Not (Real.log t = 0) :=
    ne_of_gt (Real.log_pos ht)
  have htPos : 0 < t := lt_trans Real.zero_lt_one ht
  have hRpow :
      t ^ (-(n : Real)) = t ^ (-(n : Real) - 1) * t := by
    calc
      t ^ (-(n : Real)) = t ^ ((-(n : Real) - 1) + 1) := by
        congr 1
        ring
      _ = t ^ (-(n : Real) - 1) * t ^ (1 : Real) :=
        Real.rpow_add htPos _ _
      _ = t ^ (-(n : Real) - 1) * t := by
        rw [Real.rpow_one]
  have hPow :=
    Real.hasDerivAt_rpow_const (p := -(n : Real)) (Or.inl htZero)
  have hLogInv := (Real.hasDerivAt_log htZero).inv hLogZero
  have hRaw := (hPow.mul hLogInv).neg
  refine hRaw.congr_deriv ?_
  simp only [Pi.inv_apply]
  unfold robinRealWeight
  rw [hRpow]
  field_simp [htZero, hLogZero] <;> ring
theorem robinRealWeight_nonneg
    {n : Nat} {t : Real} (ht : 1 < t) :
    0 <= robinRealWeight n t := by
  unfold robinRealWeight
  have hLogPos : 0 < Real.log t := Real.log_pos ht
  exact mul_nonneg (Real.rpow_nonneg (le_of_lt (lt_trans Real.zero_lt_one ht)) _)
    (div_nonneg
      (add_nonneg
        (mul_nonneg (Nat.cast_nonneg n) hLogPos.le) zero_le_one)
      (sq_nonneg (Real.log t)))
theorem tendsto_robinRealWeightPrimitive_atTop
    {n : Nat} (hn : 1 <= n) :
    Filter.Tendsto (robinRealWeightPrimitive n) Filter.atTop (nhds 0) := by
  have hnReal : 0 < (n : Real) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hPow :
      Filter.Tendsto (fun t : Real => t ^ (-(n : Real)))
        Filter.atTop (nhds 0) := by
    simpa using tendsto_rpow_neg_atTop hnReal
  have hLogInv :
      Filter.Tendsto (fun t : Real => Inv.inv (Real.log t))
        Filter.atTop (nhds 0) :=
    Real.tendsto_log_atTop.inv_tendsto_atTop
  change Filter.Tendsto
    (fun t : Real => -(t ^ (-(n : Real)) * Inv.inv (Real.log t)))
    Filter.atTop (nhds 0)
  simpa only [zero_mul, neg_zero] using (hPow.mul hLogInv).neg
/-- The total mass of Robin's weight is the exact cutoff boundary atom. -/
theorem integral_robinRealWeight
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 1 < x) :
    integral (volume.restrict (Ioi x)) (robinRealWeight n) =
      x ^ (-(n : Real)) * Inv.inv (Real.log x) := by
  have hDeriv : forall t : Real, Membership.mem (Ici x) t ->
      HasDerivAt (robinRealWeightPrimitive n)
        (robinRealWeight n t) t := by
    intro t ht
    exact hasDerivAt_robinRealWeightPrimitive n (lt_of_lt_of_le hx ht)
  have hNonneg : forall t : Real, Membership.mem (Ioi x) t ->
      0 <= robinRealWeight n t := by
    intro t ht
    exact robinRealWeight_nonneg (lt_trans hx ht)
  have hIntegral := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
    hDeriv hNonneg (tendsto_robinRealWeightPrimitive_atTop hn)
  rw [hIntegral]
  simp [robinRealWeightPrimitive]
theorem integrableOn_robinRealWeight
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 1 < x) :
    IntegrableOn (robinRealWeight n) (Ioi x) := by
  apply MeasureTheory.integrableOn_Ioi_deriv_of_nonneg'
    (g := robinRealWeightPrimitive n)
  . intro t ht
    exact hasDerivAt_robinRealWeightPrimitive n (lt_of_lt_of_le hx ht)
  . intro t ht
    exact robinRealWeight_nonneg (lt_trans hx ht)
  . exact tendsto_robinRealWeightPrimitive_atTop hn
/-- The pole/trivial-zero correction factor in Robin's weighted explicit
formula. -/
def robinTrivialZeroCorrectionFactor (t : Real) : Real :=
  Real.log (2 * Real.pi) +
    (1 / 2 : Real) * Real.log (1 - 1 / t ^ (2 : Nat))
theorem robinTrivialZeroCorrectionFactor_bounds
    {t : Real} (ht : 2 <= t) :
    And (0 <= robinTrivialZeroCorrectionFactor t)
      (robinTrivialZeroCorrectionFactor t <= Real.log (2 * Real.pi)) := by
  have htSq : (4 : Real) <= t ^ (2 : Nat) := by
    nlinarith
  have hInvLe : (1 : Real) / t ^ (2 : Nat) <= 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) htSq
  have hInvNonneg : 0 <= (1 : Real) / t ^ (2 : Nat) := by
    positivity
  have hInnerHalf : (1 / 2 : Real) <= 1 - 1 / t ^ (2 : Nat) := by
    linarith
  have hInnerPos : 0 < 1 - 1 / t ^ (2 : Nat) := by
    linarith
  have hInnerLeOne : 1 - 1 / t ^ (2 : Nat) <= 1 := by
    linarith
  have hLogNonpos : Real.log (1 - 1 / t ^ (2 : Nat)) <= 0 :=
    Real.log_nonpos hInnerPos.le hInnerLeOne
  have hLogLower :
      Real.log (1 / 2 : Real) <= Real.log (1 - 1 / t ^ (2 : Nat)) :=
    Real.log_le_log (by norm_num) hInnerHalf
  have hLogHalf : Real.log (1 / 2 : Real) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  have hLogTwoPos : 0 < Real.log (2 : Real) :=
    Real.log_pos (by norm_num)
  have hTwoPi : (2 : Real) <= 2 * Real.pi := by
    nlinarith [Real.pi_gt_three]
  have hLogTwoPi : Real.log (2 : Real) <= Real.log (2 * Real.pi) :=
    Real.log_le_log (by norm_num) hTwoPi
  rw [hLogHalf] at hLogLower
  unfold robinTrivialZeroCorrectionFactor
  exact And.intro (by nlinarith) (by linarith)
/-- The complete pole/trivial-zero correction in Robin's weighted explicit
formula. -/
def robinTrivialZeroCorrection (n : Nat) (x : Real) : Real :=
  integral (volume.restrict (Ioi x)) (fun t : Real =>
    robinRealWeight n t * robinTrivialZeroCorrectionFactor t)
theorem integrableOn_robinTrivialZeroCorrection_integrand
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 2 <= x) :
    IntegrableOn (fun t : Real =>
      robinRealWeight n t * robinTrivialZeroCorrectionFactor t) (Ioi x) := by
  have hxOne : 1 < x := lt_of_lt_of_le (by norm_num) hx
  have hWeight := integrableOn_robinRealWeight hn hxOne
  apply hWeight.mul_bdd (c := Real.log (2 * Real.pi))
  . have hMeas : Measurable robinTrivialZeroCorrectionFactor := by
      unfold robinTrivialZeroCorrectionFactor
      fun_prop
    exact hMeas.aestronglyMeasurable
  . filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hBounds :=
      robinTrivialZeroCorrectionFactor_bounds (le_trans hx ht.le)
    rw [Real.norm_eq_abs, abs_of_nonneg hBounds.1]
    exact hBounds.2
/-- The correction is nonnegative and at most its constant `log(2*pi)` part
times the exact total weight. -/
theorem robinTrivialZeroCorrection_bounds
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 2 <= x) :
    And (0 <= robinTrivialZeroCorrection n x)
      (robinTrivialZeroCorrection n x <=
        Real.log (2 * Real.pi) * x ^ (-(n : Real)) *
          Inv.inv (Real.log x)) := by
  have hxOne : 1 < x := lt_of_lt_of_le (by norm_num) hx
  have hWeight := integrableOn_robinRealWeight hn hxOne
  have hCorrection := integrableOn_robinTrivialZeroCorrection_integrand hn hx
  refine And.intro ?_ ?_
  . unfold robinTrivialZeroCorrection
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg
      (robinRealWeight_nonneg (lt_trans hxOne ht))
      (robinTrivialZeroCorrectionFactor_bounds (le_trans hx ht.le)).1
  . unfold robinTrivialZeroCorrection
    have hCompare :
        integral (volume.restrict (Ioi x)) (fun t : Real =>
            robinRealWeight n t * robinTrivialZeroCorrectionFactor t) <=
          integral (volume.restrict (Ioi x)) (fun t : Real =>
            robinRealWeight n t * Real.log (2 * Real.pi)) := by
      apply integral_mono_ae hCorrection (hWeight.mul_const _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_le_mul_of_nonneg_left
        (robinTrivialZeroCorrectionFactor_bounds (le_trans hx ht.le)).2
        (robinRealWeight_nonneg (lt_trans hxOne ht))
    calc
      integral (volume.restrict (Ioi x)) (fun t : Real =>
          robinRealWeight n t * robinTrivialZeroCorrectionFactor t) <=
          integral (volume.restrict (Ioi x)) (fun t : Real =>
            robinRealWeight n t * Real.log (2 * Real.pi)) := hCompare
      _ = Real.log (2 * Real.pi) * x ^ (-(n : Real)) *
          Inv.inv (Real.log x) := by
        rw [integral_mul_const, integral_robinRealWeight hn hxOne]
        ring
end
end Robin1984
end
-- Module Robin1984.Equivalence.WeightedKernelBounds
section
namespace Robin1984
noncomputable section
variable [D : Premises]
open MeasureTheory Set
theorem robinCpowLogTail_ofReal_eq
    (a : Real) (k : Nat) {x : Real} (hx : 1 < x) :
    robinCpowLogTail (a : Complex) k x =
      ((integral (volume.restrict (Ioi x)) (fun t : Real =>
        t^(a - 1) * Inv.inv ((Real.log t)^k)) : Real) : Complex) := by
  unfold robinCpowLogTail
  rw [<- integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  have htPos : 0 < t := lt_trans Real.zero_lt_one (lt_trans hx ht)
  rw [Complex.ofReal_mul, Complex.ofReal_cpow htPos.le]
  push_cast
  rfl
theorem robinCpowLogTail_ofReal_re_nonneg
    (a : Real) (k : Nat) {x : Real} (hx : 1 < x) :
    0 <= (robinCpowLogTail (a : Complex) k x).re := by
  rw [robinCpowLogTail_ofReal_eq a k hx, Complex.ofReal_re]
  apply setIntegral_nonneg measurableSet_Ioi
  intro t ht
  have htOne : 1 < t := lt_trans hx ht
  have htPos : 0 < t := lt_trans Real.zero_lt_one htOne
  exact mul_nonneg (Real.rpow_nonneg htPos.le _)
    (inv_nonneg.mpr (pow_nonneg (Real.log_pos htOne).le k))
theorem robinCpowLogTail_ofReal_re_le
    {a : Real} (ha : a < 0) (k : Nat) {x : Real} (hx : 1 < x) :
    (robinCpowLogTail (a : Complex) k x).re <=
      (-x^a / a) * Inv.inv ((Real.log x)^k) := by
  exact (Complex.re_le_norm _).trans
    (norm_robinCpowLogTail_le hx (show (a : Complex).re < 0 from ha) k)
theorem robinCpowLogTail_ofReal_recurrence
    {a : Real} (ha : a < 0) (k : Nat) {x : Real} (hx : 1 < x) :
    (robinCpowLogTail (a : Complex) k x).re =
      -Inv.inv a * x^a * Inv.inv ((Real.log x)^k) +
        ((k : Real) * Inv.inv a) * (robinCpowLogTail (a : Complex) (k + 1) x).re := by
  have hRaw := robinCpowLogTail_recurrence hx (show (a : Complex).re < 0 from ha) k
  have hPow : (x : Complex)^(a : Complex) = ((x^a : Real) : Complex) :=
    (Complex.ofReal_cpow (lt_trans Real.zero_lt_one hx).le a).symm
  rw [hPow, <- Complex.ofReal_inv] at hRaw
  have hRe := congrArg Complex.re hRaw
  simpa only [Complex.add_re, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, Complex.natCast_im, mul_zero, zero_mul, sub_zero, neg_zero,
    zero_add, add_zero] using hRe
/-- The signed next logarithmic tail is retained before taking any bound. -/
theorem robinZeroKernel_ofReal_eq_main_add_signed_tail
    (n : Nat) {r : Real} (hr : r < n) {x : Real} (hx : 1 < x) :
    (robinZeroKernel n (r : Complex) x).re =
      -(n : Real) * Inv.inv (r - n) * x^(r - n) * Inv.inv (Real.log x) +
        ((n : Real) * Inv.inv (r - n) + 1) *
          (robinCpowLogTail ((r - n : Real) : Complex) 2 x).re := by
  have hKernel := robinZeroKernel_eq_nat_mul_tail_one_add_tail_two
    (n := n) (rho := (r : Complex)) hx (show (r : Complex).re < n from hr)
  have hCast : (r : Complex) - (n : Complex) = ((r - n : Real) : Complex) := by push_cast; rfl
  rw [hCast] at hKernel
  have hKernelRe := congrArg Complex.re hKernel
  simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero] at hKernelRe
  have hRec := robinCpowLogTail_ofReal_recurrence (show r - n < 0 by linarith) 1 hx
  simp only [Nat.cast_one, pow_one, one_mul] at hRec
  rw [hKernelRe, hRec]
  ring
/-- The square-layer kernel keeps its negative second-order term. -/
theorem robinZeroKernel_half_one_upper {x : Real} (hx : 1 < x) :
    (robinZeroKernel 1 (1 / 2 : Complex) x).re <=
      2 * x^(-(1 / 2 : Real)) * Inv.inv (Real.log x) -
        2 * x^(-(1 / 2 : Real)) * Inv.inv ((Real.log x)^2) +
        8 * x^(-(1 / 2 : Real)) * Inv.inv ((Real.log x)^3) := by
  have hF := robinZeroKernel_ofReal_eq_main_add_signed_tail 1
    (r := (1 / 2 : Real)) (by norm_num) hx
  have hRec := robinCpowLogTail_ofReal_recurrence (a := -(1 / 2 : Real)) (by norm_num) 2 hx
  have hBound := robinCpowLogTail_ofReal_re_le (a := -(1 / 2 : Real)) (by norm_num) 3 hx
  norm_num at hF hRec hBound
  linarith
theorem robinZeroKernel_third_one_upper {x : Real} (hx : 1 < x) :
    (robinZeroKernel 1 (1 / 3 : Complex) x).re <=
      (3 / 2 : Real) * x^(-(2 / 3 : Real)) * Inv.inv (Real.log x) := by
  have hF := robinZeroKernel_ofReal_eq_main_add_signed_tail 1
    (r := (1 / 3 : Real)) (by norm_num) hx
  have hNonneg := robinCpowLogTail_ofReal_re_nonneg (-(2 / 3 : Real)) 2 hx
  norm_num at hF hNonneg
  linarith
/-- Both estimates retain the complete infinite square-layer tail. -/
theorem robinZeroKernel_half_two_bounds {x : Real} (hx : 1 < x) :
    And ((4 / 3 : Real) * x^(-(3 / 2 : Real)) * Inv.inv (Real.log x) -
        (2 / 9 : Real) * x^(-(3 / 2 : Real)) * Inv.inv ((Real.log x)^2) <=
          (robinZeroKernel 2 (1 / 2 : Complex) x).re)
      ((robinZeroKernel 2 (1 / 2 : Complex) x).re <=
        (4 / 3 : Real) * x^(-(3 / 2 : Real)) * Inv.inv (Real.log x)) := by
  have hF := robinZeroKernel_ofReal_eq_main_add_signed_tail 2
    (r := (1 / 2 : Real)) (by norm_num) hx
  have hNonneg := robinCpowLogTail_ofReal_re_nonneg (-(3 / 2 : Real)) 2 hx
  have hBound := robinCpowLogTail_ofReal_re_le (a := -(3 / 2 : Real)) (by norm_num) 2 hx
  norm_num at hF hNonneg hBound
  constructor <;> linarith
theorem robinZeroKernel_third_two_upper {x : Real} (hx : 1 < x) :
    (robinZeroKernel 2 (1 / 3 : Complex) x).re <=
      (6 / 5 : Real) * x^(-(5 / 3 : Real)) * Inv.inv (Real.log x) := by
  have hF := robinZeroKernel_ofReal_eq_main_add_signed_tail 2
    (r := (1 / 3 : Real)) (by norm_num) hx
  have hNonneg := robinCpowLogTail_ofReal_re_nonneg (-(5 / 3 : Real)) 2 hx
  norm_num at hF hNonneg
  linarith
end
end Robin1984
end
-- Module Robin1984.NicolasLandau.NicolasOscillation
section
namespace Robin1984
open Filter MeasureTheory Set
noncomputable section
def nicolasThetaError (x : Real) : Real :=
  Chebyshev.theta x - x
def nicolasPsiError (x : Real) : Real :=
  Chebyshev.psi x - x
def nicolasTailKernel (t : Real) : Real :=
  (1 / Real.log t + 1 / (Real.log t) ^ 2) / t ^ 2
def nicolasK (x : Real) : Real :=
  integral (volume.restrict (Ioi x))
    (fun t => nicolasThetaError t * nicolasTailKernel t)
theorem nicolasTailKernel_nonneg {t : Real} (ht : 1 <= t) :
    0 <= nicolasTailKernel t := by
  unfold nicolasTailKernel
  have hLog : 0 <= Real.log t := Real.log_nonneg ht
  positivity
theorem nicolasPrimeReciprocalSum_eq [D : Premises] {x : Real} (hx : 2 <= x) :
    Finset.sum (Nat.primesLE (Nat.floor x)) (fun p => 1 / (p : Real)) =
      Real.log (Real.log x) + D.M +
        nicolasThetaError x / (x * Real.log x) - nicolasK x := (D.recip x hx).2
theorem nicolasThetaTail_integrableOn_Ioi_two [D : Premises] :
    IntegrableOn (fun t => nicolasThetaError t * nicolasTailKernel t) (Ioi 2) :=
  (D.recip 2 le_rfl).1
theorem nicolasPrimePowerIntegrand_norm_le
    {t : Real} (ht : 3 < t) :
    norm ((Chebyshev.psi t - Chebyshev.theta t) * nicolasTailKernel t) <=
      4 * t ^ (-(3 / 2 : Real)) := by
  have htPos : 0 < t := lt_trans (by norm_num) ht
  have htOne : 1 < t := lt_trans (by norm_num) ht
  have hLog : 0 < Real.log t := Real.log_pos htOne
  have hLogOne : 1 < Real.log t := by
    rw [Real.lt_log_iff_exp_lt htPos]
    exact lt_trans Real.exp_one_lt_three ht
  have hGapNonneg : 0 <= Chebyshev.psi t - Chebyshev.theta t :=
    sub_nonneg.mpr (Chebyshev.theta_le_psi t)
  have hKernelNonneg : 0 <= nicolasTailKernel t :=
    nicolasTailKernel_nonneg htOne.le
  have hGap := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log
    (le_trans (by norm_num) ht.le)
  rw [abs_of_nonneg hGapNonneg] at hGap
  have hInvLog : 1 / Real.log t <= 1 :=
    (div_le_one hLog).2 hLogOne.le
  have hPower : Real.sqrt t / t ^ 2 = t ^ (-(3 / 2 : Real)) := by
    rw [Real.sqrt_eq_rpow, <- Real.rpow_natCast t 2, div_eq_mul_inv,
      <- Real.rpow_neg htPos.le, <- Real.rpow_add htPos]
    norm_num
  calc
    norm ((Chebyshev.psi t - Chebyshev.theta t) * nicolasTailKernel t) =
        (Chebyshev.psi t - Chebyshev.theta t) * nicolasTailKernel t := by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg hGapNonneg hKernelNonneg)]
    _ <= (2 * Real.sqrt t * Real.log t) * nicolasTailKernel t :=
      mul_le_mul_of_nonneg_right hGap hKernelNonneg
    _ = (2 * Real.sqrt t / t ^ 2) *
        (1 + 1 / Real.log t) := by
      unfold nicolasTailKernel
      field_simp [htPos.ne', hLog.ne']
    _ <= (2 * Real.sqrt t / t ^ 2) * 2 := by
      apply mul_le_mul_of_nonneg_left
      . linarith
      . positivity
    _ = 4 * t ^ (-(3 / 2 : Real)) := by
      rw [show 2 * Real.sqrt t / t ^ 2 =
        2 * (Real.sqrt t / t ^ 2) by ring, hPower]
      ring
theorem nicolasPrimePowerIntegrand_integrableOn_Ioi_three :
    IntegrableOn
      (fun t => (Chebyshev.psi t - Chebyshev.theta t) *
        nicolasTailKernel t) (Ioi 3) := by
  apply Integrable.mono'
    (g := fun t : Real => 4 * t ^ (-(3 / 2 : Real)))
  . exact (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)).const_mul 4
  . have hKernelMeas : Measurable nicolasTailKernel := by
      unfold nicolasTailKernel
      measurability
    exact ((Chebyshev.psi_mono.measurable.sub
      Chebyshev.theta_mono.measurable).mul hKernelMeas).aestronglyMeasurable
  . filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact nicolasPrimePowerIntegrand_norm_le ht
theorem nicolasPsiTail_integrableOn_Ioi_three [Premises] :
    IntegrableOn
      (fun t => nicolasPsiError t * nicolasTailKernel t) (Ioi 3) := by
  have hTheta := nicolasThetaTail_integrableOn_Ioi_two.mono_set
    (Ioi_subset_Ioi (by norm_num : (2 : Real) <= 3))
  have hSum := hTheta.add nicolasPrimePowerIntegrand_integrableOn_Ioi_three
  apply hSum.congr_fun
  . intro t ht
    change nicolasThetaError t * nicolasTailKernel t +
        (Chebyshev.psi t - Chebyshev.theta t) * nicolasTailKernel t =
      nicolasPsiError t * nicolasTailKernel t
    unfold nicolasPsiError nicolasThetaError
    ring
  . exact measurableSet_Ioi
end
end Robin1984
end
-- Module Robin1984.Mathlib.MeasureTheory.Integral.IntervalIntegral.TailReweight
section
section
open Set
namespace MeasureTheory
noncomputable section
/-- Triangular integrand used to exchange a complete tail with its weight. -/
def tailTriangle (v : Real → Real) (F : Real → Complex) (a t : Real) : Complex :=
  if a ≤ t then (v a : Complex) * F t else 0
theorem integral_tailTriangle_left
    {x t : Real} (v : Real → Real) (F : Real → Complex) :
    integral (volume.restrict (Ioi x)) (fun a => tailTriangle v F a t) =
      ((integral (volume.restrict (Ioc x t)) v : Real) : Complex) * F t := by
  have hFunction : (fun a => tailTriangle v F a t) =
      (Iic t).indicator (fun a : Real => (v a : Complex) * F t) := by
    funext a
    simp [tailTriangle, Set.indicator]
  rw [hFunction, setIntegral_indicator measurableSet_Iic]
  have hSet : Set.inter (Ioi x) (Iic t) = Ioc x t := by
    ext a
    rfl
  change integral (volume.restrict (Set.inter (Ioi x) (Iic t)))
    (fun a : Real => (v a : Complex) * F t) = _
  rw [hSet, integral_mul_const, integral_complex_ofReal]
theorem integral_norm_tailTriangle_left
    {x t : Real} {v : Real → Real} (F : Real → Complex)
    (hv : ∀ a : Real, x < a → 0 ≤ v a) :
    integral (volume.restrict (Ioi x)) (fun a => ‖tailTriangle v F a t‖) =
      integral (volume.restrict (Ioc x t)) v * ‖F t‖ := by
  have hFunction : (fun a : Real => ‖tailTriangle v F a t‖) =
      (Iic t).indicator (fun a : Real => ‖(v a : Complex)‖ * ‖F t‖) := by
    funext a
    by_cases ha : a ≤ t <;> simp [tailTriangle, Set.indicator, ha]
  rw [hFunction, setIntegral_indicator measurableSet_Iic]
  have hSet : Set.inter (Ioi x) (Iic t) = Ioc x t := by
    ext a
    rfl
  change integral (volume.restrict (Set.inter (Ioi x) (Iic t)))
    (fun a : Real => ‖(v a : Complex)‖ * ‖F t‖) = _
  rw [hSet, ← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro a ha
  dsimp only
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hv a ha.1)]
theorem integral_tailTriangle_right
    {x a : Real} (ha : x < a) (v : Real → Real) (F : Real → Complex) :
    integral (volume.restrict (Ioi x)) (fun t => tailTriangle v F a t) =
      (v a : Complex) * integral (volume.restrict (Ioi a)) F := by
  have hFunction : (fun t => tailTriangle v F a t) =
      (Ici a).indicator (fun t : Real => (v a : Complex) * F t) := by
    funext t
    simp [tailTriangle, Set.indicator]
  rw [hFunction, setIntegral_indicator measurableSet_Ici]
  have hSet : Set.inter (Ioi x) (Ici a) = Ici a := by
    apply inter_eq_right.mpr
    intro t ht
    exact lt_of_lt_of_le ha ht
  change integral (volume.restrict (Set.inter (Ioi x) (Ici a)))
    (fun t : Real => (v a : Complex) * F t) = _
  rw [hSet, integral_Ici_eq_integral_Ioi, integral_const_mul]
/-- Absolute Fubini transfers a complete tail to an increasing weight. The
integrability assumptions retain both the actual tail and its boundary term. -/
theorem complete_tail_reweight
    {x : Real} {h v : Real → Real} {F : Real → Complex}
    (hvMeas : Measurable v) (hFMeas : Measurable F)
    (hv : ∀ a : Real, x < a → 0 ≤ v a)
    (hvInt : ∀ t : Real, x < t → IntegrableOn v (Ioc x t))
    (hPrimitive : ∀ t : Real, x < t →
      integral (volume.restrict (Ioc x t)) v = h t - h x)
    (hF : IntegrableOn F (Ioi x))
    (hWeighted : IntegrableOn (fun t : Real => (h t : Complex) * F t) (Ioi x)) :
    And (IntegrableOn (fun a : Real =>
        (v a : Complex) * integral (volume.restrict (Ioi a)) F) (Ioi x))
      (integral (volume.restrict (Ioi x)) (fun t : Real => (h t : Complex) * F t) =
        (h x : Complex) * integral (volume.restrict (Ioi x)) F +
          integral (volume.restrict (Ioi x)) (fun a : Real =>
            (v a : Complex) * integral (volume.restrict (Ioi a)) F)) := by
  let J : Prod Real Real → Complex := fun z => tailTriangle v F z.1 z.2
  have hMeas : Measurable J := by
    unfold J tailTriangle
    apply Measurable.ite (measurableSet_le measurable_fst measurable_snd)
    · fun_prop
    · exact measurable_const
  have hLeftInt : ∀ t : Real, x < t →
      IntegrableOn (fun a : Real => tailTriangle v F a t) (Ioi x) := by
    intro t ht
    have hFunction : (fun a => tailTriangle v F a t) =
        (Iic t).indicator (fun a : Real => (v a : Complex) * F t) := by
      funext a
      simp [tailTriangle, Set.indicator]
    rw [hFunction, integrableOn_indicator_iff measurableSet_Iic]
    have hSet : Set.inter (Iic t) (Ioi x) = Ioc x t := by
      ext a
      change And (a ≤ t) (x < a) ↔ And (x < a) (a ≤ t)
      exact and_comm
    change IntegrableOn (fun a : Real => (v a : Complex) * F t)
      (Set.inter (Iic t) (Ioi x))
    rw [hSet]
    exact (hvInt t ht).ofReal.mul_const (F t)
  have hNormInt : IntegrableOn (fun t : Real =>
      integral (volume.restrict (Ioi x)) (fun a : Real => ‖J (a, t)‖)) (Ioi x) := by
    have hRaw := (hWeighted.sub (hF.const_mul (h x : Complex))).norm
    apply IntegrableOn.congr_fun hRaw _ measurableSet_Ioi
    intro t ht
    dsimp only [Pi.sub_apply, J]
    rw [integral_norm_tailTriangle_left F hv, hPrimitive t ht]
    have hDiff : 0 ≤ h t - h x := by
      rw [← hPrimitive t ht]
      apply setIntegral_nonneg measurableSet_Ioc
      intro a ha
      exact hv a ha.1
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hDiff]
  have hJoint : Integrable J
      ((volume.restrict (Ioi x)).prod (volume.restrict (Ioi x))) := by
    apply (integrable_prod_iff' hMeas.aestronglyMeasurable).mpr
    refine And.intro ?_ hNormInt
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hLeftInt t ht
  have hRightInt : IntegrableOn (fun a : Real =>
      (v a : Complex) * integral (volume.restrict (Ioi a)) F) (Ioi x) := by
    apply IntegrableOn.congr_fun hJoint.integral_prod_left _ measurableSet_Ioi
    intro a ha
    exact integral_tailTriangle_right ha v F
  have hSwap := integral_integral_swap (f := tailTriangle v F) hJoint
  have hLeft : integral (volume.restrict (Ioi x)) (fun t : Real =>
      integral (volume.restrict (Ioi x)) (fun a : Real => J (a, t))) =
      integral (volume.restrict (Ioi x)) (fun t : Real => (h t : Complex) * F t) -
        (h x : Complex) * integral (volume.restrict (Ioi x)) F := by
    calc
      _ = integral (volume.restrict (Ioi x)) (fun t : Real =>
          (h t : Complex) * F t - (h x : Complex) * F t) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        dsimp only [J]
        rw [integral_tailTriangle_left, hPrimitive t ht, Complex.ofReal_sub, sub_mul]
      _ = _ := by
        rw [integral_sub hWeighted (hF.const_mul (h x : Complex)), integral_const_mul]
  have hRight : integral (volume.restrict (Ioi x)) (fun a : Real =>
      integral (volume.restrict (Ioi x)) (fun t : Real => J (a, t))) =
      integral (volume.restrict (Ioi x)) (fun a : Real =>
        (v a : Complex) * integral (volume.restrict (Ioi a)) F) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro a ha
    exact integral_tailTriangle_right ha v F
  change integral (volume.restrict (Ioi x)) (fun a : Real =>
      integral (volume.restrict (Ioi x)) (fun t : Real => J (a, t))) =
    integral (volume.restrict (Ioi x)) (fun t : Real =>
      integral (volume.restrict (Ioi x)) (fun a : Real => J (a, t))) at hSwap
  rw [hLeft, hRight] at hSwap
  refine And.intro hRightInt ?_
  exact (sub_eq_iff_eq_add.mp hSwap.symm).trans (add_comm _ _)
end
end MeasureTheory
end
end
-- Module Robin1984.Equivalence.WeightedTailReweight
section
namespace Robin1984
noncomputable section
open MeasureTheory Set
/-- Compatibility theorem for absolute complete-tail reweighting. -/
theorem robin_complete_tail_reweight
    {x : Real} {h v : Real -> Real} {F : Real -> Complex}
    (hvMeas : Measurable v) (hFMeas : Measurable F)
    (hv : forall a : Real, x < a -> 0 <= v a)
    (hvInt : forall t : Real, x < t -> IntegrableOn v (Ioc x t))
    (hPrimitive : forall t : Real, x < t ->
      integral (volume.restrict (Ioc x t)) v = h t - h x)
    (hF : IntegrableOn F (Ioi x))
    (hWeighted : IntegrableOn (fun t : Real => (h t : Complex) * F t) (Ioi x)) :
    And (IntegrableOn (fun a : Real =>
        (v a : Complex) * integral (volume.restrict (Ioi a)) F) (Ioi x))
      (integral (volume.restrict (Ioi x)) (fun t : Real => (h t : Complex) * F t) =
        (h x : Complex) * integral (volume.restrict (Ioi x)) F +
          integral (volume.restrict (Ioi x)) (fun a : Real =>
            (v a : Complex) * integral (volume.restrict (Ioi a)) F)) :=
  MeasureTheory.complete_tail_reweight hvMeas hFMeas hv hvInt hPrimitive hF hWeighted
end
end Robin1984
end
-- Module Robin1984.NicolasLandau.WeightedEndpoint
section
namespace Robin1984
noncomputable section
variable [D : Premises]
open MeasureTheory Set
def robinEndpointReweight (t : Real) : Real :=
  t * (Real.log t + 1) / (2 * Real.log t + 1)
def robinEndpointReweightDerivative (t : Real) : Real :=
  Real.log t * (2 * Real.log t + 3) / (2 * Real.log t + 1)^2
theorem hasDerivAt_robinEndpointReweight {t : Real} (ht : 1 < t) :
    HasDerivAt robinEndpointReweight (robinEndpointReweightDerivative t) t := by
  have htZero : Not (t = 0) := ne_of_gt (lt_trans Real.zero_lt_one ht)
  have hLog := Real.log_pos ht
  have hDenom : Not (2 * Real.log t + 1 = 0) := by positivity
  have hNumerator := (hasDerivAt_id t).mul ((Real.hasDerivAt_log htZero).add_const 1)
  have hDenominator := ((Real.hasDerivAt_log htZero).const_mul 2).add_const 1
  have hRaw := hNumerator.div hDenominator hDenom
  change HasDerivAt robinEndpointReweight _ t at hRaw
  apply hRaw.congr_deriv
  unfold robinEndpointReweightDerivative
  dsimp only [Pi.mul_apply, id_eq]
  field_simp [htZero, hDenom] <;> ring
theorem robinEndpointReweightDerivative_bounds {t : Real} (ht : 1 < t) :
    And (0 <= robinEndpointReweightDerivative t) (robinEndpointReweightDerivative t <= 1) := by
  have hLog := Real.log_pos ht
  have hDenom : 0 < (2 * Real.log t + 1)^2 := by positivity
  unfold robinEndpointReweightDerivative
  constructor
  . positivity
  . apply (div_le_one hDenom).mpr
    nlinarith [sq_nonneg (Real.log t)]
theorem robinEndpointReweight_mul_weight_two {t : Real} (ht : 1 < t) :
    robinEndpointReweight t * robinRealWeight 2 t = robinRealWeight 1 t := by
  have htPos : 0 < t := lt_trans Real.zero_lt_one ht
  have hDenom : Not (2 * Real.log t + 1 = 0) := by
    have hLog := Real.log_pos ht
    positivity
  have hDenom' : Not (Real.log t * 2 + 1 = 0) := by
    simpa only [mul_comm] using hDenom
  unfold robinEndpointReweight robinRealWeight
  norm_num only [Nat.cast_ofNat, Nat.cast_one, one_mul]
  have hTwo : t^(-2 : Real) = Inv.inv (t^2) := by
    norm_num [Real.rpow_neg htPos.le]
  have hThree : t^(-3 : Real) = Inv.inv (t^3) := by
    norm_num [Real.rpow_neg htPos.le]
  rw [hTwo, hThree]
  field_simp [htPos.ne', hDenom, hDenom', (Real.log_pos ht).ne'] <;> ring
theorem continuousOn_robinEndpointReweightDerivative {x : Real} (hx : 1 < x) :
    ContinuousOn robinEndpointReweightDerivative (Ici x) := by
  intro t ht
  have htOne : 1 < t := lt_of_lt_of_le hx ht
  have htZero : Not (t = 0) := ne_of_gt (lt_trans Real.zero_lt_one htOne)
  have hDenom : Not (2 * Real.log t + 1 = 0) := by
    have hLog := Real.log_pos htOne
    positivity
  have hPow : Not ((2 * Real.log t + 1)^2 = 0) := pow_ne_zero 2 hDenom
  apply ContinuousAt.continuousWithinAt
  unfold robinEndpointReweightDerivative
  fun_prop (disch := assumption)
theorem integral_robinEndpointReweightDerivative
    {x t : Real} (hx : 1 < x) (ht : x <= t) :
    integral (volume.restrict (Ioc x t)) robinEndpointReweightDerivative =
      robinEndpointReweight t - robinEndpointReweight x := by
  have hCont : ContinuousOn robinEndpointReweightDerivative (Icc x t) :=
    (continuousOn_robinEndpointReweightDerivative hx).mono (fun a ha => ha.1)
  have hInt : IntervalIntegrable robinEndpointReweightDerivative volume x t :=
    hCont.intervalIntegrable_of_Icc ht
  rw [<- intervalIntegral.integral_of_le ht]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hInt
  intro a ha
  rw [uIcc_of_le ht] at ha
  exact hasDerivAt_robinEndpointReweight (lt_of_lt_of_le hx ha.1)
/-- The same exact transfer applies to the arithmetic error, every zero
kernel, and the complete logarithmic correction. -/
theorem robin_weighted_integral_reweight
    {x : Real} (hx : 1 < x) {G : Real -> Complex} (hG : Measurable G)
    (hOne : IntegrableOn (fun t : Real => G t * (robinRealWeight 1 t : Complex)) (Ioi x))
    (hTwo : IntegrableOn (fun t : Real => G t * (robinRealWeight 2 t : Complex)) (Ioi x)) :
    And (IntegrableOn (fun a : Real => (robinEndpointReweightDerivative a : Complex) *
        integral (volume.restrict (Ioi a))
          (fun t : Real => G t * (robinRealWeight 2 t : Complex))) (Ioi x))
      (integral (volume.restrict (Ioi x))
          (fun t : Real => G t * (robinRealWeight 1 t : Complex)) =
        (robinEndpointReweight x : Complex) * integral (volume.restrict (Ioi x))
          (fun t : Real => G t * (robinRealWeight 2 t : Complex)) +
        integral (volume.restrict (Ioi x)) (fun a : Real =>
          (robinEndpointReweightDerivative a : Complex) * integral (volume.restrict (Ioi a))
            (fun t : Real => G t * (robinRealWeight 2 t : Complex)))) := by
  have hProduct (t : Real) (ht : x < t) :
      (robinEndpointReweight t : Complex) * (G t * (robinRealWeight 2 t : Complex)) =
        G t * (robinRealWeight 1 t : Complex) := by
    calc
      _ = G t * ((robinEndpointReweight t * robinRealWeight 2 t : Real) : Complex) := by
        push_cast
        ring
      _ = _ := by rw [robinEndpointReweight_mul_weight_two (lt_trans hx ht)]
  have hWeighted : IntegrableOn (fun t : Real =>
      (robinEndpointReweight t : Complex) * (G t * (robinRealWeight 2 t : Complex))) (Ioi x) := by
    apply hOne.congr_fun _ measurableSet_Ioi
    intro t ht
    exact (hProduct t ht).symm
  have hResult := robin_complete_tail_reweight
    (h := robinEndpointReweight) (v := robinEndpointReweightDerivative)
    (F := fun t : Real => G t * (robinRealWeight 2 t : Complex))
    (by unfold robinEndpointReweightDerivative; fun_prop)
    (by unfold robinRealWeight; fun_prop)
    (fun a ha => (robinEndpointReweightDerivative_bounds (lt_trans hx ha)).1)
    (fun t ht => ((continuousOn_robinEndpointReweightDerivative hx).mono
      (show Icc x t <= Ici x from fun a ha => ha.1)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (fun t ht => integral_robinEndpointReweightDerivative hx ht.le) hTwo hWeighted
  refine And.intro hResult.1 ?_
  rw [<- hResult.2]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact (hProduct t ht).symm
theorem cpow_mul_robinRealWeight_eq
    (n : Nat) (rho : Complex) {t : Real} (ht : 1 < t) :
    (t : Complex)^rho * (robinRealWeight n t : Complex) =
      (t : Complex)^(rho - (n : Complex) - 1) *
        (((n : Real) * Real.log t + 1) / (Real.log t)^2 : Real) := by
  have htPos : 0 < t := lt_trans Real.zero_lt_one ht
  have htZero : Not ((t : Complex) = 0) := Complex.ofReal_ne_zero.mpr htPos.ne'
  unfold robinRealWeight
  rw [Complex.ofReal_mul, Complex.ofReal_cpow htPos.le]
  push_cast
  rw [<- mul_assoc, <- Complex.cpow_add _ _ htZero]
  congr 2
  ring
theorem robinZeroKernel_eq_integral_cpow_weight
    (n : Nat) (rho : Complex) {x : Real} (hx : 1 < x) :
    robinZeroKernel n rho x = integral (volume.restrict (Ioi x))
      (fun t : Real => (t : Complex)^rho * (robinRealWeight n t : Complex)) := by
  unfold robinZeroKernel
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact (cpow_mul_robinRealWeight_eq n rho (lt_trans hx ht)).symm
theorem integrableOn_cpow_mul_robinRealWeight
    {n : Nat} {rho : Complex} {x : Real} (hx : 1 < x) (hRe : rho.re < n) :
    IntegrableOn (fun t : Real => (t : Complex)^rho * (robinRealWeight n t : Complex)) (Ioi x) := by
  have hExp : (rho - (n : Complex) - 1).re < -1 := by
    simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re]
    linarith
  have hOne := integrableOn_cpow_div_log_pow hx hExp 1
  have hTwo := integrableOn_cpow_div_log_pow hx hExp 2
  have hRaw := (hOne.const_mul (n : Complex)).add hTwo
  apply IntegrableOn.congr_fun hRaw _ measurableSet_Ioi
  intro t ht
  dsimp only [Pi.add_apply]
  rw [cpow_mul_robinRealWeight_eq n rho (lt_trans hx ht)]
  simp only [pow_one]
  push_cast
  have hLog : Not ((Real.log t : Complex) = 0) :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (lt_trans hx ht)).ne'
  field_simp [hLog] <;> ring
/-- The endpoint transfer is exact for each complex power, including every
nontrivial zero under RH. -/
theorem robinZeroKernel_one_reweight
    {rho : Complex} {x : Real} (hx : 1 < x) (hRe : rho.re < 1) :
    And (IntegrableOn (fun a : Real =>
        (robinEndpointReweightDerivative a : Complex) * robinZeroKernel 2 rho a) (Ioi x))
      (robinZeroKernel 1 rho x = (robinEndpointReweight x : Complex) * robinZeroKernel 2 rho x +
        integral (volume.restrict (Ioi x)) (fun a : Real =>
          (robinEndpointReweightDerivative a : Complex) * robinZeroKernel 2 rho a)) := by
  have hOne : rho.re < (1 : Nat) := by simpa using hRe
  have hTwo : rho.re < (2 : Nat) := by norm_num; linarith
  have hRaw := robin_weighted_integral_reweight hx
    (G := fun t : Real => (t : Complex)^rho) (by fun_prop)
    (integrableOn_cpow_mul_robinRealWeight hx hOne)
    (integrableOn_cpow_mul_robinRealWeight hx hTwo)
  have hInt : IntegrableOn (fun a : Real =>
      (robinEndpointReweightDerivative a : Complex) * robinZeroKernel 2 rho a) (Ioi x) := by
    apply hRaw.1.congr_fun _ measurableSet_Ioi
    intro a ha
    dsimp only
    rw [robinZeroKernel_eq_integral_cpow_weight 2 rho (lt_trans hx ha)]
  refine And.intro hInt ?_
  rw [robinZeroKernel_eq_integral_cpow_weight 1 rho hx,
    robinZeroKernel_eq_integral_cpow_weight 2 rho hx]
  rw [hRaw.2]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro a ha
  dsimp only
  rw [robinZeroKernel_eq_integral_cpow_weight 2 rho (lt_trans hx ha)]
end
end Robin1984
end
-- Module PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Gamma.DigammaSeries
section
section
open Filter Topology Finset Nat
namespace Complex
/-- The norm of `(n : ℂ) + 1` is `n + 1`. -/
lemma norm_natCast_add_one (n : ℕ) : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
  rw [show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, norm_natCast]
  push_cast
  ring
/-- The partial sums of the series `∑ 1 / (m + 1)` are the harmonic numbers. -/
lemma sum_inv_natCast_add_one (n : ℕ) :
    ∑ m ∈ Finset.range n, ((m : ℂ) + 1)⁻¹ = ((harmonic n : ℚ) : ℂ) := by
  rw [harmonic]
  push_cast
  rfl
/-- The summand of the digamma series, in closed form. -/
lemma inv_add_one_sub_inv_eq {z : ℂ} {m : ℕ} (hzm : z + m ≠ 0) :
    ((m : ℂ) + 1)⁻¹ - (z + m)⁻¹ = (z - 1) * (((m : ℂ) + 1) * (z + m))⁻¹ := by
  have hm : ((m : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
  field_simp
  ring
/-- The Weierstrass bound for the digamma series summand on a bounded substrip of the
right half-plane. -/
lemma norm_inv_add_one_sub_inv_le {a R : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {z : ℂ}
    (hza : a ≤ z.re) (hzR : ‖z‖ ≤ R) (m : ℕ) :
    ‖((m : ℂ) + 1)⁻¹ - (z + m)⁻¹‖ ≤ (R + 1) / (a * ((m : ℝ) + 1) ^ 2) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hR0 : (0 : ℝ) ≤ R := le_trans (norm_nonneg z) hzR
  have hrepos : 0 < (z + m).re := by
    rw [add_re, natCast_re]
    linarith
  have hzm : z + m ≠ 0 := fun h => by simp [h] at hrepos
  have hnorm_zm : a * ((m : ℝ) + 1) ≤ ‖z + m‖ := by
    have h1 : (z + m).re ≤ ‖z + m‖ := re_le_norm _
    rw [add_re, natCast_re] at h1
    nlinarith
  have hz1 : ‖z - 1‖ ≤ R + 1 := le_trans (norm_sub_le z 1) (by rw [norm_one]; linarith)
  rw [inv_add_one_sub_inv_eq hzm, norm_mul, norm_inv, norm_mul, norm_natCast_add_one,
    ← div_eq_mul_inv]
  calc ‖z - 1‖ / (((m : ℝ) + 1) * ‖z + m‖)
      ≤ (R + 1) / (((m : ℝ) + 1) * (a * ((m : ℝ) + 1))) := by
        gcongr
    _ = (R + 1) / (a * ((m : ℝ) + 1) ^ 2) := by ring_nf
/-- Summability of the comparison series `∑ 1 / (m + 1) ^ 2`. -/
lemma summable_one_div_natCast_add_one_sq :
    Summable (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2) := by
  have h := Real.summable_one_div_nat_pow.mpr (one_lt_two : (1 : ℕ) < 2)
  exact ((summable_nat_add_iff 1).mpr h).congr fun n => by push_cast; ring
/-- A summable telescoping series whose terms tend to zero sums to its first term. -/
lemma hasSum_sub_succ_of_tendsto_zero {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [T2Space E] {a : ℕ → E} (h0 : Tendsto a atTop (𝓝 0))
    (hs : Summable fun n => a n - a (n + 1)) :
    HasSum (fun n => a n - a (n + 1)) (a 0) := by
  have h1 : Tendsto (fun n => ∑ i ∈ Finset.range n, (a i - a (i + 1))) atTop (𝓝 (a 0)) := by
    have he : ∀ n, ∑ i ∈ Finset.range n, (a i - a (i + 1)) = a 0 - a n :=
      fun n => Finset.sum_range_sub' a n
    simp only [he]
    simpa using tendsto_const_nhds.sub h0
  have h2 := hs.hasSum
  rwa [tendsto_nhds_unique h2.tendsto_sum_nat h1] at h2
/-- The sequence of approximations to a logarithm of `Gamma z`, the complex analogue of
`Real.BohrMollerup.logGammaSeq`. For `0 < z.re` it converges to a logarithm of `Gamma z`,
and its derivative sequence converges, uniformly on bounded substrips of the half-plane,
to `digamma z`. -/
noncomputable def logGammaSeq (z : ℂ) (n : ℕ) : ℂ :=
  z * (Real.log n : ℂ) + (Real.log (n !) : ℂ) - ∑ m ∈ Finset.range (n + 1), log (z + m)
/-- The increment of `logGammaSeq` in closed form. -/
lemma logGammaSeq_succ_sub {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    logGammaSeq z (n + 1) - logGammaSeq z n
      = z * ((Real.log ((n : ℝ) + 1) - Real.log n : ℝ) : ℂ) - log (1 + z / ((n : ℂ) + 1)) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnC : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have hx : 1 + z / ((n : ℂ) + 1) ≠ 0 := by
    intro h
    have hzval : z = -((n : ℂ) + 1) := by
      field_simp at h
      linear_combination h
    rw [hzval] at hz
    simp only [neg_re, add_re, natCast_re, one_re] at hz
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hfacC : (Real.log ((n + 1)!) : ℂ)
      = (Real.log ((n : ℝ) + 1) : ℂ) + (Real.log (n !) : ℂ) := by
    have hfac : Real.log (((n + 1)! : ℕ) : ℝ)
        = Real.log ((n : ℝ) + 1) + Real.log ((n ! : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      rw [Real.log_mul (by positivity) (by exact_mod_cast n.factorial_ne_zero)]
    rw [← ofReal_add]
    exact_mod_cast congrArg (fun t : ℝ => (t : ℂ)) hfac
  have hlog : log (z + ((n + 1 : ℕ) : ℂ))
      = (Real.log ((n : ℝ) + 1) : ℂ) + log (1 + z / ((n : ℂ) + 1)) := by
    have hxx : ((((n : ℝ) + 1) : ℝ) : ℂ) * (1 + z / ((n : ℂ) + 1)) = z + ((n + 1 : ℕ) : ℂ) := by
      push_cast
      field_simp
      ring
    rw [← hxx, log_ofReal_mul hn1 hx]
  unfold logGammaSeq
  rw [Finset.sum_range_succ, hfacC, hlog]
  push_cast
  ring
/-- For `0 < z.re`, the sequence `logGammaSeq z` is Cauchy. -/
lemma cauchySeq_logGammaSeq {z : ℂ} (hz : 0 < z.re) : CauchySeq (logGammaSeq z) := by
  apply cauchySeq_of_summable_dist
  apply Summable.of_norm_bounded_eventually_nat
    (g := fun n => (2 * ‖z‖ + ‖z‖ ^ 2) * (1 / ((n : ℝ) + 1) ^ 2))
    (summable_one_div_natCast_add_one_sq.mul_left _)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈2 * ‖z‖⌉₊] with n hn1 hn2
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn2R : 2 * ‖z‖ ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn2)
  have hw : ‖z / ((n : ℂ) + 1)‖ = ‖z‖ / ((n : ℝ) + 1) := by
    rw [norm_div, norm_natCast_add_one]
  have hw2 : ‖z / ((n : ℂ) + 1)‖ ≤ 1 / 2 := by
    rw [hw, div_le_iff₀ (by positivity)]
    linarith
  simp only [Nat.succ_eq_add_one]
  rw [Real.norm_of_nonneg dist_nonneg, dist_eq_norm, ← norm_neg, neg_sub,
    logGammaSeq_succ_sub hz n]
  have key : z * ((Real.log ((n : ℝ) + 1) - Real.log n : ℝ) : ℂ) - log (1 + z / ((n : ℂ) + 1))
      = z * ((Real.log ((n : ℝ) + 1) - Real.log n - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
        + (z / ((n : ℂ) + 1) - log (1 + z / ((n : ℂ) + 1))) := by
    push_cast
    ring
  rw [key]
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog_est : |Real.log ((n : ℝ) + 1) - Real.log n - ((n : ℝ) + 1)⁻¹|
      ≤ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
    have hdiv : Real.log ((n : ℝ) + 1) - Real.log n = Real.log (((n : ℝ) + 1) / n) :=
      (Real.log_div (by positivity) (by positivity)).symm
    have l1 : Real.log ((n : ℝ) + 1) - Real.log n ≤ 1 / n := by
      rw [hdiv]
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / n by positivity)
      have he : ((n : ℝ) + 1) / n - 1 = 1 / n := by
        field_simp
        ring
      linarith
    have l2 : ((n : ℝ) + 1)⁻¹ ≤ Real.log ((n : ℝ) + 1) - Real.log n := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) / ((n : ℝ) + 1) by positivity)
      rw [Real.log_div hn0.ne' (by positivity)] at h
      have he : (n : ℝ) / ((n : ℝ) + 1) - 1 = -((n : ℝ) + 1)⁻¹ := by
        field_simp
        ring
      rw [he] at h
      linarith
    have hcomp : 1 / (n : ℝ) - ((n : ℝ) + 1)⁻¹ ≤ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
      have he : 1 / (n : ℝ) - ((n : ℝ) + 1)⁻¹ = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
        field_simp
        ring
      rw [he, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [abs_le]
    constructor
    · have : (0 : ℝ) ≤ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by positivity
      linarith
    · linarith
  calc ‖z * ((Real.log ((n : ℝ) + 1) - Real.log n - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
        + (z / ((n : ℂ) + 1) - log (1 + z / ((n : ℂ) + 1)))‖
      ≤ ‖z * ((Real.log ((n : ℝ) + 1) - Real.log n - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)‖
        + ‖z / ((n : ℂ) + 1) - log (1 + z / ((n : ℂ) + 1))‖ := norm_add_le _ _
    _ ≤ ‖z‖ * (2 * (1 / ((n : ℝ) + 1) ^ 2)) + ‖z‖ ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
        apply _root_.add_le_add
        · rw [norm_mul, norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left hlog_est (norm_nonneg z)
        · have hlt : ‖z / ((n : ℂ) + 1)‖ < 1 := lt_of_le_of_lt hw2 (by norm_num)
          have hb := norm_log_one_add_sub_self_le hlt
          rw [← norm_neg, neg_sub]
          calc ‖log (1 + z / ((n : ℂ) + 1)) - z / ((n : ℂ) + 1)‖
              ≤ ‖z / ((n : ℂ) + 1)‖ ^ 2 * (1 - ‖z / ((n : ℂ) + 1)‖)⁻¹ / 2 := hb
            _ ≤ ‖z / ((n : ℂ) + 1)‖ ^ 2 * 2 / 2 := by
                have h2 : (1 - ‖z / ((n : ℂ) + 1)‖)⁻¹ ≤ 2 := by
                  rw [← one_div]
                  have h3 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2)
                    (by linarith : (1 : ℝ) / 2 ≤ 1 - ‖z / ((n : ℂ) + 1)‖)
                  simpa using h3
                gcongr
            _ = ‖z / ((n : ℂ) + 1)‖ ^ 2 := by ring
            _ = ‖z‖ ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
                rw [hw, div_pow]
                ring
    _ = (2 * ‖z‖ + ‖z‖ ^ 2) * (1 / ((n : ℝ) + 1) ^ 2) := by ring
/-- On the right half-plane, `exp (logGammaSeq z n) = GammaSeq z n` for `n ≠ 0`. -/
lemma exp_logGammaSeq {z : ℂ} (hz : 0 < z.re) {n : ℕ} (hn : n ≠ 0) :
    exp (logGammaSeq z n) = GammaSeq z n := by
  have hne : ∀ m : ℕ, z + (m : ℂ) ≠ 0 := by
    intro m h
    have hpos : 0 < (z + (m : ℂ)).re := by
      rw [add_re, natCast_re]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    simp [h] at hpos
  unfold logGammaSeq GammaSeq
  rw [exp_sub, exp_add, exp_sum]
  congr 1
  · congr 1
    · rw [natCast_log, cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), mul_comm z (log (n : ℂ))]
    · rw [natCast_log, exp_log (by exact_mod_cast n.factorial_ne_zero)]
  · exact Finset.prod_congr rfl fun m _ => exp_log (hne m)
/-- The digamma series on the right half-plane. -/
lemma hasSum_digamma_of_re_pos {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    HasSum (fun m : ℕ => ((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹)
      (digamma z₀ + Real.eulerMascheroniConstant) := by
  set a : ℝ := min (z₀.re / 2) 1 with ha_def
  set R : ℝ := ‖z₀‖ + 1 with hR_def
  have ha : 0 < a := lt_min (by linarith) one_pos
  have ha1 : a ≤ 1 := min_le_right _ _
  set s : Set ℂ := {w : ℂ | a < w.re} ∩ {w : ℂ | ‖w‖ < R} with hs_def
  have hs_open : IsOpen s :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have haz : a < z₀.re := by
    rw [ha_def]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hz₀R : ‖z₀‖ < R := by rw [hR_def]; linarith
  have hz₀s : z₀ ∈ s := ⟨haz, hz₀R⟩
  have hmem : ∀ w ∈ s, a ≤ w.re ∧ ‖w‖ ≤ R := fun w hw => ⟨le_of_lt hw.1, le_of_lt hw.2⟩
  have hre_pos : ∀ w ∈ s, 0 < w.re := fun w hw => lt_trans ha hw.1
  have hu : Summable (fun m : ℕ => (R + 1) / (a * ((m : ℝ) + 1) ^ 2)) := by
    refine (summable_one_div_natCast_add_one_sq.mul_left ((R + 1) / a)).congr fun m => ?_
    rw [mul_one_div, div_div]
  have hM : TendstoUniformlyOn
      (fun (N : ℕ) (w : ℂ) => ∑ m ∈ Finset.range N, (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹))
      (fun (w : ℂ) => ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹)) atTop s :=
    tendstoUniformlyOn_tsum_nat hu fun m w hw =>
      norm_inv_add_one_sub_inv_le ha ha1 (hmem w hw).1 (hmem w hw).2 m
  have hM1 : TendstoUniformlyOn
      (fun (n : ℕ) (w : ℂ) => ∑ m ∈ Finset.range (n + 1), (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹))
      (fun (w : ℂ) => ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹)) atTop s := by
    intro u hu'
    exact (tendsto_add_atTop_nat 1).eventually (hM u hu')
  have hcR : Tendsto (fun n : ℕ => Real.log n - (harmonic n : ℝ) - ((n : ℝ) + 1)⁻¹) atTop
      (𝓝 (-Real.eulerMascheroniConstant)) := by
    have h1 : Tendsto (fun n : ℕ => Real.log n - (harmonic n : ℝ)) atTop
        (𝓝 (-Real.eulerMascheroniConstant)) :=
      Real.tendsto_harmonic_sub_log.neg.congr fun n => by ring
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      apply Filter.Tendsto.inv_tendsto_atTop
      exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    simpa using h1.sub h2
  have hcC : Tendsto (fun n : ℕ => ((Real.log n - (harmonic n : ℝ) - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ))
      atTop (𝓝 (-(Real.eulerMascheroniConstant : ℂ))) := by
    have h := (continuous_ofReal.tendsto (-Real.eulerMascheroniConstant)).comp hcR
    have hval : ((-Real.eulerMascheroniConstant : ℝ) : ℂ) = -(Real.eulerMascheroniConstant : ℂ) := by
      push_cast
      ring
    rw [← hval]
    exact h
  have hcU := hcC.tendstoUniformlyOn_const s
  have hF' : TendstoUniformlyOn
      (fun (n : ℕ) (w : ℂ) => (Real.log n : ℂ) - ∑ m ∈ Finset.range (n + 1), (w + m)⁻¹)
      (fun (w : ℂ) => -(Real.eulerMascheroniConstant : ℂ)
        + ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹)) atTop s := by
    have hadd := hcU.add hM1
    refine hadd.congr ?_
    filter_upwards with n
    intro w hw
    simp only [Pi.add_apply]
    rw [Finset.sum_sub_distrib, sum_inv_natCast_add_one (n + 1)]
    push_cast [harmonic_succ]
    ring
  have hderiv : ∀ n : ℕ, ∀ x : ℂ, x ∈ s →
      HasDerivAt (fun w => logGammaSeq w n)
        ((Real.log n : ℂ) - ∑ m ∈ Finset.range (n + 1), (x + m)⁻¹) x := by
    intro n x hx
    have hre : 0 < x.re := hre_pos x hx
    have h1 : HasDerivAt (fun w : ℂ => w * (Real.log n : ℂ) + (Real.log (n !) : ℂ))
        ((Real.log n : ℂ)) x := (hasDerivAt_mul_const _).add_const _
    have h2 : HasDerivAt (fun w : ℂ => ∑ m ∈ Finset.range (n + 1), log (w + m))
        (∑ m ∈ Finset.range (n + 1), (x + m)⁻¹) x := by
      apply HasDerivAt.fun_sum
        (A := fun (m : ℕ) (w : ℂ) => log (w + m)) (A' := fun m : ℕ => (x + m)⁻¹)
      intro m _
      have hmem : x + (m : ℂ) ∈ slitPlane := by
        rw [mem_slitPlane_iff]
        left
        rw [add_re, natCast_re]
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
      have hinner : HasDerivAt (fun w : ℂ => w + (m : ℂ)) 1 x := (hasDerivAt_id x).add_const _
      simpa using! (hasDerivAt_log hmem).comp x hinner
    simpa only [logGammaSeq] using! h1.sub h2
  have hptw : ∀ x : ℂ, x ∈ s →
      Tendsto (fun n => logGammaSeq x n) atTop (𝓝 (limUnder atTop (logGammaSeq x))) :=
    fun x hx => (cauchySeq_logGammaSeq (hre_pos x hx)).tendsto_limUnder
  have hkey : HasDerivAt (fun w => limUnder atTop (logGammaSeq w))
      (-(Real.eulerMascheroniConstant : ℂ)
        + ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹)) z₀ :=
    hasDerivAt_of_tendstoUniformlyOn hs_open hF'
      (Filter.Eventually.of_forall fun n x hx => hderiv n x hx) hptw hz₀s
  have hEq : ∀ w ∈ s, exp (limUnder atTop (logGammaSeq w)) = Gamma w := by
    intro w hw
    have h2 := (continuous_exp.tendsto _).comp (hptw w hw)
    have h3 : Tendsto (fun n => GammaSeq w n) atTop
        (𝓝 (exp (limUnder atTop (logGammaSeq w)))) := by
      apply h2.congr'
      filter_upwards [eventually_ne_atTop 0] with n hn
      exact exp_logGammaSeq (hre_pos w hw) hn
    exact tendsto_nhds_unique h3 (GammaSeq_tendsto_Gamma w)
  have hGd : HasDerivAt Gamma (Gamma z₀ * (-(Real.eulerMascheroniConstant : ℂ)
      + ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹))) z₀ := by
    have hexp := hkey.cexp
    rw [hEq z₀ hz₀s] at hexp
    exact hexp.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hs_open.mem_nhds hz₀s) fun w hw => (hEq w hw).symm)
  have hne : ∀ m : ℕ, z₀ ≠ -(m : ℂ) := by
    intro m h
    rw [h] at hz₀
    simp only [neg_re, natCast_re] at hz₀
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hdig : digamma z₀ = -(Real.eulerMascheroniConstant : ℂ)
      + ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹) := by
    rw [digamma_def, logDeriv_apply, hGd.deriv, mul_div_cancel_left₀ _ (Gamma_ne_zero hne)]
  have hsm : Summable (fun m : ℕ => ((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹) :=
    Summable.of_norm_bounded hu fun m =>
      norm_inv_add_one_sub_inv_le ha ha1 haz.le hz₀R.le m
  have ht : ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹)
      = digamma z₀ + Real.eulerMascheroniConstant := by
    rw [hdig]
    ring
  exact ht ▸ hsm.hasSum
/-- The series representation of the digamma function: for `z` away from the poles of
`Gamma`, the series `∑ (1 / (n + 1) - 1 / (n + z))` sums to `digamma z + γ`, where `γ` is
the Euler-Mascheroni constant. -/
theorem hasSum_digamma {z : ℂ} (hz : ∀ n : ℕ, z ≠ -n) :
    HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z))
      (digamma z + Real.eulerMascheroniConstant) := by
  suffices h : HasSum (fun m : ℕ => ((m : ℂ) + 1)⁻¹ - (z + m)⁻¹)
      (digamma z + Real.eulerMascheroniConstant) by
    have e : (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z))
        = fun m : ℕ => ((m : ℂ) + 1)⁻¹ - (z + m)⁻¹ := by
      funext m
      rw [one_div, one_div, add_comm (m : ℂ) z]
    rw [e]
    exact h
  obtain ⟨N, hN⟩ : ∃ N : ℕ, -(N : ℝ) < z.re :=
    ⟨⌈-z.re⌉₊ + 1, by have := Nat.le_ceil (-z.re); push_cast; linarith⟩
  induction N generalizing z with
  | zero =>
    apply hasSum_digamma_of_re_pos
    simpa using hN
  | succ N ih =>
    by_cases hcase : -(N : ℝ) < z.re
    · exact ih hz hcase
    ·
      have hz1 : ∀ n : ℕ, z + 1 ≠ -(n : ℂ) := by
        intro n hcon
        apply hz (n + 1)
        push_cast
        linear_combination hcon
      have hre1 : -(N : ℝ) < (z + 1).re := by
        rw [add_re, one_re]
        push_cast at hN
        linarith
      have hih := ih hz1 hre1
      rw [digamma_apply_add_one z hz] at hih
      have hzm : ∀ n : ℕ, z + (n : ℂ) ≠ 0 := fun n hcon => hz n (by linear_combination hcon)
      have hnorm_lb : ∀ n : ℕ, (n : ℝ) - ‖z‖ ≤ ‖z + n‖ := by
        intro n
        have h := norm_sub_norm_le (n : ℂ) (-z)
        rw [sub_neg_eq_add, norm_neg, norm_natCast] at h
        rw [show z + (n : ℂ) = (n : ℂ) + z from add_comm _ _]
        exact h
      have ha0 : Tendsto (fun n : ℕ => (z + (n : ℂ))⁻¹) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simp only [norm_inv]
        apply Filter.Tendsto.inv_tendsto_atTop
        apply tendsto_atTop_mono hnorm_lb
        have h := tendsto_atTop_add_const_right atTop (-‖z‖) tendsto_natCast_atTop_atTop
        exact h.congr fun n => by ring
      have hts : Summable (fun n : ℕ => (z + (n : ℂ))⁻¹ - (z + ((n + 1 : ℕ) : ℂ))⁻¹) := by
        apply Summable.of_norm_bounded_eventually_nat
          (g := fun n : ℕ => 4 * (1 / ((n : ℝ) + 1) ^ 2))
          (summable_one_div_natCast_add_one_sq.mul_left _)
        filter_upwards [eventually_ge_atTop ⌈2 * ‖z‖ + 1⌉₊] with n hn
        have hnR : 2 * ‖z‖ + 1 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
        have hz0 : (0 : ℝ) ≤ ‖z‖ := norm_nonneg z
        have hb1 : ((n : ℝ) + 1) / 2 ≤ ‖z + n‖ := le_trans (by linarith) (hnorm_lb n)
        have hb2 : ((n : ℝ) + 1) / 2 ≤ ‖z + ((n + 1 : ℕ) : ℂ)‖ := by
          refine le_trans ?_ (hnorm_lb (n + 1))
          push_cast
          linarith
        have hid : (z + (n : ℂ))⁻¹ - (z + ((n + 1 : ℕ) : ℂ))⁻¹
            = ((z + n) * (z + ((n + 1 : ℕ) : ℂ)))⁻¹ := by
          have h1 := hzm n
          have h2 := hzm (n + 1)
          field_simp
          push_cast
          ring
        rw [hid, norm_inv, norm_mul,
          show (4 : ℝ) * (1 / ((n : ℝ) + 1) ^ 2)
            = ((((n : ℝ) + 1) / 2) * (((n : ℝ) + 1) / 2))⁻¹ by field_simp; ring]
        gcongr
      have htel := hasSum_sub_succ_of_tendsto_zero ha0 hts
      simp only [Nat.cast_zero, add_zero] at htel
      have hfin := hih.sub htel
      have e2 : (fun n : ℕ => (((n : ℂ) + 1)⁻¹ - (z + 1 + n)⁻¹)
            - ((z + (n : ℂ))⁻¹ - (z + ((n + 1 : ℕ) : ℂ))⁻¹))
          = fun n : ℕ => ((n : ℂ) + 1)⁻¹ - (z + n)⁻¹ := by
        funext n
        push_cast
        ring
      rw [e2] at hfin
      convert! hfin using 1
      ring
/-- The series representation of the digamma function, written as a formula:
`digamma z = -γ + ∑' n, (1 / (n + 1) - 1 / (n + z))` for `z` away from the poles. -/
theorem digamma_eq_tsum {z : ℂ} (hz : ∀ n : ℕ, z ≠ -n) :
    digamma z = -(Real.eulerMascheroniConstant : ℂ)
      + ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z)) := by
  rw [(hasSum_digamma hz).tsum_eq]
  ring
end Complex
end
end
-- Module Robin1984.NicolasLandau.WeightedMellin
section
namespace Robin1984
noncomputable section
variable [D : Premises]
open Complex MeasureTheory Set
/-- The sharp continuous test whose prime-power sum is Robin's weighted
Chebyshev integral. -/
def robinCutoffMellinTest (n : Nat) (x t : Real) : Complex :=
  if t <= x then
    (x : Complex) ^ (-(n : Complex)) *
      (((Inv.inv (Real.log x) : Real) : Complex))
  else
    (t : Complex) ^ (-(n : Complex)) *
      (((Inv.inv (Real.log t) : Real) : Complex))
theorem continuous_robinCutoffMellinTest
    (n : Nat) {x : Real} (hx : 1 < x) :
    Continuous (robinCutoffMellinTest n x) := by
  unfold robinCutoffMellinTest
  apply continuous_if_le continuous_id continuous_const
  . exact continuous_const.continuousOn
  . intro t ht
    have htOne : 1 < t := lt_of_lt_of_le hx ht
    have htZero : Not (t = 0) :=
      ne_of_gt (lt_trans Real.zero_lt_one htOne)
    have hLogZero : Not (Real.log t = 0) :=
      ne_of_gt (Real.log_pos htOne)
    have hPower : ContinuousAt (fun y : Real =>
        (y : Complex) ^ (-(n : Complex))) t :=
      Complex.continuousAt_ofReal_cpow_const t (-(n : Complex)) (Or.inr htZero)
    have hLogInv : ContinuousAt (fun y : Real => Inv.inv (Real.log y)) t :=
      ((Real.hasDerivAt_log htZero).inv hLogZero).continuousAt
    exact (hPower.mul
      (Complex.continuous_ofReal.continuousAt.comp hLogInv)).continuousWithinAt
  . intro t ht
    dsimp at ht
    rw [ht]
theorem robinCutoffMellinIntegrand_eq_lower
    (n : Nat) (s : Complex) {x t : Real} (ht : t <= x) :
    (t : Complex) ^ (s - 1) * robinCutoffMellinTest n x t =
      (t : Complex) ^ (s - 1) *
        ((x : Complex) ^ (-(n : Complex)) *
          (((Inv.inv (Real.log x) : Real) : Complex))) := by
  simp only [robinCutoffMellinTest, if_pos ht]
theorem robinCutoffMellinIntegrand_eq_upper
    (n : Nat) (s : Complex) {x t : Real} (hx : 1 < x) (ht : x < t) :
    (t : Complex) ^ (s - 1) * robinCutoffMellinTest n x t =
      (t : Complex) ^ (s - (n : Complex) - 1) *
        (((Inv.inv (Real.log t) : Real) : Complex)) := by
  have htZero : Not ((t : Complex) = 0) :=
    Complex.ofReal_ne_zero.mpr
      (ne_of_gt (lt_trans (lt_trans Real.zero_lt_one hx) ht))
  simp only [robinCutoffMellinTest, if_neg (not_le.mpr ht)]
  rw [<- mul_assoc, <- Complex.cpow_add (s - 1) (-(n : Complex)) htZero]
  congr 1
  congr 1
  ring
theorem mellinConvergent_robinCutoffMellinTest
    {n : Nat} {s : Complex} {x : Real} (hx : 1 < x)
    (hsPos : 0 < s.re) (hsLt : s.re < n) :
    MellinConvergent (robinCutoffMellinTest n x) s := by
  have hxPos : 0 < x := lt_trans Real.zero_lt_one hx
  have hLowExponent : -1 < (s - 1).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hHighExponent : (s - (n : Complex) - 1).re < -1 := by
    simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re]
    linarith
  have hLowBase :
      IntegrableOn (fun t : Real => (t : Complex) ^ (s - 1)) (Ioc 0 x) := by
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hxPos.le).mp
      (intervalIntegral.intervalIntegrable_cpow' hLowExponent)
  have hLow :
      IntegrableOn (fun t : Real =>
        (t : Complex) ^ (s - 1) * robinCutoffMellinTest n x t) (Ioc 0 x) := by
    have hLowScaled :
        IntegrableOn (fun t : Real =>
          (t : Complex) ^ (s - 1) *
            ((x : Complex) ^ (-(n : Complex)) *
              (((Inv.inv (Real.log x) : Real) : Complex)))) (Ioc 0 x) :=
      hLowBase.mul_const _
    exact hLowScaled.congr_fun
      (fun t ht => (robinCutoffMellinIntegrand_eq_lower n s ht.2).symm)
      measurableSet_Ioc
  have hHighBase :
      IntegrableOn (fun t : Real =>
        (t : Complex) ^ (s - (n : Complex) - 1) *
          (((Inv.inv (Real.log t) : Real) : Complex))) (Ioi x) := by
    simpa using integrableOn_cpow_div_log_pow hx hHighExponent 1
  have hHigh :
      IntegrableOn (fun t : Real =>
        (t : Complex) ^ (s - 1) * robinCutoffMellinTest n x t) (Ioi x) := by
    exact hHighBase.congr_fun
      (fun t ht => (robinCutoffMellinIntegrand_eq_upper n s hx ht).symm)
      measurableSet_Ioi
  unfold MellinConvergent
  simp only [smul_eq_mul]
  rw [<- Ioc_union_Ioi_eq_Ioi hxPos.le]
  exact hLow.union hHigh
/-- The exact cutoff transform, in the strip where both endpoint blocks are
integrable. -/
theorem mellin_robinCutoffMellinTest_eq_zeroKernel_div
    {n : Nat} {s : Complex} {x : Real} (hx : 1 < x)
    (hsPos : 0 < s.re) (hsLt : s.re < n) :
    mellin (robinCutoffMellinTest n x) s = robinZeroKernel n s x / s := by
  have hxPos : 0 < x := lt_trans Real.zero_lt_one hx
  have hxZero : Not ((x : Complex) = 0) :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt hxPos)
  have hsZero : Not (s = 0) := by
    intro h
    rw [h] at hsPos
    norm_num at hsPos
  have hLogZero : Not (Real.log x = 0) := ne_of_gt (Real.log_pos hx)
  have hConv := mellinConvergent_robinCutoffMellinTest hx hsPos hsLt
  have hIntegrable :
      IntegrableOn (fun t : Real =>
        (t : Complex) ^ (s - 1) * robinCutoffMellinTest n x t) (Ioi 0) := by
    simpa only [MellinConvergent, smul_eq_mul] using hConv
  have hLow := hIntegrable.mono_set (Ioc_subset_Ioi_self : Ioc 0 x <= Ioi 0)
  have hHigh := hIntegrable.mono_set (Ioi_subset_Ioi hxPos.le)
  unfold mellin
  simp only [smul_eq_mul]
  rw [<- Ioc_union_Ioi_eq_Ioi hxPos.le,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hLow hHigh]
  have hLower :
      integral (volume.restrict (Ioc 0 x)) (fun t : Real =>
          (t : Complex) ^ (s - 1) * robinCutoffMellinTest n x t) =
        (x : Complex) ^ (s - (n : Complex)) /
          (s * ((Real.log x : Real) : Complex)) := by
    calc
      integral (volume.restrict (Ioc 0 x)) (fun t : Real =>
          (t : Complex) ^ (s - 1) * robinCutoffMellinTest n x t) =
          integral (volume.restrict (Ioc 0 x)) (fun t : Real =>
            (t : Complex) ^ (s - 1) *
              ((x : Complex) ^ (-(n : Complex)) *
                (((Inv.inv (Real.log x) : Real) : Complex)))) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro t ht
        exact robinCutoffMellinIntegrand_eq_lower n s ht.2
      _ = ((x : Complex) ^ s / s) *
          ((x : Complex) ^ (-(n : Complex)) *
            (((Inv.inv (Real.log x) : Real) : Complex))) := by
        rw [integral_mul_const,
          <- intervalIntegral.integral_of_le hxPos.le,
          integral_cpow (Or.inl (by
            simp only [Complex.sub_re, Complex.one_re]
            linarith : -1 < (s - 1).re))]
        rw [show s - 1 + 1 = s by ring]
        simp only [Complex.ofReal_zero, Complex.zero_cpow hsZero, sub_zero]
      _ = ((x : Complex) ^ s * (x : Complex) ^ (-(n : Complex))) /
          (s * ((Real.log x : Real) : Complex)) := by
        push_cast
        field_simp [hsZero, hLogZero]
      _ = (x : Complex) ^ (s - (n : Complex)) /
          (s * ((Real.log x : Real) : Complex)) := by
        rw [<- Complex.cpow_add s (-(n : Complex)) hxZero]
        congr 2
  have hUpper :
      integral (volume.restrict (Ioi x)) (fun t : Real =>
          (t : Complex) ^ (s - 1) * robinCutoffMellinTest n x t) =
        robinCpowLogTail (s - (n : Complex)) 1 x := by
    unfold robinCpowLogTail
    simp only [pow_one]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    exact robinCutoffMellinIntegrand_eq_upper n s hx ht
  rw [hLower, hUpper]
  exact (robinZeroKernel_div_rho_eq_boundary_div_add_tail_one hsZero hx hsLt).symm
/-- The inverse-square norm on a nonzero vertical line is integrable. -/
theorem integrable_inverseSquare_verticalLine
    {a : Real} (ha : Not (a = 0)) :
    Integrable (fun t : Real =>
      (Inv.inv (norm ((a : Complex) + (t : Complex) * Complex.I))) ^ (2 : Nat)) := by
  have hScaled :
      Integrable (fun t : Real => Inv.inv (1 + (t / a) ^ (2 : Nat))) :=
    integrable_inv_one_add_sq.comp_div ha
  have hMajor :
      Integrable (fun t : Real =>
        Inv.inv (1 + (t / a) ^ (2 : Nat)) * Inv.inv (a ^ (2 : Nat))) :=
    hScaled.mul_const _
  apply hMajor.congr
  filter_upwards with t
  have hNormSq :
      norm ((a : Complex) + (t : Complex) * Complex.I) ^ (2 : Nat) =
        a ^ (2 : Nat) + t ^ (2 : Nat) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have hSumPos : 0 < a ^ (2 : Nat) + t ^ (2 : Nat) := by
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg t)
  rw [inv_pow, hNormSq]
  field_simp [ha, ne_of_gt hSumPos]
/-- A fixed-real-part remainder bound, used for absolute Mellin inversion
strictly inside the convergence strip. -/
theorem norm_robinZeroKernelRemainder_bracket_le_re
    {n : Nat} {s : Complex} {x : Real} (hx : 1 < x) (hs : s.re < n) :
    norm
        (-((x : Complex) ^ (s - (n : Complex))) /
            ((Real.log x : Real) : Complex) ^ (2 : Nat) +
          2 * robinCpowLogTail (s - (n : Complex)) 3 x) <=
      x ^ (s.re - (n : Real)) * Inv.inv ((Real.log x) ^ (2 : Nat)) +
        2 * ((-x ^ (s.re - (n : Real)) / (s.re - (n : Real))) *
          Inv.inv ((Real.log x) ^ (3 : Nat))) := by
  have hxPos : 0 < x := lt_trans Real.zero_lt_one hx
  have hLogPos : 0 < Real.log x := Real.log_pos hx
  have haRe : (s - (n : Complex)).re < 0 := by
    simp only [Complex.sub_re, Complex.natCast_re]
    linarith
  have hMainNorm :
      norm
          (-((x : Complex) ^ (s - (n : Complex))) /
            ((Real.log x : Real) : Complex) ^ (2 : Nat)) =
        x ^ (s.re - (n : Real)) * Inv.inv ((Real.log x) ^ (2 : Nat)) := by
    rw [norm_div, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hxPos,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLogPos]
    simp only [Complex.sub_re, Complex.natCast_re]
    rw [div_eq_mul_inv]
  have hTail :
      norm (robinCpowLogTail (s - (n : Complex)) 3 x) <=
        (-x ^ (s.re - (n : Real)) / (s.re - (n : Real))) *
          Inv.inv ((Real.log x) ^ (3 : Nat)) := by
    simpa only [Complex.sub_re, Complex.natCast_re] using
      norm_robinCpowLogTail_le hx haRe 3
  calc
    norm
        (-((x : Complex) ^ (s - (n : Complex))) /
            ((Real.log x : Real) : Complex) ^ (2 : Nat) +
          2 * robinCpowLogTail (s - (n : Complex)) 3 x) <=
        norm (-((x : Complex) ^ (s - (n : Complex))) /
          ((Real.log x : Real) : Complex) ^ (2 : Nat)) +
          norm (2 * robinCpowLogTail (s - (n : Complex)) 3 x) :=
      norm_add_le _ _
    _ = x ^ (s.re - (n : Real)) * Inv.inv ((Real.log x) ^ (2 : Nat)) +
        2 * norm (robinCpowLogTail (s - (n : Complex)) 3 x) := by
      rw [hMainNorm, norm_mul]
      norm_num
    _ <= _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hTail zero_le_two)
theorem norm_nat_div_sub_div_le_inverseSquares
    (n : Nat) (s : Complex) :
    norm (((n : Complex) / ((n : Complex) - s)) / s) <=
      ((n : Real) / 2) *
        ((Inv.inv (norm s)) ^ (2 : Nat) +
          (Inv.inv (norm (s - (n : Complex)))) ^ (2 : Nat)) := by
  have hOppNorm :
      norm ((n : Complex) - s) = norm (s - (n : Complex)) := by
    rw [show (n : Complex) - s = -(s - (n : Complex)) by ring, norm_neg]
  have hAM :
      Inv.inv (norm (s - (n : Complex))) * Inv.inv (norm s) <=
        ((Inv.inv (norm s)) ^ (2 : Nat) +
          (Inv.inv (norm (s - (n : Complex)))) ^ (2 : Nat)) / 2 := by
    nlinarith [sq_nonneg
      (Inv.inv (norm s) - Inv.inv (norm (s - (n : Complex))))]
  rw [norm_div, norm_div, Complex.norm_natCast, hOppNorm]
  calc
    (n : Real) / norm (s - (n : Complex)) / norm s =
        (n : Real) *
          (Inv.inv (norm (s - (n : Complex))) * Inv.inv (norm s)) := by ring
    _ <= (n : Real) *
        (((Inv.inv (norm s)) ^ (2 : Nat) +
          (Inv.inv (norm (s - (n : Complex)))) ^ (2 : Nat)) / 2) :=
      mul_le_mul_of_nonneg_left hAM (Nat.cast_nonneg n)
    _ = _ := by ring
/-- The exact decomposition yields an integrable inverse-square majorant on
each fixed vertical line in the convergence strip. -/
theorem norm_robinZeroKernel_div_le_inverseSquares
    {n : Nat} (hn : 1 <= n) {s : Complex} (hsZero : Not (s = 0))
    {x : Real} (hx : 1 < x) (hs : s.re < n) :
    norm (robinZeroKernel n s x / s) <=
      (((n : Real) / 2) * x ^ (s.re - (n : Real)) * Inv.inv (Real.log x)) *
        ((Inv.inv (norm s)) ^ (2 : Nat) +
          (Inv.inv (norm (s - (n : Complex)))) ^ (2 : Nat)) +
      (x ^ (s.re - (n : Real)) * Inv.inv ((Real.log x) ^ (2 : Nat)) +
        2 * ((-x ^ (s.re - (n : Real)) / (s.re - (n : Real))) *
          Inv.inv ((Real.log x) ^ (3 : Nat)))) *
        (Inv.inv (norm (s - (n : Complex)))) ^ (2 : Nat) := by
  have hxPos : 0 < x := lt_trans Real.zero_lt_one hx
  have hLogPos : 0 < Real.log x := Real.log_pos hx
  have hFactorNorm :
      norm ((x : Complex) ^ (s - (n : Complex)) *
        (((Inv.inv (Real.log x) : Real) : Complex))) =
        x ^ (s.re - (n : Real)) * Inv.inv (Real.log x) := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hxPos,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hLogPos)]
    simp only [Complex.sub_re, Complex.natCast_re]
  have hFactorNonneg : 0 <= x ^ (s.re - (n : Real)) * Inv.inv (Real.log x) :=
    mul_nonneg (Real.rpow_nonneg hxPos.le _) (inv_nonneg.mpr hLogPos.le)
  have hMain :
      norm ((((n : Complex) / ((n : Complex) - s)) *
          (x : Complex) ^ (s - (n : Complex)) *
          (((Inv.inv (Real.log x) : Real) : Complex))) / s) <=
        (((n : Real) / 2) * x ^ (s.re - (n : Real)) * Inv.inv (Real.log x)) *
          ((Inv.inv (norm s)) ^ (2 : Nat) +
            (Inv.inv (norm (s - (n : Complex)))) ^ (2 : Nat)) := by
    have hRewrite :
        (((n : Complex) / ((n : Complex) - s)) *
            (x : Complex) ^ (s - (n : Complex)) *
            (((Inv.inv (Real.log x) : Real) : Complex))) / s =
          (((n : Complex) / ((n : Complex) - s)) / s) *
            ((x : Complex) ^ (s - (n : Complex)) *
              (((Inv.inv (Real.log x) : Real) : Complex))) := by ring
    rw [hRewrite, norm_mul, hFactorNorm]
    calc
      norm (((n : Complex) / ((n : Complex) - s)) / s) *
          (x ^ (s.re - (n : Real)) * Inv.inv (Real.log x)) <=
          (((n : Real) / 2) *
            ((Inv.inv (norm s)) ^ (2 : Nat) +
              (Inv.inv (norm (s - (n : Complex)))) ^ (2 : Nat))) *
            (x ^ (s.re - (n : Real)) * Inv.inv (Real.log x)) :=
        mul_le_mul_of_nonneg_right
          (norm_nat_div_sub_div_le_inverseSquares n s) hFactorNonneg
      _ = _ := by ring
  have hRem :
      norm (robinZeroKernelRemainder n s x / s) <=
        (x ^ (s.re - (n : Real)) * Inv.inv ((Real.log x) ^ (2 : Nat)) +
          2 * ((-x ^ (s.re - (n : Real)) / (s.re - (n : Real))) *
            Inv.inv ((Real.log x) ^ (3 : Nat)))) *
          (Inv.inv (norm (s - (n : Complex)))) ^ (2 : Nat) := by
    rw [robinZeroKernelRemainder_div_rho hsZero, norm_mul, norm_inv, norm_pow]
    have hB := norm_robinZeroKernelRemainder_bracket_le_re hx hs
    have h := mul_le_mul_of_nonneg_left hB
      (inv_nonneg.mpr (sq_nonneg (norm (s - (n : Complex)))))
    simpa only [inv_pow, mul_comm] using h
  rw [robinZeroKernel_eq_main_add_remainder hn hx hs, add_div]
  exact (norm_add_le _ _).trans (add_le_add hMain hRem)
/-- Absolute vertical integrability of the exact sharp cutoff transform. -/
theorem verticalIntegrable_mellin_robinCutoffMellinTest
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 1 < x)
    {c : Real} (hcPos : 0 < c) (hcLt : c < n) :
    Complex.VerticalIntegrable (mellin (robinCutoffMellinTest n x)) c := by
  let A : Real := ((n : Real) / 2) * x ^ (c - (n : Real)) * Inv.inv (Real.log x)
  let B : Real := x ^ (c - (n : Real)) * Inv.inv ((Real.log x) ^ (2 : Nat)) +
    2 * ((-x ^ (c - (n : Real)) / (c - (n : Real))) *
      Inv.inv ((Real.log x) ^ (3 : Nat)))
  have hcZero : Not (c = 0) := ne_of_gt hcPos
  have hcnZero : Not (c - (n : Real) = 0) := ne_of_lt (sub_neg.mpr hcLt)
  have hC := integrable_inverseSquare_verticalLine hcZero
  have hN := integrable_inverseSquare_verticalLine hcnZero
  have hMajor : Integrable (fun t : Real =>
      A *
          ((Inv.inv (norm ((c : Complex) + (t : Complex) * Complex.I))) ^ (2 : Nat) +
            (Inv.inv (norm (((c - (n : Real) : Real) : Complex) +
              (t : Complex) * Complex.I))) ^ (2 : Nat)) +
        B * (Inv.inv (norm (((c - (n : Real) : Real) : Complex) +
          (t : Complex) * Complex.I))) ^ (2 : Nat)) :=
    ((hC.add hN).const_mul A).add (hN.const_mul B)
  have hPowerMeas : Measurable (fun z : Prod Real Real =>
      (z.2 : Complex) ^ ((c : Complex) + (z.1 : Complex) * Complex.I - 1)) := by
    fun_prop
  have hTestMeas : Measurable (fun z : Prod Real Real => robinCutoffMellinTest n x z.2) :=
    (continuous_robinCutoffMellinTest n hx).measurable.comp measurable_snd
  have hJoint := (hPowerMeas.mul hTestMeas).stronglyMeasurable
  have hLineMeas : AEStronglyMeasurable (fun t : Real =>
      mellin (robinCutoffMellinTest n x) ((c : Complex) + (t : Complex) * Complex.I))
      volume := by
    have h : StronglyMeasurable (fun t : Real =>
        integral (volume.restrict (Ioi (0 : Real))) (fun u : Real =>
          (u : Complex) ^ ((c : Complex) + (t : Complex) * Complex.I - 1) *
            robinCutoffMellinTest n x u)) := hJoint.integral_prod_right'
    simpa only [mellin, smul_eq_mul] using h.aestronglyMeasurable
  unfold Complex.VerticalIntegrable
  apply hMajor.mono' hLineMeas
  filter_upwards with t
  have hsRe : ((c : Complex) + (t : Complex) * Complex.I).re = c := by simp
  have hsZero : Not (((c : Complex) + (t : Complex) * Complex.I) = 0) := by
    intro h
    have hRe := congrArg Complex.re h
    rw [hsRe, Complex.zero_re] at hRe
    exact hcZero hRe
  have hsPos : 0 < ((c : Complex) + (t : Complex) * Complex.I).re := by
    rw [hsRe]
    exact hcPos
  have hsLt : ((c : Complex) + (t : Complex) * Complex.I).re < (n : Real) := by
    rw [hsRe]
    exact hcLt
  rw [mellin_robinCutoffMellinTest_eq_zeroKernel_div hx hsPos hsLt]
  have hBound := norm_robinZeroKernel_div_le_inverseSquares hn hsZero hx hsLt
  have hShift :
      (c : Complex) + (t : Complex) * Complex.I - (n : Complex) =
        ((c - (n : Real) : Real) : Complex) + (t : Complex) * Complex.I := by
    push_cast
    ring
  simpa only [hsRe, hShift, A, B] using hBound
/-- Absolute Mellin inversion for Robin's continuous cutoff test. -/
theorem mellinInv_mellin_robinCutoffMellinTest
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 1 < x)
    {c : Real} (hcPos : 0 < c) (hcLt : c < n)
    {t : Real} (ht : 0 < t) :
    mellinInv c (mellin (robinCutoffMellinTest n x)) t =
      robinCutoffMellinTest n x t := by
  apply mellinInv_mellin_eq c (robinCutoffMellinTest n x) ht
  . exact mellinConvergent_robinCutoffMellinTest hx
      (by simpa using hcPos) (by simpa using hcLt)
  . exact verticalIntegrable_mellin_robinCutoffMellinTest hn hx hcPos hcLt
  . exact (continuous_robinCutoffMellinTest n hx).continuousAt
theorem robin_summable_vonMangoldt_cpow
    {s : Complex} (hs : 1 < s.re) :
    Summable (fun m : Nat =>
      (ArithmeticFunction.vonMangoldt m : Complex) / (m : Complex) ^ s) := by
  refine (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).congr ?_
  intro m
  by_cases hm : m = 0
  case pos => simp [hm]
  case neg => rw [LSeries.term_of_ne_zero hm]
theorem robin_tsum_vonMangoldt_eq_neg_logDeriv
    {s : Complex} (hs : 1 < s.re) :
    tsum (fun m : Nat =>
      (ArithmeticFunction.vonMangoldt m : Complex) / (m : Complex) ^ s) =
      -deriv riemannZeta s / riemannZeta s := by
  rw [<- ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, LSeries]
  apply tsum_congr
  intro m
  by_cases hm : m = 0
  case pos => simp [hm]
  case neg => rw [LSeries.term_of_ne_zero hm]
theorem norm_vonMangoldt_vertical_eq
    (c t : Real) (m : Nat) :
    norm ((ArithmeticFunction.vonMangoldt m : Complex) /
        (m : Complex) ^ ((c : Complex) + (t : Complex) * Complex.I)) =
      norm ((ArithmeticFunction.vonMangoldt m : Complex) /
        (m : Complex) ^ (c : Complex)) := by
  cases m with
  | zero => simp
  | succ m =>
      rw [norm_div, norm_div,
        Complex.norm_natCast_cpow_of_pos (Nat.succ_pos m),
        Complex.norm_natCast_cpow_of_pos (Nat.succ_pos m)]
      simp
/-- On a safe line, the von Mangoldt series can be exchanged with any
integrable vertical test.  The proof supplies the summable integrated norm. -/
theorem integral_vonMangoldt_series_mul
    {c : Real} (hc : 1 < c) {H : Real -> Complex} (hH : Integrable H) :
    tsum (fun m : Nat => integral volume (fun t : Real =>
        ((ArithmeticFunction.vonMangoldt m : Complex) /
          (m : Complex) ^ ((c : Complex) + (t : Complex) * Complex.I)) * H t)) =
      integral volume (fun t : Real =>
        (-deriv riemannZeta ((c : Complex) + (t : Complex) * Complex.I) /
          riemannZeta ((c : Complex) + (t : Complex) * Complex.I)) * H t) := by
  let F : Nat -> Real -> Complex := fun m t =>
    ((ArithmeticFunction.vonMangoldt m : Complex) /
      (m : Complex) ^ ((c : Complex) + (t : Complex) * Complex.I)) * H t
  let A : Nat -> Real := fun m =>
    norm ((ArithmeticFunction.vonMangoldt m : Complex) /
      (m : Complex) ^ (c : Complex))
  have hNorm : forall m : Nat, forall t : Real, norm (F m t) = A m * norm (H t) := by
    intro m t
    dsimp [F, A]
    rw [norm_mul, norm_vonMangoldt_vertical_eq]
  have hFInt : forall m : Nat, Integrable (F m) := by
    intro m
    have hCoeffMeas : Measurable (fun t : Real =>
        (ArithmeticFunction.vonMangoldt m : Complex) /
          (m : Complex) ^ ((c : Complex) + (t : Complex) * Complex.I)) := by
      fun_prop
    have hFMeas : AEStronglyMeasurable (F m) volume :=
      hCoeffMeas.aestronglyMeasurable.mul hH.aestronglyMeasurable
    apply (hH.norm.const_mul (A m)).mono' hFMeas
    filter_upwards with t
    rw [hNorm]
  have hNormIntegral : forall m : Nat,
      integral volume (fun t : Real => norm (F m t)) =
        A m * integral volume (fun t : Real => norm (H t)) := by
    intro m
    have hFunction : (fun t : Real => norm (F m t)) =
        (fun t : Real => A m * norm (H t)) := by
      funext t
      exact hNorm m t
    rw [hFunction, integral_const_mul]
  have hASum : Summable A := by
    exact (robin_summable_vonMangoldt_cpow (s := (c : Complex)) (by simpa using hc)).norm
  have hNormSum : Summable (fun m : Nat => integral volume (fun t : Real => norm (F m t))) := by
    have h := hASum.mul_right (integral volume (fun t : Real => norm (H t)))
    exact h.congr (fun m => (hNormIntegral m).symm)
  calc
    tsum (fun m : Nat => integral volume (F m)) =
        integral volume (fun t : Real => tsum (fun m : Nat => F m t)) :=
      integral_tsum_of_summable_integral_norm hFInt hNormSum
    _ = integral volume (fun t : Real =>
        (-deriv riemannZeta ((c : Complex) + (t : Complex) * Complex.I) /
          riemannZeta ((c : Complex) + (t : Complex) * Complex.I)) * H t) := by
      apply integral_congr_ae
      filter_upwards with t
      dsimp [F]
      rw [tsum_mul_right, robin_tsum_vonMangoldt_eq_neg_logDeriv (by simpa using hc)]
theorem vonMangoldt_mul_robinCutoffMellinTest_eq_integral
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 1 < x)
    {c : Real} (hcPos : 0 < c) (hcLt : c < n) (m : Nat) :
    (ArithmeticFunction.vonMangoldt m : Complex) *
        robinCutoffMellinTest n x (m : Real) =
      (((1 / (2 * Real.pi) : Real) : Complex)) *
        integral volume (fun t : Real =>
          ((ArithmeticFunction.vonMangoldt m : Complex) /
            (m : Complex) ^ ((c : Complex) + (t : Complex) * Complex.I)) *
            mellin (robinCutoffMellinTest n x)
              ((c : Complex) + (t : Complex) * Complex.I)) := by
  by_cases hm : m = 0
  case pos => simp [hm]
  case neg =>
    have hmPos : 0 < (m : Real) := by
      exact_mod_cast (Nat.pos_of_ne_zero hm)
    have hInv := mellinInv_mellin_robinCutoffMellinTest hn hx hcPos hcLt hmPos
    simp only [mellinInv, RCLike.real_smul_eq_coe_mul, smul_eq_mul,
      Complex.ofReal_natCast] at hInv
    rw [<- hInv]
    calc
      (ArithmeticFunction.vonMangoldt m : Complex) *
          ((((1 / (2 * Real.pi) : Real) : Complex)) *
            integral volume (fun t : Real =>
              (m : Complex) ^ (-((c : Complex) + (t : Complex) * Complex.I)) *
                mellin (robinCutoffMellinTest n x)
                  ((c : Complex) + (t : Complex) * Complex.I))) =
          (((1 / (2 * Real.pi) : Real) : Complex)) *
            ((ArithmeticFunction.vonMangoldt m : Complex) *
              integral volume (fun t : Real =>
                (m : Complex) ^ (-((c : Complex) + (t : Complex) * Complex.I)) *
                  mellin (robinCutoffMellinTest n x)
                    ((c : Complex) + (t : Complex) * Complex.I))) := by ring
      _ = (((1 / (2 * Real.pi) : Real) : Complex)) *
          integral volume (fun t : Real =>
            (ArithmeticFunction.vonMangoldt m : Complex) *
              ((m : Complex) ^ (-((c : Complex) + (t : Complex) * Complex.I)) *
                mellin (robinCutoffMellinTest n x)
                  ((c : Complex) + (t : Complex) * Complex.I))) := by
        rw [integral_const_mul]
      _ = _ := by
        congr 1
        apply integral_congr_ae
        filter_upwards with t
        rw [Complex.cpow_neg, div_eq_mul_inv]
        ring
/-- The arithmetic prime-power sum is the absolutely convergent safe-line
zeta integral for the exact Robin cutoff test. -/
theorem robinPrimePowerSum_eq_safeLineIntegral
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 1 < x)
    {c : Real} (hc : 1 < c) (hcLt : c < n) :
    tsum (fun m : Nat =>
        (ArithmeticFunction.vonMangoldt m : Complex) *
          robinCutoffMellinTest n x (m : Real)) =
      (((1 / (2 * Real.pi) : Real) : Complex)) *
        integral volume (fun t : Real =>
          (-deriv riemannZeta ((c : Complex) + (t : Complex) * Complex.I) /
            riemannZeta ((c : Complex) + (t : Complex) * Complex.I)) *
            mellin (robinCutoffMellinTest n x)
              ((c : Complex) + (t : Complex) * Complex.I)) := by
  have hcPos : 0 < c := lt_trans Real.zero_lt_one hc
  have hVertical := verticalIntegrable_mellin_robinCutoffMellinTest hn hx hcPos hcLt
  have hSwap := integral_vonMangoldt_series_mul hc hVertical
  calc
    tsum (fun m : Nat =>
        (ArithmeticFunction.vonMangoldt m : Complex) *
          robinCutoffMellinTest n x (m : Real)) =
        tsum (fun m : Nat =>
          (((1 / (2 * Real.pi) : Real) : Complex)) *
            integral volume (fun t : Real =>
              ((ArithmeticFunction.vonMangoldt m : Complex) /
                (m : Complex) ^ ((c : Complex) + (t : Complex) * Complex.I)) *
                mellin (robinCutoffMellinTest n x)
                  ((c : Complex) + (t : Complex) * Complex.I))) := by
      apply tsum_congr
      intro m
      exact vonMangoldt_mul_robinCutoffMellinTest_eq_integral hn hx hcPos hcLt m
    _ = (((1 / (2 * Real.pi) : Real) : Complex)) *
        tsum (fun m : Nat => integral volume (fun t : Real =>
          ((ArithmeticFunction.vonMangoldt m : Complex) /
            (m : Complex) ^ ((c : Complex) + (t : Complex) * Complex.I)) *
            mellin (robinCutoffMellinTest n x)
              ((c : Complex) + (t : Complex) * Complex.I))) := by
      rw [tsum_mul_left]
    _ = _ := by rw [hSwap]
/-- Absolute Fubini for the resolvent of a vertical Mellin test. -/
theorem integrable_vertical_resolvent_joint
    {H : Real -> Complex} (hH : Integrable H) {c : Real} {rho : Complex}
    (hRho : rho.re < c) :
    Integrable (fun z : Prod Real Real => H z.1 *
      (z.2 : Complex) ^ (rho - ((c : Complex) + (z.1 : Complex) * Complex.I) - 1))
      (volume.prod (volume.restrict (Ioi (1 : Real)))) := by
  have hPower : IntegrableOn (fun u : Real => u ^ (rho.re - c - 1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) Real.zero_lt_one
  have hMajor := hH.norm.mul_prod hPower
  have hPowerMeas : Measurable (fun z : Prod Real Real =>
      (z.2 : Complex) ^ (rho - ((c : Complex) + (z.1 : Complex) * Complex.I) - 1)) := by
    fun_prop
  have hMeas : AEStronglyMeasurable (fun z : Prod Real Real => H z.1 *
      (z.2 : Complex) ^ (rho - ((c : Complex) + (z.1 : Complex) * Complex.I) - 1))
      (volume.prod (volume.restrict (Ioi (1 : Real)))) :=
    hH.aestronglyMeasurable.comp_fst.mul hPowerMeas.aestronglyMeasurable
  apply hMajor.mono' hMeas
  have hMem : Filter.Eventually (fun z : Prod Real Real => 1 < z.2)
      (ae (volume.prod (volume.restrict (Ioi (1 : Real))))) := by
    apply (MeasureTheory.Measure.ae_prod_iff_ae_ae
      (measurableSet_Ioi.preimage measurable_snd)).mpr
    exact Filter.Eventually.of_forall (fun _ => ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hMem] with z hz
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < z.2)]
  simp
/-- Evaluate the resolvent by an absolutely convergent tail integral, without
moving the vertical contour. -/
theorem integral_vertical_resolvent_eq_inverse_tail
    {H : Real -> Complex} (hH : Integrable H) {c : Real} {rho : Complex}
    (hRho : rho.re < c) :
    integral volume (fun t : Real =>
        H t / ((c : Complex) + (t : Complex) * Complex.I - rho)) =
      integral (volume.restrict (Ioi (1 : Real))) (fun u : Real =>
        (u : Complex) ^ (rho - 1) * integral volume (fun t : Real =>
          (u : Complex) ^ (-((c : Complex) + (t : Complex) * Complex.I)) * H t)) := by
  have hJoint := integrable_vertical_resolvent_joint hH hRho
  have hInner : forall t : Real,
      integral (volume.restrict (Ioi (1 : Real))) (fun u : Real =>
        H t * (u : Complex) ^ (rho - ((c : Complex) + (t : Complex) * Complex.I) - 1)) =
      H t / ((c : Complex) + (t : Complex) * Complex.I - rho) := by
    intro t
    rw [integral_const_mul, integral_Ioi_cpow_of_lt (by
      simp only [Complex.sub_re, Complex.add_re, Complex.one_re,
        Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im]
      linarith : (rho - ((c : Complex) + (t : Complex) * Complex.I) - 1).re < -1)
        Real.zero_lt_one]
    simp only [Complex.ofReal_one, Complex.one_cpow, sub_add_cancel]
    have hDen : rho - ((c : Complex) + (t : Complex) * Complex.I) =
        -((c : Complex) + (t : Complex) * Complex.I - rho) := by ring
    rw [hDen]
    simp only [div_eq_mul_inv, inv_neg, neg_mul, one_mul, neg_neg]
  calc
    integral volume (fun t : Real =>
        H t / ((c : Complex) + (t : Complex) * Complex.I - rho)) =
      integral volume (fun t : Real =>
        integral (volume.restrict (Ioi (1 : Real))) (fun u : Real =>
          H t * (u : Complex) ^ (rho - ((c : Complex) + (t : Complex) * Complex.I) - 1))) := by
        apply integral_congr_ae
        filter_upwards with t
        exact (hInner t).symm
    _ = integral (volume.restrict (Ioi (1 : Real))) (fun u : Real =>
        integral volume (fun t : Real =>
          H t * (u : Complex) ^ (rho - ((c : Complex) + (t : Complex) * Complex.I) - 1))) :=
      integral_integral_swap hJoint
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      dsimp only
      have huZero : Not ((u : Complex) = 0) :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans Real.zero_lt_one hu))
      rw [<- integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t
      rw [show rho - ((c : Complex) + (t : Complex) * Complex.I) - 1 =
          (rho - 1) + (-((c : Complex) + (t : Complex) * Complex.I)) by ring,
        Complex.cpow_add _ _ huZero]
      ring
/-- The resolvent of the exact cutoff transform is its multiplicative tail. -/
theorem robinCutoffMellin_resolvent_pairing
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 1 < x)
    {c : Real} (hcPos : 0 < c) (hcLt : c < n)
    {rho : Complex} (hRho : rho.re < c) :
    (((1 / (2 * Real.pi) : Real) : Complex)) *
        integral volume (fun t : Real =>
          mellin (robinCutoffMellinTest n x) ((c : Complex) + (t : Complex) * Complex.I) /
            ((c : Complex) + (t : Complex) * Complex.I - rho)) =
      integral (volume.restrict (Ioi (1 : Real))) (fun u : Real =>
        (u : Complex) ^ (rho - 1) * robinCutoffMellinTest n x u) := by
  rw [integral_vertical_resolvent_eq_inverse_tail
    (verticalIntegrable_mellin_robinCutoffMellinTest hn hx hcPos hcLt) hRho,
    <- integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  have hInv := mellinInv_mellin_robinCutoffMellinTest hn hx hcPos hcLt
    (lt_trans Real.zero_lt_one hu)
  simp only [mellinInv, RCLike.real_smul_eq_coe_mul, smul_eq_mul] at hInv
  have hScaled := congrArg (fun v : Complex => (u : Complex) ^ (rho - 1) * v) hInv
  simpa only [mul_left_comm, mul_assoc, mul_comm] using! hScaled
end
end Robin1984
end
-- Module Robin1984.NicolasLandau.WeightedZeroPairing
section
namespace Robin1984
noncomputable section
variable [D : Premises]
open Complex MeasureTheory Set
theorem integrableOn_robinCutoffMellinTest_power_tail
    {n : Nat} {x : Real} (hx : 1 < x) {rho : Complex} (hRho : rho.re < n) :
    IntegrableOn (fun u : Real =>
      (u : Complex) ^ (rho - 1) * robinCutoffMellinTest n x u) (Ioi 1) := by
  have hInterval : Not (Membership.mem (uIcc (1 : Real) x) 0) := by
    rw [uIcc_of_le hx.le]
    simp
  have hLowBase : IntegrableOn (fun u : Real => (u : Complex) ^ (rho - 1))
      (Ioc 1 x) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mp
      (intervalIntegral.intervalIntegrable_cpow (Or.inr hInterval))
  have hLowScaled : IntegrableOn (fun u : Real =>
      (u : Complex) ^ (rho - 1) *
        ((x : Complex)^(-(n : Complex)) * (((Inv.inv (Real.log x) : Real) : Complex))))
      (Ioc 1 x) := hLowBase.mul_const _
  have hLow : IntegrableOn (fun u : Real =>
      (u : Complex) ^ (rho - 1) * robinCutoffMellinTest n x u) (Ioc 1 x) :=
    hLowScaled.congr_fun
      (fun u hu => (robinCutoffMellinIntegrand_eq_lower n rho hu.2).symm)
      measurableSet_Ioc
  have hHighBase : IntegrableOn (fun u : Real =>
      (u : Complex) ^ (rho - (n : Complex) - 1) *
        (((Inv.inv (Real.log u) : Real) : Complex))) (Ioi x) := by
    simpa using integrableOn_cpow_div_log_pow hx (by
      simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re]
      linarith : (rho - (n : Complex) - 1).re < -1) 1
  have hHigh : IntegrableOn (fun u : Real =>
      (u : Complex) ^ (rho - 1) * robinCutoffMellinTest n x u) (Ioi x) :=
    hHighBase.congr_fun
      (fun u hu => (robinCutoffMellinIntegrand_eq_upper n rho hx hu).symm)
      measurableSet_Ioi
  rw [<- Ioc_union_Ioi_eq_Ioi hx.le]
  exact hLow.union hHigh
/-- The lower cutoff endpoint, kept explicitly before pairing the Hadamard
regularizer. -/
theorem robinCutoffMellinTest_power_tail_eq
    {n : Nat} {x : Real} (hx : 1 < x) {rho : Complex}
    (hRhoZero : Not (rho = 0)) (hRho : rho.re < n) :
    integral (volume.restrict (Ioi (1 : Real))) (fun u : Real =>
      (u : Complex) ^ (rho - 1) * robinCutoffMellinTest n x u) =
      robinZeroKernel n rho x / rho - robinCutoffMellinTest n x 1 / rho := by
  have hxZero : Not ((x : Complex) = 0) :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans Real.zero_lt_one hx))
  have hInterval : Not (Membership.mem (uIcc (1 : Real) x) 0) := by
    rw [uIcc_of_le hx.le]
    simp
  have hExpZero : Not (rho - 1 = -1) := by
    intro h
    apply hRhoZero
    linear_combination h
  have hInt := integrableOn_robinCutoffMellinTest_power_tail hx hRho
  have hLow := hInt.mono_set (Ioc_subset_Ioi_self : Ioc 1 x <= Ioi 1)
  have hHigh := hInt.mono_set (Ioi_subset_Ioi hx.le)
  rw [<- Ioc_union_Ioi_eq_Ioi hx.le,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hLow hHigh]
  have hLowValue : integral (volume.restrict (Ioc (1 : Real) x)) (fun u : Real =>
      (u : Complex) ^ (rho - 1) * robinCutoffMellinTest n x u) =
      ((x : Complex)^rho - 1) / rho * robinCutoffMellinTest n x 1 := by
    calc
      integral (volume.restrict (Ioc (1 : Real) x)) (fun u : Real =>
          (u : Complex) ^ (rho - 1) * robinCutoffMellinTest n x u) =
        integral (volume.restrict (Ioc (1 : Real) x)) (fun u : Real =>
          (u : Complex) ^ (rho - 1) * robinCutoffMellinTest n x 1) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro u hu
        simp only [robinCutoffMellinTest, if_pos hu.2, if_pos hx.le]
      _ = _ := by
        rw [integral_mul_const, <- intervalIntegral.integral_of_le hx.le,
          integral_cpow (Or.inr (And.intro hExpZero hInterval))]
        simp
  have hHighValue : integral (volume.restrict (Ioi x)) (fun u : Real =>
      (u : Complex) ^ (rho - 1) * robinCutoffMellinTest n x u) =
      robinCpowLogTail (rho - (n : Complex)) 1 x := by
    unfold robinCpowLogTail
    simp only [pow_one]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    exact robinCutoffMellinIntegrand_eq_upper n rho hx hu
  rw [hLowValue, hHighValue,
    robinZeroKernel_div_rho_eq_boundary_div_add_tail_one hRhoZero hx hRho]
  have hCpow : (x : Complex)^rho * (x : Complex)^(-(n : Complex)) =
      (x : Complex)^(rho - (n : Complex)) := by
    rw [<- Complex.cpow_add _ _ hxZero]
    congr 1
  simp only [robinCutoffMellinTest, if_pos hx.le, Complex.ofReal_inv]
  have hLog : Not (((Real.log x : Real) : Complex) = 0) :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.log_pos hx))
  field_simp [hRhoZero, hLog]
  linear_combination hCpow
theorem integrable_vertical_resolvent
    {H : Real -> Complex} (hH : Integrable H) {c : Real} {rho : Complex}
    (hRho : rho.re < c) :
    Integrable (fun t : Real =>
      H t / ((c : Complex) + (t : Complex) * Complex.I - rho)) := by
  have hPos : 0 < c - rho.re := sub_pos.mpr hRho
  have hCoeffMeas : Measurable (fun t : Real =>
      Inv.inv ((c : Complex) + (t : Complex) * Complex.I - rho)) := by
    fun_prop
  have hMeas : AEStronglyMeasurable (fun t : Real =>
      H t / ((c : Complex) + (t : Complex) * Complex.I - rho)) volume := by
    simpa only [div_eq_mul_inv] using!
      hH.aestronglyMeasurable.mul hCoeffMeas.aestronglyMeasurable
  apply (hH.norm.div_const (c - rho.re)).mono' hMeas
  filter_upwards with t
  have hDen : c - rho.re <= norm ((c : Complex) + (t : Complex) * Complex.I - rho) := by
    calc
      c - rho.re <= abs (c - rho.re) := le_abs_self _
      _ <= norm ((c : Complex) + (t : Complex) * Complex.I - rho) := by
        simpa using Complex.abs_re_le_norm
          ((c : Complex) + (t : Complex) * Complex.I - rho)
  rw [norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg (H t)) hPos hDen
/-- Exact zero-atom matching: the lower endpoint cancels the Hadamard
regularizing constant, leaving precisely Robin's weighted zero kernel. -/
theorem robinCutoffMellin_paired_zero_atom
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 1 < x)
    {c : Real} (hcPos : 0 < c) (hcLt : c < n)
    {rho : Complex} (hRhoZero : Not (rho = 0)) (hRho : rho.re < c) :
    (((1 / (2 * Real.pi) : Real) : Complex)) *
        integral volume (fun t : Real =>
          mellin (robinCutoffMellinTest n x) ((c : Complex) + (t : Complex) * Complex.I) *
            (1 / ((c : Complex) + (t : Complex) * Complex.I - rho) + 1 / rho)) =
      robinZeroKernel n rho x / rho := by
  let H : Real -> Complex := fun t =>
    mellin (robinCutoffMellinTest n x) ((c : Complex) + (t : Complex) * Complex.I)
  have hLine : Integrable H :=
    verticalIntegrable_mellin_robinCutoffMellinTest hn hx hcPos hcLt
  have hResolvent := integrable_vertical_resolvent hLine hRho
  have hConst := hLine.div_const rho
  have hAtOne : (((1 / (2 * Real.pi) : Real) : Complex)) *
      integral volume H = robinCutoffMellinTest n x 1 := by
    have h := mellinInv_mellin_robinCutoffMellinTest hn hx hcPos hcLt Real.zero_lt_one
    simpa only [mellinInv, Complex.ofReal_one, Complex.one_cpow,
      RCLike.real_smul_eq_coe_mul, smul_eq_mul, one_mul, H] using! h
  have hFunction : (fun t : Real => H t *
      (1 / ((c : Complex) + (t : Complex) * Complex.I - rho) + 1 / rho)) =
      (fun t : Real => H t / ((c : Complex) + (t : Complex) * Complex.I - rho) +
        H t / rho) := by
    funext t
    ring
  change (((1 / (2 * Real.pi) : Real) : Complex)) *
    integral volume (fun t : Real => H t *
      (1 / ((c : Complex) + (t : Complex) * Complex.I - rho) + 1 / rho)) = _
  rw [hFunction, integral_add hResolvent hConst, mul_add]
  have hPair : (((1 / (2 * Real.pi) : Real) : Complex)) *
      integral volume (fun t : Real =>
        H t / ((c : Complex) + (t : Complex) * Complex.I - rho)) =
      robinZeroKernel n rho x / rho - robinCutoffMellinTest n x 1 / rho := by
    rw [robinCutoffMellin_resolvent_pairing hn hx hcPos hcLt hRho,
      robinCutoffMellinTest_power_tail_eq hx hRhoZero (lt_trans hRho hcLt)]
  rw [hPair, integral_div, <- mul_div_assoc, hAtOne]
  ring
end
end Robin1984
end
-- Module Robin1984.NicolasLandau.WeightedZeroInterchange
section
namespace Robin1984
noncomputable section
variable [D : Premises]
open Complex MeasureTheory Set
theorem inv_rpow_three_halves_eq {r : Real} (hr : 0 < r) :
    (Inv.inv r) ^ (3 / 2 : Real) = 1 / (r * Real.sqrt r) := by
  rw [<- Real.rpow_neg_eq_inv_rpow, Real.rpow_neg hr.le]
  rw [show (3 / 2 : Real) = 1 + 1 / 2 by norm_num,
    Real.rpow_add hr, Real.rpow_one, <- Real.sqrt_eq_rpow, one_div]
/-- A scalar triangle inequality turns a two-resolvent product into two
integrable three-halves weights with a summable external factor. -/
theorem inv_triple_product_le_three_halves
    {R a b : Real} (hR : 0 < R) (ha : 0 < a) (hb : 0 < b)
    (hTriangle : R <= a + b) :
    1 / (R * a * b) <=
      2 * (Inv.inv R) ^ (3 / 2 : Real) *
        ((Inv.inv a) ^ (3 / 2 : Real) + (Inv.inv b) ^ (3 / 2 : Real)) := by
  rw [inv_rpow_three_halves_eq hR, inv_rpow_three_halves_eq ha,
    inv_rpow_three_halves_eq hb]
  have hRSqrt : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have haSqrt : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hbSqrt : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hOrdered : forall u v : Real, 0 < u -> 0 < v -> u <= v ->
      R <= u + v ->
      1 / (R * u * v) <= 2 * (1 / (R * Real.sqrt R)) * (1 / (u * Real.sqrt u)) := by
    intro u v hu hv huv hRuv
    have hUSqrt : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
    have hProductSq : (Real.sqrt R * Real.sqrt u)^2 <= (2 * v)^2 := by
      rw [mul_pow, Real.sq_sqrt hR.le, Real.sq_sqrt hu.le]
      have hRu : R * u <= (u + v) * u := mul_le_mul_of_nonneg_right hRuv hu.le
      have huSq : u * u <= v * v := mul_self_le_mul_self hu.le huv
      have hvu : v * u <= v * v := mul_le_mul_of_nonneg_left huv hv.le
      nlinarith [sq_nonneg v]
    have hProduct : Real.sqrt R * Real.sqrt u <= 2 * v := by
      nlinarith [sq_nonneg (Real.sqrt R * Real.sqrt u - 2 * v)]
    have hDen : R * Real.sqrt R * (u * Real.sqrt u) / 2 <= R * u * v := by
      nlinarith [mul_le_mul_of_nonneg_left hProduct (by positivity : 0 <= R * u)]
    calc
      1 / (R * u * v) <= 1 / (R * Real.sqrt R * (u * Real.sqrt u) / 2) :=
        one_div_le_one_div_of_le (by positivity) hDen
      _ = 2 * (1 / (R * Real.sqrt R)) * (1 / (u * Real.sqrt u)) := by
        field_simp
  rcases le_total a b with hab | hba
  . have h := hOrdered a b ha hb hab hTriangle
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_add_of_nonneg_right (by positivity)
  . have h := hOrdered b a hb ha hba (by linarith)
    have hSwap : R * a * b = R * b * a := by ring
    rw [hSwap]
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_add_of_nonneg_left (by positivity)
/-- The fractional weight is integrable on each vertical line used in the
safe-line interchange. -/
theorem integrable_three_halves_verticalLine
    {a : Real} (ha : 1 <= a) :
    Integrable (fun t : Real =>
      (Inv.inv (norm ((a : Complex) + (t : Complex) * Complex.I))) ^ (3 / 2 : Real)) := by
  have hBase : Integrable (fun t : Real => (1 + norm t) ^ (-(3 / 2 : Real))) :=
    integrable_one_add_norm (by norm_num)
  have hMajor := hBase.const_mul ((2 : Real) ^ (3 / 2 : Real))
  have hMeas : Measurable (fun t : Real =>
      (Inv.inv (norm ((a : Complex) + (t : Complex) * Complex.I))) ^ (3 / 2 : Real)) := by
    fun_prop
  apply hMajor.mono' hMeas.aestronglyMeasurable
  filter_upwards with t
  let s : Complex := (a : Complex) + (t : Complex) * Complex.I
  have hRe : a <= norm s := by
    calc
      a <= abs a := le_abs_self a
      _ <= norm s := by simpa [s] using Complex.abs_re_le_norm s
  have hIm : norm t <= norm s := by
    simpa [s, Real.norm_eq_abs] using Complex.abs_im_le_norm s
  have hNormPos : 0 < norm s := by linarith
  have hOnePos : 0 < 1 + norm t := by positivity
  have hLower : (1 + norm t) / 2 <= norm s := by linarith
  have hInv : Inv.inv (norm s) <= 2 * Inv.inv (1 + norm t) := by
    have h := one_div_le_one_div_of_le (by positivity : 0 < (1 + norm t) / 2) hLower
    simpa only [one_div, inv_div, div_eq_mul_inv, mul_inv, inv_inv,
      one_mul, mul_one, mul_comm] using h
  have hNonneg : 0 <= (Inv.inv (norm s)) ^ (3 / 2 : Real) :=
    Real.rpow_nonneg (inv_nonneg.mpr hNormPos.le) _
  change norm ((Inv.inv (norm s)) ^ (3 / 2 : Real)) <= _
  rw [Real.norm_eq_abs, abs_of_nonneg hNonneg]
  calc
    (Inv.inv (norm s)) ^ (3 / 2 : Real) <=
        (2 * Inv.inv (1 + norm t)) ^ (3 / 2 : Real) :=
      Real.rpow_le_rpow (inv_nonneg.mpr hNormPos.le) hInv (by norm_num)
    _ = (2 : Real) ^ (3 / 2 : Real) * (1 + norm t) ^ (-(3 / 2 : Real)) := by
      rw [Real.mul_rpow (by norm_num) (inv_nonneg.mpr hOnePos.le),
        <- Real.rpow_neg_eq_inv_rpow]
/-- A single inverse-square majorant on the safe line Re(s)=3/2.  Its constant
is used only to justify absolute integration, not in Robin's sharp bound. -/
theorem exists_robinCutoffMellin_safeLine_majorant
    {n : Nat} (hn : 2 <= n) {x : Real} (hx : 1 < x) :
    Exists fun C : Real => And (0 <= C) (forall t : Real,
      norm (mellin (robinCutoffMellinTest n x)
        ((3 / 2 : Complex) + (t : Complex) * Complex.I)) <=
        C * (Inv.inv (norm ((3 / 2 : Complex) + (t : Complex) * Complex.I))) ^ (2 : Nat)) := by
  let A : Real := ((n : Real) / 2) * x ^ ((3 / 2 : Real) - n) * Inv.inv (Real.log x)
  let B : Real := x ^ ((3 / 2 : Real) - n) * Inv.inv ((Real.log x)^2) +
    2 * ((-x ^ ((3 / 2 : Real) - n) / ((3 / 2 : Real) - n)) *
      Inv.inv ((Real.log x)^3))
  refine Exists.intro (10 * abs A + 9 * abs B) (And.intro (by positivity) ?_)
  intro t
  let s : Complex := (3 / 2 : Complex) + (t : Complex) * Complex.I
  have hnReal : (2 : Real) <= n := by exact_mod_cast hn
  have hsRe : s.re = (3 / 2 : Real) := by simp [s]
  have hsPos : 0 < s.re := by rw [hsRe]; norm_num
  have hsLt : s.re < (n : Real) := by rw [hsRe]; linarith
  have hsZero : Not (s = 0) := by
    intro h
    rw [h] at hsPos
    norm_num at hsPos
  have hnZero : Not (s - (n : Complex) = 0) := by
    intro h
    have hRe := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.natCast_re, Complex.zero_re, hsRe] at hRe
    linarith
  have hsNorm : 0 < norm s := norm_pos_iff.mpr hsZero
  have hnNorm : 0 < norm (s - (n : Complex)) := norm_pos_iff.mpr hnZero
  have hSq : norm s ^ (2 : Nat) <= 9 * norm (s - (n : Complex)) ^ (2 : Nat) := by
    have hSqS : norm s ^ (2 : Nat) = (9 / 4 : Real) + t^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [s]
      ring
    have hSqN : norm (s - (n : Complex)) ^ (2 : Nat) =
        ((3 / 2 : Real) - n)^2 + t^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [s]
      ring
    rw [hSqS, hSqN]
    have hProduct : 0 <= ((n : Real) - 1) * ((n : Real) - 2) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [sq_nonneg t]
  have hInv : (Inv.inv (norm (s - (n : Complex)))) ^ (2 : Nat) <=
      9 * (Inv.inv (norm s)) ^ (2 : Nat) := by
    have h := one_div_le_one_div_of_le
      (by positivity : 0 < norm s ^ (2 : Nat) / 9)
      (by linarith : norm s ^ (2 : Nat) / 9 <= norm (s - (n : Complex)) ^ (2 : Nat))
    simpa only [inv_pow, one_div, inv_div, div_eq_mul_inv, mul_inv, inv_inv,
      one_mul, mul_one, mul_comm] using h
  have hRaw : norm (mellin (robinCutoffMellinTest n x) s) <=
      A * ((Inv.inv (norm s)) ^ (2 : Nat) +
        (Inv.inv (norm (s - (n : Complex)))) ^ (2 : Nat)) +
      B * (Inv.inv (norm (s - (n : Complex)))) ^ (2 : Nat) := by
    rw [mellin_robinCutoffMellinTest_eq_zeroKernel_div hx hsPos hsLt]
    simpa only [hsRe, A, B] using
      norm_robinZeroKernel_div_le_inverseSquares (by omega : 1 <= n) hsZero hx hsLt
  apply hRaw.trans
  have hAbs := add_le_add
    (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity :
      0 <= (Inv.inv (norm s)) ^ (2 : Nat) +
        (Inv.inv (norm (s - (n : Complex)))) ^ (2 : Nat)))
    (mul_le_mul_of_nonneg_right (le_abs_self B)
      (sq_nonneg (Inv.inv (norm (s - (n : Complex))))))
  have hTransport := mul_le_mul_of_nonneg_left hInv
    (add_nonneg (abs_nonneg A) (abs_nonneg B))
  change _ <= (10 * abs A + 9 * abs B) * (Inv.inv (norm s)) ^ (2 : Nat)
  nlinarith
theorem norm_paired_hadamard_atom_mul_le
    {C : Real} (hC : 0 <= C) {z rho : Complex} {t : Real}
    (hRho : rho.re = (1 / 2 : Real))
    (hz : norm z <= C *
      (Inv.inv (norm ((3 / 2 : Complex) + (t : Complex) * Complex.I))) ^ (2 : Nat)) :
    norm (z * (1 / ((3 / 2 : Complex) + (t : Complex) * Complex.I - rho) + 1 / rho)) <=
      2 * C * (Inv.inv (norm rho)) ^ (3 / 2 : Real) *
        ((Inv.inv (norm ((3 / 2 : Complex) + (t : Complex) * Complex.I))) ^ (3 / 2 : Real) +
         (Inv.inv (norm ((1 : Complex) + ((t - rho.im : Real) : Complex) * Complex.I))) ^
           (3 / 2 : Real)) := by
  let s : Complex := (3 / 2 : Complex) + (t : Complex) * Complex.I
  have hsRe : s.re = (3 / 2 : Real) := by simp [s]
  have hShift : s - rho =
      (1 : Complex) + ((t - rho.im : Real) : Complex) * Complex.I := by
    apply Complex.ext
    . simp [s, hRho]
      ring
    . simp [s]
  have hRhoZero : Not (rho = 0) := by
    intro h
    rw [h] at hRho
    norm_num at hRho
  have hsZero : Not (s = 0) := by
    intro h
    rw [h] at hsRe
    norm_num at hsRe
  have hSubZero : Not (s - rho = 0) := by
    intro h
    have hReal := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.zero_re, hsRe, hRho] at hReal
    norm_num at hReal
  have hR : 0 < norm rho := norm_pos_iff.mpr hRhoZero
  have ha : 0 < norm s := norm_pos_iff.mpr hsZero
  have hb : 0 < norm (s - rho) := norm_pos_iff.mpr hSubZero
  have hTriangle : norm rho <= norm s + norm (s - rho) := by
    calc
      norm rho = norm (s - (s - rho)) := by congr 1; ring
      _ <= norm s + norm (s - rho) := norm_sub_le _ _
  have hAtom : 1 / (s - rho) + 1 / rho = s / (rho * (s - rho)) := by
    field_simp
    ring
  change norm (z * (1 / (s - rho) + 1 / rho)) <= _
  change norm z <= C * (Inv.inv (norm s)) ^ (2 : Nat) at hz
  rw [norm_mul, hAtom, norm_div, norm_mul]
  calc
    norm z * (norm s / (norm rho * norm (s - rho))) <=
        (C * (Inv.inv (norm s)) ^ (2 : Nat)) *
          (norm s / (norm rho * norm (s - rho))) :=
      mul_le_mul_of_nonneg_right hz (by positivity)
    _ = C * (1 / (norm rho * norm s * norm (s - rho))) := by
      field_simp
    _ <= C * (2 * (Inv.inv (norm rho)) ^ (3 / 2 : Real) *
        ((Inv.inv (norm s)) ^ (3 / 2 : Real) +
          (Inv.inv (norm (s - rho))) ^ (3 / 2 : Real))) :=
      mul_le_mul_of_nonneg_left (inv_triple_product_le_three_halves hR ha hb hTriangle) hC
    _ = _ := by
      rw [hShift]
      ring
theorem integrable_paired_xi_atom
    {H : Real -> Complex} (hH : Integrable H) {rho : Complex}
    (hRho : rho.re = (1 / 2 : Real)) :
    Integrable (fun t : Real => H t *
      (1 / ((3 / 2 : Complex) + (t : Complex) * Complex.I - rho) + 1 / rho)) := by
  have hR : Integrable (fun t : Real =>
      H t / ((3 / 2 : Complex) + (t : Complex) * Complex.I - rho)) := by
    simpa using! integrable_vertical_resolvent hH
      (c := (3 / 2 : Real)) (by rw [hRho]; norm_num)
  apply (hR.add (hH.div_const rho)).congr
  filter_upwards with t
  simp only [Pi.add_apply]
  ring
/-- The complete Hadamard series has summable integrated norms against every
inverse-square safe-line test.  This is the absolute-interchange obligation. -/
theorem summable_integral_norm_paired_xi_atoms
    {H : Real -> Complex} (hH : Integrable H)
    {C : Real} (hC : 0 <= C)
    (hBound : forall t : Real, norm (H t) <=
      C * (Inv.inv (norm ((3 / 2 : Complex) + (t : Complex) * Complex.I))) ^ (2 : Nat)) :
    Summable (fun p : RiemannXiDivisorZeroIndex =>
      integral volume (fun t : Real => norm (H t *
        (1 / ((3 / 2 : Complex) + (t : Complex) * Complex.I - riemannXiDivisorZeroValue p) +
          1 / riemannXiDivisorZeroValue p)))) := by
  let K : Real -> Real -> Real := fun a t =>
    (Inv.inv (norm ((a : Complex) + (t : Complex) * Complex.I))) ^ (3 / 2 : Real)
  let F : RiemannXiDivisorZeroIndex -> Real -> Complex := fun p t => H t *
    (1 / ((3 / 2 : Complex) + (t : Complex) * Complex.I - riemannXiDivisorZeroValue p) +
      1 / riemannXiDivisorZeroValue p)
  have hKLeft : Integrable (K (3 / 2)) :=
    integrable_three_halves_verticalLine (by norm_num)
  have hKRight : Integrable (K 1) :=
    integrable_three_halves_verticalLine le_rfl
  have hF : forall p : RiemannXiDivisorZeroIndex, Integrable (F p) := by
    intro p
    exact integrable_paired_xi_atom hH
      (riemannXiDivisorZeroValue_re_eq_half_of_riemannHypothesis p)
  have hMajorIntegral : forall p : RiemannXiDivisorZeroIndex,
      integral volume (fun t : Real => norm (F p t)) <=
        (2 * C * (integral volume (K (3 / 2)) + integral volume (K 1))) *
          (Inv.inv (norm (riemannXiDivisorZeroValue p))) ^ (3 / 2 : Real) := by
    intro p
    let rho : Complex := riemannXiDivisorZeroValue p
    let W : Real := (Inv.inv (norm rho)) ^ (3 / 2 : Real)
    have hShiftInt : Integrable (fun t : Real => K 1 (t - rho.im)) :=
      hKRight.comp_sub_right rho.im
    have hMajorInt : Integrable (fun t : Real =>
        2 * C * W * (K (3 / 2) t + K 1 (t - rho.im))) :=
      (hKLeft.add hShiftInt).const_mul _
    calc
      integral volume (fun t : Real => norm (F p t)) <=
          integral volume (fun t : Real =>
            2 * C * W * (K (3 / 2) t + K 1 (t - rho.im))) := by
        apply integral_mono_ae (hF p).norm hMajorInt
        filter_upwards with t
        simpa [F, K, W, rho] using norm_paired_hadamard_atom_mul_le hC
          (riemannXiDivisorZeroValue_re_eq_half_of_riemannHypothesis p) (hBound t)
      _ = _ := by
        rw [integral_const_mul, integral_add hKLeft hShiftInt,
          integral_sub_right_eq_self]
        dsimp [W, rho]
        ring
  have hSum : Summable (fun p : RiemannXiDivisorZeroIndex =>
      (2 * C * (integral volume (K (3 / 2)) + integral volume (K 1))) *
        (Inv.inv (norm (riemannXiDivisorZeroValue p))) ^ (3 / 2 : Real)) :=
    D.s32.mul_left _
  exact Summable.of_nonneg_of_le
    (fun p => integral_nonneg (fun t => norm_nonneg (F p t))) hMajorIntegral hSum
/-- Fubini for the whole multiplicity-counted xi series, with absolute
integrated norms proved above. -/
theorem integral_tsum_paired_xi_atoms
    {H : Real -> Complex} (hH : Integrable H)
    {C : Real} (hC : 0 <= C)
    (hBound : forall t : Real, norm (H t) <=
      C * (Inv.inv (norm ((3 / 2 : Complex) + (t : Complex) * Complex.I))) ^ (2 : Nat)) :
    tsum (fun p : RiemannXiDivisorZeroIndex => integral volume (fun t : Real =>
        H t * (1 / ((3 / 2 : Complex) + (t : Complex) * Complex.I - riemannXiDivisorZeroValue p) +
          1 / riemannXiDivisorZeroValue p))) =
      integral volume (fun t : Real => tsum (fun p : RiemannXiDivisorZeroIndex =>
        H t * (1 / ((3 / 2 : Complex) + (t : Complex) * Complex.I - riemannXiDivisorZeroValue p) +
          1 / riemannXiDivisorZeroValue p))) := by
  have hSupport : Function.support (fun p : RiemannXiDivisorZeroIndex =>
      (Inv.inv (norm (riemannXiDivisorZeroValue p))) ^ (2 : Nat)) = Set.univ := by
    ext p
    simp only [Function.mem_support, mem_univ, iff_true]
    exact pow_ne_zero _ (inv_ne_zero (norm_ne_zero_iff.mpr
      (riemannXiDivisorZeroValue_ne_zero p)))
  have hCount := summable_riemannXiDivisorZero_norm_inv_sq.countable_support
  rw [hSupport] at hCount
  letI : Countable RiemannXiDivisorZeroIndex := Set.countable_univ_iff.mp hCount
  exact integral_tsum_of_summable_integral_norm
    (fun p => integrable_paired_xi_atom hH
      (riemannXiDivisorZeroValue_re_eq_half_of_riemannHypothesis p))
    (summable_integral_norm_paired_xi_atoms hH hC hBound)
/-- The integrated complete zero contribution is exactly Robin's absolutely
convergent kernel sum. -/
theorem robinCutoffMellin_complete_zero_pairing
    {n : Nat} (hn : 2 <= n) {x : Real} (hx : 1 < x) :
    (((1 / (2 * Real.pi) : Real) : Complex)) *
        integral volume (fun t : Real =>
          mellin (robinCutoffMellinTest n x) ((3 / 2 : Complex) + (t : Complex) * Complex.I) *
            tsum (fun p : RiemannXiDivisorZeroIndex =>
              1 / ((3 / 2 : Complex) + (t : Complex) * Complex.I - riemannXiDivisorZeroValue p) +
                1 / riemannXiDivisorZeroValue p)) =
      tsum (fun p : RiemannXiDivisorZeroIndex =>
        robinZeroKernel n (riemannXiDivisorZeroValue p) x / riemannXiDivisorZeroValue p) := by
  choose C hC hBound using exists_robinCutoffMellin_safeLine_majorant hn hx
  have hnOne : 1 <= n := by omega
  have hnReal : (2 : Real) <= n := by exact_mod_cast hn
  have hcLt : (3 / 2 : Real) < n := by linarith
  let H : Real -> Complex := fun t =>
    mellin (robinCutoffMellinTest n x) ((3 / 2 : Complex) + (t : Complex) * Complex.I)
  have hH : Integrable H := by
    simpa [H, Complex.VerticalIntegrable] using! verticalIntegrable_mellin_robinCutoffMellinTest hnOne hx
      (by norm_num : (0 : Real) < 3 / 2) hcLt
  have hSwap := integral_tsum_paired_xi_atoms hH hC hBound
  have hIntegral : integral volume (fun t : Real => H t *
      tsum (fun p : RiemannXiDivisorZeroIndex =>
        1 / ((3 / 2 : Complex) + (t : Complex) * Complex.I - riemannXiDivisorZeroValue p) +
          1 / riemannXiDivisorZeroValue p)) =
      tsum (fun p : RiemannXiDivisorZeroIndex => integral volume (fun t : Real =>
        H t * (1 / ((3 / 2 : Complex) + (t : Complex) * Complex.I - riemannXiDivisorZeroValue p) +
          1 / riemannXiDivisorZeroValue p))) := by
    rw [hSwap]
    apply integral_congr_ae
    filter_upwards with t
    rw [tsum_mul_left]
  change (((1 / (2 * Real.pi) : Real) : Complex)) *
    integral volume (fun t : Real => H t *
      tsum (fun p : RiemannXiDivisorZeroIndex =>
        1 / ((3 / 2 : Complex) + (t : Complex) * Complex.I - riemannXiDivisorZeroValue p) +
          1 / riemannXiDivisorZeroValue p)) = _
  rw [hIntegral, <- tsum_mul_left]
  apply tsum_congr
  intro p
  have hRe := riemannXiDivisorZeroValue_re_eq_half_of_riemannHypothesis p
  simpa [H] using! robinCutoffMellin_paired_zero_atom hnOne hx
    (by norm_num : (0 : Real) < 3 / 2) hcLt (riemannXiDivisorZeroValue_ne_zero p)
    (by rw [hRe]; norm_num : (riemannXiDivisorZeroValue p).re < (3 / 2 : Real))
end
end Robin1984
end
-- Module Robin1984.NicolasLandau.WeightedGammaPairing
section
namespace Robin1984
noncomputable section
variable [D : Premises]
open Complex MeasureTheory Set
theorem half_digamma_eq_trivial_zero_series
    {s : Complex} (hs : 1 < s.re) :
    (1 / 2 : Complex) * Complex.digamma (s / 2 + 1) =
      -(Real.eulerMascheroniConstant : Complex) / 2 +
        tsum (fun k : Nat =>
          1 / (2 * ((k : Complex) + 1)) - 1 / (s + 2 * ((k : Complex) + 1))) := by
  have hPole : forall k : Nat, Not (s / 2 + 1 = -(k : Complex)) := by
    intro k h
    have hRe := congrArg Complex.re h
    simp at hRe
    have hk : 0 <= (k : Real) := Nat.cast_nonneg k
    linarith
  rw [Complex.digamma_eq_tsum hPole, mul_add]
  have hConstant : (1 / 2 : Complex) * -(Real.eulerMascheroniConstant : Complex) =
      -(Real.eulerMascheroniConstant : Complex) / 2 := by ring
  rw [hConstant, <- tsum_mul_left]
  congr 1
  apply tsum_congr
  intro k
  have hk : Not ((k : Complex) + 1 = 0) := by
    intro h
    have hRe := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hRe
    have hkNonneg : 0 <= (k : Real) := Nat.cast_nonneg k
    linarith
  have hDen : Not (s + 2 * ((k : Complex) + 1) = 0) := by
    intro h
    have hRe := congrArg Complex.re h
    simp at hRe
    have hkNonneg : 0 <= (k : Real) := Nat.cast_nonneg k
    linarith
  rw [show (k : Complex) + (s / 2 + 1) =
    (s + 2 * ((k : Complex) + 1)) / 2 by ring]
  field_simp [hk, hDen]
/-- Absolute resolvent majorant before restricting the pole to a vertical
line or to the negative even integers. -/
theorem norm_regularized_resolvent_mul_le
    {s rho z : Complex} (hs : Not (s = 0)) (hRho : Not (rho = 0))
    (hSub : Not (s - rho = 0)) {C : Real} (hC : 0 <= C)
    (hz : norm z <= C * (Inv.inv (norm s)) ^ (2 : Nat)) :
    norm (z * (1 / (s - rho) + 1 / rho)) <=
      2 * C * (Inv.inv (norm rho)) ^ (3 / 2 : Real) *
        ((Inv.inv (norm s)) ^ (3 / 2 : Real) +
          (Inv.inv (norm (s - rho))) ^ (3 / 2 : Real)) := by
  have hR : 0 < norm rho := norm_pos_iff.mpr hRho
  have ha : 0 < norm s := norm_pos_iff.mpr hs
  have hb : 0 < norm (s - rho) := norm_pos_iff.mpr hSub
  have hTriangle : norm rho <= norm s + norm (s - rho) := by
    calc
      norm rho = norm (s - (s - rho)) := by congr 1; ring
      _ <= norm s + norm (s - rho) := norm_sub_le _ _
  have hAtom : 1 / (s - rho) + 1 / rho = s / (rho * (s - rho)) := by
    field_simp [hRho, hSub] <;> ring
  rw [norm_mul, hAtom, norm_div, norm_mul]
  calc
    norm z * (norm s / (norm rho * norm (s - rho))) <=
        (C * (Inv.inv (norm s)) ^ (2 : Nat)) *
          (norm s / (norm rho * norm (s - rho))) :=
      mul_le_mul_of_nonneg_right hz (by positivity)
    _ = C * (1 / (norm rho * norm s * norm (s - rho))) := by
      field_simp
    _ <= C * (2 * (Inv.inv (norm rho)) ^ (3 / 2 : Real) *
        ((Inv.inv (norm s)) ^ (3 / 2 : Real) +
          (Inv.inv (norm (s - rho))) ^ (3 / 2 : Real))) :=
      mul_le_mul_of_nonneg_left (inv_triple_product_le_three_halves hR ha hb hTriangle) hC
    _ = _ := by ring
/-- The gamma atoms have a summable uniform majorant; the constant is used
only for exchanging the integral and the series. -/
theorem norm_gamma_atom_mul_le
    {C : Real} (hC : 0 <= C) {z : Complex} {t : Real} (k : Nat)
    (hz : norm z <= C *
      (Inv.inv (norm ((3 / 2 : Complex) + (t : Complex) * Complex.I))) ^ (2 : Nat)) :
    norm (z * (1 / (2 * ((k : Complex) + 1)) -
      1 / ((3 / 2 : Complex) + (t : Complex) * Complex.I + 2 * ((k : Complex) + 1)))) <=
      4 * C * (Inv.inv ((k : Real) + 1)) ^ (3 / 2 : Real) *
        (Inv.inv (norm ((3 / 2 : Complex) + (t : Complex) * Complex.I))) ^ (3 / 2 : Real) := by
  let s : Complex := (3 / 2 : Complex) + (t : Complex) * Complex.I
  let u : Real := 2 * ((k : Real) + 1)
  let rho : Complex := -(u : Complex)
  have hk : 0 < (k : Real) + 1 := by positivity
  have hu : 0 < u := by dsimp [u]; positivity
  have huCast : (u : Complex) = 2 * ((k : Complex) + 1) := by
    dsimp [u]
    push_cast
    ring
  have hsRe : s.re = (3 / 2 : Real) := by simp [s]
  have hRhoRe : rho.re = -u := by simp [rho]
  have hsZero : Not (s = 0) := by
    intro h
    rw [h] at hsRe
    norm_num at hsRe
  have hRhoZero : Not (rho = 0) := by
    intro h
    rw [h] at hRhoRe
    simp at hRhoRe
    linarith
  have hSubZero : Not (s - rho = 0) := by
    intro h
    have hReal := congrArg Complex.re h
    simp only [Complex.sub_re, hsRe, hRhoRe, Complex.zero_re] at hReal
    linarith
  have hsNorm : 0 < norm s := norm_pos_iff.mpr hsZero
  have hRhoNorm : norm rho = u := by
    simp [rho, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
  have hNormLe : norm s <= norm (s - rho) := by
    have hSquare : norm s ^ (2 : Nat) <= norm (s - rho) ^ (2 : Nat) := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, hsRe, hRhoRe]
      have hRhoIm : rho.im = 0 := by simp [rho]
      rw [hRhoIm]
      nlinarith
    nlinarith [norm_nonneg s, norm_nonneg (s - rho)]
  have hInvB : Inv.inv (norm (s - rho)) <= Inv.inv (norm s) := by
    simpa only [one_div] using one_div_le_one_div_of_le hsNorm hNormLe
  have hWeightB : (Inv.inv (norm (s - rho))) ^ (3 / 2 : Real) <=
      (Inv.inv (norm s)) ^ (3 / 2 : Real) :=
    Real.rpow_le_rpow (by positivity) hInvB (by norm_num)
  have hInvU : Inv.inv u <= Inv.inv ((k : Real) + 1) := by
    have hku : (k : Real) + 1 <= u := by dsimp [u]; linarith
    simpa only [one_div] using one_div_le_one_div_of_le hk hku
  have hWeightU : (Inv.inv u) ^ (3 / 2 : Real) <=
      (Inv.inv ((k : Real) + 1)) ^ (3 / 2 : Real) :=
    Real.rpow_le_rpow (by positivity) hInvU (by norm_num)
  have hAtom : z * (1 / (u : Complex) - 1 / (s + (u : Complex))) =
      -(z * (1 / (s - rho) + 1 / rho)) := by
    dsimp [rho]
    simp only [sub_neg_eq_add, div_neg]
    ring
  rw [<- huCast]
  change norm (z * (1 / (u : Complex) - 1 / (s + (u : Complex)))) <= _
  rw [hAtom, norm_neg]
  have hGeneric := norm_regularized_resolvent_mul_le hsZero hRhoZero hSubZero hC hz
  rw [hRhoNorm] at hGeneric
  apply hGeneric.trans
  calc
    2 * C * (Inv.inv u) ^ (3 / 2 : Real) *
        ((Inv.inv (norm s)) ^ (3 / 2 : Real) +
          (Inv.inv (norm (s - rho))) ^ (3 / 2 : Real)) <=
      2 * C * (Inv.inv ((k : Real) + 1)) ^ (3 / 2 : Real) *
        ((Inv.inv (norm s)) ^ (3 / 2 : Real) +
          (Inv.inv (norm s)) ^ (3 / 2 : Real)) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hWeightU (by positivity))
        (add_le_add le_rfl hWeightB) (by positivity) (by positivity)
    _ = _ := by ring
theorem integrable_gamma_atom
    {H : Real -> Complex} (hH : Integrable H) (k : Nat) :
    Integrable (fun t : Real => H t *
      (1 / (2 * ((k : Complex) + 1)) -
        1 / ((3 / 2 : Complex) + (t : Complex) * Complex.I + 2 * ((k : Complex) + 1)))) := by
  have hRho : (-(2 * ((k : Complex) + 1))).re < (3 / 2 : Real) := by
    simp
    have hk : 0 <= (k : Real) := Nat.cast_nonneg k
    linarith
  have hR : Integrable (fun t : Real =>
      H t / ((3 / 2 : Complex) + (t : Complex) * Complex.I + 2 * ((k : Complex) + 1))) := by
    simpa using! integrable_vertical_resolvent hH (c := (3 / 2 : Real)) hRho
  apply ((hH.div_const (2 * ((k : Complex) + 1))).sub hR).congr
  filter_upwards with t
  simp only [Pi.sub_apply]
  ring
theorem summable_integral_norm_gamma_atoms
    {H : Real -> Complex} (hH : Integrable H) {C : Real} (hC : 0 <= C)
    (hBound : forall t : Real, norm (H t) <=
      C * (Inv.inv (norm ((3 / 2 : Complex) + (t : Complex) * Complex.I))) ^ (2 : Nat)) :
    Summable (fun k : Nat => integral volume (fun t : Real => norm (H t *
      (1 / (2 * ((k : Complex) + 1)) -
        1 / ((3 / 2 : Complex) + (t : Complex) * Complex.I + 2 * ((k : Complex) + 1)))))) := by
  let K : Real -> Real := fun t =>
    (Inv.inv (norm ((3 / 2 : Complex) + (t : Complex) * Complex.I))) ^ (3 / 2 : Real)
  let W : Nat -> Real := fun k => (Inv.inv ((k : Real) + 1)) ^ (3 / 2 : Real)
  let F : Nat -> Real -> Complex := fun k t => H t *
    (1 / (2 * ((k : Complex) + 1)) -
      1 / ((3 / 2 : Complex) + (t : Complex) * Complex.I + 2 * ((k : Complex) + 1)))
  have hK : Integrable K := by
    simpa [K] using! integrable_three_halves_verticalLine (by norm_num : (1 : Real) <= 3 / 2)
  have hW : Summable W := by
    have h := (Real.summable_one_div_nat_add_rpow 1 (3 / 2)).mpr (by norm_num)
    apply h.congr
    intro k
    dsimp [W]
    rw [abs_of_pos (by positivity : (0 : Real) < k + 1), one_div,
      Real.inv_rpow (by positivity)]
  have hMajor : forall k : Nat, integral volume (fun t : Real => norm (F k t)) <=
      (4 * C * integral volume K) * W k := by
    intro k
    have hF : Integrable (F k) := integrable_gamma_atom hH k
    have hM : Integrable (fun t : Real => 4 * C * W k * K t) := hK.const_mul _
    calc
      integral volume (fun t : Real => norm (F k t)) <=
          integral volume (fun t : Real => 4 * C * W k * K t) := by
        apply integral_mono_ae hF.norm hM
        filter_upwards with t
        exact norm_gamma_atom_mul_le hC k (hBound t)
      _ = _ := by rw [integral_const_mul]; ring
  exact Summable.of_nonneg_of_le
    (fun k => integral_nonneg (fun t => norm_nonneg (F k t))) hMajor (hW.mul_left _)
theorem integral_tsum_gamma_atoms
    {H : Real -> Complex} (hH : Integrable H) {C : Real} (hC : 0 <= C)
    (hBound : forall t : Real, norm (H t) <=
      C * (Inv.inv (norm ((3 / 2 : Complex) + (t : Complex) * Complex.I))) ^ (2 : Nat)) :
    tsum (fun k : Nat => integral volume (fun t : Real => H t *
        (1 / (2 * ((k : Complex) + 1)) -
          1 / ((3 / 2 : Complex) + (t : Complex) * Complex.I + 2 * ((k : Complex) + 1))))) =
      integral volume (fun t : Real => tsum (fun k : Nat => H t *
        (1 / (2 * ((k : Complex) + 1)) -
          1 / ((3 / 2 : Complex) + (t : Complex) * Complex.I + 2 * ((k : Complex) + 1))))) :=
  integral_tsum_of_summable_integral_norm (integrable_gamma_atom hH)
    (summable_integral_norm_gamma_atoms hH hC hBound)
/-- Summable integrated norms also establish integrability of the sum itself,
which is needed when splitting the complete zeta identity into its terms. -/
theorem integrable_complex_series_of_integral_norm
    {Iota : Type*} [Countable Iota] {mu : Measure Real} {F : Iota -> Real -> Complex}
    (hF : forall i : Iota, Integrable (F i) mu)
    (hSum : Summable (fun i : Iota => integral mu (fun t : Real => norm (F i t)))) :
    Integrable (fun t : Real => tsum (fun i : Iota => F i t)) mu := by
  have hMeas : AEStronglyMeasurable (fun t : Real => tsum (fun i : Iota => F i t)) mu :=
    (AEMeasurable.tsum (fun i => (hF i).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
  refine And.intro hMeas ?_
  rw [hasFiniteIntegral_iff_enorm]
  calc
    lintegral mu (fun t : Real => enorm (tsum (fun i : Iota => F i t))) <=
        lintegral mu (fun t : Real => tsum (fun i : Iota => enorm (F i t))) :=
      lintegral_mono (fun _ => enorm_tsum_le_tsum_enorm)
    _ = tsum (fun i : Iota => lintegral mu (fun t : Real => enorm (F i t))) :=
      lintegral_tsum (fun i => (hF i).aestronglyMeasurable.enorm)
    _ = tsum (fun i : Iota => ENNReal.ofReal (integral mu (fun t : Real => norm (F i t)))) := by
      apply tsum_congr
      intro i
      exact (ofReal_integral_norm_eq_lintegral_enorm (hF i)).symm
    _ < Top.top := hSum.tsum_ofReal_lt_top
theorem robinCutoffMellin_gamma_atom_pairing
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 1 < x)
    {c : Real} (hcPos : 0 < c) (hcLt : c < n) (k : Nat) :
    (((1 / (2 * Real.pi) : Real) : Complex)) *
        integral volume (fun t : Real =>
          mellin (robinCutoffMellinTest n x) ((c : Complex) + (t : Complex) * Complex.I) *
            (1 / (2 * ((k : Complex) + 1)) -
              1 / ((c : Complex) + (t : Complex) * Complex.I + 2 * ((k : Complex) + 1)))) =
      robinZeroKernel n (-(2 * ((k : Complex) + 1))) x / (2 * ((k : Complex) + 1)) := by
  let rho : Complex := -(2 * ((k : Complex) + 1))
  have hRhoZero : Not (rho = 0) := by
    intro h
    have hRe := congrArg Complex.re h
    simp [rho] at hRe
    have hk : 0 <= (k : Real) := Nat.cast_nonneg k
    linarith
  have hRho : rho.re < c := by
    simp [rho]
    have hk : 0 <= (k : Real) := Nat.cast_nonneg k
    linarith
  have hPair := robinCutoffMellin_paired_zero_atom hn hx hcPos hcLt hRhoZero hRho
  have hFunction : (fun t : Real =>
      mellin (robinCutoffMellinTest n x) ((c : Complex) + (t : Complex) * Complex.I) *
        (1 / (2 * ((k : Complex) + 1)) -
          1 / ((c : Complex) + (t : Complex) * Complex.I + 2 * ((k : Complex) + 1)))) =
      (fun t : Real => -(mellin (robinCutoffMellinTest n x)
        ((c : Complex) + (t : Complex) * Complex.I) *
          (1 / ((c : Complex) + (t : Complex) * Complex.I - rho) + 1 / rho))) := by
    funext t
    dsimp [rho]
    simp only [sub_neg_eq_add, div_neg]
    ring
  rw [hFunction, integral_neg, mul_neg, hPair]
  simp only [rho, div_neg, neg_neg]
theorem integrable_shifted_gamma_test
    {H : Real -> Complex} (hH : Integrable H) {C : Real} (hC : 0 <= C)
    (hBound : forall t : Real, norm (H t) <=
      C * (Inv.inv (norm ((3 / 2 : Complex) + (t : Complex) * Complex.I))) ^ (2 : Nat)) :
    Integrable (fun t : Real => H t *
      ((1 / 2 : Complex) * Complex.digamma
        (((3 / 2 : Complex) + (t : Complex) * Complex.I) / 2 + 1) +
          (Real.eulerMascheroniConstant : Complex) / 2)) := by
  have hInt := integrable_complex_series_of_integral_norm
    (integrable_gamma_atom hH) (summable_integral_norm_gamma_atoms hH hC hBound)
  apply hInt.congr
  filter_upwards with t
  rw [tsum_mul_left, half_digamma_eq_trivial_zero_series (by simp; norm_num)]
  ring
/-- Evaluation of the complete archimedean series against the cutoff test.
The Euler constant is retained explicitly until the pole and xi constants
are combined in the complete weighted formula. -/
theorem robinCutoffMellin_complete_gamma_pairing
    {n : Nat} (hn : 2 <= n) {x : Real} (hx : 1 < x) :
    (((1 / (2 * Real.pi) : Real) : Complex)) *
        integral volume (fun t : Real =>
          mellin (robinCutoffMellinTest n x) ((3 / 2 : Complex) + (t : Complex) * Complex.I) *
            ((1 / 2 : Complex) * Complex.digamma
              (((3 / 2 : Complex) + (t : Complex) * Complex.I) / 2 + 1) +
                (Real.eulerMascheroniConstant : Complex) / 2)) =
      tsum (fun k : Nat =>
        robinZeroKernel n (-(2 * ((k : Complex) + 1))) x / (2 * ((k : Complex) + 1))) := by
  choose C hC hBound using exists_robinCutoffMellin_safeLine_majorant hn hx
  have hnOne : 1 <= n := by omega
  have hnReal : (2 : Real) <= n := by exact_mod_cast hn
  have hcLt : (3 / 2 : Real) < n := by linarith
  let H : Real -> Complex := fun t =>
    mellin (robinCutoffMellinTest n x) ((3 / 2 : Complex) + (t : Complex) * Complex.I)
  have hH : Integrable H := by
    simpa [H, Complex.VerticalIntegrable] using! verticalIntegrable_mellin_robinCutoffMellinTest
      hnOne hx (by norm_num : (0 : Real) < 3 / 2) hcLt
  have hSwap := integral_tsum_gamma_atoms hH hC hBound
  have hIntegral : integral volume (fun t : Real => H t *
      ((1 / 2 : Complex) * Complex.digamma
        (((3 / 2 : Complex) + (t : Complex) * Complex.I) / 2 + 1) +
          (Real.eulerMascheroniConstant : Complex) / 2)) =
      tsum (fun k : Nat => integral volume (fun t : Real => H t *
        (1 / (2 * ((k : Complex) + 1)) -
          1 / ((3 / 2 : Complex) + (t : Complex) * Complex.I + 2 * ((k : Complex) + 1))))) := by
    rw [hSwap]
    apply integral_congr_ae
    filter_upwards with t
    rw [tsum_mul_left, half_digamma_eq_trivial_zero_series (by simp; norm_num)]
    ring
  change (((1 / (2 * Real.pi) : Real) : Complex)) *
    integral volume (fun t : Real => H t *
      ((1 / 2 : Complex) * Complex.digamma
        (((3 / 2 : Complex) + (t : Complex) * Complex.I) / 2 + 1) +
          (Real.eulerMascheroniConstant : Complex) / 2)) = _
  rw [hIntegral, <- tsum_mul_left]
  apply tsum_congr
  intro k
  simpa [H] using! robinCutoffMellin_gamma_atom_pairing hnOne hx
    (by norm_num : (0 : Real) < 3 / 2) hcLt k
end
end Robin1984
end
-- Module Robin1984.NicolasLandau.WeightedExplicitFormula
section
namespace Robin1984
noncomputable section
variable [D : Premises]
open Complex MeasureTheory Set
theorem robin_weighted_explicit_constant :
    -D.c - (1 / 2 : Complex) * (Real.log Real.pi : Complex) -
      (Real.eulerMascheroniConstant : Complex) / 2 - 1 =
        -(Real.log (2 * Real.pi) : Complex) := by
  have hLogs : Real.log (4 * Real.pi) + Real.log Real.pi =
      2 * Real.log (2 * Real.pi) := by
    rw [Real.log_mul (by norm_num : Not ((4 : Real) = 0)) Real.pi_ne_zero,
      Real.log_mul (by norm_num : Not ((2 : Real) = 0)) Real.pi_ne_zero]
    have hFour : Real.log (4 : Real) = Real.log 2 + Real.log 2 := by
      rw [show (4 : Real) = 2 * 2 by norm_num,
        Real.log_mul (by norm_num : Not ((2 : Real) = 0)) (by norm_num : Not ((2 : Real) = 0))]
    rw [hFour]
    ring
  have hLogsC := congrArg Complex.ofReal hLogs
  push_cast at hLogsC
  have hXi := D.hc
  linear_combination (1 / 2 : Complex) * hXi - (1 / 2 : Complex) * hLogsC
theorem countable_robinXiDivisorZeroIndex : Countable RiemannXiDivisorZeroIndex := by
  have hSupport : Function.support (fun p : RiemannXiDivisorZeroIndex =>
      (Inv.inv (norm (riemannXiDivisorZeroValue p))) ^ (2 : Nat)) = Set.univ := by
    ext p
    simp only [Function.mem_support, mem_univ, iff_true]
    exact pow_ne_zero _ (inv_ne_zero (norm_ne_zero_iff.mpr
      (riemannXiDivisorZeroValue_ne_zero p)))
  have hCount := summable_riemannXiDivisorZero_norm_inv_sq.countable_support
  rw [hSupport] at hCount
  exact Set.countable_univ_iff.mp hCount
theorem integrable_complete_xi_test
    {H : Real -> Complex} (hH : Integrable H)
    {C : Real} (hC : 0 <= C)
    (hBound : forall t : Real, norm (H t) <=
      C * (Inv.inv (norm ((3 / 2 : Complex) + (t : Complex) * Complex.I))) ^ (2 : Nat)) :
    Integrable (fun t : Real => H t *
      tsum (fun p : RiemannXiDivisorZeroIndex =>
        1 / ((3 / 2 : Complex) + (t : Complex) * Complex.I - riemannXiDivisorZeroValue p) +
          1 / riemannXiDivisorZeroValue p)) := by
  letI := countable_robinXiDivisorZeroIndex
  have hInt := integrable_complex_series_of_integral_norm
    (fun p => integrable_paired_xi_atom hH
      (riemannXiDivisorZeroValue_re_eq_half_of_riemannHypothesis p))
    (summable_integral_norm_paired_xi_atoms hH hC hBound)
  apply hInt.congr
  filter_upwards with t
  rw [tsum_mul_left]
/-- The exact arithmetic weighted explicit formula, retaining every zero
with analytic multiplicity and every negative-even gamma term. -/
theorem robinPrimePowerSum_eq_weighted_explicit_series
    {n : Nat} (hn : 2 <= n) {x : Real} (hx : 1 < x) :
    tsum (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex) *
      robinCutoffMellinTest n x (m : Real)) =
      robinZeroKernel n 1 x -
        tsum (fun p : RiemannXiDivisorZeroIndex =>
          robinZeroKernel n (riemannXiDivisorZeroValue p) x / riemannXiDivisorZeroValue p) -
        (Real.log (2 * Real.pi) : Complex) * robinCutoffMellinTest n x 1 +
        tsum (fun k : Nat =>
          robinZeroKernel n (-(2 * ((k : Complex) + 1))) x / (2 * ((k : Complex) + 1))) := by
  choose C hC hBound using exists_robinCutoffMellin_safeLine_majorant hn hx
  have hnOne : 1 <= n := by omega
  have hnReal : (2 : Real) <= n := by exact_mod_cast hn
  have hcPos : (0 : Real) < 3 / 2 := by norm_num
  have hc : (1 : Real) < 3 / 2 := by norm_num
  have hcLt : (3 / 2 : Real) < n := by linarith
  let K : Complex := (((1 / (2 * Real.pi) : Real) : Complex))
  let H : Real -> Complex := fun t =>
    mellin (robinCutoffMellinTest n x) ((3 / 2 : Complex) + (t : Complex) * Complex.I)
  let C0 : Complex := -D.c -
    (1 / 2 : Complex) * (Real.log Real.pi : Complex) -
      (Real.eulerMascheroniConstant : Complex) / 2
  let Z : Real -> Complex := fun t => H t *
    tsum (fun p : RiemannXiDivisorZeroIndex =>
      1 / ((3 / 2 : Complex) + (t : Complex) * Complex.I - riemannXiDivisorZeroValue p) +
        1 / riemannXiDivisorZeroValue p)
  let B : Real -> Complex := fun t =>
    H t / ((3 / 2 : Complex) + (t : Complex) * Complex.I - 1)
  let G : Real -> Complex := fun t => H t *
    ((1 / 2 : Complex) * Complex.digamma
      (((3 / 2 : Complex) + (t : Complex) * Complex.I) / 2 + 1) +
        (Real.eulerMascheroniConstant : Complex) / 2)
  have hH : Integrable H := by
    simpa [H, Complex.VerticalIntegrable] using! verticalIntegrable_mellin_robinCutoffMellinTest
      hnOne hx hcPos hcLt
  have hZ : Integrable Z := integrable_complete_xi_test hH hC hBound
  have hB : Integrable B := by
    simpa [B] using! integrable_vertical_resolvent hH
      (c := (3 / 2 : Real)) (rho := 1) (by norm_num)
  have hG : Integrable G := integrable_shifted_gamma_test hH hC hBound
  have hConst : Integrable (fun t : Real => C0 * H t) := hH.const_mul C0
  have hSource : forall t : Real,
      (-deriv riemannZeta ((3 / 2 : Complex) + (t : Complex) * Complex.I) /
        riemannZeta ((3 / 2 : Complex) + (t : Complex) * Complex.I)) * H t =
        C0 * H t - Z t + B t + G t := by
    intro t
    rw [D.ex _ (by simp; norm_num)]
    dsimp only [C0, Z, B, G]
    ring
  have hArithmetic : tsum (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex) *
      robinCutoffMellinTest n x (m : Real)) =
      K * integral volume (fun t : Real =>
        (-deriv riemannZeta ((3 / 2 : Complex) + (t : Complex) * Complex.I) /
          riemannZeta ((3 / 2 : Complex) + (t : Complex) * Complex.I)) * H t) := by
    simpa [K, H] using! robinPrimePowerSum_eq_safeLineIntegral hnOne hx hc hcLt
  have hIntegral : integral volume (fun t : Real =>
      (-deriv riemannZeta ((3 / 2 : Complex) + (t : Complex) * Complex.I) /
        riemannZeta ((3 / 2 : Complex) + (t : Complex) * Complex.I)) * H t) =
      C0 * integral volume H - integral volume Z + integral volume B + integral volume G := by
    calc
      integral volume (fun t : Real =>
          (-deriv riemannZeta ((3 / 2 : Complex) + (t : Complex) * Complex.I) /
            riemannZeta ((3 / 2 : Complex) + (t : Complex) * Complex.I)) * H t) =
          integral volume (fun t : Real => C0 * H t - Z t + B t + G t) :=
        integral_congr_ae (Filter.Eventually.of_forall hSource)
      _ = _ := by
        have hAdd := integral_add ((hConst.sub hZ).add hB) hG
        have hMid := integral_add (hConst.sub hZ) hB
        have hSub := integral_sub hConst hZ
        simp only [Pi.add_apply, Pi.sub_apply] at hAdd hMid hSub
        rw [hAdd, hMid, hSub, integral_const_mul]
  have hAtOne : K * integral volume H = robinCutoffMellinTest n x 1 := by
    have h := mellinInv_mellin_robinCutoffMellinTest hnOne hx hcPos hcLt Real.zero_lt_one
    simpa [mellinInv, RCLike.real_smul_eq_coe_mul, smul_eq_mul, H, K] using! h
  have hZeros : K * integral volume Z =
      tsum (fun p : RiemannXiDivisorZeroIndex =>
        robinZeroKernel n (riemannXiDivisorZeroValue p) x / riemannXiDivisorZeroValue p) := by
    simpa [K, Z, H] using! robinCutoffMellin_complete_zero_pairing hn hx
  have hGamma : K * integral volume G =
      tsum (fun k : Nat =>
        robinZeroKernel n (-(2 * ((k : Complex) + 1))) x / (2 * ((k : Complex) + 1))) := by
    simpa [K, G, H] using! robinCutoffMellin_complete_gamma_pairing hn hx
  have hPole : K * integral volume B = robinZeroKernel n 1 x - robinCutoffMellinTest n x 1 := by
    have h := robinCutoffMellin_resolvent_pairing hnOne hx hcPos hcLt
      (rho := 1) (by norm_num)
    rw [robinCutoffMellinTest_power_tail_eq hx (by norm_num : Not ((1 : Complex) = 0))
      (by simp; linarith : (1 : Complex).re < (n : Real))] at h
    simpa [K, B, H] using! h
  have hC0 : C0 - 1 = -(Real.log (2 * Real.pi) : Complex) := robin_weighted_explicit_constant
  rw [hArithmetic, hIntegral]
  have hAlgebra : K * (C0 * integral volume H - integral volume Z +
      integral volume B + integral volume G) =
      C0 * (K * integral volume H) - K * integral volume Z +
        K * integral volume B + K * integral volume G := by ring
  rw [hAlgebra, hAtOne, hZeros, hPole, hGamma]
  linear_combination robinCutoffMellinTest n x 1 * hC0
end
end Robin1984
end
-- Module Robin1984.NicolasLandau.WeightedPsiIntegral
section
namespace Robin1984
noncomputable section
variable [D : Premises]
open Complex MeasureTheory Set
theorem norm_robinCutoffMellinTest_le
    (n : Nat) {x y : Real} (hx : 1 < x) (hy : 0 < y) :
    norm (robinCutoffMellinTest n x y) <=
      Inv.inv (Real.log x) * y ^ (-(n : Real)) := by
  have hNorm : forall r : Real, 1 < r ->
      norm ((r : Complex)^(-(n : Complex)) *
        (((Inv.inv (Real.log r) : Real) : Complex))) =
      r ^ (-(n : Real)) * Inv.inv (Real.log r) := by
    intro r hr
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans Real.zero_lt_one hr),
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.log_pos hr))]
    simp
  by_cases hxy : y <= x
  . simp only [robinCutoffMellinTest, if_pos hxy]
    rw [hNorm x hx]
    have hPow : x ^ (-(n : Real)) <= y ^ (-(n : Real)) :=
      Real.rpow_le_rpow_of_nonpos hy hxy (neg_nonpos.mpr (Nat.cast_nonneg n))
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_right hPow (inv_nonneg.mpr (Real.log_pos hx).le)
  . have hyOne : 1 < y := lt_trans hx (lt_of_not_ge hxy)
    simp only [robinCutoffMellinTest, if_neg hxy]
    rw [hNorm y hyOne]
    have hLog : Real.log x <= Real.log y :=
      (Real.log_le_log_iff (lt_trans Real.zero_lt_one hx) hy).mpr (le_of_not_ge hxy)
    have hInv : Inv.inv (Real.log y) <= Inv.inv (Real.log x) := by
      simpa only [one_div] using one_div_le_one_div_of_le (Real.log_pos hx) hLog
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left hInv (Real.rpow_nonneg hy.le _)
/-- Absolute convergence of the prime-power cutoff sum follows from the
ordinary von Mangoldt Dirichlet series, including both sides of the cutoff. -/
theorem summable_robinPrimePowerCutoff
    {n : Nat} (hn : 2 <= n) {x : Real} (hx : 1 < x) :
    Summable (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex) *
      robinCutoffMellinTest n x (m : Real)) := by
  have hnReal : (2 : Real) <= n := by exact_mod_cast hn
  have hnRe : 1 < (n : Complex).re := by simp; linarith
  have hMajor := (robin_summable_vonMangoldt_cpow hnRe).norm.mul_left (Inv.inv (Real.log x))
  apply hMajor.of_norm_bounded
  intro m
  by_cases hm : m = 0
  . simp [hm]
  . have hmPos : 0 < (m : Real) := by exact_mod_cast Nat.pos_of_ne_zero hm
    rw [norm_mul]
    calc
      norm (ArithmeticFunction.vonMangoldt m : Complex) * norm (robinCutoffMellinTest n x m) <=
          norm (ArithmeticFunction.vonMangoldt m : Complex) *
            (Inv.inv (Real.log x) * (m : Real) ^ (-(n : Real))) :=
        mul_le_mul_of_nonneg_left (norm_robinCutoffMellinTest_le n hx hmPos) (norm_nonneg _)
      _ = Inv.inv (Real.log x) *
          norm ((ArithmeticFunction.vonMangoldt m : Complex) / (m : Complex) ^ (n : Complex)) := by
        rw [norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hm)]
        simp only [Complex.natCast_re]
        rw [Real.rpow_neg hmPos.le]
        ring
def robinPrimePowerIndicator (n m : Nat) (t : Real) : Real :=
  (Ici (m : Real)).indicator
    (fun u : Real => ArithmeticFunction.vonMangoldt m * robinRealWeight n u) t
theorem robinPrimePowerIndicator_nonneg
    {n m : Nat} {t : Real} (ht : 1 < t) :
    0 <= robinPrimePowerIndicator n m t := by
  unfold robinPrimePowerIndicator
  by_cases hm : (m : Real) <= t
  . rw [Set.indicator_of_mem (s := Ici (m : Real)) hm]
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (robinRealWeight_nonneg ht)
  . rw [Set.indicator_of_notMem (s := Ici (m : Real)) hm]
theorem integrableOn_robinPrimePowerIndicator
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 1 < x) (m : Nat) :
    IntegrableOn (robinPrimePowerIndicator n m) (Ioi x) := by
  exact ((integrableOn_robinRealWeight hn hx).const_mul (ArithmeticFunction.vonMangoldt m)).indicator
    measurableSet_Ici
theorem complex_integral_robinRealWeight
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 1 < x) :
    ((integral (volume.restrict (Ioi x)) (robinRealWeight n) : Real) : Complex) =
      (x : Complex) ^ (-(n : Complex)) * (((Inv.inv (Real.log x) : Real) : Complex)) := by
  rw [integral_robinRealWeight hn hx, Complex.ofReal_mul,
    Complex.ofReal_cpow (lt_trans Real.zero_lt_one hx).le]
  simp
/-- One prime-power contribution is exactly the integral of its surviving
step against Robin's weight. -/
theorem integral_robinPrimePowerIndicator
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 1 < x) (m : Nat) :
    integral (volume.restrict (Ioi x))
        (fun t : Real => (robinPrimePowerIndicator n m t : Complex)) =
      (ArithmeticFunction.vonMangoldt m : Complex) * robinCutoffMellinTest n x (m : Real) := by
  rw [integral_complex_ofReal]
  by_cases hm : (m : Real) <= x
  . have hIntegral : integral (volume.restrict (Ioi x)) (robinPrimePowerIndicator n m) =
        ArithmeticFunction.vonMangoldt m *
          integral (volume.restrict (Ioi x)) (robinRealWeight n) := by
      calc
        integral (volume.restrict (Ioi x)) (robinPrimePowerIndicator n m) =
            integral (volume.restrict (Ioi x)) (fun t : Real =>
              ArithmeticFunction.vonMangoldt m * robinRealWeight n t) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro t ht
          exact Set.indicator_of_mem (s := Ici (m : Real)) (le_trans hm (le_of_lt ht)) _
        _ = _ := integral_const_mul _ _
    rw [hIntegral, Complex.ofReal_mul, complex_integral_robinRealWeight hn hx]
    simp only [robinCutoffMellinTest, if_pos hm]
  . have hmGt : x < (m : Real) := lt_of_not_ge hm
    have hmOne : 1 < (m : Real) := lt_trans hx hmGt
    have hSet : Set.inter (Ioi x) (Ici (m : Real)) = Ici (m : Real) := by
      apply inter_eq_right.mpr
      intro t ht
      exact lt_of_lt_of_le hmGt ht
    have hIntegral : integral (volume.restrict (Ioi x)) (robinPrimePowerIndicator n m) =
        ArithmeticFunction.vonMangoldt m *
          integral (volume.restrict (Ioi (m : Real))) (robinRealWeight n) := by
      unfold robinPrimePowerIndicator
      rw [setIntegral_indicator measurableSet_Ici]
      change integral (volume.restrict (Set.inter (Ioi x) (Ici (m : Real))))
        (fun t : Real => ArithmeticFunction.vonMangoldt m * robinRealWeight n t) = _
      rw [hSet, integral_Ici_eq_integral_Ioi, integral_const_mul]
    rw [hIntegral, Complex.ofReal_mul, complex_integral_robinRealWeight hn hmOne]
    simp only [robinCutoffMellinTest, if_neg hm]
theorem summable_integral_norm_robinPrimePowerIndicators
    {n : Nat} (hn : 2 <= n) {x : Real} (hx : 1 < x) :
    Summable (fun m : Nat => integral (volume.restrict (Ioi x))
      (fun t : Real => norm (robinPrimePowerIndicator n m t : Complex))) := by
  have hnOne : 1 <= n := by omega
  have hMajor := (summable_robinPrimePowerCutoff hn hx).norm
  apply Summable.of_nonneg_of_le
    (fun m => integral_nonneg (fun t => norm_nonneg (robinPrimePowerIndicator n m t : Complex)))
    (fun m => ?_) hMajor
  have hReal := integrableOn_robinPrimePowerIndicator hnOne hx m
  have hComplex : IntegrableOn
      (fun t : Real => (robinPrimePowerIndicator n m t : Complex)) (Ioi x) := hReal.ofReal
  calc
    integral (volume.restrict (Ioi x)) (fun t : Real => norm (robinPrimePowerIndicator n m t : Complex)) =
        integral (volume.restrict (Ioi x)) (robinPrimePowerIndicator n m) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (robinPrimePowerIndicator_nonneg (lt_trans hx ht))]
    _ = (integral (volume.restrict (Ioi x))
        (fun t : Real => (robinPrimePowerIndicator n m t : Complex))).re := by
      rw [integral_complex_ofReal, Complex.ofReal_re]
    _ = ((ArithmeticFunction.vonMangoldt m : Complex) *
        robinCutoffMellinTest n x (m : Real)).re := by
      rw [integral_robinPrimePowerIndicator hnOne hx]
    _ <= norm ((ArithmeticFunction.vonMangoldt m : Complex) *
        robinCutoffMellinTest n x (m : Real)) :=
      (le_abs_self _).trans (Complex.abs_re_le_norm _)
theorem tsum_robinPrimePowerIndicators
    (n : Nat) {t : Real} (ht : 0 <= t) :
    tsum (fun m : Nat => (robinPrimePowerIndicator n m t : Complex)) =
      (Chebyshev.psi t : Complex) * (robinRealWeight n t : Complex) := by
  have hSupport : forall m : Nat, Not (Membership.mem (Finset.Icc 0 (Nat.floor t)) m) ->
      (robinPrimePowerIndicator n m t : Complex) = 0 := by
    intro m hm
    have hmFloor : Not (m <= Nat.floor t) := by
      intro hmLe
      exact hm (Finset.mem_Icc.mpr (And.intro (Nat.zero_le m) hmLe))
    have hmT : Not ((m : Real) <= t) := by
      intro hmLe
      exact hmFloor ((Nat.le_floor_iff ht).mpr hmLe)
    simp only [robinPrimePowerIndicator,
      Set.indicator_of_notMem (s := Ici (m : Real)) hmT, Complex.ofReal_zero]
  rw [tsum_eq_sum hSupport]
  calc
    Finset.sum (Finset.Icc 0 (Nat.floor t)) (fun m : Nat =>
        (robinPrimePowerIndicator n m t : Complex)) =
      Finset.sum (Finset.Icc 0 (Nat.floor t)) (fun m : Nat =>
        (ArithmeticFunction.vonMangoldt m : Complex) * (robinRealWeight n t : Complex)) := by
      apply Finset.sum_congr rfl
      intro m hm
      have hmT : (m : Real) <= t := (Nat.le_floor_iff ht).mp (Finset.mem_Icc.mp hm).2
      simp only [robinPrimePowerIndicator,
        Set.indicator_of_mem (s := Ici (m : Real)) hmT, Complex.ofReal_mul]
    _ = _ := by
      rw [<- Finset.sum_mul, Chebyshev.psi_eq_sum_Icc]
      push_cast
      rfl
/-- The arithmetic cutoff sum equals the complete weighted Chebyshev
integral, including every prime power at its actual threshold. -/
theorem robinPrimePowerSum_eq_integral_psi_weight
    {n : Nat} (hn : 2 <= n) {x : Real} (hx : 1 < x) :
    tsum (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex) *
        robinCutoffMellinTest n x (m : Real)) =
      integral (volume.restrict (Ioi x)) (fun t : Real =>
        ((Chebyshev.psi t * robinRealWeight n t : Real) : Complex)) := by
  have hnOne : 1 <= n := by omega
  have hF : forall m : Nat, IntegrableOn
      (fun t : Real => (robinPrimePowerIndicator n m t : Complex)) (Ioi x) := by
    intro m
    exact (integrableOn_robinPrimePowerIndicator hnOne hx m).ofReal
  calc
    tsum (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex) *
        robinCutoffMellinTest n x (m : Real)) =
      tsum (fun m : Nat => integral (volume.restrict (Ioi x))
        (fun t : Real => (robinPrimePowerIndicator n m t : Complex))) := by
      apply tsum_congr
      intro m
      exact (integral_robinPrimePowerIndicator hnOne hx m).symm
    _ = integral (volume.restrict (Ioi x)) (fun t : Real =>
        tsum (fun m : Nat => (robinPrimePowerIndicator n m t : Complex))) :=
      integral_tsum_of_summable_integral_norm hF (summable_integral_norm_robinPrimePowerIndicators hn hx)
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [tsum_robinPrimePowerIndicators n (lt_trans (lt_trans Real.zero_lt_one hx) ht).le,
        Complex.ofReal_mul]
theorem integrableOn_complex_psi_robinRealWeight
    {n : Nat} (hn : 2 <= n) {x : Real} (hx : 1 < x) :
    IntegrableOn (fun t : Real => ((Chebyshev.psi t * robinRealWeight n t : Real) : Complex))
      (Ioi x) := by
  have hnOne : 1 <= n := by omega
  have hF : forall m : Nat, IntegrableOn
      (fun t : Real => (robinPrimePowerIndicator n m t : Complex)) (Ioi x) := by
    intro m
    exact (integrableOn_robinPrimePowerIndicator hnOne hx m).ofReal
  have hInt : IntegrableOn (fun t : Real =>
      tsum (fun m : Nat => (robinPrimePowerIndicator n m t : Complex))) (Ioi x) :=
    integrable_complex_series_of_integral_norm hF (summable_integral_norm_robinPrimePowerIndicators hn hx)
  apply hInt.congr_fun _ measurableSet_Ioi
  intro t ht
  dsimp only
  rw [tsum_robinPrimePowerIndicators n (lt_trans (lt_trans Real.zero_lt_one hx) ht).le,
    Complex.ofReal_mul]
end
end Robin1984
end
-- Module Robin1984.NicolasLandau.WeightedTrivialCorrection
section
namespace Robin1984
noncomputable section
variable [D : Premises]
open Complex MeasureTheory Set
def robinNegativeEvenAtom (n k : Nat) (t : Real) : Real :=
  robinRealWeight n t * (1 / t^2)^(k + 1) / (2 * ((k : Real) + 1))
theorem robinNegativeEvenAtom_bounds
    (n k : Nat) {t : Real} (ht : 2 <= t) :
    And (0 <= robinNegativeEvenAtom n k t)
      (robinNegativeEvenAtom n k t <= (1 / 4 : Real)^(k + 1) * robinRealWeight n t) := by
  have hWeight : 0 <= robinRealWeight n t := robinRealWeight_nonneg (by linarith)
  have hSquare : (4 : Real) <= t^2 := by nlinarith
  have hRatio : 1 / t^2 <= (1 / 4 : Real) :=
    one_div_le_one_div_of_le (by norm_num) hSquare
  have hRatioNonneg : 0 <= 1 / t^2 := by positivity
  have hk : 0 <= (k : Real) := Nat.cast_nonneg k
  have hDen : 1 <= 2 * ((k : Real) + 1) := by linarith
  have hPower : (1 / t^2)^(k + 1) <= (1 / 4 : Real)^(k + 1) := by
    gcongr
  refine And.intro ?_ ?_
  . unfold robinNegativeEvenAtom
    positivity
  . have hDiv : (1 / t^2)^(k + 1) / (2 * ((k : Real) + 1)) <= (1 / t^2)^(k + 1) := by
      have h := div_le_div_of_nonneg_left (pow_nonneg hRatioNonneg (k + 1))
        (by norm_num : (0 : Real) < 1) hDen
      simpa only [div_one] using h
    unfold robinNegativeEvenAtom
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (hDiv.trans hPower) hWeight).trans_eq (mul_comm _ _)
theorem integrableOn_robinNegativeEvenAtom
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 2 <= x) (k : Nat) :
    IntegrableOn (robinNegativeEvenAtom n k) (Ioi x) := by
  have hxOne : 1 < x := by linarith
  have hMeas : Measurable (robinNegativeEvenAtom n k) := by
    unfold robinNegativeEvenAtom robinRealWeight
    fun_prop
  apply ((integrableOn_robinRealWeight hn hxOne).const_mul ((1 / 4 : Real)^(k + 1))).mono'
    hMeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hBounds := robinNegativeEvenAtom_bounds n k (le_trans hx (le_of_lt ht))
  rw [Real.norm_eq_abs, abs_of_nonneg hBounds.1]
  exact hBounds.2
theorem summable_integral_norm_robinNegativeEvenAtoms
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 2 <= x) :
    Summable (fun k : Nat => integral (volume.restrict (Ioi x))
      (fun t : Real => norm (robinNegativeEvenAtom n k t : Complex))) := by
  have hxOne : 1 < x := by linarith
  have hWeight := integrableOn_robinRealWeight hn hxOne
  have hGeom : Summable (fun k : Nat => (1 / 4 : Real)^(k + 1)) := by
    simpa only [pow_succ] using
      (summable_geometric_of_norm_lt_one (by norm_num : norm (1 / 4 : Real) < 1)).mul_right (1 / 4)
  have hBound : forall k : Nat, integral (volume.restrict (Ioi x))
      (fun t : Real => norm (robinNegativeEvenAtom n k t : Complex)) <=
      (1 / 4 : Real)^(k + 1) * integral (volume.restrict (Ioi x)) (robinRealWeight n) := by
    intro k
    have hF : IntegrableOn (fun t : Real => (robinNegativeEvenAtom n k t : Complex)) (Ioi x) :=
      (integrableOn_robinNegativeEvenAtom hn hx k).ofReal
    calc
      integral (volume.restrict (Ioi x)) (fun t : Real => norm (robinNegativeEvenAtom n k t : Complex)) <=
          integral (volume.restrict (Ioi x)) (fun t : Real =>
            (1 / 4 : Real)^(k + 1) * robinRealWeight n t) := by
        apply integral_mono_ae hF.norm (hWeight.const_mul _)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hBounds := robinNegativeEvenAtom_bounds n k (le_trans hx (le_of_lt ht))
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hBounds.1]
        exact hBounds.2
      _ = _ := integral_const_mul _ _
  exact Summable.of_nonneg_of_le
    (fun k => integral_nonneg (fun t => norm_nonneg (robinNegativeEvenAtom n k t : Complex)))
    hBound (hGeom.mul_right _)
theorem tsum_robinNegativeEvenAtoms
    (n : Nat) {t : Real} (ht : 2 <= t) :
    tsum (fun k : Nat => robinNegativeEvenAtom n k t) =
      -(robinRealWeight n t / 2) * Real.log (1 - 1 / t^2) := by
  have hSquare : (4 : Real) <= t^2 := by nlinarith
  have hRatio : 1 / t^2 <= (1 / 4 : Real) :=
    one_div_le_one_div_of_le (by norm_num) hSquare
  have hAbs : abs (1 / t^2) < (1 : Real) := by
    rw [abs_of_nonneg (by positivity : (0 : Real) <= 1 / t^2)]
    linarith
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one hAbs).mul_left (robinRealWeight n t / 2)
  have hFunction : (fun k : Nat =>
      (robinRealWeight n t / 2) * ((1 / t^2)^(k + 1) / ((k : Real) + 1))) =
      (fun k : Nat => robinNegativeEvenAtom n k t) := by
    funext k
    unfold robinNegativeEvenAtom
    field_simp [ne_of_gt (show 0 < t by linarith)] <;> ring
  rw [hFunction] at h
  rw [h.tsum_eq]
  ring
theorem robinNegativeEvenAtom_eq_kernel_integrand
    (n k : Nat) {t : Real} (ht : 1 < t) :
    ((t : Complex) ^ (-(2 * ((k : Complex) + 1)) - (n : Complex) - 1) *
        (((n : Real) * Real.log t + 1) / (Real.log t)^2 : Real)) /
          (2 * ((k : Complex) + 1)) =
      (robinNegativeEvenAtom n k t : Complex) := by
  have htPos : 0 < t := lt_trans Real.zero_lt_one ht
  have hPower : t ^ (-(2 * ((k : Real) + 1)) - (n : Real) - 1) =
      t ^ (-(n : Real) - 1) * (1 / t^2)^(k + 1) := by
    rw [show -(2 * ((k : Real) + 1)) - (n : Real) - 1 =
        (-(n : Real) - 1) + (-2) * ((k : Real) + 1) by ring,
      Real.rpow_add htPos, Real.rpow_mul htPos.le]
    rw [show (k : Real) + 1 = ((k + 1 : Nat) : Real) by simp,
      Real.rpow_natCast, Real.rpow_neg htPos.le, Real.rpow_two]
    simp only [one_div]
  have hExponent : -(2 * ((k : Complex) + 1)) - (n : Complex) - 1 =
      ((-(2 * ((k : Real) + 1)) - (n : Real) - 1 : Real) : Complex) := by
    push_cast
    ring
  rw [hExponent, <- Complex.ofReal_cpow htPos.le, hPower]
  unfold robinNegativeEvenAtom robinRealWeight
  push_cast
  ring
theorem robinNegativeEvenKernel_eq_integral
    (n k : Nat) {x : Real} (hx : 1 < x) :
    robinZeroKernel n (-(2 * ((k : Complex) + 1))) x / (2 * ((k : Complex) + 1)) =
      integral (volume.restrict (Ioi x))
        (fun t : Real => (robinNegativeEvenAtom n k t : Complex)) := by
  unfold robinZeroKernel
  rw [<- integral_div]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  exact robinNegativeEvenAtom_eq_kernel_integrand n k (lt_trans hx ht)
theorem tsum_robinNegativeEvenKernels_eq_log_integral
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 2 <= x) :
    tsum (fun k : Nat =>
        robinZeroKernel n (-(2 * ((k : Complex) + 1))) x / (2 * ((k : Complex) + 1))) =
      integral (volume.restrict (Ioi x)) (fun t : Real =>
        ((-(robinRealWeight n t / 2) * Real.log (1 - 1 / t^2) : Real) : Complex)) := by
  have hxOne : 1 < x := by linarith
  have hF : forall k : Nat, IntegrableOn
      (fun t : Real => (robinNegativeEvenAtom n k t : Complex)) (Ioi x) := by
    intro k
    exact (integrableOn_robinNegativeEvenAtom hn hx k).ofReal
  calc
    tsum (fun k : Nat =>
        robinZeroKernel n (-(2 * ((k : Complex) + 1))) x / (2 * ((k : Complex) + 1))) =
      tsum (fun k : Nat => integral (volume.restrict (Ioi x))
        (fun t : Real => (robinNegativeEvenAtom n k t : Complex))) := by
      apply tsum_congr
      intro k
      exact robinNegativeEvenKernel_eq_integral n k hxOne
    _ = integral (volume.restrict (Ioi x)) (fun t : Real =>
        tsum (fun k : Nat => (robinNegativeEvenAtom n k t : Complex))) :=
      integral_tsum_of_summable_integral_norm hF (summable_integral_norm_robinNegativeEvenAtoms hn hx)
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [<- Complex.ofReal_tsum, tsum_robinNegativeEvenAtoms n (le_trans hx (le_of_lt ht))]
/-- The constant and complete negative-even series are precisely the
correction already bounded in Robin's Lemma 2. -/
theorem robin_explicit_correction_eq
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 2 <= x) :
    -(Real.log (2 * Real.pi) : Complex) * robinCutoffMellinTest n x 1 +
        tsum (fun k : Nat =>
          robinZeroKernel n (-(2 * ((k : Complex) + 1))) x / (2 * ((k : Complex) + 1))) =
      -(robinTrivialZeroCorrection n x : Complex) := by
  have hxOne : 1 < x := by linarith
  have hWeight := integrableOn_robinRealWeight hn hxOne
  have hCorr := integrableOn_robinTrivialZeroCorrection_integrand hn hx
  have hOne : robinCutoffMellinTest n x 1 =
      ((integral (volume.restrict (Ioi x)) (robinRealWeight n) : Real) : Complex) := by
    simp only [robinCutoffMellinTest, if_pos hxOne.le]
    exact (complex_integral_robinRealWeight hn hxOne).symm
  have hFunction : (fun t : Real =>
      -(robinRealWeight n t / 2) * Real.log (1 - 1 / t^2)) =
      (fun t : Real => Real.log (2 * Real.pi) * robinRealWeight n t -
        robinRealWeight n t * robinTrivialZeroCorrectionFactor t) := by
    funext t
    unfold robinTrivialZeroCorrectionFactor
    ring
  rw [tsum_robinNegativeEvenKernels_eq_log_integral hn hx,
    integral_complex_ofReal, hFunction]
  have hSub := integral_sub (hWeight.const_mul (Real.log (2 * Real.pi))) hCorr
  rw [hSub, integral_const_mul, hOne]
  change -(Real.log (2 * Real.pi) : Complex) *
      ((integral (volume.restrict (Ioi x)) (robinRealWeight n) : Real) : Complex) +
      ((Real.log (2 * Real.pi) * integral (volume.restrict (Ioi x)) (robinRealWeight n) -
        robinTrivialZeroCorrection n x : Real) : Complex) = _
  push_cast
  ring
end
end Robin1984
end
-- Module Robin1984.NicolasLandau.WeightedPsiError
section
namespace Robin1984
noncomputable section
variable [D : Premises]
open Complex MeasureTheory Set
def robinPsiWeightedErrorIntegral (n : Nat) (x : Real) : Real :=
  integral (volume.restrict (Ioi x)) (fun t : Real =>
    (Chebyshev.psi t - t) * robinRealWeight n t)
theorem complex_t_mul_robinRealWeight_eq
    (n : Nat) {t : Real} (ht : 1 < t) :
    ((t * robinRealWeight n t : Real) : Complex) =
      (t : Complex)^(-(n : Complex)) *
        (((n : Real) * Real.log t + 1) / (Real.log t)^2 : Real) := by
  have htPos : 0 < t := lt_trans Real.zero_lt_one ht
  have hPower : t * t^(-(n : Real) - 1) = t^(-(n : Real)) := by
    calc
      t * t^(-(n : Real) - 1) = t^(1 : Real) * t^(-(n : Real) - 1) := by rw [Real.rpow_one]
      _ = t^((1 : Real) + (-(n : Real) - 1)) := (Real.rpow_add htPos _ _).symm
      _ = _ := by congr 1; ring
  have hReal : t * robinRealWeight n t =
      t^(-(n : Real)) * (((n : Real) * Real.log t + 1) / (Real.log t)^2) := by
    unfold robinRealWeight
    rw [<- mul_assoc, hPower]
  rw [hReal, Complex.ofReal_mul, Complex.ofReal_cpow htPos.le]
  simp
theorem robinZeroKernel_one_eq_integral_t_weight
    (n : Nat) {x : Real} (hx : 1 < x) :
    robinZeroKernel n 1 x = integral (volume.restrict (Ioi x))
      (fun t : Real => ((t * robinRealWeight n t : Real) : Complex)) := by
  unfold robinZeroKernel
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [show (1 : Complex) - (n : Complex) - 1 = -(n : Complex) by ring]
  exact (complex_t_mul_robinRealWeight_eq n (lt_trans hx ht)).symm
theorem integrableOn_complex_t_robinRealWeight
    {n : Nat} (hn : 2 <= n) {x : Real} (hx : 1 < x) :
    IntegrableOn (fun t : Real => ((t * robinRealWeight n t : Real) : Complex)) (Ioi x) := by
  have hnReal : (2 : Real) <= n := by exact_mod_cast hn
  have hExp : (-(n : Complex)).re < -1 := by simp; linarith
  have hOne := integrableOn_cpow_div_log_pow hx hExp 1
  have hTwo := integrableOn_cpow_div_log_pow hx hExp 2
  have hInt : IntegrableOn (fun t : Real =>
      (n : Complex) * ((t : Complex)^(-(n : Complex)) *
        (((Inv.inv ((Real.log t)^1) : Real) : Complex))) +
      (t : Complex)^(-(n : Complex)) * (((Inv.inv ((Real.log t)^2) : Real) : Complex)))
      (Ioi x) := (hOne.const_mul (n : Complex)).add hTwo
  apply hInt.congr_fun _ measurableSet_Ioi
  intro t ht
  dsimp only
  rw [complex_t_mul_robinRealWeight_eq n (lt_trans hx ht)]
  simp only [pow_one]
  push_cast
  have hLog : Not (((Real.log t : Real) : Complex) = 0) :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.log_pos (lt_trans hx ht)))
  field_simp [hLog] <;> ring
theorem integrableOn_robinPsiWeightedError
    {n : Nat} (hn : 2 <= n) {x : Real} (hx : 1 < x) :
    IntegrableOn (fun t : Real => (Chebyshev.psi t - t) * robinRealWeight n t) (Ioi x) := by
  have hPsi := integrableOn_complex_psi_robinRealWeight hn hx
  have hMain := integrableOn_complex_t_robinRealWeight hn hx
  have hRaw := (hPsi.sub hMain).re
  have hInt : IntegrableOn (fun t : Real =>
      (((Chebyshev.psi t * robinRealWeight n t : Real) : Complex) -
        ((t * robinRealWeight n t : Real) : Complex)).re) (Ioi x) := by
    simpa only [Pi.sub_apply, RCLike.re_to_complex] using! hRaw
  apply hInt.congr_fun _ measurableSet_Ioi
  intro t ht
  dsimp only
  simp only [Complex.sub_re, Complex.ofReal_re]
  ring
/-- The complete weighted explicit formula for n>=2.  The n=1 endpoint is
not included in this theorem. -/
theorem robinPsiWeightedErrorIntegral_eq_zero_sum_correction
    {n : Nat} (hn : 2 <= n) {x : Real} (hx : 2 <= x) :
    (robinPsiWeightedErrorIntegral n x : Complex) =
      -tsum (fun p : RiemannXiDivisorZeroIndex =>
        robinZeroKernel n (riemannXiDivisorZeroValue p) x / riemannXiDivisorZeroValue p) -
          (robinTrivialZeroCorrection n x : Complex) := by
  have hxOne : 1 < x := by linarith
  have hnOne : 1 <= n := by omega
  have hPsi := integrableOn_complex_psi_robinRealWeight hn hxOne
  have hMain := integrableOn_complex_t_robinRealWeight hn hxOne
  have hError : (robinPsiWeightedErrorIntegral n x : Complex) =
      integral (volume.restrict (Ioi x)) (fun t : Real =>
        ((Chebyshev.psi t * robinRealWeight n t : Real) : Complex)) -
      integral (volume.restrict (Ioi x)) (fun t : Real =>
        ((t * robinRealWeight n t : Real) : Complex)) := by
    rw [robinPsiWeightedErrorIntegral, <- integral_complex_ofReal]
    have hFunction : (fun t : Real => (((Chebyshev.psi t - t) * robinRealWeight n t : Real) : Complex)) =
        (fun t : Real => ((Chebyshev.psi t * robinRealWeight n t : Real) : Complex) -
          ((t * robinRealWeight n t : Real) : Complex)) := by
      funext t
      push_cast
      ring
    rw [hFunction]
    exact integral_sub hPsi hMain
  rw [hError, <- robinPrimePowerSum_eq_integral_psi_weight hn hxOne,
    <- robinZeroKernel_one_eq_integral_t_weight n hxOne,
    robinPrimePowerSum_eq_weighted_explicit_series hn hxOne]
  have hCorrection := robin_explicit_correction_eq hnOne hx
  linear_combination hCorrection
/-- Robin's printed scalar bound for the nontrivial-zero contribution. -/
def robinPsiWeightedErrorScalar (n : Nat) (x : Real) : Real :=
  (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
    (x ^ ((1 / 2 : Real) - (n : Real)) * Inv.inv (Real.log x) *
      ((n : Real) + Inv.inv (Real.log x) +
        4 * Inv.inv (((2 * n - 1 : Nat) : Real) * (Real.log x)^2)))
end
end Robin1984
end
-- Module Robin1984.NicolasLandau.WeightedEndpointArithmetic
section
namespace Robin1984
noncomputable section
variable [D : Premises]
open MeasureTheory Set
theorem robinRealWeight_one_eq_nicolasTailKernel {t : Real} (ht : 1 < t) :
    robinRealWeight 1 t = nicolasTailKernel t := by
  have htPos : 0 < t := lt_trans Real.zero_lt_one ht
  unfold robinRealWeight nicolasTailKernel
  norm_num [Real.rpow_neg htPos.le]
  field_simp [htPos.ne', (Real.log_pos ht).ne'] <;> ring
theorem integrableOn_robinPsiWeightedError_one
    {x : Real} (hx : 2 <= x) :
    IntegrableOn (fun t : Real => (Chebyshev.psi t - t) * robinRealWeight 1 t) (Ioi x) := by
  have hTail : IntegrableOn (fun t : Real =>
      (Chebyshev.psi t - t) * robinRealWeight 1 t) (Ioi 3) := by
    apply nicolasPsiTail_integrableOn_Ioi_three.congr_fun _ measurableSet_Ioi
    intro t ht
    dsimp only
    rw [robinRealWeight_one_eq_nicolasTailKernel (lt_trans (by norm_num : (1 : Real) < 3) ht)]
    rfl
  have hWeight : IntegrableOn (robinRealWeight 1) (Ioc 2 3) :=
    (integrableOn_robinRealWeight (by norm_num : 1 <= (1 : Nat)) (by norm_num : (1 : Real) < 2)).mono_set
      Ioc_subset_Ioi_self
  have hProduct : IntegrableOn (fun t : Real =>
      robinRealWeight 1 t * (Chebyshev.psi t - t)) (Ioc 2 3) := by
    apply hWeight.mul_bdd (c := Chebyshev.psi 3 + 3)
    . exact (Chebyshev.psi_mono.measurable.sub measurable_id).aestronglyMeasurable
    . filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs]
      calc
        abs (Chebyshev.psi t - t) <= abs (Chebyshev.psi t) + abs t := abs_sub _ _
        _ = Chebyshev.psi t + t := by
          rw [abs_of_nonneg (Chebyshev.psi_nonneg t), abs_of_nonneg (by linarith [ht.1])]
        _ <= Chebyshev.psi 3 + 3 := add_le_add (Chebyshev.psi_mono ht.2) ht.2
  have hCompact : IntegrableOn (fun t : Real =>
      (Chebyshev.psi t - t) * robinRealWeight 1 t) (Ioc 2 3) := by
    simpa only [mul_comm] using hProduct
  have hAll := hCompact.union hTail
  rw [Ioc_union_Ioi_eq_Ioi (by norm_num : (2 : Real) <= 3)] at hAll
  exact hAll.mono_set (Ioi_subset_Ioi hx)
theorem complex_integral_mul_robinRealWeight
    (g : Real -> Real) (n : Nat) (x : Real) :
    integral (volume.restrict (Ioi x)) (fun t : Real =>
        (g t : Complex) * (robinRealWeight n t : Complex)) =
      ((integral (volume.restrict (Ioi x)) (fun t : Real => g t * robinRealWeight n t) : Real) : Complex) := by
  simp_rw [<- Complex.ofReal_mul]
  exact integral_complex_ofReal
theorem robinPsiWeightedErrorIntegral_one_reweight {x : Real} (hx : 2 <= x) :
    And (IntegrableOn (fun t : Real => (robinEndpointReweightDerivative t : Complex) *
        (robinPsiWeightedErrorIntegral 2 t : Complex)) (Ioi x))
      ((robinPsiWeightedErrorIntegral 1 x : Complex) =
        (robinEndpointReweight x : Complex) * (robinPsiWeightedErrorIntegral 2 x : Complex) +
        integral (volume.restrict (Ioi x)) (fun t : Real =>
          (robinEndpointReweightDerivative t : Complex) * (robinPsiWeightedErrorIntegral 2 t : Complex))) := by
  have hxOne : 1 < x := by linarith
  have hOne : IntegrableOn (fun t : Real =>
      ((Chebyshev.psi t - t : Real) : Complex) * (robinRealWeight 1 t : Complex)) (Ioi x) := by
    have hCast : IntegrableOn (fun t : Real =>
        (((Chebyshev.psi t - t) * robinRealWeight 1 t : Real) : Complex)) (Ioi x) :=
      (integrableOn_robinPsiWeightedError_one hx).ofReal
    simpa only [Complex.ofReal_mul] using! hCast
  have hTwo : IntegrableOn (fun t : Real =>
      ((Chebyshev.psi t - t : Real) : Complex) * (robinRealWeight 2 t : Complex)) (Ioi x) := by
    have hCast : IntegrableOn (fun t : Real =>
        (((Chebyshev.psi t - t) * robinRealWeight 2 t : Real) : Complex)) (Ioi x) :=
      (integrableOn_robinPsiWeightedError (by norm_num : 2 <= (2 : Nat)) hxOne).ofReal
    simpa only [Complex.ofReal_mul] using! hCast
  have hRaw := robin_weighted_integral_reweight hxOne
    (G := fun t : Real => ((Chebyshev.psi t - t : Real) : Complex))
    (Complex.continuous_ofReal.measurable.comp (Chebyshev.psi_mono.measurable.sub measurable_id)) hOne hTwo
  simpa only [complex_integral_mul_robinRealWeight, robinPsiWeightedErrorIntegral] using! hRaw
theorem robinTrivialZeroCorrection_one_reweight {x : Real} (hx : 2 <= x) :
    And (IntegrableOn (fun t : Real => (robinEndpointReweightDerivative t : Complex) *
        (robinTrivialZeroCorrection 2 t : Complex)) (Ioi x))
      ((robinTrivialZeroCorrection 1 x : Complex) =
        (robinEndpointReweight x : Complex) * (robinTrivialZeroCorrection 2 x : Complex) +
        integral (volume.restrict (Ioi x)) (fun t : Real =>
          (robinEndpointReweightDerivative t : Complex) * (robinTrivialZeroCorrection 2 t : Complex))) := by
  have hxOne : 1 < x := by linarith
  have hInt (n : Nat) (hn : 1 <= n) : IntegrableOn (fun t : Real =>
      (robinTrivialZeroCorrectionFactor t : Complex) * (robinRealWeight n t : Complex)) (Ioi x) := by
    have hCast : IntegrableOn (fun t : Real =>
        ((robinRealWeight n t * robinTrivialZeroCorrectionFactor t : Real) : Complex)) (Ioi x) :=
      (integrableOn_robinTrivialZeroCorrection_integrand hn hx).ofReal
    simpa only [Complex.ofReal_mul, mul_comm] using! hCast
  have hEq (n : Nat) (a : Real) :
      integral (volume.restrict (Ioi a)) (fun t : Real =>
        (robinTrivialZeroCorrectionFactor t : Complex) * (robinRealWeight n t : Complex)) =
        (robinTrivialZeroCorrection n a : Complex) := by
    rw [complex_integral_mul_robinRealWeight]
    unfold robinTrivialZeroCorrection
    congr 1
    apply integral_congr_ae
    filter_upwards with t
    exact mul_comm _ _
  have hRaw := robin_weighted_integral_reweight hxOne
    (G := fun t : Real => (robinTrivialZeroCorrectionFactor t : Complex))
    (by unfold robinTrivialZeroCorrectionFactor; fun_prop)
    (hInt 1 (by norm_num)) (hInt 2 (by norm_num))
  simpa only [hEq] using! hRaw
end
end Robin1984
end
-- Module Robin1984.NicolasLandau.WeightedEndpointZeros
section
namespace Robin1984
noncomputable section
variable [D : Premises]
open MeasureTheory Set
def robinEndpointZeroMajorant (t : Real) : Real :=
  2 * (t^(-(3 / 2 : Real)) * Inv.inv (Real.log t)) +
    t^(-(3 / 2 : Real)) * Inv.inv ((Real.log t)^2) +
    (4 / 3 : Real) * (t^(-(3 / 2 : Real)) * Inv.inv ((Real.log t)^3))
theorem integrableOn_robinEndpointZeroMajorant {x : Real} (hx : 1 < x) :
    IntegrableOn robinEndpointZeroMajorant (Ioi x) := by
  have hTerm (k : Nat) : IntegrableOn (fun t : Real =>
      t^(-(3 / 2 : Real)) * Inv.inv ((Real.log t)^k)) (Ioi x) := by
    have hRaw := (integrableOn_cpow_div_log_pow (a := -(3 / 2 : Complex)) hx (by norm_num) k).norm
    apply IntegrableOn.congr_fun hRaw _ measurableSet_Ioi
    intro t ht
    dsimp only
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans Real.zero_lt_one (lt_trans hx ht)),
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (Real.log_pos (lt_trans hx ht)).le k))]
    norm_num
  have hRaw := ((hTerm 1).const_mul 2).add (hTerm 2) |>.add ((hTerm 3).const_mul (4 / 3 : Real))
  simpa only [robinEndpointZeroMajorant, Pi.add_apply, pow_one] using! hRaw
theorem norm_robinEndpointZeroAtom_le
    {rho : Complex} (hRho : Not (rho = 0)) (hRe : rho.re = (1 / 2 : Real))
    {t : Real} (ht : 1 < t) :
    norm ((robinEndpointReweightDerivative t : Complex) * (robinZeroKernel 2 rho t / rho)) <=
      (Inv.inv (norm rho))^2 * robinEndpointZeroMajorant t := by
  have hDerivative := robinEndpointReweightDerivative_bounds ht
  have hKernel := norm_robinZeroKernel_div_rho_le_robinXiZeroWeight
    (n := 2) (by norm_num) hRho hRe ht
  have hKernel' : norm (robinZeroKernel 2 rho t / rho) <=
      (Inv.inv (norm rho))^2 * robinEndpointZeroMajorant t := by
    convert hKernel using 1
    unfold robinEndpointZeroMajorant
    norm_num
    ring_nf
    simp
  calc
    _ = robinEndpointReweightDerivative t * norm (robinZeroKernel 2 rho t / rho) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hDerivative.1]
    _ <= 1 * norm (robinZeroKernel 2 rho t / rho) :=
      mul_le_mul_of_nonneg_right hDerivative.2 (norm_nonneg _)
    _ <= _ := by simpa only [one_mul] using hKernel'
theorem integrableOn_robinEndpointZeroAtom
    {rho : Complex} {x : Real} (hx : 1 < x) (hRe : rho.re < 1) :
    IntegrableOn (fun t : Real =>
      (robinEndpointReweightDerivative t : Complex) * (robinZeroKernel 2 rho t / rho)) (Ioi x) := by
  have hRaw := (robinZeroKernel_one_reweight hx hRe).1.div_const rho
  apply IntegrableOn.congr_fun hRaw _ measurableSet_Ioi
  intro t ht
  dsimp only
  ring
/-- The n=1 transfer may be integrated through all zeros, with analytic
multiplicity, because the integrated absolute norms are summable. -/
theorem summable_integral_norm_robinEndpointZeroAtoms
    {x : Real} (hx : 1 < x) :
    Summable (fun p : RiemannXiDivisorZeroIndex =>
      integral (volume.restrict (Ioi x)) (fun t : Real =>
        norm ((robinEndpointReweightDerivative t : Complex) *
          (robinZeroKernel 2 (riemannXiDivisorZeroValue p) t / riemannXiDivisorZeroValue p)))) := by
  have hM := integrableOn_robinEndpointZeroMajorant hx
  have hMajor (p : RiemannXiDivisorZeroIndex) :
      integral (volume.restrict (Ioi x)) (fun t : Real =>
        norm ((robinEndpointReweightDerivative t : Complex) *
          (robinZeroKernel 2 (riemannXiDivisorZeroValue p) t / riemannXiDivisorZeroValue p))) <=
      (Inv.inv (norm (riemannXiDivisorZeroValue p)))^2 *
        integral (volume.restrict (Ioi x)) robinEndpointZeroMajorant := by
    have hRe := riemannXiDivisorZeroValue_re_eq_half_of_riemannHypothesis p
    have hInt := integrableOn_robinEndpointZeroAtom hx (show (riemannXiDivisorZeroValue p).re < 1 by linarith)
    calc
      _ <= integral (volume.restrict (Ioi x)) (fun t : Real =>
          (Inv.inv (norm (riemannXiDivisorZeroValue p)))^2 * robinEndpointZeroMajorant t) := by
        apply integral_mono_ae hInt.norm (hM.const_mul _)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact norm_robinEndpointZeroAtom_le (riemannXiDivisorZeroValue_ne_zero p) hRe (lt_trans hx ht)
      _ = _ := integral_const_mul _ _
  exact Summable.of_nonneg_of_le
    (fun p => integral_nonneg (fun t => norm_nonneg _)) hMajor
    (summable_robinXiZeroWeight.mul_right _)
theorem robin_complete_zero_sum_one_reweight
    {x : Real} (hx : 1 < x) :
    And (IntegrableOn (fun t : Real => (robinEndpointReweightDerivative t : Complex) *
        tsum (fun p : RiemannXiDivisorZeroIndex =>
          robinZeroKernel 2 (riemannXiDivisorZeroValue p) t / riemannXiDivisorZeroValue p)) (Ioi x))
      (tsum (fun p : RiemannXiDivisorZeroIndex =>
          robinZeroKernel 1 (riemannXiDivisorZeroValue p) x / riemannXiDivisorZeroValue p) =
        (robinEndpointReweight x : Complex) * tsum (fun p : RiemannXiDivisorZeroIndex =>
          robinZeroKernel 2 (riemannXiDivisorZeroValue p) x / riemannXiDivisorZeroValue p) +
        integral (volume.restrict (Ioi x)) (fun t : Real =>
          (robinEndpointReweightDerivative t : Complex) * tsum (fun p : RiemannXiDivisorZeroIndex =>
            robinZeroKernel 2 (riemannXiDivisorZeroValue p) t / riemannXiDivisorZeroValue p))) := by
  letI := countable_robinXiDivisorZeroIndex
  let Z (p : RiemannXiDivisorZeroIndex) (t : Real) : Complex :=
    (robinEndpointReweightDerivative t : Complex) *
      (robinZeroKernel 2 (riemannXiDivisorZeroValue p) t / riemannXiDivisorZeroValue p)
  have hInt (p : RiemannXiDivisorZeroIndex) : IntegrableOn (Z p) (Ioi x) := by
    have hRe := riemannXiDivisorZeroValue_re_eq_half_of_riemannHypothesis p
    exact integrableOn_robinEndpointZeroAtom hx (by linarith)
  have hNorm : Summable (fun p : RiemannXiDivisorZeroIndex =>
      integral (volume.restrict (Ioi x)) (fun t : Real => norm (Z p t))) :=
    summable_integral_norm_robinEndpointZeroAtoms hx
  have hSumInt : Summable (fun p : RiemannXiDivisorZeroIndex =>
      integral (volume.restrict (Ioi x)) (Z p)) :=
    hNorm.of_norm_bounded (fun p => norm_integral_le_integral_norm _)
  have hSeries := integrable_complex_series_of_integral_norm hInt hNorm
  have hWholeInt : IntegrableOn (fun t : Real => (robinEndpointReweightDerivative t : Complex) *
      tsum (fun p : RiemannXiDivisorZeroIndex =>
        robinZeroKernel 2 (riemannXiDivisorZeroValue p) t / riemannXiDivisorZeroValue p)) (Ioi x) := by
    apply IntegrableOn.congr_fun hSeries _ measurableSet_Ioi
    intro t ht
    dsimp only [Z]
    rw [tsum_mul_left]
  have hAtom (p : RiemannXiDivisorZeroIndex) :
      robinZeroKernel 1 (riemannXiDivisorZeroValue p) x / riemannXiDivisorZeroValue p =
        (robinEndpointReweight x : Complex) *
          (robinZeroKernel 2 (riemannXiDivisorZeroValue p) x / riemannXiDivisorZeroValue p) +
          integral (volume.restrict (Ioi x)) (Z p) := by
    have hRe := riemannXiDivisorZeroValue_re_eq_half_of_riemannHypothesis p
    have hRaw := (robinZeroKernel_one_reweight hx (show (riemannXiDivisorZeroValue p).re < 1 by linarith)).2
    rw [hRaw, add_div, mul_div_assoc]
    congr 1
    rw [<- integral_div]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only [Z]
    ring
  refine And.intro hWholeInt ?_
  calc
    _ = tsum (fun p : RiemannXiDivisorZeroIndex =>
        (robinEndpointReweight x : Complex) *
          (robinZeroKernel 2 (riemannXiDivisorZeroValue p) x / riemannXiDivisorZeroValue p) +
          integral (volume.restrict (Ioi x)) (Z p)) := tsum_congr hAtom
    _ = (robinEndpointReweight x : Complex) * tsum (fun p : RiemannXiDivisorZeroIndex =>
          robinZeroKernel 2 (riemannXiDivisorZeroValue p) x / riemannXiDivisorZeroValue p) +
          tsum (fun p : RiemannXiDivisorZeroIndex => integral (volume.restrict (Ioi x)) (Z p)) := by
      rw [((summable_robinZeroKernel_div_rho (by norm_num : 1 <= (2 : Nat)) hx).mul_left
        (robinEndpointReweight x : Complex)).tsum_add hSumInt, tsum_mul_left]
    _ = _ := by
      rw [integral_tsum_of_summable_integral_norm hInt hNorm]
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only [Z]
      rw [tsum_mul_left]
end
end Robin1984
end
-- Module Robin1984.Equivalence.RobinLemmaTwo
section
namespace Robin1984
noncomputable section
variable [D : Premises]
open MeasureTheory Set
theorem robinPsiWeightedErrorIntegral_one_eq_zero_sum_correction
    {x : Real} (hx : 2 <= x) :
    (robinPsiWeightedErrorIntegral 1 x : Complex) =
      -tsum (fun p : RiemannXiDivisorZeroIndex =>
        robinZeroKernel 1 (riemannXiDivisorZeroValue p) x / riemannXiDivisorZeroValue p) -
          (robinTrivialZeroCorrection 1 x : Complex) := by
  have hxOne : 1 < x := by linarith
  let Z (t : Real) : Complex := tsum (fun p : RiemannXiDivisorZeroIndex =>
    robinZeroKernel 2 (riemannXiDivisorZeroValue p) t / riemannXiDivisorZeroValue p)
  have hJ := robinPsiWeightedErrorIntegral_one_reweight hx
  have hC := robinTrivialZeroCorrection_one_reweight hx
  have hZ := robin_complete_zero_sum_one_reweight hxOne
  have hInside : integral (volume.restrict (Ioi x)) (fun t : Real =>
      (robinEndpointReweightDerivative t : Complex) * (robinPsiWeightedErrorIntegral 2 t : Complex)) =
      -integral (volume.restrict (Ioi x)) (fun t : Real =>
        (robinEndpointReweightDerivative t : Complex) * Z t) -
        integral (volume.restrict (Ioi x)) (fun t : Real =>
          (robinEndpointReweightDerivative t : Complex) * (robinTrivialZeroCorrection 2 t : Complex)) := by
    calc
      _ = integral (volume.restrict (Ioi x)) (fun t : Real =>
          -((robinEndpointReweightDerivative t : Complex) * Z t) -
            (robinEndpointReweightDerivative t : Complex) * (robinTrivialZeroCorrection 2 t : Complex)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        dsimp only
        rw [robinPsiWeightedErrorIntegral_eq_zero_sum_correction
          (by norm_num : 2 <= (2 : Nat)) (le_trans hx ht.le)]
        dsimp only [Z]
        ring
      _ = _ := by
        have hNeg : IntegrableOn (fun t : Real =>
            -((robinEndpointReweightDerivative t : Complex) * Z t)) (Ioi x) := hZ.1.neg
        rw [integral_sub hNeg hC.1, integral_neg]
  rw [hJ.2, robinPsiWeightedErrorIntegral_eq_zero_sum_correction
    (by norm_num : 2 <= (2 : Nat)) hx, hInside, hZ.2, hC.2]
  dsimp only [Z]
  ring
/-- The weighted explicit formula has no missing natural-number endpoint. -/
theorem robinPsiWeightedErrorIntegral_eq_zero_sum_correction_all
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 2 <= x) :
    (robinPsiWeightedErrorIntegral n x : Complex) =
      -tsum (fun p : RiemannXiDivisorZeroIndex =>
        robinZeroKernel n (riemannXiDivisorZeroValue p) x / riemannXiDivisorZeroValue p) -
          (robinTrivialZeroCorrection n x : Complex) := by
  by_cases hOne : n = 1
  . subst n
    exact robinPsiWeightedErrorIntegral_one_eq_zero_sum_correction hx
  . exact robinPsiWeightedErrorIntegral_eq_zero_sum_correction (by omega) hx
/-- Both printed bounds of Robin 1984 Lemma 2 for every n>=1 and x>=2. -/
theorem robinPsiWeightedErrorIntegral_bounds_all
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 2 <= x) :
    And (-robinPsiWeightedErrorScalar n x -
        Real.log (2 * Real.pi) * x^(-(n : Real)) * Inv.inv (Real.log x) <=
          robinPsiWeightedErrorIntegral n x)
      (robinPsiWeightedErrorIntegral n x <= robinPsiWeightedErrorScalar n x) := by
  have hxOne : 1 < x := by linarith
  let Z : Complex := tsum (fun p : RiemannXiDivisorZeroIndex =>
    robinZeroKernel n (riemannXiDivisorZeroValue p) x / riemannXiDivisorZeroValue p)
  have hNorm : norm Z <= robinPsiWeightedErrorScalar n x :=
    norm_tsum_robinZeroKernel_div_rho_le_paper hn hxOne
  have hReal := abs_le.mp ((Complex.abs_re_le_norm Z).trans hNorm)
  have hIdentity := congrArg Complex.re
    (robinPsiWeightedErrorIntegral_eq_zero_sum_correction_all hn hx)
  change robinPsiWeightedErrorIntegral n x =
    -Z.re - robinTrivialZeroCorrection n x at hIdentity
  have hCorr := robinTrivialZeroCorrection_bounds hn hx
  constructor <;> linarith [hReal.1, hReal.2, hCorr.1, hCorr.2]
end
end Robin1984
end
-- Module Robin1984.NicolasLandau.WeightedPrimePowerTail
section
namespace Robin1984
noncomputable section
variable [D : Premises]
open MeasureTheory Set
theorem robinRealWeight_rpow_pullback
    (n k : Nat) (hk : 0 < k) {u : Real} (hu : 1 < u) :
    (k : Real) * u^((k : Real) - 1) * robinRealWeight n (u^(k : Real)) =
      Inv.inv (k : Real) * robinRealWeight (k * n) u := by
  have huPos : 0 < u := lt_trans Real.zero_lt_one hu
  have hkPos : (0 : Real) < k := by exact_mod_cast hk
  have hPowers : u^((k : Real) - 1) * (u^(k : Real))^(-(n : Real) - 1) =
      u^(-((k : Real) * n) - 1) := by
    rw [<- Real.rpow_mul huPos.le, <- Real.rpow_add huPos]
    congr 1
    ring
  unfold robinRealWeight
  rw [Real.log_rpow huPos]
  simp only [Nat.cast_mul]
  calc
    _ = (k : Real) * (u^((k : Real) - 1) * (u^(k : Real))^(-(n : Real) - 1)) *
        (((n : Real) * ((k : Real) * Real.log u) + 1) / ((k : Real) * Real.log u)^2) := by ring
    _ = _ := by
      rw [hPowers]
      field_simp [hkPos.ne', (Real.log_pos hu).ne'] <;> ring
/-- Exact change of variable for an arbitrary root-scale integrand. -/
theorem integral_root_mul_robinRealWeight
    (g : Real -> Real) (n k : Nat) (hk : 0 < k) {x : Real} (hx : 1 < x) :
    integral (volume.restrict (Ioi x)) (fun t : Real =>
        g (t^(Inv.inv (k : Real))) * robinRealWeight n t) =
      Inv.inv (k : Real) * integral (volume.restrict (Ioi (x^(Inv.inv (k : Real)))))
        (fun u : Real => g u * robinRealWeight (k * n) u) := by
  have hkPos : (0 : Real) < k := by exact_mod_cast hk
  have hxPos : 0 < x := lt_trans Real.zero_lt_one hx
  have hRoot : 1 < x^(Inv.inv (k : Real)) := Real.one_lt_rpow hx (inv_pos.mpr hkPos)
  have hChange := integral_comp_rpow_Ioi_of_pos'
    (g := fun t : Real => g (t^(Inv.inv (k : Real))) * robinRealWeight n t)
    hkPos hxPos.le
  rw [<- hChange, <- integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  have huOne : 1 < u := lt_trans hRoot hu
  have huPos : 0 < u := lt_trans Real.zero_lt_one huOne
  have hRootBack : (u^(k : Real))^(Inv.inv (k : Real)) = u := by
    rw [<- Real.rpow_mul huPos.le]
    have hCancel : (k : Real) * Inv.inv (k : Real) = 1 := by field_simp
    rw [hCancel, Real.rpow_one]
  rw [smul_eq_mul, hRootBack]
  calc
    _ = g u * ((k : Real) * u^((k : Real) - 1) * robinRealWeight n (u^(k : Real))) := by ring
    _ = _ := by rw [robinRealWeight_rpow_pullback n k hk huOne]; ring
theorem integrableOn_rpow_mul_robinRealWeight
    {n : Nat} {r x : Real} (hx : 1 < x) (hr : r < n) :
    IntegrableOn (fun t : Real => t^r * robinRealWeight n t) (Ioi x) := by
  have hRaw := (integrableOn_cpow_mul_robinRealWeight (rho := (r : Complex)) hx hr).norm
  apply IntegrableOn.congr_fun hRaw _ measurableSet_Ioi
  intro t ht
  dsimp only
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans Real.zero_lt_one (lt_trans hx ht)),
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (robinRealWeight_nonneg (lt_trans hx ht))]
  rfl
theorem integral_rpow_mul_robinRealWeight
    (n : Nat) (r : Real) {x : Real} (hx : 1 < x) :
    integral (volume.restrict (Ioi x)) (fun t : Real => t^r * robinRealWeight n t) =
      (robinZeroKernel n (r : Complex) x).re := by
  have hEq : robinZeroKernel n (r : Complex) x =
      ((integral (volume.restrict (Ioi x)) (fun t : Real => t^r * robinRealWeight n t) : Real) : Complex) := by
    rw [robinZeroKernel_eq_integral_cpow_weight n (r : Complex) hx, <- integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [Complex.ofReal_mul, Complex.ofReal_cpow (lt_trans Real.zero_lt_one (lt_trans hx ht)).le]
  rw [hEq, Complex.ofReal_re]
theorem inv_nat_lt_nat_of_two_le
    {n k : Nat} (hn : 1 <= n) (hk : 2 <= k) : Inv.inv (k : Real) < n := by
  have hkGt : (1 : Real) < k := by exact_mod_cast (show 1 < k by omega)
  have hnReal : (1 : Real) <= n := by exact_mod_cast hn
  have hInv : Inv.inv (k : Real) < 1 := by
    simpa only [one_div, inv_one] using one_div_lt_one_div_of_lt Real.zero_lt_one hkGt
  exact lt_of_lt_of_le hInv hnReal
theorem integrableOn_psi_root_mul_robinRealWeight
    {n k : Nat} (hn : 1 <= n) (hk : 2 <= k) {x : Real} (hx : 1 < x) :
    IntegrableOn (fun t : Real =>
      Chebyshev.psi (t^(Inv.inv (k : Real))) * robinRealWeight n t) (Ioi x) := by
  have hMain := integrableOn_rpow_mul_robinRealWeight hx (inv_nat_lt_nat_of_two_le hn hk)
  have hPsiMeas : Measurable (fun t : Real => Chebyshev.psi (t^(Inv.inv (k : Real)))) :=
    Chebyshev.psi_mono.measurable.comp (by fun_prop)
  have hWeightMeas : Measurable (robinRealWeight n) := by unfold robinRealWeight; fun_prop
  apply Integrable.mono' (hMain.const_mul (Real.log 4 + 4))
    (hPsiMeas.mul hWeightMeas).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htOne : 1 < t := lt_trans hx ht
  have htNonneg : 0 <= t := le_of_lt (lt_trans Real.zero_lt_one htOne)
  have hWeight := robinRealWeight_nonneg (n := n) htOne
  dsimp only [Pi.mul_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Chebyshev.psi_nonneg _) hWeight)]
  calc
    _ <= ((Real.log 4 + 4) * t^(Inv.inv (k : Real))) * robinRealWeight n t :=
      mul_le_mul_of_nonneg_right (Chebyshev.psi_le_const_mul_self (Real.rpow_nonneg htNonneg _)) hWeight
    _ = _ := by ring
/-- Each complete root-scale prime-power tail is an elementary real-power
kernel plus a weighted psi error whose bound is already proved. -/
theorem integral_psi_root_mul_robinRealWeight_eq
    {n k : Nat} (hn : 1 <= n) (hk : 2 <= k) {x : Real} (hx : 1 < x) :
    integral (volume.restrict (Ioi x)) (fun t : Real =>
        Chebyshev.psi (t^(Inv.inv (k : Real))) * robinRealWeight n t) =
      (robinZeroKernel n ((Inv.inv (k : Real)) : Complex) x).re +
        Inv.inv (k : Real) * robinPsiWeightedErrorIntegral (k * n) (x^(Inv.inv (k : Real))) := by
  have hPsi := integrableOn_psi_root_mul_robinRealWeight hn hk hx
  have hMain := integrableOn_rpow_mul_robinRealWeight hx (inv_nat_lt_nat_of_two_le hn hk)
  have hError : IntegrableOn (fun t : Real =>
      (Chebyshev.psi (t^(Inv.inv (k : Real))) - t^(Inv.inv (k : Real))) * robinRealWeight n t) (Ioi x) := by
    apply IntegrableOn.congr_fun (hPsi.sub hMain) _ measurableSet_Ioi
    intro t ht
    dsimp only [Pi.sub_apply]
    ring
  calc
    _ = integral (volume.restrict (Ioi x)) (fun t : Real =>
        t^(Inv.inv (k : Real)) * robinRealWeight n t) +
      integral (volume.restrict (Ioi x)) (fun t : Real =>
        (Chebyshev.psi (t^(Inv.inv (k : Real))) - t^(Inv.inv (k : Real))) * robinRealWeight n t) := by
      rw [<- integral_add hMain hError]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      ring
    _ = _ := by
      rw [integral_rpow_mul_robinRealWeight n _ hx,
        integral_root_mul_robinRealWeight (fun u : Real => Chebyshev.psi u - u) n k (by omega) hx]
      simp only [Complex.ofReal_inv, robinPsiWeightedErrorIntegral]
def robinPrimePowerWeightedTail (n : Nat) (x : Real) : Real :=
  integral (volume.restrict (Ioi x)) (fun t : Real =>
    (Chebyshev.psi t - Chebyshev.theta t) * robinRealWeight n t)
theorem integrableOn_robinPrimePowerWeightedTail
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 1 < x) :
    IntegrableOn (fun t : Real =>
      (Chebyshev.psi t - Chebyshev.theta t) * robinRealWeight n t) (Ioi x) := by
  have hTwo := integrableOn_psi_root_mul_robinRealWeight hn (by norm_num : 2 <= (2 : Nat)) hx
  have hThree := integrableOn_psi_root_mul_robinRealWeight hn (by norm_num : 2 <= (3 : Nat)) hx
  have hFive := integrableOn_psi_root_mul_robinRealWeight hn (by norm_num : 2 <= (5 : Nat)) hx
  have hWeightMeas : Measurable (robinRealWeight n) := by unfold robinRealWeight; fun_prop
  apply Integrable.mono' ((hTwo.add hThree).add hFive)
    (((Chebyshev.psi_mono.measurable.sub Chebyshev.theta_mono.measurable).mul hWeightMeas).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hWeight := robinRealWeight_nonneg (n := n) (lt_trans hx ht)
  dsimp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi t)) hWeight)]
  simpa only [add_mul, Nat.cast_ofNat] using
    mul_le_mul_of_nonneg_right (Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi t) hWeight
theorem robinPrimePowerWeightedTail_le_three_root_integrals
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 1 < x) :
    robinPrimePowerWeightedTail n x <=
      integral (volume.restrict (Ioi x)) (fun t : Real => Chebyshev.psi (t^(Inv.inv (2 : Real))) * robinRealWeight n t) +
      integral (volume.restrict (Ioi x)) (fun t : Real => Chebyshev.psi (t^(Inv.inv (3 : Real))) * robinRealWeight n t) +
      integral (volume.restrict (Ioi x)) (fun t : Real => Chebyshev.psi (t^(Inv.inv (5 : Real))) * robinRealWeight n t) := by
  have hTwo := integrableOn_psi_root_mul_robinRealWeight hn (by norm_num : 2 <= (2 : Nat)) hx
  have hThree := integrableOn_psi_root_mul_robinRealWeight hn (by norm_num : 2 <= (3 : Nat)) hx
  have hFive := integrableOn_psi_root_mul_robinRealWeight hn (by norm_num : 2 <= (5 : Nat)) hx
  have hAdd := integral_add (hTwo.add hThree) hFive
  simp only [Pi.add_apply] at hAdd
  rw [integral_add hTwo hThree] at hAdd
  norm_num at hAdd
  norm_num
  have hMono : robinPrimePowerWeightedTail n x <= integral (volume.restrict (Ioi x))
      (fun t : Real =>
        Chebyshev.psi (t^(Inv.inv (2 : Real))) * robinRealWeight n t +
        Chebyshev.psi (t^(Inv.inv (3 : Real))) * robinRealWeight n t +
        Chebyshev.psi (t^(Inv.inv (5 : Real))) * robinRealWeight n t) := by
    unfold robinPrimePowerWeightedTail
    apply integral_mono_ae (integrableOn_robinPrimePowerWeightedTail hn hx) ((hTwo.add hThree).add hFive)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp only [Pi.add_apply]
    simpa only [add_mul, Nat.cast_ofNat] using
      mul_le_mul_of_nonneg_right (Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi t)
        (robinRealWeight_nonneg (n := n) (lt_trans hx ht))
  norm_num at hMono
  exact hMono.trans_eq hAdd
theorem three_root_integrals_le_robinPrimePowerWeightedTail
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 1 < x) :
    integral (volume.restrict (Ioi x)) (fun t : Real => Chebyshev.psi (t^(Inv.inv (2 : Real))) * robinRealWeight n t) +
      integral (volume.restrict (Ioi x)) (fun t : Real => Chebyshev.psi (t^(Inv.inv (3 : Real))) * robinRealWeight n t) +
      integral (volume.restrict (Ioi x)) (fun t : Real => Chebyshev.psi (t^(Inv.inv (7 : Real))) * robinRealWeight n t) <=
        robinPrimePowerWeightedTail n x := by
  have hTwo := integrableOn_psi_root_mul_robinRealWeight hn (by norm_num : 2 <= (2 : Nat)) hx
  have hThree := integrableOn_psi_root_mul_robinRealWeight hn (by norm_num : 2 <= (3 : Nat)) hx
  have hSeven := integrableOn_psi_root_mul_robinRealWeight hn (by norm_num : 2 <= (7 : Nat)) hx
  have hAdd := integral_add (hTwo.add hThree) hSeven
  simp only [Pi.add_apply] at hAdd
  rw [integral_add hTwo hThree] at hAdd
  norm_num at hAdd
  norm_num
  have hMono : integral (volume.restrict (Ioi x)) (fun t : Real =>
      Chebyshev.psi (t^(Inv.inv (2 : Real))) * robinRealWeight n t +
      Chebyshev.psi (t^(Inv.inv (3 : Real))) * robinRealWeight n t +
      Chebyshev.psi (t^(Inv.inv (7 : Real))) * robinRealWeight n t) <=
      robinPrimePowerWeightedTail n x := by
    unfold robinPrimePowerWeightedTail
    apply integral_mono_ae ((hTwo.add hThree).add hSeven) (integrableOn_robinPrimePowerWeightedTail hn hx)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp only [Pi.add_apply]
    have htNonneg : 0 <= t := le_of_lt (lt_trans Real.zero_lt_one (lt_trans hx ht))
    simpa only [add_mul, Nat.cast_ofNat] using
      mul_le_mul_of_nonneg_right (Chebyshev.psi_sub_theta_ge_psi_add_psi_add_psi htNonneg)
        (robinRealWeight_nonneg (n := n) (lt_trans hx ht))
  norm_num at hMono
  exact hAdd.symm.trans_le hMono
def robinRootPsiTailUpper (n k : Nat) (x : Real) : Real :=
  (robinZeroKernel n ((Inv.inv (k : Real)) : Complex) x).re +
    Inv.inv (k : Real) * robinPsiWeightedErrorScalar (k * n) (x^(Inv.inv (k : Real)))
def robinRootPsiTailLower (n k : Nat) (x : Real) : Real :=
  (robinZeroKernel n ((Inv.inv (k : Real)) : Complex) x).re +
    Inv.inv (k : Real) * (-robinPsiWeightedErrorScalar (k * n) (x^(Inv.inv (k : Real))) -
      Real.log (2 * Real.pi) * (x^(Inv.inv (k : Real)))^(-((k * n : Nat) : Real)) *
        Inv.inv (Real.log (x^(Inv.inv (k : Real)))))
theorem integral_psi_root_mul_robinRealWeight_bounds
    {n k : Nat} (hn : 1 <= n) (hk : 2 <= k)
    {x : Real} (hx : 1 < x) (hRoot : 2 <= x^(Inv.inv (k : Real))) :
    And (robinRootPsiTailLower n k x <=
        integral (volume.restrict (Ioi x)) (fun t : Real =>
          Chebyshev.psi (t^(Inv.inv (k : Real))) * robinRealWeight n t))
      (integral (volume.restrict (Ioi x)) (fun t : Real =>
          Chebyshev.psi (t^(Inv.inv (k : Real))) * robinRealWeight n t) <=
        robinRootPsiTailUpper n k x) := by
  have hkn : 1 <= k * n := by nlinarith
  have hBounds := robinPsiWeightedErrorIntegral_bounds_all hkn hRoot
  have hkNonneg : 0 <= Inv.inv (k : Real) := inv_nonneg.mpr (Nat.cast_nonneg k)
  rw [integral_psi_root_mul_robinRealWeight_eq hn hk hx]
  constructor
  . exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hBounds.1 hkNonneg)
  . exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hBounds.2 hkNonneg)
theorem two_le_root_of_pow_le
    {k : Nat} (hk : 0 < k) {x : Real} (hx : (2 : Real)^k <= x) :
    2 <= x^(Inv.inv (k : Real)) := by
  have hkPos : (0 : Real) < k := by exact_mod_cast hk
  have hPower : ((2 : Real)^k)^(Inv.inv (k : Real)) = 2 := by
    rw [<- Real.rpow_natCast, <- Real.rpow_mul (by norm_num : (0 : Real) <= 2)]
    have hCancel : (k : Real) * Inv.inv (k : Real) = 1 := by field_simp
    rw [hCancel, Real.rpow_one]
  have hCompare := Real.rpow_le_rpow (by positivity : (0 : Real) <= 2^k) hx (inv_nonneg.mpr hkPos.le)
  rw [hPower] at hCompare
  exact hCompare
/-- Explicit cumulative prime-power bounds. They depend only on the already
proved Robin zero scalar at four root scales, not an assumed pointwise
prime-power envelope. -/
theorem robinPrimePowerWeightedTail_root_bounds
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 128 <= x) :
    And (robinRootPsiTailLower n 2 x + robinRootPsiTailLower n 3 x + robinRootPsiTailLower n 7 x <=
        robinPrimePowerWeightedTail n x)
      (robinPrimePowerWeightedTail n x <=
        robinRootPsiTailUpper n 2 x + robinRootPsiTailUpper n 3 x + robinRootPsiTailUpper n 5 x) := by
  have hxOne : 1 < x := by linarith
  have hRootTwo : 2 <= x^(Inv.inv ((2 : Nat) : Real)) :=
    two_le_root_of_pow_le (by norm_num : 0 < (2 : Nat)) (by norm_num; linarith)
  have hRootThree : 2 <= x^(Inv.inv ((3 : Nat) : Real)) :=
    two_le_root_of_pow_le (by norm_num : 0 < (3 : Nat)) (by norm_num; linarith)
  have hRootFive : 2 <= x^(Inv.inv ((5 : Nat) : Real)) :=
    two_le_root_of_pow_le (by norm_num : 0 < (5 : Nat)) (by norm_num; linarith)
  have hRootSeven : 2 <= x^(Inv.inv ((7 : Nat) : Real)) :=
    two_le_root_of_pow_le (by norm_num : 0 < (7 : Nat)) (by norm_num; linarith)
  have hTwo := integral_psi_root_mul_robinRealWeight_bounds hn (by norm_num : 2 <= (2 : Nat)) hxOne hRootTwo
  have hThree := integral_psi_root_mul_robinRealWeight_bounds hn (by norm_num : 2 <= (3 : Nat)) hxOne hRootThree
  have hFive := integral_psi_root_mul_robinRealWeight_bounds hn (by norm_num : 2 <= (5 : Nat)) hxOne hRootFive
  have hSeven := integral_psi_root_mul_robinRealWeight_bounds hn (by norm_num : 2 <= (7 : Nat)) hxOne hRootSeven
  have hUpper := robinPrimePowerWeightedTail_le_three_root_integrals hn hxOne
  have hLower := three_root_integrals_le_robinPrimePowerWeightedTail hn hxOne
  constructor
  . exact (add_le_add (add_le_add hTwo.1 hThree.1) hSeven.1).trans hLower
  . exact hUpper.trans (add_le_add (add_le_add hTwo.2 hThree.2) hFive.2)
end
end Robin1984
end
-- Module Robin1984.Equivalence.PrimePowerFirstWeightBounds
section
namespace Robin1984
noncomputable section
variable [D : Premises]
theorem robinZeroKernel_third_one_lower {x : Real} (hx : 1 < x) :
    (3 / 2 : Real) * x^(-(2 / 3 : Real)) * Inv.inv (Real.log x) -
      (3 / 4 : Real) * x^(-(2 / 3 : Real)) * Inv.inv ((Real.log x)^2) <=
        (robinZeroKernel 1 (1 / 3 : Complex) x).re := by
  have hF := robinZeroKernel_ofReal_eq_main_add_signed_tail 1
    (r := (1 / 3 : Real)) (by norm_num) hx
  have hBound := robinCpowLogTail_ofReal_re_le (a := -(2 / 3 : Real)) (by norm_num) 2 hx
  norm_num at hF hBound
  linarith
theorem robinZeroKernel_fifth_one_upper {x : Real} (hx : 1 < x) :
    (robinZeroKernel 1 (1 / 5 : Complex) x).re <=
      (5 / 4 : Real) * x^(-(4 / 5 : Real)) * Inv.inv (Real.log x) := by
  have hF := robinZeroKernel_ofReal_eq_main_add_signed_tail 1
    (r := (1 / 5 : Real)) (by norm_num) hx
  have hNonneg := robinCpowLogTail_ofReal_re_nonneg (-(4 / 5 : Real)) 2 hx
  norm_num at hF hNonneg
  linarith
/-- Normalize every root error in the same original-x units before estimating. -/
theorem robin_root_error_scalar_eq
    {n k : Nat} (hn : 1 <= n) (hk : 2 <= k) {x : Real} (hx : 1 < x) :
    Inv.inv (k : Real) * robinPsiWeightedErrorScalar (k * n) (x^(Inv.inv (k : Real))) =
      (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
        x^((1 / 2 : Real) * Inv.inv (k : Real) - n) * Inv.inv (Real.log x) *
          (((k * n : Nat) : Real) + (k : Real) * Inv.inv (Real.log x) +
            4 * (k : Real)^2 * Inv.inv (((2 * (k * n) - 1 : Nat) : Real) * (Real.log x)^2)) := by
  have hxPos : 0 < x := lt_trans Real.zero_lt_one hx
  have hkPos : (0 : Real) < k := by exact_mod_cast (show 0 < k by omega)
  have hkn : 1 <= k * n := by nlinarith
  have hOddNat : 0 < 2 * (k * n) - 1 := by omega
  have hOdd : Not (((2 * (k * n) - 1 : Nat) : Real) = 0) := by
    exact_mod_cast (Nat.ne_of_gt hOddNat)
  have hExp : Inv.inv (k : Real) * ((1 / 2 : Real) - ((k * n : Nat) : Real)) =
      (1 / 2 : Real) * Inv.inv (k : Real) - n := by
    rw [Nat.cast_mul]
    field_simp [hkPos.ne'] <;> ring
  unfold robinPsiWeightedErrorScalar
  rw [<- Real.rpow_mul hxPos.le, Real.log_rpow hxPos, hExp]
  field_simp [hkPos.ne', (Real.log_pos hx).ne', hOdd] <;> ring
theorem robin_log_ge_nine {x : Real} (hx : 20000 <= x) :
    9 <= Real.log x := by
  have h : Real.log ((2 : Real)^14) <= Real.log x :=
    Real.log_le_log (by positivity) (by norm_num; linarith)
  rw [Real.log_pow] at h
  have hTwo := robin_log_two_lower
  norm_num at h
  linarith
/-- Exact rational-power certification, before any rounded coefficient is used. -/
theorem robin_rpow_neg_div_le_of_pow
    {x b : Real} {a d : Nat} (hx : 0 < x) (hb : 0 <= b) (hd : 0 < d)
    (h : 1 <= b^d * x^a) : x^(-((a : Real) / (d : Real))) <= b := by
  have hdPos : (0 : Real) < d := by exact_mod_cast hd
  apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg hx.le _) hb hdPos).mp
  rw [<- Real.rpow_mul hx.le]
  have hExp : (-((a : Real) / (d : Real))) * (d : Real) = -(a : Real) := by
    field_simp
  rw [hExp, Real.rpow_neg hx.le, Real.rpow_natCast, Real.rpow_natCast]
  have hPos := pow_pos hx a
  have hCancel : Inv.inv (x^a) * x^a = 1 := by field_simp
  nlinarith
theorem robin_root_power_ratios {x : Real} (hx : 20000 <= x) :
    And (x^(-(2 / 15 : Real)) <= 27 / 100)
      (And (x^(-(1 / 12 : Real)) <= 11 / 25)
        (And (x^(-(1 / 6 : Real)) <= 1 / 5)
          (x^(-(7 / 30 : Real)) <= 1 / 10))) := by
  have hxPos : 0 < x := by linarith
  have hTwo : x^(-(2 / 15 : Real)) <= 27 / 100 := by
    apply robin_rpow_neg_div_le_of_pow (a := 2) (d := 15) hxPos (by norm_num) (by omega)
    have hPow : (20000 : Real)^2 <= x^2 := by gcongr
    norm_num at hPow
    norm_num
    nlinarith
  have hTwelve : x^(-(1 / 12 : Real)) <= 11 / 25 := by
    have h := robin_rpow_neg_div_le_of_pow (a := 1) (d := 12) (b := (11 / 25 : Real))
      hxPos (by norm_num) (by omega) (by norm_num; linarith)
    norm_num at h
    exact h
  have hSix : x^(-(1 / 6 : Real)) <= 1 / 5 := by
    have h := robin_rpow_neg_div_le_of_pow (a := 1) (d := 6) (b := (1 / 5 : Real))
      hxPos (by norm_num) (by omega) (by norm_num; linarith)
    norm_num at h
    exact h
  have hThirty : x^(-(7 / 30 : Real)) <= 1 / 10 := by
    apply robin_rpow_neg_div_le_of_pow (a := 7) (d := 30) hxPos (by norm_num) (by omega)
    have hPow : (20000 : Real)^7 <= x^7 := by gcongr
    norm_num at hPow
    norm_num
    linarith
  exact And.intro hTwo (And.intro hTwelve (And.intro hSix hThirty))
theorem robin_root_error_one_upper
    {k : Nat} (hk : 2 <= k) {x : Real} (hx : 20000 <= x) :
    Inv.inv (k : Real) * robinPsiWeightedErrorScalar k (x^(Inv.inv (k : Real))) <=
      (1 / 20 : Real) * x^((1 / 2 : Real) * Inv.inv (k : Real) - 1) *
        Inv.inv (Real.log x) *
          ((k : Real) + (k : Real) / 9 + 4 * (k : Real)^2 /
            (((2 * k - 1 : Nat) : Real) * 81)) := by
  have hxOne : 1 < x := by linarith
  have hLog := robin_log_ge_nine hx
  have hLogPos := Real.log_pos hxOne
  have hq : Inv.inv (Real.log x) <= (1 / 9 : Real) := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : Real) < 9) hLog
  have hqNonneg : 0 <= Inv.inv (Real.log x) := inv_nonneg.mpr hLogPos.le
  have hOddNat : 0 < 2 * k - 1 := by omega
  have hOdd : (0 : Real) < ((2 * k - 1 : Nat) : Real) := by exact_mod_cast hOddNat
  have hBracket : (k : Real) + (k : Real) * Inv.inv (Real.log x) +
      4 * (k : Real)^2 * Inv.inv (((2 * k - 1 : Nat) : Real) * (Real.log x)^2) <=
      (k : Real) + (k : Real) / 9 + 4 * (k : Real)^2 /
        (((2 * k - 1 : Nat) : Real) * 81) := by
    rw [mul_inv, <- inv_pow]
    have hqSq : (Inv.inv (Real.log x))^2 <= (1 / 9 : Real)^2 := by gcongr
    calc
      _ <= (k : Real) + (k : Real) * (1 / 9 : Real) +
          4 * (k : Real)^2 * (Inv.inv (((2 * k - 1 : Nat) : Real)) * (1 / 9 : Real)^2) := by
        gcongr
      _ = _ := by field_simp; ring
  have hBracketNonneg : 0 <= (k : Real) + (k : Real) * Inv.inv (Real.log x) +
      4 * (k : Real)^2 * Inv.inv (((2 * k - 1 : Nat) : Real) * (Real.log x)^2) := by positivity
  have hEq := robin_root_error_scalar_eq (n := 1) (by omega) hk hxOne
  simp only [Nat.mul_one, Nat.cast_one] at hEq
  rw [hEq]
  calc
    _ <= (1 / 20 : Real) * x^((1 / 2 : Real) * Inv.inv (k : Real) - 1) *
        Inv.inv (Real.log x) *
        ((k : Real) + (k : Real) * Inv.inv (Real.log x) +
          4 * (k : Real)^2 * Inv.inv (((2 * k - 1 : Nat) : Real) * (Real.log x)^2)) := by
      gcongr
      exact robin_zero_constant_le_one_twentieth
    _ <= _ := by gcongr
theorem robin_scaled_rpow_log_le
    {x r s a b : Real} (hx : 1 < x) (ha : 0 <= a) (h : x^s <= b) :
    a * x^(r + s) * Inv.inv (Real.log x) <=
      a * b * (x^r * Inv.inv (Real.log x)) := by
  have hxPos : 0 < x := lt_trans Real.zero_lt_one hx
  have hLogPos := Real.log_pos hx
  have hScale : 0 <= x^r * Inv.inv (Real.log x) := by positivity
  rw [Real.rpow_add hxPos]
  calc
    _ = a * x^s * (x^r * Inv.inv (Real.log x)) := by ring
    _ <= _ := by gcongr
theorem robin_root_error_one_normalized
    {k : Nat} (hk : 2 <= k) {x b : Real} (hx : 20000 <= x)
    (hPower : x^((1 / 2 : Real) * Inv.inv (k : Real) - 1 / 3) <= b) :
    Inv.inv (k : Real) * robinPsiWeightedErrorScalar k (x^(Inv.inv (k : Real))) <=
      ((1 / 20 : Real) *
        ((k : Real) + (k : Real) / 9 + 4 * (k : Real)^2 /
          (((2 * k - 1 : Nat) : Real) * 81)) * b) *
            (x^(-(2 / 3 : Real)) * Inv.inv (Real.log x)) := by
  have hxOne : 1 < x := by linarith
  have hOddNat : 0 < 2 * k - 1 := by omega
  have hOdd : (0 : Real) < ((2 * k - 1 : Nat) : Real) := by exact_mod_cast hOddNat
  have hCoef : 0 <= (1 / 20 : Real) *
      ((k : Real) + (k : Real) / 9 + 4 * (k : Real)^2 /
        (((2 * k - 1 : Nat) : Real) * 81)) := by positivity
  have h := robin_scaled_rpow_log_le (r := -(2 / 3 : Real)) hxOne hCoef hPower
  have hExp : -(2 / 3 : Real) + ((1 / 2 : Real) * Inv.inv (k : Real) - 1 / 3) =
      (1 / 2 : Real) * Inv.inv (k : Real) - 1 := by ring
  rw [hExp] at h
  have hUpper := robin_root_error_one_upper hk hx
  nlinarith
/-- The complete prime-power upper tail used by Robin's Mertens estimate.
All three root errors are bounded before their common scale is compared. -/
theorem robinPrimePowerWeightedTail_one_upper
    {x : Real} (hx : 20000 <= x) :
    robinPrimePowerWeightedTail 1 x <=
      (robinZeroKernel 1 (1 / 2 : Complex) x).re +
        (4 / 3 : Real) * (robinZeroKernel 1 (1 / 3 : Complex) x).re := by
  have hxOne : 1 < x := by linarith
  have hLogPos := Real.log_pos hxOne
  have hScale : 0 <= x^(-(2 / 3 : Real)) * Inv.inv (Real.log x) := by positivity
  have hRatios := robin_root_power_ratios hx
  have hTwo := robin_root_error_one_normalized (k := 2) (by omega) hx
    (b := (11 / 25 : Real)) (by norm_num; exact hRatios.2.1)
  have hThree := robin_root_error_one_normalized (k := 3) (by omega) hx
    (b := (1 / 5 : Real)) (by norm_num; exact hRatios.2.2.1)
  have hFive := robin_root_error_one_normalized (k := 5) (by omega) hx
    (b := (1 / 10 : Real)) (by norm_num; exact hRatios.2.2.2)
  norm_num at hTwo hThree hFive
  have hTwoBound : (1 / 2 : Real) * robinPsiWeightedErrorScalar 2 (x^(1 / 2 : Real)) <=
      (51 / 1000 : Real) * (x^(-(2 / 3 : Real)) * Inv.inv (Real.log x)) := by nlinarith
  have hThreeBound : (1 / 3 : Real) * robinPsiWeightedErrorScalar 3 (x^(1 / 3 : Real)) <=
      (35 / 1000 : Real) * (x^(-(2 / 3 : Real)) * Inv.inv (Real.log x)) := by nlinarith
  have hFiveBound : (1 / 5 : Real) * robinPsiWeightedErrorScalar 5 (x^(1 / 5 : Real)) <=
      (29 / 1000 : Real) * (x^(-(2 / 3 : Real)) * Inv.inv (Real.log x)) := by nlinarith
  have hFifthPower := robin_scaled_rpow_log_le (r := -(2 / 3 : Real)) hxOne
    (by norm_num : (0 : Real) <= 5 / 4) hRatios.1
  norm_num at hFifthPower
  have hFifth := robinZeroKernel_fifth_one_upper hxOne
  have hFifthBound : (robinZeroKernel 1 (1 / 5 : Complex) x).re <=
      (27 / 80 : Real) * (x^(-(2 / 3 : Real)) * Inv.inv (Real.log x)) := by nlinarith
  have hq : Inv.inv (Real.log x) <= (1 / 9 : Real) := by
    simpa only [one_div] using
      one_div_le_one_div_of_le (by norm_num : (0 : Real) < 9) (robin_log_ge_nine hx)
  have hCorrection : (3 / 4 : Real) * x^(-(2 / 3 : Real)) * Inv.inv ((Real.log x)^2) <=
      (1 / 12 : Real) * (x^(-(2 / 3 : Real)) * Inv.inv (Real.log x)) := by
    rw [<- inv_pow]
    have h := mul_le_mul_of_nonneg_right hq hScale
    nlinarith
  have hThirdLower := robinZeroKernel_third_one_lower hxOne
  have hThirdBound : (17 / 12 : Real) * (x^(-(2 / 3 : Real)) * Inv.inv (Real.log x)) <=
      (robinZeroKernel 1 (1 / 3 : Complex) x).re := by nlinarith
  have hRoot := (robinPrimePowerWeightedTail_root_bounds (n := 1) (by omega)
    (by linarith : 128 <= x)).2
  unfold robinRootPsiTailUpper at hRoot
  norm_num at hRoot
  linarith
end
end Robin1984
end
-- Module Robin1984.Equivalence.LargeHeightExplicitBounds
section
namespace Robin1984
noncomputable section
variable [D : Premises]
/-- Algebraic proof of the decreasing logarithmic power ratio after its maximum. -/
theorem robin_log_mul_rpow_neg_le
    {b x r : Real} (hb : 1 < b) (hbx : b <= x) (hr : 0 < r)
    (hStart : 1 <= r * Real.log b) :
    Real.log x * x^(-r) <= Real.log b * b^(-r) := by
  have hbPos : 0 < b := by linarith
  have hxPos : 0 < x := by linarith
  let t : Real := (x / b)^r
  have ht : 1 <= t := Real.one_le_rpow ((one_le_div hbPos).mpr hbx) hr.le
  have htPos : 0 < t := by linarith
  have hLogT : Real.log t = r * (Real.log x - Real.log b) := by
    dsimp [t]
    rw [Real.log_rpow (div_pos hxPos hbPos), Real.log_div hxPos.ne' hbPos.ne']
  have hLog := Real.log_le_sub_one_of_pos htPos
  have hFirst : Real.log x <= Real.log b * t := by nlinarith
  have hEq : t * x^(-r) = b^(-r) := by
    dsimp [t]
    rw [Real.div_rpow hxPos.le hbPos.le, Real.rpow_neg hxPos.le, Real.rpow_neg hbPos.le]
    have hXPow : Not (x^r = 0) := (Real.rpow_pos_of_pos hxPos r).ne'
    field_simp
  have h := mul_le_mul_of_nonneg_right hFirst (Real.rpow_nonneg hxPos.le (-r))
  calc
    _ <= (Real.log b * t) * x^(-r) := h
    _ = _ := by rw [mul_assoc, hEq]
theorem robin_74500_power_sixth :
    (74500 : Real)^(-(1 / 6 : Real)) <= (1549 / 10000 : Real) := by
  have h := robin_rpow_neg_div_le_of_pow (x := (74500 : Real)) (a := 1) (d := 6)
    (b := (1549 / 10000 : Real)) (by norm_num) (by norm_num) (by omega) (by norm_num)
  norm_num at h
  exact h
theorem robin_log_times_sixth_power_bound {H : Real} (hH : 74500 <= H) :
    Real.log H * H^(-(1 / 6 : Real)) <= (87 / 50 : Real) := by
  have hMono := robin_log_mul_rpow_neg_le (b := (74500 : Real)) (by norm_num) hH
    (r := (1 / 6 : Real)) (by norm_num)
    (by nlinarith [robin_log_74500_bounds.1])
  have hProduct : Real.log (74500 : Real) * (74500 : Real)^(-(1 / 6 : Real)) <=
      (1123 / 100 : Real) * (1549 / 10000 : Real) := by
    exact mul_le_mul robin_log_74500_bounds.2 robin_74500_power_sixth
      (Real.rpow_nonneg (by norm_num : (0 : Real) <= 74500) _)
      (by norm_num : (0 : Real) <= 1123 / 100)
  nlinarith
theorem robin_large_height_log_and_powers {H : Real} (hH : 74500 <= H) :
    And ((56 / 5 : Real) <= Real.log H)
      (And (H^(-(1 / 4 : Real)) <= (61 / 1000 : Real))
        (H^(-(1 / 2 : Real)) <= (1 / 272 : Real))) := by
  have hHPos : 0 < H := by linarith
  have hLog := Real.log_le_log (by norm_num : (0 : Real) < 74500) hH
  have hQuarter := robin_rpow_neg_div_le_of_pow (a := 1) (d := 4) (b := (61 / 1000 : Real))
    hHPos (by norm_num) (by omega) (by norm_num; linarith)
  have hHalf := robin_rpow_neg_div_le_of_pow (a := 1) (d := 2) (b := (1 / 272 : Real))
    hHPos (by norm_num) (by omega) (by norm_num; linarith)
  norm_num at hQuarter hHalf
  exact And.intro (robin_log_74500_bounds.1.trans hLog) (And.intro hQuarter hHalf)
theorem robin_sqrt_two_lower : (7071 / 5000 : Real) <= Real.sqrt 2 := by
  have hSquare := Real.sq_sqrt (by norm_num : (0 : Real) <= 2)
  have hNonneg := Real.sqrt_nonneg (2 : Real)
  nlinarith
theorem robin_fourth_root_two_upper : (2 : Real)^(1 / 4 : Real) <= (119 / 100 : Real) := by
  apply (Real.rpow_le_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : Real) < 4)).mp
  rw [<- Real.rpow_mul (by norm_num : (0 : Real) <= 2)]
  norm_num [Real.rpow_natCast]
end
end Robin1984
end
-- Module Robin1984.NicolasLandau.MertensWeightedBound
section
namespace Robin1984
noncomputable section
variable [D : Premises]
open MeasureTheory Set
theorem robin_theta_tail_eq_psi_sub_prime_power {x : Real} (hx : 2 <= x) :
    nicolasK x = robinPsiWeightedErrorIntegral 1 x - robinPrimePowerWeightedTail 1 x := by
  have hPsi := integrableOn_robinPsiWeightedError_one hx
  have hPowers := integrableOn_robinPrimePowerWeightedTail (n := 1) (by omega)
    (by linarith : 1 < x)
  unfold nicolasK robinPsiWeightedErrorIntegral robinPrimePowerWeightedTail
  rw [<- integral_sub hPsi hPowers]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  have htX : x < t := ht
  rw [robinRealWeight_one_eq_nicolasTailKernel (by linarith : 1 < t)]
  unfold nicolasThetaError
  ring
/-- Every term is in the original x-normalization; no theta endpoint estimate
is assumed here. -/
def robinMertensWeightedScalar (x : Real) : Real :=
  (2 + (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi))) *
      x^(-(1 / 2 : Real)) * Inv.inv (Real.log x) +
    ((Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) - 2) *
      x^(-(1 / 2 : Real)) * Inv.inv ((Real.log x)^2) +
    (8 + 4 * (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi))) *
      x^(-(1 / 2 : Real)) * Inv.inv ((Real.log x)^3) +
    2 * x^(-(2 / 3 : Real)) * Inv.inv (Real.log x) +
    Real.log (2 * Real.pi) * x^(-(1 : Real)) * Inv.inv (Real.log x)
theorem robin_prime_power_sub_psi_tail_le_scalar
    {x : Real} (hx : 20000 <= x) :
    robinPrimePowerWeightedTail 1 x - robinPsiWeightedErrorIntegral 1 x <=
      robinMertensWeightedScalar x := by
  have hxOne : 1 < x := by linarith
  have hPower := robinPrimePowerWeightedTail_one_upper hx
  have hHalf := robinZeroKernel_half_one_upper hxOne
  have hThird := robinZeroKernel_third_one_upper hxOne
  have hPsi := (robinPsiWeightedErrorIntegral_bounds_all (n := 1) (by omega)
    (by linarith : 2 <= x)).1
  have hScalar : robinPsiWeightedErrorScalar 1 x =
      (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
        x^(-(1 / 2 : Real)) *
          (Inv.inv (Real.log x) + Inv.inv ((Real.log x)^2) +
            4 * Inv.inv ((Real.log x)^3)) := by
    unfold robinPsiWeightedErrorScalar
    norm_num
    field_simp [(Real.log_pos hxOne).ne']
  rw [hScalar] at hPsi
  norm_num at hPsi
  unfold robinMertensWeightedScalar
  linarith
end
end Robin1984
end
-- Module Robin1984.Analytic.MertensExplicitCoefficient
section
namespace Robin1984
noncomputable section
variable [D : Premises]
theorem robinMertensWeightedScalar_normalized {H : Real} (hH : 1 < H) :
    robinMertensWeightedScalar H = (H^(-(1 / 2 : Real)) * Inv.inv (Real.log H)) *
      ((2 + (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi))) +
        ((Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) - 2) * Inv.inv (Real.log H) +
        (8 + 4 * (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi))) * (Inv.inv (Real.log H))^2 +
        2 * H^(-(1 / 6 : Real)) + Real.log (2 * Real.pi) * H^(-(1 / 2 : Real))) := by
  have hHPos : 0 < H := by linarith
  have hThird : H^(-(2 / 3 : Real)) = H^(-(1 / 2 : Real)) * H^(-(1 / 6 : Real)) := by
    rw [<- Real.rpow_add hHPos]
    norm_num
  have hFull : H^(-(1 : Real)) = H^(-(1 / 2 : Real)) * H^(-(1 / 2 : Real)) := by
    rw [<- Real.rpow_add hHPos]
    norm_num
  unfold robinMertensWeightedScalar
  rw [hThird, hFull]
  simp only [<- inv_pow]
  ring
theorem robinMertensWeightedScalar_lt_113_div_50
    {H : Real} (hH : 74500 <= H) :
    robinMertensWeightedScalar H <
      (113 / 50 : Real) * (H^(-(1 / 2 : Real)) * Inv.inv (Real.log H)) := by
  have hHOne : 1 < H := by linarith
  have hHPos : 0 < H := by linarith
  have hLogPos := Real.log_pos hHOne
  have hData := robin_large_height_log_and_powers hH
  have hQ : Inv.inv (Real.log H) <= (5 / 56 : Real) := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : Real) < 56 / 5) hData.1
    norm_num only [one_div, inv_div, inv_inv] at h
    exact h
  have hQNonneg : 0 <= Inv.inv (Real.log H) := inv_nonneg.mpr hLogPos.le
  have hQSq : (Inv.inv (Real.log H))^2 <= (5 / 56 : Real)^2 := by gcongr
  have hLogQ : Real.log H * Inv.inv (Real.log H) = 1 := by field_simp
  have hSixth : H^(-(1 / 6 : Real)) <= (87 / 50 : Real) * Inv.inv (Real.log H) := by
    have h := mul_le_mul_of_nonneg_right (robin_log_times_sixth_power_bound hH) hQNonneg
    calc
      _ = (Real.log H * H^(-(1 / 6 : Real))) * Inv.inv (Real.log H) := by
        rw [mul_right_comm, hLogQ, one_mul]
      _ <= _ := h
  have hC := mul_le_mul_of_nonneg_right robin_zero_constant_le_one_twentieth
    (show 0 <= 1 + Inv.inv (Real.log H) + 4 * (Inv.inv (Real.log H))^2 by positivity)
  have hPi := mul_le_mul robin_log_two_pi_upper hData.2.2
    (Real.rpow_nonneg hHPos.le _) (by norm_num : (0 : Real) <= 46 / 25)
  have hPoly :
      (2 + (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi))) +
        ((Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) - 2) * Inv.inv (Real.log H) +
        (8 + 4 * (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi))) * (Inv.inv (Real.log H))^2 +
        2 * H^(-(1 / 6 : Real)) + Real.log (2 * Real.pi) * H^(-(1 / 2 : Real)) <
          (113 / 50 : Real) := by
    nlinarith
  rw [robinMertensWeightedScalar_normalized hHOne]
  have hScalePos : 0 < H^(-(1 / 2 : Real)) * Inv.inv (Real.log H) := by
    exact mul_pos (Real.rpow_pos_of_pos hHPos _) (inv_pos.mpr hLogPos)
  nlinarith [mul_lt_mul_of_pos_left hPoly hScalePos]
end
end Robin1984
end
-- Module Robin1984.Analytic.PrimeCostLowerBound
section
namespace Robin1984
noncomputable section
theorem robin_prime_square_reference_sign {u v : Real} (hu : 1 < u) (hv : 1 < v) :
    And (u <= v -> Real.log u / (v^2 * Real.log v) <= (Inv.inv u)^2)
      (v <= u -> (Inv.inv u)^2 <= Real.log u / (v^2 * Real.log v)) := by
  have huPos : 0 < u := by linarith
  have hvPos : 0 < v := by linarith
  have hLogU := Real.log_pos hu
  have hLogV := Real.log_pos hv
  have hFactor : 0 < u^2 * (v^2 * Real.log v) := by positivity
  have hEq : ((Inv.inv u)^2 - Real.log u / (v^2 * Real.log v)) *
      (u^2 * (v^2 * Real.log v)) = v^2 * Real.log v - u^2 * Real.log u := by
    field_simp
  constructor
  . intro h
    have hLog := Real.log_le_log huPos h
    have hMul : u^2 * Real.log u <= v^2 * Real.log v := by gcongr
    nlinarith
  . intro h
    have hLog := Real.log_le_log hvPos h
    have hMul : v^2 * Real.log v <= u^2 * Real.log u := by gcongr
    nlinarith
theorem robin_minimum_prime_cost_ge_block
    {H s b : Real} (hH : 1 < H) (hs : 1 < s) (hsb : s <= b)
    (hDen : H * Real.log H <= s^2 * Real.log s) :
    Chebyshev.theta s / (s^2 * Real.log s) +
        Finset.sum ((Finset.Ioc (Nat.floor s) (Nat.floor b)).filter Nat.Prime)
          (fun p => (Inv.inv (p : Real))^2) <=
      Finset.sum (Nat.primesLE (Nat.floor b))
        (fun p => min (Real.log p / (H * Real.log H)) ((Inv.inv (p : Real))^2)) := by
  classical
  have hsNonneg : 0 <= s := by linarith
  have hbNonneg : 0 <= b := by linarith
  have hHPos : 0 < H := by linarith
  have hLogH := Real.log_pos hH
  have hSubset : Nat.primesLE (Nat.floor s) <= Nat.primesLE (Nat.floor b) :=
    Nat.primesLE_mono (Nat.floor_mono hsb)
  have hSmall : Chebyshev.theta s / (s^2 * Real.log s) <=
      Finset.sum (Nat.primesLE (Nat.floor s))
        (fun p => min (Real.log p / (H * Real.log H)) ((Inv.inv (p : Real))^2)) := by
    rw [Chebyshev.theta_eq_sum_primesLE, Finset.sum_div]
    apply Finset.sum_le_sum
    intro p hp
    have hpPrime := Nat.prime_of_mem_primesLE hp
    have hpOne : (1 : Real) < p := by exact_mod_cast hpPrime.one_lt
    have hpLe : (p : Real) <= s := (Nat.le_floor_iff hsNonneg).mp (Nat.le_of_mem_primesLE hp)
    have hAlpha : Real.log (p : Real) / (s^2 * Real.log s) <=
        Real.log p / (H * Real.log H) :=
      div_le_div_of_nonneg_left (Real.log_pos hpOne).le (mul_pos hHPos hLogH) hDen
    exact le_min hAlpha ((robin_prime_square_reference_sign hpOne hs).1 hpLe)
  have hLarge :
      Finset.sum ((Finset.Ioc (Nat.floor s) (Nat.floor b)).filter Nat.Prime)
        (fun p => (Inv.inv (p : Real))^2) <=
      Finset.sum ((Finset.Ioc (Nat.floor s) (Nat.floor b)).filter Nat.Prime)
        (fun p => min (Real.log p / (H * Real.log H)) ((Inv.inv (p : Real))^2)) := by
    apply Finset.sum_le_sum
    intro p hp
    have hpPrime := (Finset.mem_filter.mp hp).2
    have hpOne : (1 : Real) < p := by exact_mod_cast hpPrime.one_lt
    have hpGt : Nat.floor s < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have hpGe : s <= (p : Real) := by
      by_contra h
      have hpLe : p <= Nat.floor s := Nat.le_floor (le_of_lt (lt_of_not_ge h))
      omega
    have hAlpha : Real.log (p : Real) / (s^2 * Real.log s) <=
        Real.log p / (H * Real.log H) :=
      div_le_div_of_nonneg_left (Real.log_pos hpOne).le (mul_pos hHPos hLogH) hDen
    exact le_min (((robin_prime_square_reference_sign hpOne hs).2 hpGe).trans hAlpha) le_rfl
  have hDiff : SDiff.sdiff (Nat.primesLE (Nat.floor b)) (Nat.primesLE (Nat.floor s)) =
      (Finset.Ioc (Nat.floor s) (Nat.floor b)).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    . intro h
      have hGt : Nat.floor s < p := by
        by_contra hNot
        exact h.2 (And.intro (Nat.le_of_not_gt hNot) h.1.2)
      exact And.intro (And.intro hGt h.1.1) h.1.2
    . intro h
      exact And.intro (And.intro h.1.2 h.2)
        (fun hOther => (Nat.not_lt_of_ge hOther.1) h.1.1)
  have hSum := Finset.sum_sdiff hSubset
    (f := fun p : Nat => min (Real.log p / (H * Real.log H)) ((Inv.inv (p : Real))^2))
  rw [hDiff] at hSum
  linarith
end
end Robin1984
end
-- Module Robin1984.Analytic.PrimePowerSecondWeightBounds
section
namespace Robin1984
noncomputable section
variable [D : Premises]
theorem robin_log_ge_five {x : Real} (hx : 366 <= x) : 5 <= Real.log x := by
  have h : Real.log ((2 : Real)^8) <= Real.log x :=
    Real.log_le_log (by positivity) (by norm_num; linarith)
  rw [Real.log_pow] at h
  have hTwo := robin_log_two_lower
  norm_num at h
  linarith
theorem robin_root_error_upper_log_five
    {n k : Nat} (hn : 1 <= n) (hk : 2 <= k) {x : Real} (hx : 366 <= x) :
    Inv.inv (k : Real) * robinPsiWeightedErrorScalar (k * n) (x^(Inv.inv (k : Real))) <=
      (1 / 20 : Real) * x^((1 / 2 : Real) * Inv.inv (k : Real) - n) *
        Inv.inv (Real.log x) *
          (((k * n : Nat) : Real) + (k : Real) / 5 + 4 * (k : Real)^2 /
            (((2 * (k * n) - 1 : Nat) : Real) * 25)) := by
  have hxOne : 1 < x := by linarith
  have hLog := robin_log_ge_five hx
  have hLogPos := Real.log_pos hxOne
  have hq : Inv.inv (Real.log x) <= (1 / 5 : Real) := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : Real) < 5) hLog
  have hqNonneg : 0 <= Inv.inv (Real.log x) := inv_nonneg.mpr hLogPos.le
  have hkn : 1 <= k * n := by nlinarith
  have hOddNat : 0 < 2 * (k * n) - 1 := by omega
  have hOdd : (0 : Real) < ((2 * (k * n) - 1 : Nat) : Real) := by exact_mod_cast hOddNat
  have hBracket : ((k * n : Nat) : Real) + (k : Real) * Inv.inv (Real.log x) +
      4 * (k : Real)^2 * Inv.inv (((2 * (k * n) - 1 : Nat) : Real) * (Real.log x)^2) <=
      ((k * n : Nat) : Real) + (k : Real) / 5 + 4 * (k : Real)^2 /
        (((2 * (k * n) - 1 : Nat) : Real) * 25) := by
    rw [mul_inv, <- inv_pow]
    have hqSq : (Inv.inv (Real.log x))^2 <= (1 / 5 : Real)^2 := by gcongr
    calc
      _ <= ((k * n : Nat) : Real) + (k : Real) * (1 / 5 : Real) +
          4 * (k : Real)^2 * (Inv.inv (((2 * (k * n) - 1 : Nat) : Real)) * (1 / 5 : Real)^2) := by
        gcongr
      _ = _ := by field_simp; ring
  have hBracketNonneg : 0 <= ((k * n : Nat) : Real) + (k : Real) * Inv.inv (Real.log x) +
      4 * (k : Real)^2 * Inv.inv (((2 * (k * n) - 1 : Nat) : Real) * (Real.log x)^2) := by positivity
  rw [robin_root_error_scalar_eq hn hk hxOne]
  calc
    _ <= (1 / 20 : Real) * x^((1 / 2 : Real) * Inv.inv (k : Real) - n) *
        Inv.inv (Real.log x) *
        (((k * n : Nat) : Real) + (k : Real) * Inv.inv (Real.log x) +
          4 * (k : Real)^2 * Inv.inv (((2 * (k * n) - 1 : Nat) : Real) * (Real.log x)^2)) := by
      gcongr
      exact robin_zero_constant_le_one_twentieth
    _ <= _ := by gcongr
theorem robin_root_error_two_normalized
    {k : Nat} (hk : 2 <= k) {x b : Real} (hx : 366 <= x)
    (hPower : x^((1 / 2 : Real) * Inv.inv (k : Real) - 1 / 2) <= b) :
    Inv.inv (k : Real) * robinPsiWeightedErrorScalar (k * 2) (x^(Inv.inv (k : Real))) <=
      ((1 / 20 : Real) *
        (((k * 2 : Nat) : Real) + (k : Real) / 5 + 4 * (k : Real)^2 /
          (((2 * (k * 2) - 1 : Nat) : Real) * 25)) * b) *
            (x^(-(3 / 2 : Real)) * Inv.inv (Real.log x)) := by
  have hxOne : 1 < x := by linarith
  have hOddNat : 0 < 2 * (k * 2) - 1 := by omega
  have hOdd : (0 : Real) < ((2 * (k * 2) - 1 : Nat) : Real) := by exact_mod_cast hOddNat
  have hCoef : 0 <= (1 / 20 : Real) *
      (((k * 2 : Nat) : Real) + (k : Real) / 5 + 4 * (k : Real)^2 /
        (((2 * (k * 2) - 1 : Nat) : Real) * 25)) := by positivity
  have h := robin_scaled_rpow_log_le (r := -(3 / 2 : Real)) hxOne hCoef hPower
  have hExp : -(3 / 2 : Real) + ((1 / 2 : Real) * Inv.inv (k : Real) - 1 / 2) =
      (1 / 2 : Real) * Inv.inv (k : Real) - 2 := by ring
  rw [hExp] at h
  have hUpper := robin_root_error_upper_log_five (n := 2) (by omega) hk hx
  norm_num only [Nat.cast_ofNat] at hUpper
  nlinarith
theorem robin_second_weight_root_ratios {x : Real} (hx : 366 <= x) :
    And (x^(-(1 / 6 : Real)) <= 3 / 8)
      (And (x^(-(3 / 10 : Real)) <= 171 / 1000)
        (And (x^(-(1 / 4 : Real)) <= 229 / 1000)
          (And (x^(-(1 / 3 : Real)) <= 7 / 50)
            (x^(-(2 / 5 : Real)) <= 19 / 200)))) := by
  have hxPos : 0 < x := by linarith
  have hSix := robin_rpow_neg_div_le_of_pow (a := 1) (d := 6) (b := (3 / 8 : Real))
    hxPos (by norm_num) (by omega) (by norm_num; linarith)
  have hTen : x^(-(3 / 10 : Real)) <= 171 / 1000 := by
    apply robin_rpow_neg_div_le_of_pow (a := 3) (d := 10) hxPos (by norm_num) (by omega)
    have hPow : (366 : Real)^3 <= x^3 := by gcongr
    norm_num at hPow
    norm_num
    nlinarith
  have hFour := robin_rpow_neg_div_le_of_pow (a := 1) (d := 4) (b := (229 / 1000 : Real))
    hxPos (by norm_num) (by omega) (by norm_num; linarith)
  have hThree := robin_rpow_neg_div_le_of_pow (a := 1) (d := 3) (b := (7 / 50 : Real))
    hxPos (by norm_num) (by omega) (by norm_num; linarith)
  have hFive : x^(-(2 / 5 : Real)) <= 19 / 200 := by
    apply robin_rpow_neg_div_le_of_pow (a := 2) (d := 5) hxPos (by norm_num) (by omega)
    have hPow : (366 : Real)^2 <= x^2 := by gcongr
    norm_num at hPow
    norm_num
    nlinarith
  norm_num at hSix hFour hThree
  exact And.intro hSix (And.intro hTen (And.intro hFour (And.intro hThree hFive)))
theorem robinZeroKernel_fifth_two_upper {x : Real} (hx : 1 < x) :
    (robinZeroKernel 2 (1 / 5 : Complex) x).re <=
      (10 / 9 : Real) * x^(-(9 / 5 : Real)) * Inv.inv (Real.log x) := by
  have hF := robinZeroKernel_ofReal_eq_main_add_signed_tail 2
    (r := (1 / 5 : Real)) (by norm_num) hx
  have hNonneg := robinCpowLogTail_ofReal_re_nonneg (-(9 / 5 : Real)) 2 hx
  norm_num at hF hNonneg
  linarith
theorem robinPrimePowerWeightedTail_two_upper
    {x : Real} (hx : 366 <= x) :
    robinPrimePowerWeightedTail 2 x <=
      (213 / 100 : Real) * (x^(-(3 / 2 : Real)) * Inv.inv (Real.log x)) := by
  have hxOne : 1 < x := by linarith
  have hLogPos := Real.log_pos hxOne
  have hScale : 0 <= x^(-(3 / 2 : Real)) * Inv.inv (Real.log x) := by positivity
  have hRatios := robin_second_weight_root_ratios hx
  have hHalf := (robinZeroKernel_half_two_bounds hxOne).2
  have hThird := robinZeroKernel_third_two_upper hxOne
  have hFifth := robinZeroKernel_fifth_two_upper hxOne
  have hThirdPower := robin_scaled_rpow_log_le (r := -(3 / 2 : Real)) hxOne
    (by norm_num : (0 : Real) <= 6 / 5) hRatios.1
  have hFifthPower := robin_scaled_rpow_log_le (r := -(3 / 2 : Real)) hxOne
    (by norm_num : (0 : Real) <= 10 / 9) hRatios.2.1
  norm_num at hThirdPower hFifthPower
  have hTwoError := robin_root_error_two_normalized (k := 2) (by omega) hx
    (b := (229 / 1000 : Real)) (by norm_num; exact hRatios.2.2.1)
  have hThreeError := robin_root_error_two_normalized (k := 3) (by omega) hx
    (b := (7 / 50 : Real)) (by norm_num; exact hRatios.2.2.2.1)
  have hFiveError := robin_root_error_two_normalized (k := 5) (by omega) hx
    (b := (19 / 200 : Real)) (by norm_num; exact hRatios.2.2.2.2)
  norm_num at hTwoError hThreeError hFiveError
  have hRoot := (robinPrimePowerWeightedTail_root_bounds (n := 2) (by omega)
    (by linarith : 128 <= x)).2
  unfold robinRootPsiTailUpper at hRoot
  norm_num at hRoot
  linarith
theorem robinPsiWeightedErrorScalar_two_upper {x : Real} (hx : 366 <= x) :
    robinPsiWeightedErrorScalar 2 x <=
      (7 / 60 : Real) * (x^(-(3 / 2 : Real)) * Inv.inv (Real.log x)) := by
  have hxOne : 1 < x := by linarith
  have hLogPos := Real.log_pos hxOne
  have hq : Inv.inv (Real.log x) <= (1 / 5 : Real) := by
    simpa only [one_div] using one_div_le_one_div_of_le
      (by norm_num : (0 : Real) < 5) (robin_log_ge_five hx)
  have hqNonneg : 0 <= Inv.inv (Real.log x) := inv_nonneg.mpr hLogPos.le
  have hqSq : (Inv.inv (Real.log x))^2 <= (1 / 5 : Real)^2 := by gcongr
  have hPoly : 2 + Inv.inv (Real.log x) + (4 / 3 : Real) * (Inv.inv (Real.log x))^2 <=
      (7 / 3 : Real) := by nlinarith
  have hPolyNonneg : 0 <= 2 + Inv.inv (Real.log x) + (4 / 3 : Real) * (Inv.inv (Real.log x))^2 := by positivity
  have hScale : 0 <= x^(-(3 / 2 : Real)) * Inv.inv (Real.log x) := by positivity
  have hEq : robinPsiWeightedErrorScalar 2 x =
      (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
        (x^(-(3 / 2 : Real)) * Inv.inv (Real.log x)) *
          (2 + Inv.inv (Real.log x) + (4 / 3 : Real) * (Inv.inv (Real.log x))^2) := by
    unfold robinPsiWeightedErrorScalar
    norm_num
    field_simp [hLogPos.ne']
  rw [hEq]
  calc
    _ <= (1 / 20 : Real) * (x^(-(3 / 2 : Real)) * Inv.inv (Real.log x)) *
        (2 + Inv.inv (Real.log x) + (4 / 3 : Real) * (Inv.inv (Real.log x))^2) := by
      gcongr
      exact robin_zero_constant_le_one_twentieth
    _ <= (1 / 20 : Real) * (x^(-(3 / 2 : Real)) * Inv.inv (Real.log x)) * (7 / 3) := by gcongr
    _ = _ := by ring
theorem robin_second_theta_error_tail_lower
    {x : Real} (hx : 366 <= x) :
    -(9 / 4 : Real) * x^(-(3 / 2 : Real)) * Inv.inv (Real.log x) -
        Real.log (2 * Real.pi) * x^(-(2 : Real)) * Inv.inv (Real.log x) <=
      robinPsiWeightedErrorIntegral 2 x - robinPrimePowerWeightedTail 2 x := by
  have hK := robinPrimePowerWeightedTail_two_upper hx
  have hS := robinPsiWeightedErrorScalar_two_upper hx
  have hJ := (robinPsiWeightedErrorIntegral_bounds_all (n := 2) (by omega)
    (by linarith : 2 <= x)).1
  have hScale : 0 <= x^(-(3 / 2 : Real)) * Inv.inv (Real.log x) := by
    have hxOne : 1 < x := by linarith
    exact mul_nonneg (Real.rpow_nonneg (by linarith : (0 : Real) <= x) _)
      (inv_nonneg.mpr (Real.log_pos hxOne).le)
  norm_num only [Nat.cast_ofNat] at hJ
  nlinarith
end
end Robin1984
end
-- Module Robin1984.Mathlib.NumberTheory.Chebyshev.PrimeLogAbel
section
section
open Finset MeasureTheory
namespace Chebyshev
noncomputable section
/-- The logarithm of a natural number when it is prime, and zero otherwise. -/
noncomputable def primeLogCoeff (n : Nat) : Real :=
  if Nat.Prime n then Real.log (n : Real) else 0
/-- Partial sums of `primeLogCoeff` are exactly `Chebyshev.theta`. -/
theorem sum_primeLogCoeff_Icc_eq_theta (x : Real) :
    (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, primeLogCoeff n) = theta x := by
  rw [theta_eq_sum_Icc]
  simp [primeLogCoeff, Finset.sum_filter]
/-- Abel summation specialized to the prime-log coefficient. -/
theorem primeLogCoeff_abel
    {f : Real → Real} {a b : Real}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt Real f t)
    (hf_int : IntegrableOn (deriv f) (Set.Icc a b)) :
    ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k * primeLogCoeff k =
      f b * theta b - f a * theta a -
        ∫ t in Set.Ioc a b, deriv f t * theta t := by
  rw [sum_mul_eq_sub_sub_integral_mul primeLogCoeff ha hab hf_diff hf_int]
  rw [sum_primeLogCoeff_Icc_eq_theta b, sum_primeLogCoeff_Icc_eq_theta a]
  have hInt :
      ∫ t in Set.Ioc a b,
          deriv f t * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, primeLogCoeff k) =
        ∫ t in Set.Ioc a b, deriv f t * theta t := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro t _ht
    change deriv f t * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, primeLogCoeff k) =
      deriv f t * theta t
    rw [sum_primeLogCoeff_Icc_eq_theta t]
  rw [hInt]
end
end Chebyshev
end
end
-- Module Robin1984.Mathlib.NumberTheory.Chebyshev.PrimeSquareAbel
section
section
open Finset MeasureTheory
namespace Chebyshev
noncomputable section
/-- Kernel that converts the prime-log coefficient into reciprocal squares. -/
noncomputable def primeSquareKernel (x : Real) : Real :=
  1 / (x ^ 2 * Real.log x)
/-- Positive kernel obtained from `-d/dt (1/(t^2 log t))`. -/
noncomputable def primeSquareTailKernel (x : Real) : Real :=
  (2 * Real.log x + 1) / (x ^ 3 * Real.log x ^ 2)
theorem primeSquareKernel_mul_primeLogCoeff (n : Nat) :
    primeSquareKernel n * primeLogCoeff n =
      if Nat.Prime n then (n : Real)⁻¹ ^ 2 else 0 := by
  by_cases hp : Nat.Prime n
  · have hnpos : 0 < (n : Real) := by exact_mod_cast hp.pos
    have hn : (n : Real) ≠ 0 := ne_of_gt hnpos
    have hlog : Real.log (n : Real) ≠ 0 :=
      ne_of_gt (Real.log_pos (by exact_mod_cast hp.one_lt))
    simp [primeSquareKernel, primeLogCoeff, hp, div_eq_mul_inv]
    field_simp [hn, hlog]
  · simp [primeSquareKernel, primeLogCoeff, hp]
/-- The Abel left-hand side for `1/(t^2 log t)` is the reciprocal-square prime sum. -/
theorem sum_primeSquareKernel_mul_primeLogCoeff (s : Finset Nat) :
    (∑ n ∈ s, primeSquareKernel n * primeLogCoeff n) =
      ∑ n ∈ s with Nat.Prime n, (n : Real)⁻¹ ^ 2 := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  rw [primeSquareKernel_mul_primeLogCoeff n]
theorem differentiableAt_primeSquareKernel (x : Real)
    (hx : x ≠ 0) (hlog : Real.log x ≠ 0) :
    DifferentiableAt Real primeSquareKernel x := by
  have hden : x ^ 2 * Real.log x ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hx) hlog
  have hdiff :
      DifferentiableAt Real (fun y : Real => y ^ 2 * Real.log y) x := by
    exact (differentiableAt_id.pow 2).mul (Real.differentiableAt_log hx)
  have hfun : primeSquareKernel =
      (fun y : Real => Inv.inv (y ^ 2 * Real.log y)) := by
    funext y
    unfold primeSquareKernel
    rw [one_div]
  rw [hfun]
  exact hdiff.inv hden
/-- Derivative of the reciprocal-square Abel kernel on the nonsingular region. -/
theorem deriv_primeSquareKernel (x : Real)
    (hx : x ≠ 0) (hlog : Real.log x ≠ 0) :
    deriv primeSquareKernel x =
      - (2 * Real.log x + 1) / (x ^ 3 * Real.log x ^ 2) := by
  have hden : x ^ 2 * Real.log x ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hx) hlog
  have hdiff :
      DifferentiableAt Real (fun y : Real => y ^ 2 * Real.log y) x := by
    exact (differentiableAt_id.pow 2).mul (Real.differentiableAt_log hx)
  have hsq : HasDerivAt (fun y : Real => y ^ 2) (2 * x) x := by
    refine ((hasDerivAt_id' x).pow 2).congr_deriv ?_
    ring
  have hden_deriv :
      HasDerivAt (fun y : Real => y ^ 2 * Real.log y)
        (x * (2 * Real.log x + 1)) x := by
    refine (hsq.mul (Real.hasDerivAt_log hx)).congr_deriv ?_
    field_simp [hx]
  have hfun : primeSquareKernel =
      (fun y : Real => Inv.inv (y ^ 2 * Real.log y)) := by
    funext y
    unfold primeSquareKernel
    rw [one_div]
  rw [hfun]
  rw [deriv_fun_inv'' hdiff hden, hden_deriv.deriv]
  field_simp [hx, hlog]
theorem deriv_primeSquareKernel_eq_neg_tailKernel (x : Real)
    (hx : x ≠ 0) (hlog : Real.log x ≠ 0) :
    deriv primeSquareKernel x = -primeSquareTailKernel x := by
  rw [deriv_primeSquareKernel x hx hlog]
  simp [primeSquareTailKernel]
  ring
theorem continuousAt_primeSquareTailKernel {x : Real}
    (hx : x ≠ 0) (hlog : Real.log x ≠ 0) :
    ContinuousAt primeSquareTailKernel x := by
  change ContinuousAt
    (fun y : Real =>
      (2 * Real.log y + 1) / (y ^ 3 * Real.log y ^ 2)) x
  have hden : x ^ 3 * Real.log x ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 hx) (pow_ne_zero 2 hlog)
  exact
    (((Real.continuousAt_log hx).const_mul 2).add continuousAt_const).div
      ((continuousAt_id.pow 3).mul ((Real.continuousAt_log hx).pow 2))
      hden
theorem continuousOn_primeSquareTailKernel {a b : Real} (ha : 1 < a) :
    ContinuousOn primeSquareTailKernel (Set.Icc a b) := by
  intro x hx
  have hx_gt_one : 1 < x := lt_of_lt_of_le ha hx.1
  have hx_pos : 0 < x := lt_trans zero_lt_one hx_gt_one
  exact (continuousAt_primeSquareTailKernel
    (ne_of_gt hx_pos)
    (ne_of_gt (Real.log_pos hx_gt_one))).continuousWithinAt
theorem integrableOn_deriv_primeSquareKernel_Icc {a b : Real} (ha : 1 < a) :
    IntegrableOn (deriv primeSquareKernel) (Set.Icc a b) := by
  have hK :
      IntegrableOn (fun t : Real => -primeSquareTailKernel t)
        (Set.Icc a b) :=
    (continuousOn_primeSquareTailKernel (a := a) (b := b) ha).neg.integrableOn_Icc
  refine hK.congr_fun ?_ measurableSet_Icc
  intro x hx
  have hx_gt_one : 1 < x := lt_of_lt_of_le ha hx.1
  have hx_pos : 0 < x := lt_trans zero_lt_one hx_gt_one
  rw [deriv_primeSquareKernel_eq_neg_tailKernel x
    (ne_of_gt hx_pos) (ne_of_gt (Real.log_pos hx_gt_one))]
/-- Abel summation for reciprocal squares over primes. -/
theorem primeSquareKernel_abel
    {a b : Real}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hk_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt Real primeSquareKernel t)
    (hk_int : IntegrableOn (deriv primeSquareKernel) (Set.Icc a b)) :
    (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ with Nat.Prime k, (k : Real)⁻¹ ^ 2) =
      primeSquareKernel b * theta b -
        primeSquareKernel a * theta a -
          ∫ t in Set.Ioc a b, deriv primeSquareKernel t * theta t := by
  rw [← sum_primeSquareKernel_mul_primeLogCoeff
    (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊)]
  exact primeLogCoeff_abel ha hab hk_diff hk_int
/-- Reciprocal-square Abel identity on intervals past `1`. -/
theorem primeSquareKernel_abel_gt_one
    {a b : Real}
    (ha : 1 < a) (hab : a ≤ b)
    (hk_int : IntegrableOn (deriv primeSquareKernel) (Set.Icc a b)) :
    (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ with Nat.Prime k, (k : Real)⁻¹ ^ 2) =
      primeSquareKernel b * theta b -
        primeSquareKernel a * theta a -
          ∫ t in Set.Ioc a b, deriv primeSquareKernel t * theta t := by
  refine primeSquareKernel_abel (le_trans zero_le_one ha.le) hab ?_ hk_int
  intro t ht
  have ht_gt_one : 1 < t := lt_of_lt_of_le ha ht.1
  have ht_pos : 0 < t := lt_trans zero_lt_one ht_gt_one
  exact differentiableAt_primeSquareKernel t
    (ne_of_gt ht_pos)
    (ne_of_gt (Real.log_pos ht_gt_one))
/-- Abel summation for reciprocal squares with the positive tail kernel displayed. -/
theorem primeSquareKernel_abel_tailKernel_form
    {a b : Real}
    (ha : 1 < a) (hab : a ≤ b)
    (hk_int : IntegrableOn (deriv primeSquareKernel) (Set.Icc a b)) :
    (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ with Nat.Prime k, (k : Real)⁻¹ ^ 2) =
      primeSquareKernel b * theta b -
        primeSquareKernel a * theta a +
          ∫ t in Set.Ioc a b, primeSquareTailKernel t * theta t := by
  have hAbel := primeSquareKernel_abel_gt_one ha hab hk_int
  have hDerivInt :
      (∫ t in Set.Ioc a b, deriv primeSquareKernel t * theta t) =
        -∫ t in Set.Ioc a b, primeSquareTailKernel t * theta t := by
    rw [← integral_neg]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have ht_gt_one : 1 < t := lt_trans ha ht.1
    have ht_pos : 0 < t := lt_trans zero_lt_one ht_gt_one
    change deriv primeSquareKernel t * theta t =
      -(primeSquareTailKernel t * theta t)
    rw [deriv_primeSquareKernel_eq_neg_tailKernel t
      (ne_of_gt ht_pos) (ne_of_gt (Real.log_pos ht_gt_one))]
    ring
  rw [hDerivInt] at hAbel
  linarith
/-- Abel summation for reciprocal squares on finite intervals past `1`. -/
theorem primeSquareKernel_abel_tailKernel_form_finite
    {a b : Real} (ha : 1 < a) (hab : a ≤ b) :
    (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ with Nat.Prime k, (k : Real)⁻¹ ^ 2) =
      primeSquareKernel b * theta b -
        primeSquareKernel a * theta a +
          ∫ t in Set.Ioc a b, primeSquareTailKernel t * theta t :=
  primeSquareKernel_abel_tailKernel_form
    ha hab (integrableOn_deriv_primeSquareKernel_Icc (a := a) (b := b) ha)
end
end Chebyshev
end
end
-- Module Robin1984.Finite.PrimeSquareAbel
section
namespace Robin1984.FiniteSupport
open Finset
open MeasureTheory
noncomputable section
/-- Compatibility alias for the upstream-ready reciprocal-square kernel. -/
noncomputable abbrev primeSquareKernel : Real → Real :=
  Chebyshev.primeSquareKernel
/-- Compatibility alias for the upstream-ready positive tail kernel. -/
noncomputable abbrev primeSquareTailKernel : Real → Real :=
  Chebyshev.primeSquareTailKernel
theorem primeSquareKernel_abel_tailKernel_form_finite
    {a b : Real}
    (ha : 1 < a) (hab : a ≤ b) :
    (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ with Nat.Prime k, (k : Real)⁻¹ ^ 2) =
      primeSquareKernel b * Chebyshev.theta b -
        primeSquareKernel a * Chebyshev.theta a +
          ∫ t in Set.Ioc a b,
            primeSquareTailKernel t * Chebyshev.theta t :=
  Chebyshev.primeSquareKernel_abel_tailKernel_form_finite ha hab
end
end Robin1984.FiniteSupport
end
-- Module Robin1984.Analytic.PrimeSquareAbelBound
section
namespace Robin1984
noncomputable section
variable [D : Premises]
open MeasureTheory Set
def robinThetaWeightedTailTwo (x : Real) : Real :=
  integral (volume.restrict (Ioi x)) (fun t : Real => Chebyshev.theta t * robinRealWeight 2 t)
theorem integrableOn_robinThetaWeightedTailTwo {x : Real} (hx : 1 < x) :
    IntegrableOn (fun t : Real => Chebyshev.theta t * robinRealWeight 2 t) (Ioi x) := by
  have hMain : IntegrableOn (fun t : Real => t * robinRealWeight 2 t) (Ioi x) := by
    simpa only [Real.rpow_one] using
      integrableOn_rpow_mul_robinRealWeight (n := 2) (r := 1) hx (by norm_num)
  have hJ := integrableOn_robinPsiWeightedError (n := 2) (by omega) hx
  have hK := integrableOn_robinPrimePowerWeightedTail (n := 2) (by omega) hx
  apply ((hJ.add hMain).sub hK).congr_fun _ measurableSet_Ioi
  intro t _
  dsimp only [Pi.add_apply, Pi.sub_apply]
  ring
theorem robinThetaWeightedTailTwo_eq_main_add_errors {x : Real} (hx : 1 < x) :
    robinThetaWeightedTailTwo x = (robinZeroKernel 2 (1 : Complex) x).re +
      robinPsiWeightedErrorIntegral 2 x - robinPrimePowerWeightedTail 2 x := by
  have hMain : IntegrableOn (fun t : Real => t * robinRealWeight 2 t) (Ioi x) := by
    simpa only [Real.rpow_one] using
      integrableOn_rpow_mul_robinRealWeight (n := 2) (r := 1) hx (by norm_num)
  have hMainEq : integral (volume.restrict (Ioi x)) (fun t : Real => t * robinRealWeight 2 t) =
      (robinZeroKernel 2 (1 : Complex) x).re := by
    simpa only [Real.rpow_one, Complex.ofReal_one] using integral_rpow_mul_robinRealWeight 2 1 hx
  have hJ := integrableOn_robinPsiWeightedError (n := 2) (by omega) hx
  have hK := integrableOn_robinPrimePowerWeightedTail (n := 2) (by omega) hx
  have hEq : robinThetaWeightedTailTwo x =
      integral (volume.restrict (Ioi x)) (fun t : Real =>
        (t * robinRealWeight 2 t + (Chebyshev.psi t - t) * robinRealWeight 2 t) -
          (Chebyshev.psi t - Chebyshev.theta t) * robinRealWeight 2 t) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    dsimp only
    ring
  have hPlus : IntegrableOn (fun t : Real =>
      t * robinRealWeight 2 t + (Chebyshev.psi t - t) * robinRealWeight 2 t) (Ioi x) := hMain.add hJ
  rw [hEq, integral_sub hPlus hK, integral_add hMain hJ, hMainEq]
  rfl
theorem robinZeroKernel_one_two_bounds {x : Real} (hx : 1 < x) :
    And (2 * x^(-(1 : Real)) * Inv.inv (Real.log x) -
        x^(-(1 : Real)) * Inv.inv ((Real.log x)^2) <=
          (robinZeroKernel 2 (1 : Complex) x).re)
      ((robinZeroKernel 2 (1 : Complex) x).re <=
        2 * x^(-(1 : Real)) * Inv.inv (Real.log x)) := by
  have hF := robinZeroKernel_ofReal_eq_main_add_signed_tail 2
    (r := (1 : Real)) (by norm_num) hx
  have hNonneg := robinCpowLogTail_ofReal_re_nonneg (-(1 : Real)) 2 hx
  have hBound := robinCpowLogTail_ofReal_re_le (a := -(1 : Real)) (by norm_num) 2 hx
  norm_num at hF hNonneg hBound
  constructor <;> linarith
theorem robinPrimePowerWeightedTail_nonneg
    {n : Nat} {x : Real} (hx : 1 <= x) :
    0 <= robinPrimePowerWeightedTail n x := by
  unfold robinPrimePowerWeightedTail
  apply setIntegral_nonneg measurableSet_Ioi
  intro t ht
  exact mul_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi t))
    (robinRealWeight_nonneg (n := n) (lt_of_le_of_lt hx ht))
theorem robinThetaWeightedTailTwo_upper
    {x : Real} (hx : 2 <= x) :
    robinThetaWeightedTailTwo x <=
      2 * x^(-(1 : Real)) * Inv.inv (Real.log x) +
        robinPsiWeightedErrorScalar 2 x := by
  have hxOne : 1 < x := by linarith
  have hIdentity := robinThetaWeightedTailTwo_eq_main_add_errors hxOne
  have hZero := (robinZeroKernel_one_two_bounds hxOne).2
  have hPsi :=
    (robinPsiWeightedErrorIntegral_bounds_all
      (n := 2) (by omega) hx).2
  have hPrime := robinPrimePowerWeightedTail_nonneg
    (n := 2) (by linarith : (1 : Real) <= x)
  rw [hIdentity]
  linarith
theorem robinThetaWeightedTailTwo_lower
    {x : Real} (hx : 366 <= x) :
    2 * x^(-(1 : Real)) * Inv.inv (Real.log x) -
      x^(-(1 : Real)) * Inv.inv ((Real.log x)^2) -
      (9 / 4 : Real) * x^(-(3 / 2 : Real)) * Inv.inv (Real.log x) -
      Real.log (2 * Real.pi) * x^(-(2 : Real)) * Inv.inv (Real.log x) <=
        robinThetaWeightedTailTwo x := by
  have hxOne : 1 < x := by linarith
  have hMain := (robinZeroKernel_one_two_bounds hxOne).1
  have hErrors := robin_second_theta_error_tail_lower hx
  rw [robinThetaWeightedTailTwo_eq_main_add_errors hxOne]
  linarith
theorem robinRealWeight_two_eq_primeSquareTailKernel {t : Real} (ht : 1 < t) :
    robinRealWeight 2 t = Robin1984.FiniteSupport.primeSquareTailKernel t := by
  have htPos : 0 < t := by linarith
  unfold robinRealWeight Robin1984.FiniteSupport.primeSquareTailKernel
    Chebyshev.primeSquareTailKernel
  norm_num [Real.rpow_neg htPos.le]
  field_simp
/-- The lower endpoint occurs once with each sign and cancels exactly. The
upper endpoint remains in the identity. -/
theorem robin_complete_prime_square_block_eq
    {s b : Real} (hs : 1 < s) (hsb : s <= b) :
    Chebyshev.theta s / (s^2 * Real.log s) +
        Finset.sum ((Finset.Ioc (Nat.floor s) (Nat.floor b)).filter Nat.Prime)
          (fun p => (Inv.inv (p : Real))^2) =
      Chebyshev.theta b / (b^2 * Real.log b) +
        robinThetaWeightedTailTwo s - robinThetaWeightedTailTwo b := by
  have hAbel := Robin1984.FiniteSupport.primeSquareKernel_abel_tailKernel_form_finite hs hsb
  have hSplit := intervalIntegral.integral_Ioi_sub_Ioi
    (integrableOn_robinThetaWeightedTailTwo hs) hsb
  rw [intervalIntegral.integral_of_le hsb] at hSplit
  have hKernel : integral (volume.restrict (Ioc s b)) (fun t : Real =>
        Robin1984.FiniteSupport.primeSquareTailKernel t * Chebyshev.theta t) =
      integral (volume.restrict (Ioc s b)) (fun t : Real => Chebyshev.theta t * robinRealWeight 2 t) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [robinRealWeight_two_eq_primeSquareTailKernel (lt_trans hs ht.1)]
    exact mul_comm _ _
  rw [hKernel] at hAbel
  unfold Robin1984.FiniteSupport.primeSquareKernel
    Chebyshev.primeSquareKernel at hAbel
  change robinThetaWeightedTailTwo s - robinThetaWeightedTailTwo b = _ at hSplit
  rw [<- hSplit] at hAbel
  rw [hAbel]
  ring
theorem robin_complete_prime_square_block_lower
    {s b : Real} (hs : 366 <= s) (hsb : s <= b) :
    2 * s^(-(1 : Real)) * Inv.inv (Real.log s) -
      s^(-(1 : Real)) * Inv.inv ((Real.log s)^2) -
      (9 / 4 : Real) * s^(-(3 / 2 : Real)) * Inv.inv (Real.log s) -
      Real.log (2 * Real.pi) * s^(-(2 : Real)) * Inv.inv (Real.log s) -
      2 * b^(-(1 : Real)) * Inv.inv (Real.log b) -
      robinPsiWeightedErrorScalar 2 b <=
        Chebyshev.theta s / (s^2 * Real.log s) +
          Finset.sum ((Finset.Ioc (Nat.floor s) (Nat.floor b)).filter Nat.Prime)
            (fun p => (Inv.inv (p : Real))^2) := by
  have hsOne : 1 < s := by linarith
  have hbOne : 1 < b := lt_of_lt_of_le hsOne hsb
  have hbLog := Real.log_pos hbOne
  have hBoundary : 0 <= Chebyshev.theta b / (b^2 * Real.log b) := by
    exact div_nonneg (Chebyshev.theta_nonneg b) (by positivity)
  have hLower := robinThetaWeightedTailTwo_lower hs
  have hUpper := robinThetaWeightedTailTwo_upper (by linarith : 2 <= b)
  rw [robin_complete_prime_square_block_eq hsOne hsb]
  linarith
end
end Robin1984
end
-- Module Robin1984.Analytic.PrimeCostExplicitCoefficient
section
namespace Robin1984
noncomputable section
variable [D : Premises]
theorem robin_large_log_ratios {H : Real} (hH : 74500 <= H) :
    And ((16 / 17 : Real) <= Real.log H / (Real.log H + Real.log 2))
      (And (Real.log H / (Real.log H + Real.log 2) <= 1)
        (And (Inv.inv (Real.log H + Real.log 2) <= (17 / 202 : Real))
          (Real.log H / (Real.log H - Real.log 2) <= (107 / 100 : Real)))) := by
  have hL := (robin_large_height_log_and_powers hH).1
  have hTwoLower : (69 / 100 : Real) <= Real.log 2 := by linarith [robin_log_two_lower]
  have hTwoUpper : Real.log 2 <= (7 / 10 : Real) := by linarith [robin_log_two_upper]
  have hPlus : 0 < Real.log H + Real.log 2 := by linarith
  have hMinus : 0 < Real.log H - Real.log 2 := by linarith
  have hUeq : (Real.log H / (Real.log H + Real.log 2)) *
      (Real.log H + Real.log 2) = Real.log H := by field_simp
  have hWeq : (Real.log H / (Real.log H - Real.log 2)) *
      (Real.log H - Real.log 2) = Real.log H := by field_simp
  have hUlo : (16 / 17 : Real) <= Real.log H / (Real.log H + Real.log 2) := by
    nlinarith
  have hUhi : Real.log H / (Real.log H + Real.log 2) <= 1 := by
    apply (div_le_one hPlus).mpr
    linarith
  have hV := one_div_le_one_div_of_le (by norm_num : (0 : Real) < 202 / 17)
    (show (202 / 17 : Real) <= Real.log H + Real.log 2 by linarith)
  norm_num only [one_div, inv_div, inv_inv] at hV
  have hW : Real.log H / (Real.log H - Real.log 2) <= (107 / 100 : Real) := by
    nlinarith
  exact And.intro hUlo (And.intro hUhi (And.intro hV hW))
theorem robin_prime_cost_products {H : Real} (hH : 74500 <= H) :
    And
      (H^(-(1 / 4 : Real)) * (Real.log H / (Real.log H + Real.log 2)) <=
        (573 / 10000 : Real))
      (And
        (H^(-(1 / 2 : Real)) * (Real.log H / (Real.log H + Real.log 2)) <=
          (7 / 2000 : Real))
        (H^(-(1 / 2 : Real)) * (Real.log H / (Real.log H - Real.log 2)) <=
          (197 / 50000 : Real))) := by
  have hHPos : 0 < H := by linarith
  have hRatios := robin_large_log_ratios hH
  have hQuarterAtCutoff :
      (74500 : Real)^(-(1 / 4 : Real)) <= (303 / 5000 : Real) := by
    have h := robin_rpow_neg_div_le_of_pow
      (x := (74500 : Real)) (a := 1) (d := 4) (b := (303 / 5000 : Real))
      (by norm_num) (by norm_num) (by omega) (by norm_num)
    norm_num at h
    exact h
  have hQuarterMono := robin_log_mul_rpow_neg_le
    (b := (74500 : Real)) (by norm_num) hH
    (r := (1 / 4 : Real)) (by norm_num)
    (by nlinarith [robin_log_74500_bounds.1])
  have hQuarterNumerator : Real.log H * H^(-(1 / 4 : Real)) <=
      (1123 / 100 : Real) * (303 / 5000 : Real) := by
    have hAtCutoff : Real.log (74500 : Real) * (74500 : Real)^(-(1 / 4 : Real)) <=
        (1123 / 100 : Real) * (303 / 5000 : Real) := by
      exact mul_le_mul robin_log_74500_bounds.2 hQuarterAtCutoff
        (Real.rpow_nonneg (by norm_num : (0 : Real) <= 74500) _)
        (by norm_num : (0 : Real) <= 1123 / 100)
    exact hQuarterMono.trans hAtCutoff
  have hHalfMono := robin_log_mul_rpow_neg_le
    (b := (74500 : Real)) (by norm_num) hH
    (r := (1 / 2 : Real)) (by norm_num)
    (by nlinarith [robin_log_74500_bounds.1])
  have hHalfNumerator : Real.log H * H^(-(1 / 2 : Real)) <=
      (1123 / 100 : Real) * (1 / 272 : Real) := by
    have hAtCutoff : Real.log (74500 : Real) * (74500 : Real)^(-(1 / 2 : Real)) <=
        (1123 / 100 : Real) * (1 / 272 : Real) := by
      exact mul_le_mul robin_log_74500_bounds.2
        ((robin_large_height_log_and_powers (show (74500 : Real) <= 74500 by norm_num)).2.2)
        (Real.rpow_nonneg (by norm_num : (0 : Real) <= 74500) _)
        (by norm_num : (0 : Real) <= 1123 / 100)
    exact hHalfMono.trans hAtCutoff
  have hPlus : 0 < Real.log H + Real.log 2 := by
    nlinarith [(robin_large_height_log_and_powers hH).1, robin_log_two_lower]
  have hMinus : 0 < Real.log H - Real.log 2 := by
    nlinarith [(robin_large_height_log_and_powers hH).1, robin_log_two_upper]
  have hW : 0 <= Real.log H / (Real.log H - Real.log 2) := by
    exact div_nonneg (Real.log_nonneg (by linarith)) hMinus.le
  have hQuarterEq : H^(-(1 / 4 : Real)) *
      (Real.log H / (Real.log H + Real.log 2)) =
      (Real.log H * H^(-(1 / 4 : Real))) * Inv.inv (Real.log H + Real.log 2) := by
    field_simp
  have hHalfEq : H^(-(1 / 2 : Real)) *
      (Real.log H / (Real.log H + Real.log 2)) =
      (Real.log H * H^(-(1 / 2 : Real))) * Inv.inv (Real.log H + Real.log 2) := by
    field_simp
  have hQuarter : H^(-(1 / 4 : Real)) *
      (Real.log H / (Real.log H + Real.log 2)) <= (573 / 10000 : Real) := by
    rw [hQuarterEq]
    calc
      _ <= ((1123 / 100 : Real) * (303 / 5000 : Real)) * (17 / 202 : Real) := by
        exact mul_le_mul hQuarterNumerator hRatios.2.2.1 (inv_nonneg.mpr hPlus.le)
          (by positivity)
      _ <= _ := by norm_num
  have hHalf : H^(-(1 / 2 : Real)) *
      (Real.log H / (Real.log H + Real.log 2)) <= (7 / 2000 : Real) := by
    rw [hHalfEq]
    calc
      _ <= ((1123 / 100 : Real) * (1 / 272 : Real)) * (17 / 202 : Real) := by
        exact mul_le_mul hHalfNumerator hRatios.2.2.1 (inv_nonneg.mpr hPlus.le)
          (by positivity)
      _ <= _ := by norm_num
  have hFar : H^(-(1 / 2 : Real)) *
      (Real.log H / (Real.log H - Real.log 2)) <= (197 / 50000 : Real) := by
    calc
      _ <= (1 / 272 : Real) * (107 / 100 : Real) := by
        exact mul_le_mul (robin_large_height_log_and_powers hH).2.2 hRatios.2.2.2
          hW (by norm_num)
      _ <= _ := by norm_num
  exact And.intro hQuarter (And.intro hHalf hFar)
def robinPrimeCostNormalized (H : Real) : Real :=
  2 * Real.sqrt 2 * (Real.log H / (Real.log H + Real.log 2)) *
      (1 - Inv.inv (Real.log H + Real.log 2)) -
    (9 / 4 : Real) * (2 : Real)^(1 / 4 : Real) * H^(-(1 / 4 : Real)) *
      (Real.log H / (Real.log H + Real.log 2)) -
    Real.log (2 * Real.pi) * H^(-(1 / 2 : Real)) *
      (Real.log H / (Real.log H + Real.log 2)) -
    4 * H^(-(1 / 2 : Real)) *
      (Real.log H / (Real.log H - Real.log 2)) -
    (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
      (2 * Real.sqrt 2) * H^(-(1 : Real)) *
      (Real.log H / (Real.log H - Real.log 2)) *
      (2 + Inv.inv (Real.log H - Real.log 2) +
        (4 / 3 : Real) * (Inv.inv (Real.log H - Real.log 2))^2)
theorem robinPrimeCostNormalized_ge
    {H : Real} (hH : 74500 <= H) :
    (113 / 50 : Real) <= robinPrimeCostNormalized H := by
  have hHPos : 0 < H := by linarith
  have hData := robin_large_height_log_and_powers hH
  have hRatios := robin_large_log_ratios hH
  have hProducts := robin_prime_cost_products hH
  have hLogTwoPos : 0 < Real.log (2 : Real) := Real.log_pos (by norm_num)
  have hLogHPos : 0 < Real.log H := by linarith [hData.1]
  have hU : 0 <= Real.log H / (Real.log H + Real.log 2) := by positivity
  have hW : 0 <= Real.log H / (Real.log H - Real.log 2) := by
    have hMinus : 0 < Real.log H - Real.log 2 := by linarith [hData.1, robin_log_two_upper]
    positivity
  have hV : 0 <= 1 - Inv.inv (Real.log H + Real.log 2) := by linarith [hRatios.2.2.1]
  have hMain : 2 * (7071 / 5000 : Real) * (16 / 17 : Real) *
      (1 - (17 / 202 : Real)) <=
      2 * Real.sqrt 2 * (Real.log H / (Real.log H + Real.log 2)) *
        (1 - Inv.inv (Real.log H + Real.log 2)) := by
    have hOne := mul_le_mul_of_nonneg_left robin_sqrt_two_lower (by norm_num : (0 : Real) <= 2)
    have hTwo := mul_le_mul hOne hRatios.1 (by norm_num : (0 : Real) <= 16 / 17)
      (by positivity : (0 : Real) <= 2 * Real.sqrt 2)
    exact mul_le_mul hTwo (sub_le_sub_left hRatios.2.2.1 1)
      (by norm_num : (0 : Real) <= 1 - 17 / 202) (by positivity)
  have hRoot : (9 / 4 : Real) * (2 : Real)^(1 / 4 : Real) * H^(-(1 / 4 : Real)) *
      (Real.log H / (Real.log H + Real.log 2)) <=
        (9 / 4 : Real) * (119 / 100 : Real) * (573 / 10000 : Real) := by
    calc
      _ = (9 / 4 : Real) * (2 : Real)^(1 / 4 : Real) *
          (H^(-(1 / 4 : Real)) * (Real.log H / (Real.log H + Real.log 2))) := by ring
      _ <= _ := by
        have hCoeff : (9 / 4 : Real) * (2 : Real)^(1 / 4 : Real) <=
            (9 / 4 : Real) * (119 / 100 : Real) :=
          mul_le_mul_of_nonneg_left robin_fourth_root_two_upper (by norm_num)
        exact mul_le_mul hCoeff hProducts.1
          (mul_nonneg (Real.rpow_nonneg hHPos.le _) hU)
          (by positivity)
  have hPi : Real.log (2 * Real.pi) * H^(-(1 / 2 : Real)) *
      (Real.log H / (Real.log H + Real.log 2)) <=
        (46 / 25 : Real) * (7 / 2000 : Real) := by
    calc
      _ = Real.log (2 * Real.pi) *
          (H^(-(1 / 2 : Real)) * (Real.log H / (Real.log H + Real.log 2))) := by ring
      _ <= _ := by
        exact mul_le_mul robin_log_two_pi_upper hProducts.2.1
          (mul_nonneg (Real.rpow_nonneg hHPos.le _) hU)
          (by norm_num)
  have hFar : 4 * H^(-(1 / 2 : Real)) *
      (Real.log H / (Real.log H - Real.log 2)) <=
        4 * (197 / 50000 : Real) := by nlinarith [hProducts.2.2]
  have hSqrtUpper : Real.sqrt 2 <= (3 / 2 : Real) := by
    have hSquare := Real.sq_sqrt (by norm_num : (0 : Real) <= 2)
    have hNonneg := Real.sqrt_nonneg (2 : Real)
    nlinarith
  have hInvH : H^(-(1 : Real)) <= (1 / 74500 : Real) := by
    rw [Real.rpow_neg_one]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : Real) < 74500) hH
  have hQMinus : Inv.inv (Real.log H - Real.log 2) <= (2 / 21 : Real) := by
    have hDen : (21 / 2 : Real) <= Real.log H - Real.log 2 := by
      nlinarith [hData.1, robin_log_two_upper]
    have h := one_div_le_one_div_of_le (by norm_num : (0 : Real) < 21 / 2) hDen
    norm_num only [one_div, inv_div, inv_inv] at h
    exact h
  have hQMinusNonneg : 0 <= Inv.inv (Real.log H - Real.log 2) := by
    exact inv_nonneg.mpr (by nlinarith [hData.1, robin_log_two_upper])
  have hQMinusSq : (Inv.inv (Real.log H - Real.log 2))^2 <= (2 / 21 : Real)^2 := by
    nlinarith [mul_self_le_mul_self hQMinusNonneg hQMinus]
  have hTailPoly : 2 + Inv.inv (Real.log H - Real.log 2) +
      (4 / 3 : Real) * (Inv.inv (Real.log H - Real.log 2))^2 <= (211 / 100 : Real) := by
    nlinarith
  have hTailPolyNonneg : 0 <= 2 + Inv.inv (Real.log H - Real.log 2) +
      (4 / 3 : Real) * (Inv.inv (Real.log H - Real.log 2))^2 := by positivity
  have hInvHNonneg : 0 <= H^(-(1 : Real)) :=
    Real.rpow_nonneg hHPos.le (-(1 : Real))
  have hTail :
      (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
        (2 * Real.sqrt 2) * H^(-(1 : Real)) *
        (Real.log H / (Real.log H - Real.log 2)) *
        (2 + Inv.inv (Real.log H - Real.log 2) +
          (4 / 3 : Real) * (Inv.inv (Real.log H - Real.log 2))^2) <=
          (1 / 10000 : Real) := by
    have hFirst := mul_le_mul_of_nonneg_right robin_zero_constant_le_one_twentieth
      (mul_nonneg (mul_nonneg (mul_nonneg (by positivity : 0 <= 2 * Real.sqrt 2)
        hInvHNonneg) hW) hTailPolyNonneg)
    have hSqrtFactor : (1 / 20 : Real) * (2 * Real.sqrt 2) <=
        (1 / 20 : Real) * (2 * (3 / 2 : Real)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hSqrtUpper (by norm_num)) (by norm_num)
    have hWithH : (1 / 20 : Real) * (2 * Real.sqrt 2) * H^(-(1 : Real)) <=
        (1 / 20 : Real) * (2 * (3 / 2 : Real)) * (1 / 74500 : Real) := by
      exact mul_le_mul hSqrtFactor hInvH hInvHNonneg (by positivity)
    have hWithW : (1 / 20 : Real) * (2 * Real.sqrt 2) * H^(-(1 : Real)) *
        (Real.log H / (Real.log H - Real.log 2)) <=
        (1 / 20 : Real) * (2 * (3 / 2 : Real)) * (1 / 74500 : Real) *
          (107 / 100 : Real) := by
      exact mul_le_mul hWithH hRatios.2.2.2 hW (by positivity)
    have hWithPoly : (1 / 20 : Real) * (2 * Real.sqrt 2) * H^(-(1 : Real)) *
        (Real.log H / (Real.log H - Real.log 2)) *
        (2 + Inv.inv (Real.log H - Real.log 2) +
          (4 / 3 : Real) * (Inv.inv (Real.log H - Real.log 2))^2) <=
        (1 / 20 : Real) * (2 * (3 / 2 : Real)) * (1 / 74500 : Real) *
          (107 / 100 : Real) * (211 / 100 : Real) := by
      exact mul_le_mul hWithW hTailPoly hTailPolyNonneg (by positivity)
    calc
      _ <= (1 / 20 : Real) * (2 * Real.sqrt 2) * H^(-(1 : Real)) *
          (Real.log H / (Real.log H - Real.log 2)) *
          (2 + Inv.inv (Real.log H - Real.log 2) +
            (4 / 3 : Real) * (Inv.inv (Real.log H - Real.log 2))^2) := by
        simpa only [mul_assoc] using hFirst
      _ <= (1 / 20 : Real) * (2 * (3 / 2 : Real)) * (1 / 74500 : Real) *
          (107 / 100 : Real) * (211 / 100 : Real) := by
        exact hWithPoly
      _ <= _ := by norm_num
  unfold robinPrimeCostNormalized
  nlinarith
theorem robin_prime_cost_root_geometry {H : Real} (hH : 74500 <= H) :
    And (366 <= Real.sqrt (2 * H))
      (And (Real.sqrt (2 * H) <= H / 2)
        (H * Real.log H <=
          (Real.sqrt (2 * H))^2 * Real.log (Real.sqrt (2 * H)))) := by
  have hHPos : 0 < H := by linarith
  have hSq := Real.sq_sqrt (show 0 <= 2 * H by linarith)
  have hNonneg := Real.sqrt_nonneg (2 * H)
  have hRoot : 366 <= Real.sqrt (2 * H) := by nlinarith
  have hHalf : Real.sqrt (2 * H) <= H / 2 := by
    nlinarith [mul_nonneg hHPos.le (show 0 <= H - 8 by linarith)]
  have hLog : Real.log (Real.sqrt (2 * H)) =
      (1 / 2 : Real) * (Real.log H + Real.log 2) := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow (show 0 < 2 * H by linarith),
      Real.log_mul (by norm_num : Not ((2 : Real) = 0)) hHPos.ne']
    ring
  have hDen : H * Real.log H <=
      (Real.sqrt (2 * H))^2 * Real.log (Real.sqrt (2 * H)) := by
    rw [hSq, hLog]
    nlinarith [mul_nonneg hHPos.le
      (Real.log_nonneg (by norm_num : (1 : Real) <= 2))]
  exact And.intro hRoot (And.intro hHalf hDen)
theorem robin_prime_cost_block_normalized {H : Real} (hH : 74500 <= H) :
    (let s := Real.sqrt (2 * H)
     let b := H / 2
     2 * s^(-(1 : Real)) * Inv.inv (Real.log s) -
       s^(-(1 : Real)) * Inv.inv ((Real.log s)^2) -
       (9 / 4 : Real) * s^(-(3 / 2 : Real)) * Inv.inv (Real.log s) -
       Real.log (2 * Real.pi) * s^(-(2 : Real)) * Inv.inv (Real.log s) -
       2 * b^(-(1 : Real)) * Inv.inv (Real.log b) -
       robinPsiWeightedErrorScalar 2 b) =
      (H^(-(1 / 2 : Real)) * Inv.inv (Real.log H)) *
        robinPrimeCostNormalized H := by
  have hHPos : 0 < H := by linarith
  have hLogHPos : 0 < Real.log H := Real.log_pos (by linarith)
  have hPlus : Not (Real.log H + Real.log 2 = 0) := by positivity
  have hMinus : Not (Real.log H - Real.log 2 = 0) := by
    have hL := (robin_large_height_log_and_powers hH).1
    have hU := robin_log_two_upper
    linarith
  have hRootPow (r : Real) : (Real.sqrt (2 * H))^r =
      (2 : Real)^(r / 2) * H^(r / 2) := by
    rw [Real.sqrt_eq_rpow, <- Real.rpow_mul (show 0 <= 2 * H by linarith),
      show (1 / 2 : Real) * r = r / 2 by ring,
      Real.mul_rpow (by norm_num) hHPos.le]
  have hHalfTwo : (2 : Real)^(-(1 / 2 : Real)) = Real.sqrt 2 / 2 := by
    rw [Real.rpow_neg (by norm_num : (0 : Real) <= 2), <- Real.sqrt_eq_rpow]
    have hSq := Real.sq_sqrt (by norm_num : (0 : Real) <= 2)
    have hPos := Real.sqrt_pos.mpr (by norm_num : (0 : Real) < 2)
    field_simp
    nlinarith
  have hQuarterTwo : (2 : Real)^(-(3 / 4 : Real)) =
      (2 : Real)^(1 / 4 : Real) / 2 := by
    have h := Real.rpow_add (by norm_num : (0 : Real) < 2)
      (1 / 4 : Real) (-1 : Real)
    norm_num at h
    linarith
  have hThreeQuarter : H^(-(3 / 4 : Real)) =
      H^(-(1 / 2 : Real)) * H^(-(1 / 4 : Real)) := by
    rw [<- Real.rpow_add hHPos]
    norm_num
  have hFull : H^(-(1 : Real)) =
      H^(-(1 / 2 : Real)) * H^(-(1 / 2 : Real)) := by
    rw [<- Real.rpow_add hHPos]
    norm_num
  have hThreeFull : H^(-(3 / 2 : Real)) =
      H^(-(1 / 2 : Real)) * H^(-(1 : Real)) := by
    rw [<- Real.rpow_add hHPos]
    norm_num
  have hOne : (Real.sqrt (2 * H))^(-(1 : Real)) =
      (Real.sqrt 2 / 2) * H^(-(1 / 2 : Real)) := by
    have h := hRootPow (-1)
    rw [show (-1 : Real) / 2 = -(1 / 2 : Real) by norm_num, hHalfTwo] at h
    exact h
  have hThree : (Real.sqrt (2 * H))^(-(3 / 2 : Real)) =
      ((2 : Real)^(1 / 4 : Real) / 2) *
        (H^(-(1 / 2 : Real)) * H^(-(1 / 4 : Real))) := by
    have h := hRootPow (-(3 / 2 : Real))
    rw [show (-(3 / 2 : Real)) / 2 = -(3 / 4 : Real) by norm_num,
      hQuarterTwo, hThreeQuarter] at h
    exact h
  have hTwo : (Real.sqrt (2 * H))^(-(2 : Real)) =
      (1 / 2 : Real) * H^(-(1 : Real)) := by
    have h := hRootPow (-2)
    norm_num at h
    norm_num
    exact h
  have hB : (H / 2)^(-(1 : Real)) = 2 * H^(-(1 : Real)) := by
    rw [Real.div_rpow hHPos.le (by norm_num)]
    norm_num
    ring
  have hTwoScaled : (Real.sqrt (2 * H))^(-(2 : Real)) =
      (1 / 2 : Real) *
        (H^(-(1 / 2 : Real)) * H^(-(1 / 2 : Real))) := by
    rw [hTwo, hFull]
  have hBScaled : (H / 2)^(-(1 : Real)) =
      2 * (H^(-(1 / 2 : Real)) * H^(-(1 / 2 : Real))) := by
    rw [hB, hFull]
  have hTwoThree : (2 : Real)^(-(3 / 2 : Real)) = Real.sqrt 2 / 4 := by
    rw [show (-(3 / 2 : Real)) = -(1 / 2 : Real) + (-1 : Real) by ring,
      Real.rpow_add (by norm_num : (0 : Real) < 2), hHalfTwo]
    norm_num
    ring
  have hBThree : (H / 2)^(-(3 / 2 : Real)) =
      (2 * Real.sqrt 2) * (H^(-(1 / 2 : Real)) * H^(-(1 : Real))) := by
    rw [Real.div_rpow hHPos.le (by norm_num), hTwoThree, hThreeFull]
    have hSq := Real.sq_sqrt (by norm_num : (0 : Real) <= 2)
    have hPos := Real.sqrt_pos.mpr (by norm_num : (0 : Real) < 2)
    field_simp
    nlinarith
  have hLogS : Real.log (Real.sqrt (2 * H)) =
      (1 / 2 : Real) * (Real.log H + Real.log 2) := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow (show 0 < 2 * H by linarith),
      Real.log_mul (by norm_num : Not ((2 : Real) = 0)) hHPos.ne']
    ring
  have hLogB : Real.log (H / 2) = Real.log H - Real.log 2 :=
    Real.log_div hHPos.ne' (by norm_num)
  have hScalar : robinPsiWeightedErrorScalar 2 (H / 2) =
      (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
        ((H / 2)^(-(3 / 2 : Real)) * Inv.inv (Real.log (H / 2)) *
          (2 + Inv.inv (Real.log (H / 2)) +
            4 * Inv.inv (3 * (Real.log (H / 2))^2))) := by
    unfold robinPsiWeightedErrorScalar
    norm_num
  dsimp only
  rw [hScalar, hOne, hThree, hTwoScaled, hBScaled, hBThree, hLogS, hLogB]
  unfold robinPrimeCostNormalized
  field_simp [hLogHPos.ne', hPlus, hMinus]
  ring
theorem robin_minimum_prime_cost_ge_large_scalar
    {H : Real} (hH : 74500 <= H) :
    (113 / 50 : Real) *
        (H^(-(1 / 2 : Real)) * Inv.inv (Real.log H)) <=
      Finset.sum (Nat.primesLE (Nat.floor (H / 2)))
        (fun p => min (Real.log p / (H * Real.log H))
          ((Inv.inv (p : Real))^2)) := by
  have hGeometry := robin_prime_cost_root_geometry hH
  have hHOne : 1 < H := by linarith
  have hSOne : 1 < Real.sqrt (2 * H) := by linarith [hGeometry.1]
  have hBlock := robin_complete_prime_square_block_lower
    hGeometry.1 hGeometry.2.1
  have hMin := robin_minimum_prime_cost_ge_block
    hHOne hSOne hGeometry.2.1 hGeometry.2.2
  have hNorm := robin_prime_cost_block_normalized hH
  dsimp only at hNorm
  rw [hNorm] at hBlock
  have hLogPos := Real.log_pos hHOne
  have hScale : 0 <= H^(-(1 / 2 : Real)) * Inv.inv (Real.log H) := by
    positivity
  have h := (mul_le_mul_of_nonneg_left
    (robinPrimeCostNormalized_ge hH) hScale).trans (hBlock.trans hMin)
  linarith
end
end Robin1984
end
-- Module Robin1984.Arithmetic.Definitions
section
namespace Robin1984.Core
/-- Sum of divisors `sigma(n)`, using Mathlib's arithmetic-function definition. -/
noncomputable def sigmaOneNat (n : Nat) : Nat :=
  ArithmeticFunction.sigma 1 n
end Robin1984.Core
namespace Robin1984
end Robin1984
end
-- Module Robin1984.Arithmetic.RobinBounds
section
namespace Robin1984
/-- The abundancy ratio `sigma(n) / n`, regarded as a real number. -/
noncomputable def abundancy (n : Nat) : Real :=
  (Core.sigmaOneNat n : Real) / (n : Real)
end Robin1984
end
-- Module Robin1984.ColossallyAbundant.CAProfile
section
namespace Robin1984
end Robin1984
namespace Robin1984
/-- Finite Euler-factor correction attached to the top exponent of one prime. -/
noncomputable def primeTowerTopCorrection (p j : Nat) : Real :=
  - Real.log (1 - (p : Real) ^ (-(j + 1 : Int)))
/-- For a base above `1`, the Euler-factor term at a positive layer has a
strictly positive logarithm argument. -/
theorem one_sub_prime_zpow_neg_pos
    {p : Nat} (hp : 1 < (p : Real)) {j : Nat} (hj : 0 < j) :
    0 < 1 - (p : Real) ^ (-(j : Int)) := by
  have hp_nonneg : 0 <= (p : Real) := le_of_lt (lt_trans zero_lt_one hp)
  have hpow_gt_one : 1 < (p : Real) ^ j := by
    exact (one_lt_pow_iff_of_nonneg hp_nonneg hj.ne').mpr hp
  have hinv_lt_one : ((p : Real) ^ j)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ hpow_gt_one
  rw [zpow_neg, zpow_natCast]
  exact sub_pos.mpr hinv_lt_one
/-- The endpoint correction drop is the local prime-power abundancy factor. -/
theorem primeTowerTopCorrection_zero_sub_eq_log_geom_div_pow
    {p k : Nat} (hp : 1 < (p : Real)) :
    primeTowerTopCorrection p 0 - primeTowerTopCorrection p k =
      Real.log
        (((Finset.range (k + 1)).sum (fun i => (p : Real) ^ i)) /
          ((p : Real) ^ k)) := by
  have hA : 0 < 1 - (p : Real) ^ (-(k + 1 : Int)) := by
    simpa using
      one_sub_prime_zpow_neg_pos (p := p) hp (j := k + 1)
        (Nat.succ_pos k)
  have hB : 0 < 1 - (p : Real) ^ (-(1 : Int)) := by
    simpa using
      one_sub_prime_zpow_neg_pos (p := p) hp (j := 1)
        (by norm_num : 0 < 1)
  have hlog :
      primeTowerTopCorrection p 0 - primeTowerTopCorrection p k =
        Real.log
          (((1 - (p : Real) ^ (-(k + 1 : Int))) /
            (1 - (p : Real) ^ (-(1 : Int))))) := by
    dsimp [primeTowerTopCorrection]
    rw [Real.log_div (ne_of_gt hA) (ne_of_gt hB)]
    ring
  rw [hlog]
  apply congrArg Real.log
  have hp_pos : 0 < (p : Real) := lt_trans zero_lt_one hp
  have hp0 : (p : Real) ≠ 0 := ne_of_gt hp_pos
  have hp1 : (p : Real) ≠ 1 := ne_of_gt hp
  have hz : (p : Real) ^ ((k : Int) + 1) = (p : Real) ^ (k + 1) := by
    simpa using zpow_natCast (p : Real) (k + 1)
  rw [geom_sum_eq hp1]
  rw [zpow_neg, zpow_neg, hz]
  norm_num
  field_simp [hp0, hp1]
  ring
/-- The factorization endpoint-correction product is exactly
`log (sigma(n) / n)`. -/
theorem factorization_primeTowerTopCorrection_sum_eq_log_abundancy
    {n : Nat} (hn : n ≠ 0) :
    n.factorization.sum
        (fun p k =>
          primeTowerTopCorrection p 0 - primeTowerTopCorrection p k) =
      Real.log (abundancy n) := by
  classical
  let localGain : Nat → Real := fun p =>
    ((Finset.range (n.factorization p + 1)).sum
        (fun i => (p : Real) ^ i)) /
      ((p : Real) ^ n.factorization p)
  have hsum :
      n.factorization.sum
          (fun p k =>
            primeTowerTopCorrection p 0 - primeTowerTopCorrection p k) =
        ∑ p ∈ n.factorization.support, Real.log (localGain p) := by
    rw [Finsupp.sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hpPrime : Nat.Prime p :=
      Nat.prime_of_mem_primeFactors (by
        simpa [Nat.support_factorization] using hp)
    have hpReal : 1 < (p : Real) := by exact_mod_cast hpPrime.one_lt
    simp [localGain,
      primeTowerTopCorrection_zero_sub_eq_log_geom_div_pow
        (p := p) (k := n.factorization p) hpReal]
  have hlocal_ne :
      ∀ p ∈ n.factorization.support, localGain p ≠ 0 := by
    intro p hp
    have hpPrime : Nat.Prime p :=
      Nat.prime_of_mem_primeFactors (by
        simpa [Nat.support_factorization] using hp)
    have hp_pos : 0 < (p : Real) := by exact_mod_cast hpPrime.pos
    have hden : (p : Real) ^ n.factorization p ≠ 0 :=
      pow_ne_zero _ (ne_of_gt hp_pos)
    have hnum_pos :
        0 <
          (Finset.range (n.factorization p + 1)).sum
            (fun i => (p : Real) ^ i) := by
      refine Finset.sum_pos (fun i _hi => pow_pos hp_pos i) ?_
      exact ⟨0, by simp⟩
    dsimp [localGain]
    exact div_ne_zero (ne_of_gt hnum_pos) hden
  have hprod_log :
      (∑ p ∈ n.factorization.support, Real.log (localGain p)) =
        Real.log (∏ p ∈ n.factorization.support, localGain p) :=
    (Real.log_prod hlocal_ne).symm
  rw [hsum, hprod_log]
  apply congrArg Real.log
  unfold abundancy
  have hsigma :
      (Robin1984.Core.sigmaOneNat n : Real) =
        ∏ p ∈ n.factorization.support,
          (Finset.range (n.factorization p + 1)).sum
            (fun i => (p : Real) ^ i) := by
    have h :=
      ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
        (k := 1) (n := n) hn
    unfold Robin1984.Core.sigmaOneNat
    rw [h]
    simp [Nat.support_factorization]
  have hnprod :
      (n : Real) =
        ∏ p ∈ n.factorization.support,
          (p : Real) ^ n.factorization p := by
    have hNat :
        (∏ p ∈ n.factorization.support, p ^ n.factorization p) = n := by
      simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hn
    exact_mod_cast hNat.symm
  rw [hsigma, hnprod]
  dsimp [localGain]
  rw [Finset.prod_div_distrib]
end Robin1984
end
-- Module Robin1984.Analytic.PrimeReferenceSign
section
namespace Robin1984
noncomputable section
theorem robin_prime_reference_atom_sign {u v : Real} (hu : 1 < u) (hv : 1 < v) :
    And (u <= v -> 0 <= 1 / u - Real.log u / (v * Real.log v))
      (v <= u -> 1 / u - Real.log u / (v * Real.log v) <= 0) := by
  have huPos : 0 < u := by linarith
  have hvPos : 0 < v := by linarith
  have hLogU := Real.log_pos hu
  have hLogV := Real.log_pos hv
  have hFactor : 0 < u * (v * Real.log v) := by positivity
  have hEq : (1 / u - Real.log u / (v * Real.log v)) *
      (u * (v * Real.log v)) = v * Real.log v - u * Real.log u := by
    field_simp
  constructor
  . intro h
    have hLog := Real.log_le_log huPos h
    have hMul : u * Real.log u <= v * Real.log v := by gcongr
    nlinarith
  . intro h
    have hLog := Real.log_le_log hvPos h
    have hMul : v * Real.log v <= u * Real.log u := by gcongr
    nlinarith
end
end Robin1984
end
-- Module Robin1984.Equivalence.ExponentProxyBound
section
namespace Robin1984
noncomputable section
def robinExponentLogProxy (H p : Real) (a : Nat) : Real :=
  if a = 0 then 0 else
    1 / p - (a : Real) * Real.log p / (H * Real.log H) - (Inv.inv p)^(a + 1)
theorem robin_absent_prime_cost {H p : Real} (hH : 2 <= H) (hp : 2 <= p) (hpH : p <= H / 2) :
    (Inv.inv p)^2 <= 1 / p - Real.log p / (H * Real.log H) := by
  have hHPos : 0 < H := by linarith
  have hpPos : 0 < p := by linarith
  have hpOne : 1 < p := by linarith
  have hHOne : 1 < H := by linarith
  have hLogH := Real.log_pos hHOne
  have hLogP := Real.log_pos hpOne
  have hLog : Real.log p <= Real.log H := Real.log_le_log hpPos (by linarith)
  have hSmall : Real.log p / (H * Real.log H) <= 1 / H := by
    have h := div_le_div_of_nonneg_right hLog (mul_nonneg hHPos.le hLogH.le)
    have hEq : Real.log H / (H * Real.log H) = 1 / H := by field_simp
    exact h.trans_eq hEq
  have hInv : 1 / H <= 1 / (2 * p) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hLast : (Inv.inv p)^2 <= 1 / p - 1 / (2 * p) := by
    have hInvP : 0 < Inv.inv p := inv_pos.mpr hpPos
    have hInvLe : Inv.inv p <= (1 / 2 : Real) := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : Real) < 2) hp
    have hEq : 1 / p - 1 / (2 * p) = (1 / 2 : Real) * Inv.inv p := by ring
    rw [hEq]
    nlinarith
  linarith
/-- The a=0 branch is essential: omitted primes pay from the benchmark. -/
theorem robin_exponent_proxy_plus_cost_le_benchmark
    {H p : Real} (hH : 2 <= H) (hp : 2 <= p) (a : Nat) :
    robinExponentLogProxy H p a +
        (if p <= H / 2 then min (Real.log p / (H * Real.log H)) ((Inv.inv p)^2) else 0) <=
      (if p <= H then 1 / p - Real.log p / (H * Real.log H) else 0) := by
  have hpOne : 1 < p := by linarith
  have hHOne : 1 < H := by linarith
  have hLogP := Real.log_pos hpOne
  have hLogH := Real.log_pos hHOne
  have hCost : 0 <= Real.log p / (H * Real.log H) := by positivity
  have hPow : 0 <= (Inv.inv p)^(a + 1) := by positivity
  have hSigns := robin_prime_reference_atom_sign hpOne hHOne
  by_cases ha : a = 0
  . subst a
    rw [robinExponentLogProxy, if_pos rfl, zero_add]
    by_cases hpHalf : p <= H / 2
    . have hpFull : p <= H := by linarith
      rw [if_pos hpHalf, if_pos hpFull]
      exact (min_le_right _ _).trans (robin_absent_prime_cost hH hp hpHalf)
    . rw [if_neg hpHalf]
      split_ifs with hpFull
      . exact hSigns.1 hpFull
      . exact le_rfl
  . have haOne : 1 <= a := by omega
    have haReal : (1 : Real) <= a := by exact_mod_cast haOne
    unfold robinExponentLogProxy
    rw [if_neg ha]
    have hMul : (a : Real) * Real.log p / (H * Real.log H) =
        (a : Real) * (Real.log p / (H * Real.log H)) := by ring
    rw [hMul]
    by_cases hpHalf : p <= H / 2
    . have hpFull : p <= H := by linarith
      rw [if_pos hpHalf, if_pos hpFull]
      by_cases haEq : a = 1
      . subst a
        norm_num
        linarith [min_le_right (Real.log p / (H * Real.log H)) (Inv.inv (p^2))]
      . have haTwo : (2 : Real) <= a := by exact_mod_cast (show 2 <= a by omega)
        have hMin := min_le_left (Real.log p / (H * Real.log H)) ((Inv.inv p)^2)
        nlinarith
    . rw [if_neg hpHalf, add_zero]
      by_cases hpFull : p <= H
      . rw [if_pos hpFull]
        nlinarith
      . rw [if_neg hpFull]
        have hNeg := hSigns.2 (le_of_lt (lt_of_not_ge hpFull))
        nlinarith
theorem robin_complete_exponent_proxy_bound
    {H : Real} (hH : 2 <= H) (a : Nat -> Nat) (S : Finset Nat)
    (hPrime : forall p, Membership.mem S p -> Nat.Prime p)
    (hContains : forall p, Membership.mem (Nat.primesLE (Nat.floor H)) p -> Membership.mem S p) :
    Finset.sum S (fun p => robinExponentLogProxy H p (a p)) +
        Finset.sum (Nat.primesLE (Nat.floor (H / 2)))
          (fun p => min (Real.log p / (H * Real.log H)) ((Inv.inv (p : Real))^2)) <=
      Finset.sum (Nat.primesLE (Nat.floor H))
        (fun p => 1 / (p : Real) - Real.log p / (H * Real.log H)) := by
  classical
  have hHNonneg : 0 <= H := by linarith
  have hHalfNonneg : 0 <= H / 2 := by linarith
  have hSubset : Nat.primesLE (Nat.floor H) <= S := hContains
  have hHalfSubset : Nat.primesLE (Nat.floor (H / 2)) <= S :=
    (Nat.primesLE_mono (Nat.floor_mono (by linarith : H / 2 <= H))).trans hSubset
  have hSum := Finset.sum_le_sum (s := S) (fun p hp =>
    robin_exponent_proxy_plus_cost_le_benchmark (p := (p : Real)) hH
      (by exact_mod_cast (hPrime p hp).two_le) (a p))
  rw [Finset.sum_add_distrib] at hSum
  have hFilter (y : Real) (hy : 0 <= y)
      (hSub : Nat.primesLE (Nat.floor y) <= S) :
      S.filter (fun p : Nat => (p : Real) <= y) = Nat.primesLE (Nat.floor y) := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE]
    constructor
    . intro hp
      exact And.intro (Nat.le_floor hp.2) (hPrime p hp.1)
    . intro hp
      exact And.intro (hSub (Nat.mem_primesLE.mpr hp)) ((Nat.le_floor_iff hy).mp hp.1)
  rw [<- Finset.sum_filter, <- Finset.sum_filter,
    hFilter (H / 2) hHalfNonneg hHalfSubset, hFilter H hHNonneg hSubset] at hSum
  exact hSum
end
end Robin1984
end
-- Module Robin1984.Equivalence.AbundancyExponentBound
section
namespace Robin1984
noncomputable section
variable [D : Premises]
/-- The one-sided Euler correction at a natural number. -/
def eulerSummand (p : Nat) : Real :=
  if p.Prime then Real.log (1 - 1 / (p : Real)) + 1 / (p : Real) else 0
theorem robin_mertens_summand_sum_lower (S : Finset Nat) :
    D.M - Real.eulerMascheroniConstant <= Finset.sum S eulerSummand := D.lower S
theorem robin_prime_factor_gain_le {p : Nat} (hp : Nat.Prime p) (a : Nat) :
    primeTowerTopCorrection p 0 - primeTowerTopCorrection p a <=
      1 / (p : Real) - (Inv.inv (p : Real))^(a + 1) - eulerSummand p := by
  have hpOne : (1 : Real) < p := by exact_mod_cast hp.one_lt
  have hPow : (p : Real)^(-(a + 1 : Int)) = (Inv.inv (p : Real))^(a + 1) := by
    rw [zpow_neg, show (a : Int) + 1 = ((a + 1 : Nat) : Int) by omega,
      zpow_natCast, <- inv_pow]
  have hNext : 0 < 1 - (Inv.inv (p : Real))^(a + 1) := by
    rw [<- hPow]
    exact one_sub_prime_zpow_neg_pos hpOne (by omega : 0 < a + 1)
  have hLog := Real.log_le_sub_one_of_pos hNext
  have hTop : primeTowerTopCorrection p a = -Real.log (1 - (Inv.inv (p : Real))^(a + 1)) := by
    unfold primeTowerTopCorrection
    rw [hPow]
  have hZero : primeTowerTopCorrection p 0 = -Real.log (1 - 1 / (p : Real)) := by
    norm_num [primeTowerTopCorrection, one_div]
  rw [hZero, hTop]
  simp only [eulerSummand, if_pos hp]
  linarith
theorem robin_log_abundancy_le_actual_proxy {n : Nat} (hn : Not (n = 0)) (H : Real) :
    Real.log (abundancy n) <= Real.eulerMascheroniConstant - D.M +
      Finset.sum n.factorization.support (fun p => robinExponentLogProxy H p (n.factorization p)) +
        Real.log (n : Real) / (H * Real.log H) := by
  classical
  have hPrime (p : Nat) (hp : Membership.mem n.factorization.support p) : Nat.Prime p :=
    Nat.prime_of_mem_primeFactors (by simpa only [Nat.support_factorization] using hp)
  have hGain := Finset.sum_le_sum (s := n.factorization.support)
    (fun p hp => robin_prime_factor_gain_le (hPrime p hp) (n.factorization p))
  have hGainEq := factorization_primeTowerTopCorrection_sum_eq_log_abundancy hn
  rw [Finsupp.sum] at hGainEq
  rw [hGainEq, Finset.sum_sub_distrib] at hGain
  have hM := robin_mertens_summand_sum_lower n.factorization.support
  have hHeight : Finset.sum n.factorization.support
      (fun p => (n.factorization p : Real) * Real.log p / (H * Real.log H)) =
        Real.log (n : Real) / (H * Real.log H) := by
    rw [<- Finset.sum_div, Real.log_nat_eq_sum_factorization, Finsupp.sum]
  have hProxy : Finset.sum n.factorization.support (fun p => robinExponentLogProxy H p (n.factorization p)) =
      Finset.sum n.factorization.support (fun p => 1 / (p : Real) - (Inv.inv (p : Real))^(n.factorization p + 1)) -
        Real.log (n : Real) / (H * Real.log H) := by
    rw [<- hHeight, <- Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have hNe : Not (n.factorization p = 0) := Finsupp.mem_support_iff.mp hp
    rw [robinExponentLogProxy, if_neg hNe]
    ring
  linarith
theorem robin_log_abundancy_le_complete_prime_cost
    {n : Nat} (hn : Not (n = 0))
    (hH : 20000 <= Real.log (n : Real)) :
    Real.log (abundancy n) - Real.eulerMascheroniConstant -
        Real.log (Real.log (Real.log (n : Real))) <=
      robinMertensWeightedScalar (Real.log (n : Real)) -
        Finset.sum (Nat.primesLE (Nat.floor (Real.log (n : Real) / 2)))
          (fun p => min (Real.log p / (Real.log (n : Real) * Real.log (Real.log (n : Real))))
            ((Inv.inv (p : Real))^2)) := by
  classical
  let H : Real := Real.log (n : Real)
  let S : Finset Nat := Union.union n.factorization.support (Nat.primesLE (Nat.floor H))
  have hHTwo : 2 <= H := by dsimp [H]; linarith
  have hPrime (p : Nat) (hp : Membership.mem S p) : Nat.Prime p := by
    rcases Finset.mem_union.mp hp with hLeft | hRight
    . exact Nat.prime_of_mem_primeFactors (by simpa only [Nat.support_factorization] using hLeft)
    . exact Nat.prime_of_mem_primesLE hRight
  have hContains : forall p, Membership.mem (Nat.primesLE (Nat.floor H)) p -> Membership.mem S p :=
    fun p hp => Finset.mem_union_right _ hp
  have hProxy := robin_complete_exponent_proxy_bound hHTwo n.factorization S hPrime hContains
  have hSubset : n.factorization.support <= S := Finset.subset_union_left
  have hSumEq : Finset.sum n.factorization.support (fun p => robinExponentLogProxy H p (n.factorization p)) =
      Finset.sum S (fun p => robinExponentLogProxy H p (n.factorization p)) := by
    apply Finset.sum_subset hSubset
    intro p _ hp
    have hZero : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    rw [robinExponentLogProxy, hZero, if_pos rfl]
  rw [<- hSumEq] at hProxy
  have hArithmetic := robin_log_abundancy_le_actual_proxy hn H
  have hPrimeSum := nicolasPrimeReciprocalSum_eq hHTwo
  rw [robin_theta_tail_eq_psi_sub_prime_power hHTwo] at hPrimeSum
  unfold nicolasThetaError at hPrimeSum
  have hTail := robin_prime_power_sub_psi_tail_le_scalar hH
  rw [Finset.sum_sub_distrib, <- Finset.sum_div, <- Chebyshev.theta_eq_sum_primesLE] at hProxy
  simp only [sub_div] at hPrimeSum
  change Real.log (abundancy n) - Real.eulerMascheroniConstant - Real.log (Real.log H) <=
    robinMertensWeightedScalar H -
      Finset.sum (Nat.primesLE (Nat.floor (H / 2)))
        (fun p => min (Real.log p / (H * Real.log H)) ((Inv.inv (p : Real))^2))
  change robinPrimePowerWeightedTail 1 H - robinPsiWeightedErrorIntegral 1 H <=
    robinMertensWeightedScalar H at hTail
  change Real.log (abundancy n) <= Real.eulerMascheroniConstant - D.M +
    Finset.sum n.factorization.support (fun p => robinExponentLogProxy H p (n.factorization p)) +
      H / (H * Real.log H) at hArithmetic
  linarith
end
end Robin1984
end
-- Module Robin1984.Equivalence.LargeHeightRobin
section
namespace Robin1984
noncomputable section
variable [D : Premises]
theorem robin_comparison {n : Nat} (hH : 74500 <= Real.log (n : Real)) :
    Real.log ((ArithmeticFunction.sigma 1 n : Real) / n) - Real.eulerMascheroniConstant -
        Real.log (Real.log (Real.log (n : Real))) <
      (113 / 50 : Real) * ((Real.log (n : Real))^(-(1 / 2 : Real)) * Inv.inv (Real.log (Real.log (n : Real)))) -
        Finset.sum (Nat.primesLE (Nat.floor (Real.log (n : Real) / 2)))
          (fun p => min (Real.log p / (Real.log (n : Real) * Real.log (Real.log (n : Real))))
            ((Inv.inv (p : Real))^2)) ∧
      (113 / 50 : Real) * ((Real.log (n : Real))^(-(1 / 2 : Real)) * Inv.inv (Real.log (Real.log (n : Real)))) <=
        Finset.sum (Nat.primesLE (Nat.floor (Real.log (n : Real) / 2)))
          (fun p => min (Real.log p / (Real.log (n : Real) * Real.log (Real.log (n : Real))))
            ((Inv.inv (p : Real))^2)) := by
  have hn : Not (n = 0) := by
    intro hZero
    subst n
    norm_num at hH
  have hArithmetic := robin_log_abundancy_le_complete_prime_cost hn (by linarith : 20000 <= Real.log (n : Real))
  have hMertens := robinMertensWeightedScalar_lt_113_div_50 hH
  exact ⟨lt_of_le_of_lt hArithmetic (by linarith), robin_minimum_prime_cost_ge_large_scalar hH⟩
end
end Robin1984
end
end PartCompare

section PartLcm

/-! For the lcm of the integers up to N, the exponent of p is the integer
logarithm to base p of N. Separate the exact Euler factors from the tail
estimate: primes up to √N contribute O(√N/N), and larger primes contribute
O(∑_{k>√N} k⁻²). The change of height from theta to psi is absorbed below. -/
namespace RobinLcmTransfer
open Real Filter Finset
open scoped ArithmeticFunction.sigma

def H1 : Prop := ∀ N : ℕ, 2 ≤ N →
  log ((σ 1 (Nat.lcmUpto N) : ℝ) / Nat.lcmUpto N) +
    log (∏ p ∈ Nat.primesLE N, (1-1/(p:ℝ))) =
    ∑ p ∈ Nat.primesLE N, log (1-1/(p:ℝ)^(p.log N + 1))

def H2 : Prop := ∃ K : ℝ, ∀ᶠ x : ℝ in atTop,
  -(∑ p ∈ Nat.primesLE ⌊x⌋₊, log (1-1/(p:ℝ)^(p.log ⌊x⌋₊ + 1))) ≤ K/sqrt x

lemma logs {u v : ℝ} (hu : exp 1 ≤ u) (hv : u ≤ v) :
    log (log v) - log (log u) ≤ (v-u)/u := by
  have up : 0 < u := (exp_pos _).trans_le hu
  have vp := up.trans_le hv
  have lu : 1 ≤ log u := (le_log_iff_exp_le up).mpr hu
  have lvp : 0 < log v := by linarith [log_le_log up hv]
  have lup : 0 < log u := by linarith
  have a := log_le_sub_one_of_pos (div_pos vp up)
  rw [log_div vp.ne' up.ne'] at a
  have b := log_le_sub_one_of_pos (div_pos lvp lup)
  rw [log_div lvp.ne' lup.ne'] at b
  have s : log v / log u - 1 = (log v-log u)/log u := by field_simp
  rw [s] at b
  have h := div_le_self (sub_nonneg.mpr (log_le_log up hv)) lu
  have e : v/u-1=(v-u)/u := by field_simp
  linarith

private lemma localFactor (p : ℝ) (hp : 1<p) (k : ℕ) :
    (∑ i ∈ range (k+1), p^i) / p^k * (1-1/p) = 1-1/p^(k+1) := by
  have h := geom_sum_mul p (k+1)
  have pn : p ≠ 0 := by linarith
  rw [pow_succ] at h ⊢
  field_simp
  nlinarith

private theorem exactFactors : H1 := by
  intro N _
  let S := Nat.primesLE N
  have prime (p : ℕ) (h : p ∈ S) : (1:ℝ)<p := by
    exact_mod_cast (Nat.prime_of_mem_primesLE h).one_lt
  have pos₁ (p : ℕ) (h : p ∈ S) : 0 < (1-1/(p:ℝ)) := by
    have hp := prime p h
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr hp)
  have pos₂ (p : ℕ) (h : p ∈ S) : 0 < 1-1/(p:ℝ)^(p.log N+1) := by
    have hp := prime p h
    have a := one_lt_pow₀ hp (Nat.succ_ne_zero (p.log N))
    exact sub_pos.mpr ((div_lt_one (zero_lt_one.trans a)).mpr a)
  have sigma : (σ 1 (Nat.lcmUpto N) : ℝ) = ∏ p ∈ S, ∑ i ∈ range (p.log N+1), (p:ℝ)^i := by
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (Nat.lcmUpto_ne_zero N), Nat.primeFactors_lcmUpto]
    push_cast
    apply prod_congr rfl
    intro p hp
    simp [Nat.factorization_lcmUpto N (Nat.prime_of_mem_primesLE hp)]
  have lcm : (Nat.lcmUpto N : ℝ) = ∏ p ∈ S, (p:ℝ)^(p.log N) := by
    exact_mod_cast Nat.lcmUpto_eq_prod_pow_log N
  have ratio : 0 < (σ 1 (Nat.lcmUpto N) : ℝ) / Nat.lcmUpto N := by
    apply div_pos
    · exact_mod_cast ArithmeticFunction.sigma_pos 1 _ (Nat.lcmUpto_ne_zero N)
    · exact_mod_cast Nat.lcmUpto_pos N
  rw [← log_mul ratio.ne' (prod_pos pos₁).ne', ← log_prod (fun p h => (pos₂ p h).ne')]
  apply congrArg log
  rw [sigma,lcm,← prod_div_distrib,← prod_mul_distrib]
  exact prod_congr rfl fun p h => localFactor _ (prime _ h) _

private lemma logLoss {A : ℝ} (hA : 2 ≤ A) : -log (1-1/A) ≤ 2/A := by
  have pos : 0 < 1-1/A := by
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have h := log_le_sub_one_of_pos (inv_pos.mpr pos)
  rw [log_inv] at h
  apply h.trans
  have e : (1-1/A)⁻¹ - 1 = 1/(A-1) := by
    have h₁ : A ≠ 0 := by linarith
    have h₂ : A-1 ≠ 0 := by linarith
    rw [show 1-1/A = (A-1)/A by field_simp, inv_div]
    field_simp
    <;> ring
  rw [e,div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

private lemma telescope (m : ℝ) (n : ℕ) :
    ∑ i ∈ range n, (1/(m+i)-1/(m+i+1)) = 1/m-1/(m+n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih];push_cast;ring_nf

private theorem tailEstimate : H2 := by
  refine ⟨24,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℝ)] with x hx
  let m : ℝ := ⌊sqrt x⌋₊
  let N := ⌊x⌋₊
  have sq := sq_sqrt (by linarith : 0≤x)
  have sm := sqrt_nonneg x
  have ml : m ≤ sqrt x := Nat.floor_le sm
  have mu : sqrt x < m+1 := Nat.lt_floor_add_one _
  have mp : 0 < m := by nlinarith
  have nonneg (i : ℕ) : 0 ≤ 1/(m+i)-1/(m+i+1) := by
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  rw [← sum_neg_distrib]
  calc
    _ ≤ ∑ p ∈ Nat.primesLE N, 12 * (1/(m+p)-1/(m+p+1)) := by
      apply sum_le_sum
      intro p h
      have ph := Nat.prime_of_mem_primesLE h
      have p2 : (2:ℝ)≤p := by exact_mod_cast ph.two_le
      let A := (p:ℝ)^(p.log N+1)
      have nx := Nat.lt_pow_succ_log_self ph.one_lt N
      have nA : (N:ℝ)+1 ≤ A := by
        dsimp [A]
        exact_mod_cast (Nat.succ_le_of_lt nx)
      have xx : x < (N:ℝ)+1 := Nat.lt_floor_add_one _
      have kp : 0 < p.log N := Nat.log_pos_iff.mpr ⟨Nat.le_of_mem_primesLE h,ph.one_lt⟩
      have pA : (p:ℝ)^2 ≤ A := by
        dsimp only [A]
        exact pow_le_pow_right₀ (by linarith) (Nat.succ_le_succ kp)
      have den : (m+p)*(m+p+1) ≤ 6*A := by
        by_cases small : (p:ℝ) ≤ sqrt x
        · have a : m+p ≤ 2*sqrt x := by linarith
          have b : m+p+1 ≤ 3*sqrt x := by nlinarith
          nlinarith [mul_le_mul a b (by positivity) (by positivity)]
        · have a : m+p ≤ 2*p := by linarith
          have b : m+p+1 ≤ 3*p := by linarith
          nlinarith [mul_le_mul a b (by positivity) (by positivity)]
      apply (logLoss (A:=A) (by linarith)).trans
      have pos : 0 < m+(p:ℝ) := by positivity
      have pos' : 0 < m+(p:ℝ)+1 := by positivity
      have e : 12 * (1/(m+p)-1/(m+p+1)) = 12 / ((m+p)*(m+p+1)) := by field_simp;ring
      rw [e, div_le_div_iff₀ (by linarith) (mul_pos pos pos')]
      linarith
    _ ≤ ∑ p ∈ range (N+1), 12 * (1/(m+p)-1/(m+p+1)) := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun p h => mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_mem_primesLE h))
      · exact fun p _ _ => mul_nonneg (by norm_num) (nonneg p)
    _ ≤ 24 / sqrt x := by
      rw [← mul_sum,telescope]
      have h : 0 ≤ 1/(m+((N+1:ℕ):ℝ)) := by positivity
      have r : 12/m ≤ 24/sqrt x := by
        rw [div_le_div_iff₀ mp (sqrt_pos.2 (by linarith))]
        nlinarith
      apply le_trans _ r
      calc _ ≤ 12*(1/m) := mul_le_mul_of_nonneg_left (sub_le_self _ h) (by norm_num)
           _ = _ := by ring

private lemma lcm_height {P : ℕ} (hP : 40 ≤ P) : (P : ℝ) / 8 ≤ Real.log (Nat.lcmUpto P) := by
  have P40 : (40 : ℝ) ≤ P := by exact_mod_cast hP
  have Ppos : (0 : ℝ) < P + 1 := by positivity
  have hlog := Real.log_le_sub_one_of_pos (show 0 < ((P : ℝ) + 1) / 4 by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at hlog
  have hfour : Real.log 4 < 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_two_lt_d9]
  have hhalf : (1 : ℝ) / 2 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have h := Chebyshev.psi_ge P
  rw [Chebyshev.psi_eq_log_lcmUpto] at h
  nlinarith [mul_le_mul_of_nonneg_left hhalf.le (show (0 : ℝ) ≤ P by positivity)]

theorem main : H1 → H2 → ∀ b : ℝ, 0 < b → b < 1/2 → ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in Filter.atTop,
    let n := Nat.lcmUpto ⌊x⌋₊;
    -(Real.log (Real.exp eulerMascheroniConstant * Real.log (Chebyshev.theta x) *
      ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ)))) - ε * x ^ (-b) ≤
      Real.log ((σ 1 n : ℝ) / n) - eulerMascheroniConstant - Real.log (Real.log (Real.log n)) := by
  rintro factors ⟨K,tail⟩ b hb bh ε he
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let D := 32*|C|+|K|+1
  have decay := (tendsto_rpow_atTop (show 0<(1/2:ℝ)-b by linarith)).eventually_ge_atTop (D/ε)
  have large := tendsto_sqrt_atTop.eventually_ge_atTop (32*|C|)
  filter_upwards [tail,decay,large,eventually_ge_atTop (128:ℝ)] with x ht hd hl hx
  let N := ⌊x⌋₊
  have xp : 0<x := by linarith
  have hp : 0<sqrt x := sqrt_pos.2 xp
  have sq := sq_sqrt xp.le
  have n40 : 40 ≤ N := Nat.le_floor (by push_cast; linarith)
  have psi : Chebyshev.psi x = log (Nat.lcmUpto N) := by
    rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_log_lcmUpto]
  have height := lcm_height n40
  have xf := Nat.lt_floor_add_one x
  change x < (N:ℝ)+1 at xf
  have loss := hC x
  have small := mul_le_mul_of_nonneg_right hl hp.le
  have theta : x/32 ≤ Chebyshev.theta x := by
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) hp.le]
  have tp : 0 < Chebyshev.theta x := by linarith
  have te : exp 1 ≤ Chebyshev.theta x := by linarith [exp_one_lt_three]
  have cmp := logs te (Chebyshev.theta_le_psi x)
  have ratio : (Chebyshev.psi x-Chebyshev.theta x)/Chebyshev.theta x ≤ 32*|C|/sqrt x := by
    rw [div_le_div_iff₀ tp hp]
    calc _ ≤ C*sqrt x*sqrt x := mul_le_mul_of_nonneg_right loss hp.le
         _ ≤ |C| * x := by nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) xp.le, congrArg (C*·) sq]
         _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left theta (abs_nonneg C)]
  have poweq : x^(1/2-b:ℝ)=sqrt x*x^(-b) := by rw [sqrt_eq_rpow,←rpow_add xp] <;> ring_nf
  change D/ε ≤ x^(1/2-b:ℝ) at hd
  rw [poweq,div_le_iff₀ he] at hd
  have allowed : (32*|C|+K)/sqrt x ≤ ε*x^(-b) := by
    rw [div_le_iff₀ hp]
    dsimp [D] at hd
    linarith [le_abs_self K]
  have Ppos : 0 < ∏ p ∈ Nat.primesLE N, (1-1/(p:ℝ)) := by
    apply prod_pos
    intro p h
    have p1 : (1:ℝ)<p := by exact_mod_cast (Nat.prime_of_mem_primesLE h).one_lt
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr p1)
  have F := factors N (by omega)
  change -log (exp eulerMascheroniConstant * log (Chebyshev.theta x) * _) - _ ≤ _
  rw [log_mul (mul_pos (exp_pos _) (log_pos (by linarith))).ne' Ppos.ne',
    log_mul (exp_pos _).ne' (log_pos (by linarith : 1 < Chebyshev.theta x)).ne',log_exp]
  have combined := cmp.trans ratio
  rw [psi] at combined
  rw [add_div] at allowed
  linarith

end RobinLcmTransfer

end PartLcm

theorem OMA.solution : OMA.R_RiemannHypothesis_robin_criterion_R2_H2_R1.H1 := by
  refine ⟨RobinFiniteCert.main_bound, ?_, RobinLcmTransfer.main RobinLcmTransfer.exactFactors RobinLcmTransfer.tailEstimate⟩
  rintro ⟨M, lower, recip⟩ ⟨I, z, c, ne, re, s32, s2, sum, hc, ex⟩ n hn
  letI : Robin1984.Premises := ⟨M, lower, recip, I, z, c, ne, re, s32, s2, sum, hc, ex⟩
  exact Robin1984.robin_comparison hn
