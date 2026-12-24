import OMAReductions.R_RiemannHypothesis_robin_criterion_R1_H1_R3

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

theorem main_bound : OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R3.H1 := by
  intro n hlo hlog_lt
  by_cases h7560 : 7560 ≤ n
  · exact main_bound_ge_7560 n h7560 hlog_lt
  · exact main_bound_lt_7560 n hlo (by omega)

end RobinFiniteCert

theorem OMA.solution : OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R3.H1 :=
  RobinFiniteCert.main_bound
