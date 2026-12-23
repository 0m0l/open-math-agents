import OMAReductions.R_Transcendental_transcendental_gamma_one_div_six_R3

/-!
Lerch's Derivative Formula at `a ∈ {1, 1/3, 2/3}` via Bohr-Mollerup Convexity

Proves `OMA.R_Transcendental_transcendental_gamma_one_div_six_R3.H3`:
for `a ∈ {1, 1/3, 2/3}`, `HasDerivAt (hurwitzZeta (a : UnitAddCircle)) ((Real.log (Real.Gamma a) - Real.log (2 * π) / 2 : ℝ) : ℂ) 0`.

Method:
1. Extend `hurwitzZeta` to all `a > 0` as `H a s = hurwitzZeta (a : UnitAddCircle) s - ∑_{k < ⌈a⌉₊ - 1} (baseFrac a + k) ^ (-s)`,
   satisfying `H a = hurwitzZeta a` on `(0, 1]`, `H (a + 1) s = H a s - a ^ (-s)`, and
   `HasSum (fun n => (n + a) ^ (-s)) (H a s)` for `1 < s.re`.
2. Prove the duplication identity `H (1/2) s + H 1 s = 2 ^ s * H 1 s` on `ℂ \ {1}`, differentiating
   at `0` to get `deriv (H (1/2)) 0 = -(Real.log 2 / 2 : ℝ)`.
3. Express `H a s = riemannZeta s - (a - 1) * phi s + ∑' n, T a n s` on `{s | -1/4 < s.re ∧ s ≠ 1}`,
   where `phi` removes the pole of `s * riemannZeta (s + 1)` at `0` and the tail `T a (n + N0) s`
   has uniform `O((n + 1)^(-7/4))` norm and `O((n + 1)^(-3/2))` derivative norm on bounded subsets,
   yielding `deriv (H a) 0 = deriv riemannZeta 0 - (a - 1) * deriv phi 0 + ∑' n, ((a - 1)/(n + 1) - log((n + a)/(n + 1)))`.
4. Imaginary parts of shift and duplication force `deriv (H a) 0` to be real. The real part
   `g a = (deriv (H a) 0).re - (deriv riemannZeta 0).re` is convex on `(0, ∞)` with `g 1 = 0` and
   `g (a + 1) = g a + log a`. Comparing with `Real.log ∘ Real.Gamma` (convex by Holder on the Gamma
   integral) via the Bohr-Mollerup secant sandwich gives `g a = Real.log (Real.Gamma a)` for all `a ∈ (0, 1]`.
5. Evaluating at `a = 1/2` gives `(deriv riemannZeta 0).re = -Real.log (2 * π) / 2`, proving Lerch's
   formula for every `a ∈ (0, 1]`, in particular `a ∈ {1, 1/3, 2/3}`.
-/

namespace OMA.LerchH3

open Real Complex Filter Topology MeasureTheory HurwitzZeta Finset
open scoped BigOperators

private noncomputable def shiftCount (a : ℝ) : ℕ := Nat.ceil a - 1

private noncomputable def baseFrac (a : ℝ) : ℝ := a - (shiftCount a : ℝ)

private lemma baseFrac_bounds {a : ℝ} (ha : 0 < a) : 0 < baseFrac a ∧ baseFrac a ≤ 1 := by
  have hpos : 1 ≤ Nat.ceil a := Nat.ceil_pos.mpr ha
  have hle : a ≤ (Nat.ceil a : ℝ) := Nat.le_ceil a
  have hlt : ((Nat.ceil a - 1 : ℕ) : ℝ) < a := by
    by_contra h
    have h' : a ≤ ((Nat.ceil a - 1 : ℕ) : ℝ) := not_lt.mp h
    have hceil : Nat.ceil a ≤ Nat.ceil a - 1 := Nat.ceil_le.mpr h'
    omega
  have hcast : ((Nat.ceil a - 1 : ℕ) : ℝ) + 1 = (Nat.ceil a : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hpos
  unfold baseFrac shiftCount
  constructor <;> linarith

private lemma coe_unitAddCircle_add_nat (x : ℝ) :
    ∀ n : ℕ, ((x + (n : ℝ) : ℝ) : UnitAddCircle) = (x : UnitAddCircle)
  | 0 => by simp
  | n + 1 => by
    rw [Nat.cast_succ, ← add_assoc, AddCircle.coe_add_period 1, coe_unitAddCircle_add_nat x n]

private lemma baseFrac_coe_eq (a : ℝ) :
    (baseFrac a : UnitAddCircle) = (a : UnitAddCircle) := by
  have h : baseFrac a + (shiftCount a : ℝ) = a := by unfold baseFrac; ring
  rw [← coe_unitAddCircle_add_nat (baseFrac a) (shiftCount a), h]

private noncomputable def H (a : ℝ) (s : ℂ) : ℂ :=
  hurwitzZeta (a : UnitAddCircle) s -
    ∑ k ∈ Finset.range (shiftCount a), (((baseFrac a + (k : ℝ) : ℝ) : ℂ) ^ (-s))

private lemma H_eq_hurwitzZeta {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (s : ℂ) :
    H a s = hurwitzZeta (a : UnitAddCircle) s := by
  have hceil : Nat.ceil a = 1 := by
    apply le_antisymm
    · exact Nat.ceil_le.mpr (by simpa using ha1)
    · exact Nat.ceil_pos.mpr ha0
  unfold H shiftCount
  rw [hceil]
  simp

private lemma H_one (s : ℂ) : H 1 s = riemannZeta s := by
  rw [H_eq_hurwitzZeta zero_lt_one le_rfl, AddCircle.coe_period (1 : ℝ), hurwitzZeta_zero]

private lemma H_add_one {a : ℝ} (ha : 0 < a) (s : ℂ) :
    H (a + 1) s = H a s - (a : ℂ) ^ (-s) := by
  have hceil : Nat.ceil (a + 1) = Nat.ceil a + 1 := Nat.ceil_add_one ha.le
  have hpos : 1 ≤ Nat.ceil a := Nat.ceil_pos.mpr ha
  have hsc : shiftCount (a + 1) = shiftCount a + 1 := by
    unfold shiftCount; rw [hceil]; omega
  have hbf : baseFrac (a + 1) = baseFrac a := by
    unfold baseFrac; rw [hsc]; push_cast; ring
  have hcoe : ((a + 1 : ℝ) : UnitAddCircle) = (a : UnitAddCircle) := AddCircle.coe_add_period 1 a
  have hlast : baseFrac a + (shiftCount a : ℝ) = a := by unfold baseFrac; ring
  unfold H
  rw [hcoe, hsc, hbf, Finset.sum_range_succ, hlast]
  ring

private lemma hasDerivAt_const_cpow_neg {x : ℝ} (hx : 0 < x) (s : ℂ) :
    HasDerivAt (fun z : ℂ => (x : ℂ) ^ (-z)) (-(Real.log x : ℂ) * (x : ℂ) ^ (-s)) s := by
  have hne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have h1 : HasDerivAt (fun z : ℂ => (x : ℂ) ^ (-z)) ((x : ℂ) ^ (-s) * Complex.log (x : ℂ) * (-1)) s :=
    ((hasDerivAt_id' s).neg).const_cpow (Or.inl hne)
  have hlog : Complex.log (x : ℂ) = (Real.log x : ℂ) := (Complex.ofReal_log hx.le).symm
  have hval : (x : ℂ) ^ (-s) * Complex.log (x : ℂ) * (-1) = -(Real.log x : ℂ) * (x : ℂ) ^ (-s) := by
    rw [hlog]; ring
  rwa [hval] at h1

private lemma differentiableAt_H {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (H a) s := by
  unfold H
  refine (HurwitzZeta.differentiableAt_hurwitzZeta _ hs).sub ?_
  refine DifferentiableAt.fun_sum fun k _ => ?_
  have hpos : 0 < baseFrac a + (k : ℝ) := by
    have := (baseFrac_bounds ha).1; positivity
  exact (hasDerivAt_const_cpow_neg hpos s).differentiableAt

private lemma deriv_H_add_one {a : ℝ} (ha : 0 < a) :
    deriv (H (a + 1)) 0 = deriv (H a) 0 + (Real.log a : ℂ) := by
  have hfun : H (a + 1) = fun s => H a s - (a : ℂ) ^ (-s) := funext (H_add_one ha)
  rw [hfun]
  have hdH : HasDerivAt (H a) (deriv (H a) 0) 0 :=
    (differentiableAt_H ha (by norm_num)).hasDerivAt
  have hdc : HasDerivAt (fun s : ℂ => (a : ℂ) ^ (-s)) (-(Real.log a : ℂ)) 0 := by
    simpa [neg_zero, Complex.cpow_zero, mul_one] using hasDerivAt_const_cpow_neg ha 0
  have hsub : HasDerivAt (fun s => H a s - (a : ℂ) ^ (-s))
      (deriv (H a) 0 - (-(Real.log a : ℂ))) 0 := hdH.sub hdc
  rw [hsub.deriv]
  ring

private lemma hasSum_H_of_one_lt_re {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => ((n + a : ℝ) : ℂ) ^ (-s)) (H a s) := by
  have hb := baseFrac_bounds ha
  have hbase : HasSum (fun n : ℕ => ((n + baseFrac a : ℝ) : ℂ) ^ (-s))
      (hurwitzZeta (a : UnitAddCircle) s) := by
    rw [← baseFrac_coe_eq a]
    by_cases hb1 : baseFrac a = 1
    · rw [hb1, AddCircle.coe_period (1 : ℝ), hurwitzZeta_zero]
      have hsum_norm : Summable (fun n : ℕ => ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖) := by
        have hre : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-s.re)) := by
          have h := (Real.summable_nat_rpow_inv (p := s.re)).mpr hs
          have hsh := (summable_nat_add_iff 1).mpr h
          refine hsh.congr fun n => ?_
          push_cast
          rw [Real.rpow_neg (by positivity)]
        refine hre.congr fun n => ?_
        have hn1 : 0 < (n : ℝ) + 1 := by positivity
        rw [norm_div, norm_one, show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_cpow_eq_rpow_re_of_pos hn1, Real.rpow_neg hn1.le, one_div]
      have hsum : HasSum (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1) ^ s) (riemannZeta s) := by
        rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
        exact (Summable.of_norm hsum_norm).hasSum
      refine hsum.congr_fun fun n => ?_
      push_cast
      rw [Complex.cpow_neg, one_div]
    · have hlt : baseFrac a < 1 := lt_of_le_of_ne hb.2 hb1
      have hz := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re
        (show baseFrac a ∈ _ by constructor <;> linarith) hs
      refine hz.congr_fun fun n => ?_
      push_cast
      rw [Complex.cpow_neg, one_div]
  have hshift := (hasSum_nat_add_iff' (shiftCount a)).mpr hbase
  have hv : hurwitzZeta (a : UnitAddCircle) s -
      ∑ k ∈ Finset.range (shiftCount a), ((k + baseFrac a : ℝ) : ℂ) ^ (-s) = H a s := by
    unfold H
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [add_comm]
  have hshift' : HasSum (fun n : ℕ => ((n + a : ℝ) : ℂ) ^ (-s))
      (hurwitzZeta (a : UnitAddCircle) s -
        ∑ k ∈ Finset.range (shiftCount a), ((k + baseFrac a : ℝ) : ℂ) ^ (-s)) := by
    refine hshift.congr_fun fun n => ?_
    have h : ((n + shiftCount a : ℕ) : ℝ) + baseFrac a = (n : ℝ) + a := by
      unfold baseFrac; push_cast; ring
    rw [h]
  rwa [hv] at hshift'

private lemma duplication_half_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    H (1 / 2) s + H 1 s = (2 : ℂ) ^ s * H 1 s := by
  have h1 := hasSum_H_of_one_lt_re (show (0 : ℝ) < 1 / 2 by norm_num) hs
  have h2 := hasSum_H_of_one_lt_re (show (0 : ℝ) < 1 by norm_num) hs
  have h1' : HasSum (fun n : ℕ => ((2 * n + 1 : ℝ) : ℂ) ^ (-s)) ((2 : ℂ) ^ (-s) * H (1 / 2) s) := by
    refine (h1.mul_left ((2 : ℂ) ^ (-s))).congr_fun fun n => ?_
    have hnn : (0 : ℝ) ≤ (n : ℝ) + 1 / 2 := by positivity
    have hmul : (2 : ℂ) ^ (-s) * (((n : ℝ) + 1 / 2 : ℝ) : ℂ) ^ (-s) =
        (((2 : ℝ) * ((n : ℝ) + 1 / 2) : ℝ) : ℂ) ^ (-s) := by
      rw [← Complex.ofReal_ofNat, ← Complex.mul_cpow_ofReal_nonneg (by norm_num) hnn,
        ← Complex.ofReal_mul]
    rw [hmul]
    congr 1; push_cast; ring
  have h2' : HasSum (fun n : ℕ => ((2 * n + 2 : ℝ) : ℂ) ^ (-s)) ((2 : ℂ) ^ (-s) * H 1 s) := by
    refine (h2.mul_left ((2 : ℂ) ^ (-s))).congr_fun fun n => ?_
    have hnn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    have hmul : (2 : ℂ) ^ (-s) * (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s) =
        (((2 : ℝ) * ((n : ℝ) + 1) : ℝ) : ℂ) ^ (-s) := by
      rw [← Complex.ofReal_ofNat, ← Complex.mul_cpow_ofReal_nonneg (by norm_num) hnn,
        ← Complex.ofReal_mul]
    rw [hmul]
    congr 1; push_cast; ring
  have hsum : HasSum (fun m : ℕ => ((m + 1 : ℝ) : ℂ) ^ (-s))
      ((2 : ℂ) ^ (-s) * H (1 / 2) s + (2 : ℂ) ^ (-s) * H 1 s) :=
    HasSum.even_add_odd (f := fun m : ℕ => ((m + 1 : ℝ) : ℂ) ^ (-s))
      (h1'.congr_fun fun n => by congr 1; push_cast; ring)
      (h2'.congr_fun fun n => by congr 1; push_cast; ring)
  have heq : (2 : ℂ) ^ (-s) * H (1 / 2) s + (2 : ℂ) ^ (-s) * H 1 s = H 1 s :=
    hsum.unique h2
  have hmul2 := congrArg (fun z => (2 : ℂ) ^ s * z) heq
  have hcancel : (2 : ℂ) ^ s * (2 : ℂ) ^ (-s) = 1 := by
    rw [← Complex.cpow_add _ _ (by norm_num), add_neg_cancel, Complex.cpow_zero]
  calc H (1 / 2) s + H 1 s
      = 1 * H (1 / 2) s + 1 * H 1 s := by ring
    _ = (2 : ℂ) ^ s * ((2 : ℂ) ^ (-s) * H (1 / 2) s + (2 : ℂ) ^ (-s) * H 1 s) := by
        rw [← hcancel]; ring
    _ = (2 : ℂ) ^ s * H 1 s := hmul2

private lemma isPreconnected_compl_one : IsPreconnected (({1} : Set ℂ)ᶜ) := by
  let U : Set ℂ := ({1} : Set ℂ)ᶜ
  let base : ℂ := 2 + Complex.I
  have hbase : base ∈ U := by
    intro h
    have := congrArg Complex.im (Set.mem_singleton_iff.mp h)
    simp [base] at this
  have seg : ∀ a b : ℂ, (∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • a + t • b ∈ U) → JoinedIn U a b := by
    intro a b hab
    refine ⟨{ toFun := fun t => (1 - (t : ℝ)) • a + (t : ℝ) • b
              continuous_toFun := by fun_prop
              source' := by simp
              target' := by simp }, fun t => hab t t.2.1 t.2.2⟩
  have hjoin : ∀ z ∈ U, JoinedIn U z base := by
    intro z hz
    by_cases him : 0 ≤ z.im
    · let z1 : ℂ := z + Complex.I
      have h1 : JoinedIn U z z1 := seg z z1 fun t ht0 _ => by
        have him' : ((1 - t) • z + t • z1).im = z.im + t := by simp [z1]; ring
        intro heq
        have heq' : (1 - t) • z + t • z1 = 1 := Set.mem_singleton_iff.mp heq
        by_cases ht : t = 0
        · subst ht; simp at heq'; exact hz (Set.mem_singleton_iff.mpr heq')
        · have := congrArg Complex.im heq'
          rw [him', Complex.one_im] at this
          linarith [lt_of_le_of_ne ht0 (Ne.symm ht)]
      have h2 : JoinedIn U z1 base := seg z1 base fun t ht0 ht1 => by
        have him' : ((1 - t) • z1 + t • base).im = (1 - t) * (z.im + 1) + t := by simp [z1, base]; ring
        intro heq
        have := congrArg Complex.im (Set.mem_singleton_iff.mp heq)
        rw [him', Complex.one_im] at this
        nlinarith
      exact h1.trans h2
    · have him_neg : z.im < 0 := lt_of_not_ge him
      let z1 : ℂ := ⟨2, z.im⟩
      have h1 : JoinedIn U z z1 := seg z z1 fun t _ _ => by
        have him' : ((1 - t) • z + t • z1).im = z.im := by simp [z1]; ring
        intro heq
        have := congrArg Complex.im (Set.mem_singleton_iff.mp heq)
        rw [him', Complex.one_im] at this
        linarith
      have h2 : JoinedIn U z1 base := seg z1 base fun t _ _ => by
        have hre : ((1 - t) • z1 + t • base).re = 2 := by simp [z1, base]; ring
        intro heq
        have := congrArg Complex.re (Set.mem_singleton_iff.mp heq)
        rw [hre, Complex.one_re] at this
        norm_num at this
      exact h1.trans h2
  have hpc : IsPathConnected U := ⟨base, hbase, fun z hz => (hjoin z hz).symm⟩
  exact hpc.isConnected.isPreconnected

private lemma duplication_half {s : ℂ} (hs : s ≠ 1) :
    H (1 / 2) s + H 1 s = (2 : ℂ) ^ s * H 1 s := by
  let U : Set ℂ := ({1} : Set ℂ)ᶜ
  have hU_open : IsOpen U := isOpen_compl_singleton
  have hU_conn : IsPreconnected U := isPreconnected_compl_one
  have hf : AnalyticOnNhd ℂ (fun z => H (1 / 2) z + H 1 z) U := by
    rw [analyticOnNhd_iff_differentiableOn hU_open]
    intro z hz
    exact ((differentiableAt_H (by norm_num) hz).add (differentiableAt_H (by norm_num) hz)).differentiableWithinAt
  have hg : AnalyticOnNhd ℂ (fun z => (2 : ℂ) ^ z * H 1 z) U := by
    rw [analyticOnNhd_iff_differentiableOn hU_open]
    intro z hz
    have h2 : DifferentiableAt ℂ (fun w : ℂ => (2 : ℂ) ^ w) z :=
      (differentiableAt_id).const_cpow (Or.inl (by norm_num))
    exact (h2.mul (differentiableAt_H (by norm_num) hz)).differentiableWithinAt
  have hev : (fun z => H (1 / 2) z + H 1 z) =ᶠ[𝓝 (2 : ℂ)] (fun z => (2 : ℂ) ^ z * H 1 z) := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    exact duplication_half_of_one_lt_re hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hU_conn (show (2 : ℂ) ∈ U from by simp [U]) hev hs

private lemma deriv_H_half : deriv (H (1 / 2)) 0 = (-(Real.log 2 / 2 : ℝ) : ℂ) := by
  have hev : (fun s => H (1 / 2) s + H 1 s) =ᶠ[𝓝 (0 : ℂ)] (fun s => (2 : ℂ) ^ s * H 1 s) := by
    filter_upwards [(isOpen_compl_singleton (x := (1 : ℂ))).mem_nhds (by norm_num)] with s hs
    exact duplication_half hs
  have hd_lhs : HasDerivAt (fun s => H (1 / 2) s + H 1 s) (deriv (H (1 / 2)) 0 + deriv (H 1) 0) 0 :=
    (differentiableAt_H (by norm_num) (by norm_num)).hasDerivAt.add
      (differentiableAt_H (by norm_num) (by norm_num)).hasDerivAt
  have hd_2 : HasDerivAt (fun s : ℂ => (2 : ℂ) ^ s) (Real.log 2 : ℂ) 0 := by
    have h := (hasDerivAt_id' (0 : ℂ)).const_cpow (c := (2 : ℂ)) (Or.inl (by norm_num))
    rw [Complex.cpow_zero, one_mul, mul_one] at h
    have hlog : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
      rw [← Complex.ofReal_ofNat, Complex.ofReal_log (by norm_num)]
    rwa [hlog] at h
  have hd_rhs : HasDerivAt (fun s => (2 : ℂ) ^ s * H 1 s)
      ((Real.log 2 : ℂ) * H 1 0 + (2 : ℂ) ^ (0 : ℂ) * deriv (H 1) 0) 0 :=
    hd_2.mul (differentiableAt_H (by norm_num) (by norm_num)).hasDerivAt
  have heq := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
  rw [H_one, riemannZeta_zero, Complex.cpow_zero, one_mul] at heq
  push_cast
  linear_combination heq

private lemma abs_log_one_add_sub_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have hpos : 0 < 1 + x := by linarith [(abs_le.mp hx).1]
  have hhi : Real.log (1 + x) ≤ x := by
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have hlo : x - 2 * x ^ 2 ≤ Real.log (1 + x) := by
    have hinv : Real.log ((1 + x)⁻¹) ≤ (1 + x)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hinv
    have h1 : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [hpos.ne']; ring
    have h2 : x - 2 * x ^ 2 ≤ x / (1 + x) := by
      rw [le_div_iff₀ hpos]
      have hhalf : 1 / 2 ≤ 1 + x := by linarith [(abs_le.mp hx).1]
      nlinarith [sq_nonneg x]
    linarith
  rw [abs_le]
  constructor <;> linarith [sq_nonneg x]

private lemma norm_exp_sub_one_sub_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.exp w - 1 - w‖ ≤ ‖w‖ ^ 2 := by
  have h := Complex.exp_bound hw (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial, Nat.cast_one, div_one, Nat.succ_eq_add_one] at h
  norm_num at h
  have hsub : Complex.exp w - 1 - w = Complex.exp w - (1 + w) := by ring
  rw [hsub]
  nlinarith [sq_nonneg ‖w‖]

private lemma norm_exp_sub_one_le_two {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.exp w - 1‖ ≤ 2 * ‖w‖ := by
  have h1 := norm_exp_sub_one_sub_le hw
  have h2 : Complex.exp w - 1 = (Complex.exp w - 1 - w) + w := by ring
  rw [h2]
  calc ‖(Complex.exp w - 1 - w) + w‖ ≤ ‖Complex.exp w - 1 - w‖ + ‖w‖ := norm_add_le _ _
    _ ≤ ‖w‖ ^ 2 + ‖w‖ := add_le_add h1 le_rfl
    _ ≤ 2 * ‖w‖ := by nlinarith [norm_nonneg w]

private lemma real_log_le_four_rpow {t : ℝ} (ht : 1 ≤ t) : Real.log t ≤ 4 * t ^ (1 / 4 : ℝ) := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht0 (1 / 4 : ℝ))
  rw [Real.log_rpow ht0] at h
  linarith

private noncomputable def T (a : ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  ((n + a : ℝ) : ℂ) ^ (-s) - ((n + 1 : ℝ) : ℂ) ^ (-s) +
    s * ((a - 1 : ℝ) : ℂ) * ((n + 1 : ℝ) : ℂ) ^ (-s - 1)

private noncomputable def T' (a : ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  -((Real.log (n + a) : ℝ) : ℂ) * ((n + a : ℝ) : ℂ) ^ (-s) +
    ((Real.log (n + 1) : ℝ) : ℂ) * ((n + 1 : ℝ) : ℂ) ^ (-s) +
    ((a - 1 : ℝ) : ℂ) * (1 - s * ((Real.log (n + 1) : ℝ) : ℂ)) * ((n + 1 : ℝ) : ℂ) ^ (-s - 1)

private lemma hasDerivAt_T {a : ℝ} (ha : 0 < a) (n : ℕ) (s : ℂ) :
    HasDerivAt (T a n) (T' a n s) s := by
  have hna : 0 < (n : ℝ) + a := by positivity
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have h1 := hasDerivAt_const_cpow_neg hna s
  have h2 := hasDerivAt_const_cpow_neg hn1 s
  have h3 : HasDerivAt (fun z : ℂ => ((n + 1 : ℝ) : ℂ) ^ (-z - 1))
      (-((Real.log (n + 1) : ℝ) : ℂ) * ((n + 1 : ℝ) : ℂ) ^ (-s - 1)) s := by
    have hne : ((n + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn1.ne'
    have hsub : HasDerivAt (fun z : ℂ => -z - 1) (-1) s := ((hasDerivAt_id' s).neg).sub_const 1
    have hc := hsub.const_cpow (Or.inl hne)
    have hlog : Complex.log ((n + 1 : ℝ) : ℂ) = ((Real.log (n + 1) : ℝ) : ℂ) :=
      (Complex.ofReal_log hn1.le).symm
    have hval : ((n + 1 : ℝ) : ℂ) ^ (-s - 1) * Complex.log ((n + 1 : ℝ) : ℂ) * (-1) =
        -((Real.log (n + 1) : ℝ) : ℂ) * ((n + 1 : ℝ) : ℂ) ^ (-s - 1) := by
      rw [hlog]; ring
    rwa [hval] at hc
  have h4 : HasDerivAt (fun z : ℂ => z * ((a - 1 : ℝ) : ℂ) * ((n + 1 : ℝ) : ℂ) ^ (-z - 1))
      ((1 * ((a - 1 : ℝ) : ℂ)) * ((n + 1 : ℝ) : ℂ) ^ (-s - 1) +
        (s * ((a - 1 : ℝ) : ℂ)) * (-((Real.log (n + 1) : ℝ) : ℂ) * ((n + 1 : ℝ) : ℂ) ^ (-s - 1))) s :=
    ((hasDerivAt_id' s).mul_const ((a - 1 : ℝ) : ℂ)).mul h3
  have hall : HasDerivAt (T a n)
      ((-(Real.log (n + a) : ℂ) * ((n + a : ℝ) : ℂ) ^ (-s) -
        -(Real.log (n + 1) : ℂ) * ((n + 1 : ℝ) : ℂ) ^ (-s)) +
        ((1 * ((a - 1 : ℝ) : ℂ)) * ((n + 1 : ℝ) : ℂ) ^ (-s - 1) +
          (s * ((a - 1 : ℝ) : ℂ)) * (-((Real.log (n + 1) : ℝ) : ℂ) * ((n + 1 : ℝ) : ℂ) ^ (-s - 1)))) s :=
    (h1.sub h2).add h4
  have hval : (-(Real.log (n + a) : ℂ) * ((n + a : ℝ) : ℂ) ^ (-s) -
      -(Real.log (n + 1) : ℂ) * ((n + 1 : ℝ) : ℂ) ^ (-s)) +
      ((1 * ((a - 1 : ℝ) : ℂ)) * ((n + 1 : ℝ) : ℂ) ^ (-s - 1) +
        (s * ((a - 1 : ℝ) : ℂ)) * (-((Real.log (n + 1) : ℝ) : ℂ) * ((n + 1 : ℝ) : ℂ) ^ (-s - 1))) =
      T' a n s := by
    unfold T'
    ring
  rwa [hval] at hall

private lemma T'_zero {a : ℝ} (ha : 0 < a) (n : ℕ) :
    T' a n 0 = (((a - 1) / ((n : ℝ) + 1) - Real.log (((n : ℝ) + a) / ((n : ℝ) + 1)) : ℝ) : ℂ) := by
  have hna : 0 < (n : ℝ) + a := by positivity
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  unfold T'
  simp only [neg_zero, zero_sub, zero_mul, sub_zero, Complex.cpow_zero, Complex.cpow_neg_one, mul_one]
  rw [Real.log_div hna.ne' hn1.ne']
  push_cast
  rw [div_eq_mul_inv]
  ring

private lemma T_factor {a : ℝ} (ha : 0 < a) (n : ℕ) (s : ℂ) :
    let x : ℝ := (a - 1) / ((n : ℝ) + 1)
    T a n s = ((n + 1 : ℝ) : ℂ) ^ (-s) *
      (Complex.exp (-s * ((Real.log (1 + x) : ℝ) : ℂ)) - 1 + s * (x : ℂ)) := by
  intro x
  have hna : 0 < (n : ℝ) + a := by positivity
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have h1x : 1 + x = ((n : ℝ) + a) / ((n : ℝ) + 1) := by
    dsimp only [x]; field_simp [hn1.ne']; ring
  have h1x_pos : 0 < 1 + x := by rw [h1x]; positivity
  have hprod : ((n + a : ℝ) : ℂ) ^ (-s) =
      ((n + 1 : ℝ) : ℂ) ^ (-s) * Complex.exp (-s * ((Real.log (1 + x) : ℝ) : ℂ)) := by
    have hna_eq : (n : ℝ) + a = ((n : ℝ) + 1) * (1 + x) := by rw [h1x]; field_simp [hn1.ne']
    rw [hna_eq, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hn1.le h1x_pos.le]
    congr 1
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h1x_pos.ne'),
      ← Complex.ofReal_log h1x_pos.le, mul_comm]
  have hneg1 : ((n + 1 : ℝ) : ℂ) ^ (-s - 1) =
      ((n + 1 : ℝ) : ℂ) ^ (-s) * (((n + 1 : ℝ) : ℂ)⁻¹) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hn1.ne'),
      Complex.cpow_neg_one]
  unfold T
  rw [hprod, hneg1]
  have hxC : (x : ℂ) = ((a - 1 : ℝ) : ℂ) * ((n + 1 : ℝ) : ℂ)⁻¹ := by
    dsimp only [x]; push_cast; rw [div_eq_mul_inv]
  rw [hxC]
  ring

private lemma T'_factor {a : ℝ} (ha : 0 < a) (n : ℕ) (s : ℂ) :
    let x : ℝ := (a - 1) / ((n : ℝ) + 1)
    let E : ℂ := Complex.exp (-s * ((Real.log (1 + x) : ℝ) : ℂ))
    T' a n s = ((n + 1 : ℝ) : ℂ) ^ (-s) *
      (-((Real.log ((n : ℝ) + 1) : ℝ) : ℂ) * (E - 1 + s * (x : ℂ))
        - ((Real.log (1 + x) : ℝ) : ℂ) * (E - 1)
        - (((Real.log (1 + x) - x : ℝ) : ℂ))) := by
  intro x E
  have hna : 0 < (n : ℝ) + a := by positivity
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have h1x : 1 + x = ((n : ℝ) + a) / ((n : ℝ) + 1) := by
    dsimp only [x]; field_simp [hn1.ne']; ring
  have h1x_pos : 0 < 1 + x := by rw [h1x]; positivity
  have hprod : ((n + a : ℝ) : ℂ) ^ (-s) = ((n + 1 : ℝ) : ℂ) ^ (-s) * E := by
    have hna_eq : (n : ℝ) + a = ((n : ℝ) + 1) * (1 + x) := by rw [h1x]; field_simp [hn1.ne']
    rw [hna_eq, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hn1.le h1x_pos.le]
    congr 1
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h1x_pos.ne'),
      ← Complex.ofReal_log h1x_pos.le, mul_comm]
  have hlog_na : Real.log ((n : ℝ) + a) = Real.log ((n : ℝ) + 1) + Real.log (1 + x) := by
    rw [h1x, Real.log_div hna.ne' hn1.ne']; ring
  have hneg1 : ((n + 1 : ℝ) : ℂ) ^ (-s - 1) =
      ((n + 1 : ℝ) : ℂ) ^ (-s) * (((n + 1 : ℝ) : ℂ)⁻¹) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hn1.ne'),
      Complex.cpow_neg_one]
  have hxC : (x : ℂ) = ((a - 1 : ℝ) : ℂ) * ((n + 1 : ℝ) : ℂ)⁻¹ := by
    dsimp only [x]; push_cast; rw [div_eq_mul_inv]
  unfold T'
  rw [hprod, hlog_na, hneg1]
  push_cast
  rw [hxC]
  push_cast
  ring

private lemma norm_T_and_T'_tail {a M : ℝ} (ha : 0 < a) (hM : 1 ≤ M) :
    ∃ (N0 : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (n : ℕ) (s : ℂ), N0 ≤ n → -(1 / 4 : ℝ) ≤ s.re → ‖s‖ ≤ M →
      ‖T a n s‖ ≤ C * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) ∧
      ‖T' a n s‖ ≤ C * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
  let N0 : ℕ := Nat.ceil (4 * M * |a - 1|) + 1
  let C : ℝ := (16 * M ^ 2 + 16 * M + 2) * (a - 1) ^ 2
  refine ⟨N0, C, by positivity, fun n s hn hre hnorm => ?_⟩
  have hn1 : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn1_pos : 0 < (n : ℝ) + 1 := by positivity
  have hcpow_norm : ‖((n + 1 : ℝ) : ℂ) ^ (-s)‖ ≤ ((n : ℝ) + 1) ^ (1 / 4 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hn1_pos]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by simp; linarith)
  let x : ℝ := (a - 1) / ((n : ℝ) + 1)
  have h4M : 4 * M * |a - 1| ≤ (n : ℝ) + 1 := by
    have h1 : 4 * M * |a - 1| ≤ (Nat.ceil (4 * M * |a - 1|) : ℝ) := Nat.le_ceil _
    have h2 : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [N0] at h2; push_cast at h2; linarith
  have hx_abs : |x| ≤ 1 / (4 * M) := by
    dsimp only [x]
    rw [abs_div, abs_of_pos hn1_pos, div_le_div_iff₀ hn1_pos (by positivity)]
    linarith
  have hx_half : |x| ≤ 1 / 2 := by
    have : 1 / (4 * M) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact hx_abs.trans this
  have hlog_err := abs_log_one_add_sub_le hx_half
  have hlog_abs : |Real.log (1 + x)| ≤ 2 * |x| := by
    have h1 : |Real.log (1 + x)| ≤ |Real.log (1 + x) - x| + |x| := by
      simpa using abs_add_le (Real.log (1 + x) - x) x
    have h2 : 2 * x ^ 2 ≤ |x| := by rw [← sq_abs]; nlinarith [abs_nonneg x]
    linarith
  let w : ℂ := -s * ((Real.log (1 + x) : ℝ) : ℂ)
  have hw_norm : ‖w‖ ≤ 2 * M * |x| := by
    dsimp only [w]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hmul := mul_le_mul hnorm hlog_abs (abs_nonneg _) (by positivity)
    linarith
  have hw_le1 : ‖w‖ ≤ 1 := by
    have : 2 * M * |x| ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hx_abs (by positivity : 0 ≤ 2 * M)
      have hEq : 2 * M * (1 / (4 * M)) = 1 / 2 := by field_simp [show M ≠ 0 by linarith]; ring
      linarith
    linarith
  have hexp2 := norm_exp_sub_one_sub_le hw_le1
  have hexp1 := norm_exp_sub_one_le_two hw_le1
  have hbr : ‖Complex.exp w - 1 + s * (x : ℂ)‖ ≤ (4 * M ^ 2 + 2 * M) * x ^ 2 := by
    have hsplit : Complex.exp w - 1 + s * (x : ℂ) =
        (Complex.exp w - 1 - w) + (-s) * (((Real.log (1 + x) - x : ℝ) : ℂ)) := by
      dsimp only [w]; push_cast; ring
    rw [hsplit]
    have htri := norm_add_le (Complex.exp w - 1 - w)
      ((-s) * (((Real.log (1 + x) - x : ℝ) : ℂ)))
    have hterm2 : ‖(-s) * (((Real.log (1 + x) - x : ℝ) : ℂ))‖ ≤ 2 * M * x ^ 2 := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      have hmul := mul_le_mul hnorm hlog_err (abs_nonneg _) (by positivity)
      linarith
    have hterm1 : ‖w‖ ^ 2 ≤ 4 * M ^ 2 * x ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg w) hw_norm 2
      rw [mul_pow, mul_pow, sq_abs] at this
      linarith
    linarith
  have hrpow_id1 : ((n : ℝ) + 1) ^ (1 / 4 : ℝ) * x ^ 2 = (a - 1) ^ 2 * ((n : ℝ) + 1) ^ (-(7 / 4 : ℝ)) := by
    dsimp only [x]
    rw [div_pow, show ((n : ℝ) + 1) ^ (-(7 / 4 : ℝ)) =
        ((n : ℝ) + 1) ^ (1 / 4 : ℝ) / ((n : ℝ) + 1) ^ (2 : ℕ) by
      rw [← Real.rpow_natCast, ← Real.rpow_sub hn1_pos]; norm_num]
    ring
  have hrpow_id2 : ((n : ℝ) + 1) ^ (1 / 2 : ℝ) * x ^ 2 = (a - 1) ^ 2 * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
    dsimp only [x]
    rw [div_pow, show ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) =
        ((n : ℝ) + 1) ^ (1 / 2 : ℝ) / ((n : ℝ) + 1) ^ (2 : ℕ) by
      rw [← Real.rpow_natCast, ← Real.rpow_sub hn1_pos]; norm_num]
    ring
  have hrpow_mono : ((n : ℝ) + 1) ^ (-(7 / 4 : ℝ)) ≤ ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  constructor
  · rw [T_factor ha n s, norm_mul]
    have hmul := mul_le_mul hcpow_norm hbr (norm_nonneg _) (by positivity)
    have h1 : ((n : ℝ) + 1) ^ (1 / 4 : ℝ) * ((4 * M ^ 2 + 2 * M) * x ^ 2) =
        (4 * M ^ 2 + 2 * M) * (a - 1) ^ 2 * ((n : ℝ) + 1) ^ (-(7 / 4 : ℝ)) := by
      calc _ = (4 * M ^ 2 + 2 * M) * (((n : ℝ) + 1) ^ (1 / 4 : ℝ) * x ^ 2) := by ring
        _ = _ := by rw [hrpow_id1]; ring
    rw [h1] at hmul
    have hC1 : (4 * M ^ 2 + 2 * M) * (a - 1) ^ 2 ≤ C := by dsimp only [C]; nlinarith [sq_nonneg (a - 1)]
    exact hmul.trans (mul_le_mul hC1 hrpow_mono (by positivity) (by positivity))
  · rw [T'_factor ha n s, norm_mul]
    have hlog_n : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg hn1
    have hlog_le : Real.log ((n : ℝ) + 1) ≤ 4 * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) :=
      real_log_le_four_rpow hn1
    have h1_le_rpow : 1 ≤ ((n : ℝ) + 1) ^ (1 / 4 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
    have hA : ‖-((Real.log ((n : ℝ) + 1) : ℝ) : ℂ) * (Complex.exp w - 1 + s * (x : ℂ))‖ ≤
        4 * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) * ((4 * M ^ 2 + 2 * M) * x ^ 2) := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog_n]
      exact mul_le_mul hlog_le hbr (norm_nonneg _) (by positivity)
    have hB : ‖((Real.log (1 + x) : ℝ) : ℂ) * (Complex.exp w - 1)‖ ≤ 8 * M * x ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : ‖Complex.exp w - 1‖ ≤ 4 * M * |x| := by linarith
      have h2 := mul_le_mul hlog_abs h1 (norm_nonneg _) (by positivity)
      calc _ ≤ (2 * |x|) * (4 * M * |x|) := h2
        _ = 8 * M * |x| ^ 2 := by ring
        _ = 8 * M * x ^ 2 := by rw [sq_abs]
    have hC_term : ‖(((Real.log (1 + x) - x : ℝ) : ℂ))‖ ≤ 2 * x ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hlog_err
    have hsum_br : ‖-((Real.log ((n : ℝ) + 1) : ℝ) : ℂ) * (Complex.exp w - 1 + s * (x : ℂ)) -
        ((Real.log (1 + x) : ℝ) : ℂ) * (Complex.exp w - 1) -
        (((Real.log (1 + x) - x : ℝ) : ℂ))‖ ≤
        (16 * M ^ 2 + 16 * M + 2) * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) * x ^ 2 := by
      have htri1 := norm_sub_le
        (-((Real.log ((n : ℝ) + 1) : ℝ) : ℂ) * (Complex.exp w - 1 + s * (x : ℂ)) -
          ((Real.log (1 + x) : ℝ) : ℂ) * (Complex.exp w - 1))
        (((Real.log (1 + x) - x : ℝ) : ℂ))
      have htri2 := norm_sub_le
        (-((Real.log ((n : ℝ) + 1) : ℝ) : ℂ) * (Complex.exp w - 1 + s * (x : ℂ)))
        (((Real.log (1 + x) : ℝ) : ℂ) * (Complex.exp w - 1))
      have hBC : (8 * M + 2) * x ^ 2 ≤ (8 * M + 2) * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) * x ^ 2 := by
        have hpos : 0 ≤ (8 * M + 2) * x ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_left h1_le_rpow hpos
        linarith
      linarith
    have hmul := mul_le_mul hcpow_norm hsum_br (norm_nonneg _) (by positivity)
    have hcomb : ((n : ℝ) + 1) ^ (1 / 4 : ℝ) *
        ((16 * M ^ 2 + 16 * M + 2) * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) * x ^ 2) =
        C * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
      have hhalf : ((n : ℝ) + 1) ^ (1 / 4 : ℝ) * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) =
          ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hn1_pos]; norm_num
      calc _ = (16 * M ^ 2 + 16 * M + 2) *
              ((((n : ℝ) + 1) ^ (1 / 4 : ℝ) * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) * x ^ 2) := by ring
        _ = (16 * M ^ 2 + 16 * M + 2) * (((n : ℝ) + 1) ^ (1 / 2 : ℝ) * x ^ 2) := by rw [hhalf]
        _ = C * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by rw [hrpow_id2]; dsimp only [C]; ring
    linarith

private lemma summable_rpow_neg_three_halves :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
  have h := (Real.summable_nat_rpow_inv (p := 3 / 2)).mpr (by norm_num)
  have hshift := (summable_nat_add_iff 1).mpr h
  refine hshift.congr fun n => ?_
  push_cast
  rw [Real.rpow_neg (by positivity)]

private lemma hasDerivAt_tsum_T {a : ℝ} (ha : 0 < a) {s0 : ℂ} (hs0 : -(1 / 4 : ℝ) < s0.re) :
    HasDerivAt (fun s => ∑' n : ℕ, T a n s) (∑' n : ℕ, T' a n s0) s0 := by
  let r : ℝ := (s0.re + 1 / 4) / 2
  have hr : 0 < r := by dsimp only [r]; linarith
  let M : ℝ := max 1 (‖s0‖ + r)
  have hM : 1 ≤ M := le_max_left 1 _
  obtain ⟨N0, C, hC, hbd⟩ := norm_T_and_T'_tail ha hM
  let u : ℕ → ℝ := fun k => C * (((k + N0 : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ))
  have hu_sum : Summable u := by
    have hshift := (summable_nat_add_iff N0).mpr summable_rpow_neg_three_halves
    simpa [u] using hshift.mul_left C
  have hball_re : ∀ s ∈ Metric.ball s0 r, -(1 / 4 : ℝ) ≤ s.re ∧ ‖s‖ ≤ M := by
    intro s hs
    rw [Metric.mem_ball, dist_eq_norm] at hs
    have hre_diff : |s.re - s0.re| ≤ ‖s - s0‖ := by
      simpa using Complex.abs_re_le_norm (s - s0)
    have hre1 : -(1 / 4 : ℝ) ≤ s.re := by
      have := (abs_le.mp hre_diff).1
      dsimp only [r] at hs
      linarith
    have hnorm1 : ‖s‖ ≤ M := by
      have htri : ‖s‖ ≤ ‖s - s0‖ + ‖s0‖ := by simpa using norm_add_le (s - s0) s0
      exact (by linarith : ‖s‖ ≤ ‖s0‖ + r).trans (le_max_right 1 _)
    exact ⟨hre1, hnorm1⟩
  have htail_deriv : HasDerivAt (fun s => ∑' k : ℕ, T a (k + N0) s)
      (∑' k : ℕ, T' a (k + N0) s0) s0 := by
    refine hasDerivAt_tsum_of_isPreconnected (u := u) (t := Metric.ball s0 r)
      hu_sum Metric.isOpen_ball (convex_ball s0 r).isPreconnected
      (fun k s _ => hasDerivAt_T ha (k + N0) s)
      (fun k s hs => (hbd (k + N0) s (Nat.le_add_left N0 k) (hball_re s hs).1 (hball_re s hs).2).2)
      (Metric.mem_ball_self hr) ?_ (Metric.mem_ball_self hr)
    exact Summable.of_norm_bounded hu_sum fun k =>
      (hbd (k + N0) s0 (Nat.le_add_left N0 k) (by linarith) (le_trans (by linarith) (le_max_right 1 _))).1
  have hfin_deriv : HasDerivAt (fun s => ∑ k ∈ Finset.range N0, T a k s)
      (∑ k ∈ Finset.range N0, T' a k s0) s0 :=
    HasDerivAt.fun_sum fun k _ => hasDerivAt_T ha k s0
  have hsum_eq : (fun s => ∑' n : ℕ, T a n s) =ᶠ[𝓝 s0]
      (fun s => (∑ k ∈ Finset.range N0, T a k s) + ∑' k : ℕ, T a (k + N0) s) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with s hs
    have hsum_tail : Summable (fun k : ℕ => T a (k + N0) s) :=
      Summable.of_norm_bounded hu_sum fun k =>
        (hbd (k + N0) s (Nat.le_add_left N0 k) (hball_re s hs).1 (hball_re s hs).2).1
    have hsum_all : Summable (fun n : ℕ => T a n s) := (summable_nat_add_iff N0).mp hsum_tail
    exact (hsum_all.sum_add_tsum_nat_add N0).symm
  have hsum_deriv_eq : (∑ k ∈ Finset.range N0, T' a k s0) + ∑' k : ℕ, T' a (k + N0) s0 =
      ∑' n : ℕ, T' a n s0 := by
    have hsum_tail : Summable (fun k : ℕ => T' a (k + N0) s0) :=
      Summable.of_norm_bounded hu_sum fun k =>
        (hbd (k + N0) s0 (Nat.le_add_left N0 k) (by linarith) (le_trans (by linarith) (le_max_right 1 _))).2
    have hsum_all : Summable (fun n : ℕ => T' a n s0) := (summable_nat_add_iff N0).mp hsum_tail
    exact hsum_all.sum_add_tsum_nat_add N0
  rw [← hsum_deriv_eq]
  exact (hfin_deriv.add htail_deriv).congr_of_eventuallyEq hsum_eq

private noncomputable def phi : ℂ → ℂ :=
  Function.update (fun z : ℂ => z * riemannZeta (z + 1)) 0 1

private lemma differentiable_phi : Differentiable ℂ phi := by
  have hdiff_ne : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℂ (fun w : ℂ => w * riemannZeta (w + 1)) z := by
    intro z hz
    have hz1 : z + 1 ≠ 1 := fun h => hz (by linear_combination h)
    exact differentiableAt_id.mul ((differentiableAt_riemannZeta hz1).comp z (differentiableAt_id.add_const 1))
  have htend : Tendsto (fun w : ℂ => w * riemannZeta (w + 1)) (𝓝[≠] (0 : ℂ)) (𝓝 (1 : ℂ)) := by
    have hcomp : Tendsto (fun w : ℂ => w + 1) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Tendsto (fun w : ℂ => w + (1 : ℂ)) (𝓝 (0 : ℂ)) (𝓝 ((0 : ℂ) + 1)) :=
          (continuous_id.add continuous_const).tendsto 0
        rw [zero_add] at hc
        exact hc.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw
        intro h
        apply hw
        have h' : w + 1 = 1 := Set.mem_singleton_iff.mp h
        exact Set.mem_singleton_iff.mpr (by linear_combination h')
    have hres := riemannZeta_residue_one.comp hcomp
    refine hres.congr fun w => ?_
    simp
  have hlim : limUnder (𝓝[≠] (0 : ℂ)) (fun w : ℂ => w * riemannZeta (w + 1)) = 1 :=
    htend.limUnder_eq
  have hdiff_on : DifferentiableOn ℂ phi (Metric.ball 0 1) := by
    have h1 := Complex.differentiableOn_update_limUnder_of_isLittleO
      (f := fun w : ℂ => w * riemannZeta (w + 1)) (c := (0 : ℂ)) (s := Metric.ball 0 1)
      (Metric.isOpen_ball.mem_nhds (by norm_num))
      (fun z hz => (hdiff_ne z hz.2).differentiableWithinAt)
      (by
        rw [Asymptotics.isLittleO_iff_tendsto']
        · have hsub : Tendsto (fun w : ℂ => w * (w * riemannZeta (w + 1))) (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) := by
            have hid : Tendsto (fun w : ℂ => w) (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) :=
              tendsto_id.mono_left nhdsWithin_le_nhds
            have hm := hid.mul htend
            rwa [zero_mul] at hm
          refine hsub.congr fun w => ?_
          simp [div_inv_eq_mul, mul_comm]
        · filter_upwards [self_mem_nhdsWithin] with w hw hinv
          have hw0 : w = 0 := inv_eq_zero.mp (by simpa using hinv)
          exact (hw (Set.mem_singleton_iff.mpr hw0)).elim)
    rw [hlim] at h1
    exact h1
  intro z
  by_cases hz : z = 0
  · subst hz
    exact hdiff_on.differentiableAt (Metric.isOpen_ball.mem_nhds (by norm_num))
  · have hev : phi =ᶠ[𝓝 z] (fun w : ℂ => w * riemannZeta (w + 1)) := by
      filter_upwards [(isOpen_compl_singleton (x := (0 : ℂ))).mem_nhds hz] with w hw
      exact Function.update_of_ne hw 1 (fun u : ℂ => u * riemannZeta (u + 1))
    exact (hdiff_ne z hz).congr_of_eventuallyEq hev

private lemma isPreconnected_halfplane_punctured :
    IsPreconnected {s : ℂ | -(1 / 4 : ℝ) < s.re ∧ s ≠ 1} := by
  let U : Set ℂ := {s : ℂ | -(1 / 4 : ℝ) < s.re ∧ s ≠ 1}
  let base : ℂ := 2 + Complex.I
  have hbase : base ∈ U := by
    refine ⟨by simp [base]; norm_num, fun h => ?_⟩
    have := congrArg Complex.im h
    simp [base] at this
  have hre_seg : ∀ (x t : ℝ), -(1 / 4 : ℝ) < x → 0 ≤ t → t ≤ 1 → -(1 / 4 : ℝ) < (1 - t) * x + t * 2 := by
    intro x t hx ht0 ht1
    by_cases ht : t = 1
    · subst ht; norm_num
    · have h1 : 0 < (1 - t) * (x + 1 / 4) := mul_pos (by linarith [lt_of_le_of_ne ht1 ht]) (by linarith)
      nlinarith
  have hjoin : ∀ z ∈ U, JoinedIn U z base := by
    intro z hz
    have seg : ∀ a b : ℂ, (∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • a + t • b ∈ U) → JoinedIn U a b := by
      intro a b hab
      refine ⟨{ toFun := fun t => (1 - (t : ℝ)) • a + (t : ℝ) • b
                continuous_toFun := by fun_prop
                source' := by simp
                target' := by simp }, fun t => hab t t.2.1 t.2.2⟩
    by_cases him : 0 ≤ z.im
    · let z1 : ℂ := z + Complex.I
      have h1 : JoinedIn U z z1 := seg z z1 fun t ht0 _ => by
        have hre : ((1 - t) • z + t • z1).re = z.re := by simp [z1]; ring
        have him' : ((1 - t) • z + t • z1).im = z.im + t := by simp [z1]; ring
        refine ⟨by rw [hre]; exact hz.1, fun heq => ?_⟩
        by_cases ht : t = 0
        · subst ht; simp at heq; exact hz.2 heq
        · have := congrArg Complex.im heq
          rw [him', Complex.one_im] at this
          linarith [lt_of_le_of_ne ht0 (Ne.symm ht)]
      have h2 : JoinedIn U z1 base := seg z1 base fun t ht0 ht1 => by
        have hre : ((1 - t) • z1 + t • base).re = (1 - t) * z.re + t * 2 := by simp [z1, base]
        have him' : ((1 - t) • z1 + t • base).im = (1 - t) * (z.im + 1) + t := by simp [z1, base]; ring
        refine ⟨by rw [hre]; exact hre_seg z.re t hz.1 ht0 ht1, fun heq => ?_⟩
        have := congrArg Complex.im heq
        rw [him', Complex.one_im] at this
        nlinarith
      exact h1.trans h2
    · have him_neg : z.im < 0 := lt_of_not_ge him
      let z1 : ℂ := ⟨2, z.im⟩
      have h1 : JoinedIn U z z1 := seg z z1 fun t ht0 ht1 => by
        have hre : ((1 - t) • z + t • z1).re = (1 - t) * z.re + t * 2 := by simp [z1]
        have him' : ((1 - t) • z + t • z1).im = z.im := by simp [z1]; ring
        refine ⟨by rw [hre]; exact hre_seg z.re t hz.1 ht0 ht1, fun heq => ?_⟩
        have := congrArg Complex.im heq
        rw [him', Complex.one_im] at this
        linarith
      have h2 : JoinedIn U z1 base := seg z1 base fun t _ _ => by
        have hre : ((1 - t) • z1 + t • base).re = 2 := by simp [z1, base]; ring
        refine ⟨by rw [hre]; norm_num, fun heq => ?_⟩
        have := congrArg Complex.re heq
        rw [hre, Complex.one_re] at this
        norm_num at this
      exact h1.trans h2
  have hpc : IsPathConnected U := ⟨base, hbase, fun z hz => (hjoin z hz).symm⟩
  exact hpc.isConnected.isPreconnected

private lemma H_eq_reg_series {a : ℝ} (ha : 0 < a) {s : ℂ} (hre : -(1 / 4 : ℝ) < s.re) (hs1 : s ≠ 1) :
    H a s = riemannZeta s - ((a - 1 : ℝ) : ℂ) * phi s + ∑' n : ℕ, T a n s := by
  let U : Set ℂ := {z : ℂ | -(1 / 4 : ℝ) < z.re ∧ z ≠ 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
  have hf : AnalyticOnNhd ℂ (H a) U := by
    rw [analyticOnNhd_iff_differentiableOn hU_open]
    exact fun z hz => (differentiableAt_H ha hz.2).differentiableWithinAt
  have hg : AnalyticOnNhd ℂ (fun z => riemannZeta z - ((a - 1 : ℝ) : ℂ) * phi z + ∑' n : ℕ, T a n z) U := by
    rw [analyticOnNhd_iff_differentiableOn hU_open]
    intro z hz
    have h1 := differentiableAt_riemannZeta hz.2
    have h2 := (differentiable_phi z).const_mul ((a - 1 : ℝ) : ℂ)
    have h3 := (hasDerivAt_tsum_T ha hz.1).differentiableAt
    exact ((h1.sub h2).add h3).differentiableWithinAt
  have hev : H a =ᶠ[𝓝 (2 : ℂ)] (fun z => riemannZeta z - ((a - 1 : ℝ) : ℂ) * phi z + ∑' n : ℕ, T a n z) := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    have hz0 : z ≠ 0 := fun h => by rw [h] at hz; norm_num at hz
    have hphi_z : phi z = z * riemannZeta (z + 1) :=
      Function.update_of_ne hz0 1 (fun w : ℂ => w * riemannZeta (w + 1))
    have hS1 := hasSum_H_of_one_lt_re ha hz
    have hS2 : HasSum (fun n : ℕ => ((n + 1 : ℝ) : ℂ) ^ (-z)) (riemannZeta z) := by
      simpa [H_one] using hasSum_H_of_one_lt_re zero_lt_one hz
    have hS3 : HasSum (fun n : ℕ => ((n + 1 : ℝ) : ℂ) ^ (-z - 1)) (riemannZeta (z + 1)) := by
      have hz1 : 1 < (z + 1).re := by simp; linarith
      have h := hasSum_H_of_one_lt_re zero_lt_one hz1
      rw [H_one] at h
      convert h using 1
      ext n; congr 1; ring
    have hST : HasSum (fun n : ℕ => T a n z)
        (H a z - riemannZeta z + z * ((a - 1 : ℝ) : ℂ) * riemannZeta (z + 1)) :=
      (hS1.sub hS2).add (hS3.mul_left (z * ((a - 1 : ℝ) : ℂ)))
    rw [hST.tsum_eq, hphi_z]
    ring
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_halfplane_punctured
    (show (2 : ℂ) ∈ U by refine ⟨by norm_num, by norm_num⟩) hev ⟨hre, hs1⟩

private lemma deriv_H_formula {a : ℝ} (ha : 0 < a) :
    deriv (H a) 0 = deriv riemannZeta 0 - ((a - 1 : ℝ) : ℂ) * deriv phi 0 +
      ((∑' n : ℕ, ((a - 1) / ((n : ℝ) + 1) - Real.log (((n : ℝ) + a) / ((n : ℝ) + 1))) : ℝ) : ℂ) := by
  let U : Set ℂ := {z : ℂ | -(1 / 4 : ℝ) < z.re ∧ z ≠ 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
  have hev : H a =ᶠ[𝓝 (0 : ℂ)] (fun z => riemannZeta z - ((a - 1 : ℝ) : ℂ) * phi z + ∑' n : ℕ, T a n z) := by
    filter_upwards [hU_open.mem_nhds (show (0 : ℂ) ∈ U by refine ⟨by norm_num, by norm_num⟩)] with z hz
    exact H_eq_reg_series ha hz.1 hz.2
  have hd1 : HasDerivAt riemannZeta (deriv riemannZeta 0) 0 :=
    (differentiableAt_riemannZeta (by norm_num)).hasDerivAt
  have hd2 : HasDerivAt (fun z => ((a - 1 : ℝ) : ℂ) * phi z) (((a - 1 : ℝ) : ℂ) * deriv phi 0) 0 :=
    (differentiable_phi 0).hasDerivAt.const_mul _
  have hd3 := hasDerivAt_tsum_T ha (show -(1 / 4 : ℝ) < (0 : ℂ).re by norm_num)
  have hd_rhs := (hd1.sub hd2).add hd3
  have hderiv := (hd_rhs.congr_of_eventuallyEq hev).deriv
  rw [hderiv]
  congr 1
  have htsum : (∑' n : ℕ, T' a n 0) =
      ∑' n : ℕ, (((a - 1) / ((n : ℝ) + 1) - Real.log (((n : ℝ) + a) / ((n : ℝ) + 1)) : ℝ) : ℂ) :=
    tsum_congr fun n => T'_zero ha n
  rw [htsum, Complex.ofReal_tsum]

private lemma deriv_H_im_zero {a : ℝ} (ha : 0 < a) : (deriv (H a) 0).im = 0 := by
  have hphi_im : (deriv phi 0).im = 0 := by
    have hshift := congrArg Complex.im (deriv_H_add_one (show (0 : ℝ) < 1 by norm_num))
    have h1 := congrArg Complex.im (deriv_H_formula (show (0 : ℝ) < 1 by norm_num))
    have h2 := congrArg Complex.im (deriv_H_formula (show (0 : ℝ) < 2 by norm_num))
    norm_num at hshift h1 h2
    linarith
  have hzeta_im : (deriv riemannZeta 0).im = 0 := by
    have hh := congrArg Complex.im deriv_H_half
    have hf := congrArg Complex.im (deriv_H_formula (show (0 : ℝ) < 1 / 2 by norm_num))
    simp only [Complex.ofReal_im, Complex.neg_im, Complex.add_im, Complex.sub_im, Complex.mul_im,
      Complex.ofReal_re, zero_mul, mul_zero, sub_zero, add_zero, hphi_im] at hh hf
    linarith
  have hfa := congrArg Complex.im (deriv_H_formula ha)
  simp only [Complex.ofReal_im, Complex.add_im, Complex.sub_im, Complex.mul_im,
    Complex.ofReal_re, zero_mul, mul_zero, sub_zero, add_zero, hphi_im, hzeta_im] at hfa
  exact hfa

private noncomputable def gFun (a : ℝ) : ℝ :=
  (deriv (H a) 0).re - (deriv riemannZeta 0).re

private lemma gFun_one : gFun 1 = 0 := by
  unfold gFun
  have : H 1 = riemannZeta := funext H_one
  rw [this, sub_self]

private lemma gFun_add_one {a : ℝ} (ha : 0 < a) : gFun (a + 1) = gFun a + Real.log a := by
  unfold gFun
  have h := congrArg Complex.re (deriv_H_add_one ha)
  simp only [Complex.add_re, Complex.ofReal_re] at h
  linarith

private lemma summable_real_term {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ => (a - 1) / ((n : ℝ) + 1) - Real.log (((n : ℝ) + a) / ((n : ℝ) + 1))) := by
  obtain ⟨N0, C, _, hbd⟩ := norm_T_and_T'_tail ha (le_rfl : (1 : ℝ) ≤ 1)
  have htail : Summable (fun k : ℕ => (a - 1) / (((k + N0 : ℕ) : ℝ) + 1) -
      Real.log ((((k + N0 : ℕ) : ℝ) + a) / (((k + N0 : ℕ) : ℝ) + 1))) := by
    have hsum_u : Summable (fun k : ℕ => C * (((k + N0 : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ))) :=
      ((summable_nat_add_iff N0).mpr summable_rpow_neg_three_halves).mul_left C
    refine Summable.of_norm_bounded hsum_u fun k => ?_
    have h := (hbd (k + N0) 0 (Nat.le_add_left N0 k) (by norm_num) (by norm_num)).2
    rw [T'_zero ha (k + N0), Complex.norm_real] at h
    exact h
  exact (summable_nat_add_iff N0).mp htail

private lemma convexOn_gFun : ConvexOn ℝ (Set.Ioi 0) gFun := by
  have hformula : ∀ a : ℝ, 0 < a →
      gFun a = -(a - 1) * (deriv phi 0).re +
        ∑' n : ℕ, ((a - 1) / ((n : ℝ) + 1) - Real.log (((n : ℝ) + a) / ((n : ℝ) + 1))) := by
    intro a ha
    unfold gFun
    have h := congrArg Complex.re (deriv_H_formula ha)
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at h
    linarith
  refine ⟨convex_Ioi 0, fun x hx y hy u v hu hv huv => ?_⟩
  have hxy : 0 < u * x + v * y := by
    rcases eq_or_lt_of_le hu with rfl | hu'
    · rw [zero_add] at huv; subst huv; simpa using hy
    · nlinarith [Set.mem_Ioi.mp hx, Set.mem_Ioi.mp hy]
  have hx' : 0 < x := Set.mem_Ioi.mp hx
  have hy' : 0 < y := Set.mem_Ioi.mp hy
  simp only [smul_eq_mul]
  rw [hformula (u * x + v * y) hxy, hformula x hx', hformula y hy']
  let fn : ℕ → ℝ → ℝ := fun n a => (a - 1) / ((n : ℝ) + 1) - Real.log (((n : ℝ) + a) / ((n : ℝ) + 1))
  have hterm : ∀ n : ℕ, fn n (u * x + v * y) ≤ u * fn n x + v * fn n y := by
    intro n
    have hn1 : 0 < (n : ℝ) + 1 := by positivity
    have hnx : 0 < (n : ℝ) + x := by positivity
    have hny : 0 < (n : ℝ) + y := by positivity
    have hnxy : 0 < (n : ℝ) + (u * x + v * y) := by positivity
    have hconc := strictConcaveOn_log_Ioi.concaveOn.2 hnx hny hu hv huv
    have hcomb : u * ((n : ℝ) + x) + v * ((n : ℝ) + y) = (n : ℝ) + (u * x + v * y) := by
      have : (u + v) * (n : ℝ) = (n : ℝ) := by rw [huv, one_mul]
      linarith
    simp only [smul_eq_mul] at hconc
    rw [hcomb] at hconc
    dsimp only [fn]
    rw [Real.log_div hnxy.ne' hn1.ne', Real.log_div hnx.ne' hn1.ne', Real.log_div hny.ne' hn1.ne']
    have hlin : (u * x + v * y - 1) / ((n : ℝ) + 1) =
        u * ((x - 1) / ((n : ℝ) + 1)) + v * ((y - 1) / ((n : ℝ) + 1)) := by
      have : u * x + v * y - 1 = u * (x - 1) + v * (y - 1) := by nlinarith
      rw [this]; ring
    have hlog1 : (u + v) * Real.log ((n : ℝ) + 1) = Real.log ((n : ℝ) + 1) := by rw [huv, one_mul]
    linarith
  have htsum_le : (∑' n : ℕ, fn n (u * x + v * y)) ≤
      u * (∑' n : ℕ, fn n x) + v * (∑' n : ℕ, fn n y) := by
    have h1 := (summable_real_term hx').mul_left u
    have h2 := (summable_real_term hy').mul_left v
    rw [← tsum_mul_left, ← tsum_mul_left, ← h1.tsum_add h2]
    exact (summable_real_term hxy).tsum_le_tsum hterm (h1.add h2)
  have haff : -(u * x + v * y - 1) * (deriv phi 0).re =
      u * (-(x - 1) * (deriv phi 0).re) + v * (-(y - 1) * (deriv phi 0).re) := by
    have : u * x + v * y - 1 = u * (x - 1) + v * (y - 1) := by nlinarith
    rw [this]; ring
  linarith

private lemma convexOn_log_Gamma : ConvexOn ℝ (Set.Ioi 0) (fun x => Real.log (Real.Gamma x)) := by
  refine ⟨convex_Ioi 0, fun x hx y hy u v hu hv huv => ?_⟩
  have hx' : 0 < x := Set.mem_Ioi.mp hx
  have hy' : 0 < y := Set.mem_Ioi.mp hy
  rcases eq_or_lt_of_le hu with rfl | hu'
  · rw [zero_add] at huv; subst huv; simp
  rcases eq_or_lt_of_le hv with rfl | hv'
  · rw [add_zero] at huv; subst huv; simp
  have hGamma_le : Real.Gamma (u * x + v * y) ≤ Real.Gamma x ^ u * Real.Gamma y ^ v := by
    have hxy : 0 < u * x + v * y := by nlinarith
    let A : ℝ := Real.Gamma x
    let B : ℝ := Real.Gamma y
    have hA : 0 < A := Real.Gamma_pos_of_pos hx'
    have hB : 0 < B := Real.Gamma_pos_of_pos hy'
    have hAB : 0 < A ^ u * B ^ v := mul_pos (Real.rpow_pos_of_pos hA u) (Real.rpow_pos_of_pos hB v)
    let F : ℝ → ℝ := fun t => Real.exp (-t) * t ^ (x - 1)
    let G : ℝ → ℝ := fun t => Real.exp (-t) * t ^ (y - 1)
    let Hxy : ℝ → ℝ := fun t => Real.exp (-t) * t ^ (u * x + v * y - 1)
    let c1 : ℝ := A ^ u * B ^ v * (u / A)
    let c2 : ℝ := A ^ u * B ^ v * (v / B)
    have hpt : ∀ t ∈ Set.Ioi (0 : ℝ), Hxy t ≤ c1 * F t + c2 * G t := by
      intro t ht
      have ht0 : 0 < t := Set.mem_Ioi.mp ht
      have hFt : 0 < F t := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos ht0 _)
      have hGt : 0 < G t := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos ht0 _)
      have hFA : 0 < F t / A := div_pos hFt hA
      have hGB : 0 < G t / B := div_pos hGt hB
      have hcomb_pos : 0 < u * (F t / A) + v * (G t / B) := by positivity
      have hlog_ineq := strictConcaveOn_log_Ioi.concaveOn.2
        (Set.mem_Ioi.mpr hFA) (Set.mem_Ioi.mpr hGB) hu hv huv
      simp only [smul_eq_mul] at hlog_ineq
      have hexp := Real.exp_le_exp.mpr hlog_ineq
      rw [Real.exp_log hcomb_pos, Real.exp_add,
        mul_comm u, ← Real.rpow_def_of_pos hFA u,
        mul_comm v, ← Real.rpow_def_of_pos hGB v] at hexp
      have hprod_eq : (F t / A) ^ u * (G t / B) ^ v = Hxy t / (A ^ u * B ^ v) := by
        rw [Real.div_rpow hFt.le hA.le, Real.div_rpow hGt.le hB.le, div_mul_div_comm]
        congr 1
        dsimp only [F, G, Hxy]
        rw [Real.mul_rpow (Real.exp_pos _).le (Real.rpow_pos_of_pos ht0 _).le,
          Real.mul_rpow (Real.exp_pos _).le (Real.rpow_pos_of_pos ht0 _).le,
          ← Real.rpow_mul ht0.le, ← Real.rpow_mul ht0.le]
        calc (Real.exp (-t) ^ u * t ^ ((x - 1) * u)) * (Real.exp (-t) ^ v * t ^ ((y - 1) * v))
            = (Real.exp (-t) ^ u * Real.exp (-t) ^ v) *
                (t ^ ((x - 1) * u) * t ^ ((y - 1) * v)) := by ring
          _ = Real.exp (-t) * t ^ (u * x + v * y - 1) := by
                rw [← Real.rpow_add (Real.exp_pos _), huv, Real.rpow_one, ← Real.rpow_add ht0]
                congr 2; nlinarith
      rw [hprod_eq, div_le_iff₀ hAB] at hexp
      have hrhs : (u * (F t / A) + v * (G t / B)) * (A ^ u * B ^ v) = c1 * F t + c2 * G t := by
        dsimp only [c1, c2]; ring
      linarith
    have hInt_xy : IntegrableOn Hxy (Set.Ioi 0) volume := Real.GammaIntegral_convergent hxy
    have hInt_x : IntegrableOn F (Set.Ioi 0) volume := Real.GammaIntegral_convergent hx'
    have hInt_y : IntegrableOn G (Set.Ioi 0) volume := Real.GammaIntegral_convergent hy'
    have hInt_rhs : IntegrableOn (fun t => c1 * F t + c2 * G t) (Set.Ioi 0) volume :=
      (hInt_x.const_mul c1).add (hInt_y.const_mul c2)
    have hmono := MeasureTheory.setIntegral_mono_on hInt_xy hInt_rhs measurableSet_Ioi hpt
    have hrhs_int : ∫ t in Set.Ioi (0 : ℝ), (c1 * F t + c2 * G t) = A ^ u * B ^ v := by
      rw [MeasureTheory.integral_add (hInt_x.const_mul c1) (hInt_y.const_mul c2),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      have hIx : ∫ t in Set.Ioi (0 : ℝ), F t = A := (Real.Gamma_eq_integral hx').symm
      have hIy : ∫ t in Set.Ioi (0 : ℝ), G t = B := (Real.Gamma_eq_integral hy').symm
      rw [hIx, hIy]
      dsimp only [c1, c2]
      have h1 : A ^ u * B ^ v * (u / A) * A = A ^ u * B ^ v * u := by
        rw [mul_assoc, div_mul_cancel₀ u hA.ne']
      have h2 : A ^ u * B ^ v * (v / B) * B = A ^ u * B ^ v * v := by
        rw [mul_assoc, div_mul_cancel₀ v hB.ne']
      rw [h1, h2, ← mul_add, huv, mul_one]
    rw [Real.Gamma_eq_integral hxy]
    change ∫ t in Set.Ioi (0 : ℝ), Hxy t ≤ A ^ u * B ^ v
    linarith
  have hlog := Real.log_le_log (Real.Gamma_pos_of_pos (by nlinarith)) hGamma_le
  rw [Real.log_mul (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos hx') _).ne'
    (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos hy') _).ne',
    Real.log_rpow (Real.Gamma_pos_of_pos hx'), Real.log_rpow (Real.Gamma_pos_of_pos hy')] at hlog
  simpa [smul_eq_mul] using hlog

private lemma bohr_mollerup_eq {f1 f2 : ℝ → ℝ}
    (hc1 : ConvexOn ℝ (Set.Ioi 0) f1) (hc2 : ConvexOn ℝ (Set.Ioi 0) f2)
    (h1_one : f1 1 = 0) (h2_one : f2 1 = 0)
    (h1_shift : ∀ x : ℝ, 0 < x → f1 (x + 1) = f1 x + Real.log x)
    (h2_shift : ∀ x : ℝ, 0 < x → f2 (x + 1) = f2 x + Real.log x)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) : f1 a = f2 a := by
  have hiter : ∀ (f : ℝ → ℝ), (∀ x : ℝ, 0 < x → f (x + 1) = f x + Real.log x) →
      ∀ (x : ℝ), 0 < x → ∀ n : ℕ, f (x + (n : ℝ)) = f x + ∑ k ∈ Finset.range n, Real.log (x + (k : ℝ)) := by
    intro f hsh x hx n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc, hsh (x + (n : ℝ)) (by positivity), ih, Finset.sum_range_succ]
      ring
  have hbounds : ∀ (f : ℝ → ℝ), ConvexOn ℝ (Set.Ioi 0) f → f 1 = 0 →
      (∀ x : ℝ, 0 < x → f (x + 1) = f x + Real.log x) →
      ∀ n : ℕ, 1 ≤ n →
        a * Real.log (n : ℝ) ≤
          f a + ∑ k ∈ Finset.range (n + 1), Real.log (a + (k : ℝ)) -
            ∑ k ∈ Finset.range n, Real.log (1 + (k : ℝ)) ∧
        f a + ∑ k ∈ Finset.range (n + 1), Real.log (a + (k : ℝ)) -
            ∑ k ∈ Finset.range n, Real.log (1 + (k : ℝ)) ≤
          a * Real.log ((n : ℝ) + 1) := by
    intro f hcf hf1 hsh n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hslope1 : a * (f ((n : ℝ) + 1) - f (n : ℝ)) ≤ f ((n : ℝ) + 1 + a) - f ((n : ℝ) + 1) := by
      have ha1_pos : 0 < a + 1 := by linarith
      have hc := hcf.2 (Set.mem_Ioi.mpr hn_pos)
        (Set.mem_Ioi.mpr (show (0 : ℝ) < (n : ℝ) + 1 + a by positivity))
        (show 0 ≤ a / (a + 1) by positivity)
        (show 0 ≤ 1 / (a + 1) by positivity)
        (by rw [← add_div, div_self ha1_pos.ne'])
      have harg : (a / (a + 1)) • (n : ℝ) + (1 / (a + 1)) • ((n : ℝ) + 1 + a) = (n : ℝ) + 1 := by
        simp only [smul_eq_mul]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff ha1_pos.ne']
        ring
      rw [harg, smul_eq_mul, smul_eq_mul] at hc
      have hmul := mul_le_mul_of_nonneg_left hc ha1_pos.le
      have h1 : (a + 1) * (a / (a + 1) * f (n : ℝ) + 1 / (a + 1) * f ((n : ℝ) + 1 + a)) =
          a * f (n : ℝ) + f ((n : ℝ) + 1 + a) := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, mul_comm (a + 1) (a / (a + 1)),
          div_mul_cancel₀ a ha1_pos.ne', mul_comm (a + 1) (1 / (a + 1)),
          div_mul_cancel₀ 1 ha1_pos.ne', one_mul]
      rw [h1] at hmul
      linarith
    have hslope2 : f ((n : ℝ) + 1 + a) - f ((n : ℝ) + 1) ≤ a * (f ((n : ℝ) + 2) - f ((n : ℝ) + 1)) := by
      have hc := hcf.2 (Set.mem_Ioi.mpr (show (0 : ℝ) < (n : ℝ) + 1 by positivity))
        (Set.mem_Ioi.mpr (show (0 : ℝ) < (n : ℝ) + 2 by positivity))
        (show 0 ≤ 1 - a by linarith) ha0.le (by ring)
      have harg : (1 - a) • ((n : ℝ) + 1) + a • ((n : ℝ) + 2) = (n : ℝ) + 1 + a := by
        simp only [smul_eq_mul]; ring
      rw [harg, smul_eq_mul, smul_eq_mul] at hc
      linarith
    have hfn1 : f ((n : ℝ) + 1) - f (n : ℝ) = Real.log (n : ℝ) := by
      rw [hsh (n : ℝ) hn_pos]; ring
    have hfn2 : f ((n : ℝ) + 2) - f ((n : ℝ) + 1) = Real.log ((n : ℝ) + 1) := by
      rw [show (n : ℝ) + 2 = ((n : ℝ) + 1) + 1 by ring, hsh ((n : ℝ) + 1) (by positivity)]; ring
    have hfa_diff : f ((n : ℝ) + 1 + a) - f ((n : ℝ) + 1) =
        f a + ∑ k ∈ Finset.range (n + 1), Real.log (a + (k : ℝ)) -
          ∑ k ∈ Finset.range n, Real.log (1 + (k : ℝ)) := by
      have hL : f ((n : ℝ) + 1 + a) = f a + ∑ k ∈ Finset.range (n + 1), Real.log (a + (k : ℝ)) := by
        rw [show (n : ℝ) + 1 + a = a + ((n + 1 : ℕ) : ℝ) by push_cast; ring]
        exact hiter f hsh a ha0 (n + 1)
      have hR : f ((n : ℝ) + 1) = ∑ k ∈ Finset.range n, Real.log (1 + (k : ℝ)) := by
        rw [show (n : ℝ) + 1 = 1 + (n : ℝ) by ring, hiter f hsh 1 zero_lt_one n, hf1, zero_add]
      rw [hL, hR]
    rw [hfn1, hfa_diff] at hslope1
    rw [hfn2, hfa_diff] at hslope2
    exact ⟨hslope1, hslope2⟩
  by_contra hne
  have hpos : 0 < |f1 a - f2 a| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let N : ℕ := Nat.ceil (a / |f1 a - f2 a|) + 1
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have hb1 := hbounds f1 hc1 h1_one h1_shift N hN1
  have hb2 := hbounds f2 hc2 h2_one h2_shift N hN1
  have hdiff : |f1 a - f2 a| ≤ a * (Real.log ((N : ℝ) + 1) - Real.log (N : ℝ)) := by
    rw [abs_le]; constructor <;> linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_bd : Real.log ((N : ℝ) + 1) - Real.log (N : ℝ) ≤ 1 / (N : ℝ) := by
    rw [← Real.log_div (by positivity) hN_pos.ne']
    have h1 : (((N : ℝ) + 1) / (N : ℝ)) = 1 + 1 / (N : ℝ) := by field_simp [hN_pos.ne']
    rw [h1]
    have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (N : ℝ) by positivity)
    linarith
  have hlt : a * (1 / (N : ℝ)) < |f1 a - f2 a| := by
    rw [mul_one_div, div_lt_iff₀ hN_pos]
    have hceil : a / |f1 a - f2 a| ≤ (Nat.ceil (a / |f1 a - f2 a|) : ℝ) := Nat.le_ceil _
    have hN_gt : a / |f1 a - f2 a| < (N : ℝ) := by
      dsimp only [N]; push_cast; linarith
    have := (div_lt_iff₀ hpos).mp hN_gt
    linarith
  have hle_mul : a * (Real.log ((N : ℝ) + 1) - Real.log (N : ℝ)) ≤ a * (1 / (N : ℝ)) :=
    mul_le_mul_of_nonneg_left hlog_bd ha0.le
  linarith

private lemma gFun_eq_log_Gamma {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    gFun a = Real.log (Real.Gamma a) := by
  refine bohr_mollerup_eq convexOn_gFun convexOn_log_Gamma gFun_one
    (by rw [Real.Gamma_one, Real.log_one]) (fun _ hx => gFun_add_one hx) ?_ ha0 ha1
  intro x hx
  rw [Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne', add_comm]

private lemma deriv_riemannZeta_zero_re :
    (deriv riemannZeta 0).re = -(Real.log (2 * π) / 2) := by
  have hg_half := gFun_eq_log_Gamma (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  unfold gFun at hg_half
  have hd_half : (deriv (H (1 / 2)) 0).re = -(Real.log 2 / 2) := by
    rw [deriv_H_half, Complex.neg_re, Complex.ofReal_re]
  rw [hd_half, Real.Gamma_one_half_eq, Real.log_sqrt Real.pi_pos.le] at hg_half
  rw [Real.log_mul (by norm_num) Real.pi_pos.ne']
  linarith

private lemma hasDerivAt_hurwitzZeta_zero_of_Ioc {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    HasDerivAt (hurwitzZeta (a : UnitAddCircle))
      ((Real.log (Real.Gamma a) - Real.log (2 * π) / 2 : ℝ) : ℂ) 0 := by
  have hfun : hurwitzZeta (a : UnitAddCircle) = H a := funext fun s => (H_eq_hurwitzZeta ha0 ha1 s).symm
  rw [hfun]
  have hd : HasDerivAt (H a) (deriv (H a) 0) 0 :=
    (differentiableAt_H ha0 (by norm_num)).hasDerivAt
  have hval : deriv (H a) 0 = ((Real.log (Real.Gamma a) - Real.log (2 * π) / 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.ofReal_re]
      have hg := gFun_eq_log_Gamma ha0 ha1
      unfold gFun at hg
      linarith [deriv_riemannZeta_zero_re]
    · simp only [Complex.ofReal_im, deriv_H_im_zero ha0]
  rwa [hval] at hd

end OMA.LerchH3

theorem OMA.solution : OMA.R_Transcendental_transcendental_gamma_one_div_six_R3.H3 := by
  intro a ha
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl
  · exact OMA.LerchH3.hasDerivAt_hurwitzZeta_zero_of_Ioc (by norm_num) (by norm_num)
  · exact OMA.LerchH3.hasDerivAt_hurwitzZeta_zero_of_Ioc (by norm_num) (by norm_num)
  · exact OMA.LerchH3.hasDerivAt_hurwitzZeta_zero_of_Ioc (by norm_num) (by norm_num)
