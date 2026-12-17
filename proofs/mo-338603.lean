import OMAStatements.S_mo_338603

-- Credit: @kent234535

/-!
# Zero-One Law for Hamiltonian Paths in Random Hamming Distance Graphs (`OMA.S_mo_338603`)

We prove the complete zero-one law and superpolynomial path-count growth for random
`n`-element subgraphs of the `d(n)`-dimensional Hamming cube (`d(n) = ω(log n)`).

Architecture (100% elementary finite counting + deterministic quasirandom Hamiltonicity):
1. Elementary exponential and binomial bounds (`exp(-u) ≤ 1 - u + u²/2`, `cosh u ≤ exp(u²/2)`,
   exact Hoeffding lower/upper tails for `Bin(d, 1/2)`, central binomial bound
   `C(2m, m)² (2m + 1) ≤ (4^m)²`, `Var(Bin(r, 1/2)) = r/4`, and `Fintype.prod_sum` Bernoulli tails).
2. Degree and codegree bounds on `Vertex d = Fin d → Bool` at `(α, β) = (1, 1/2)`:
   XOR invariance gives `deg / 2^d ≥ 0.499` for large `d`; for pairs with
   `|hammingDist v w - d/2| ≤ 10^{-12} d`, decomposing `Fin d ≃ Fin m ⊕ Fin m ⊕ Fin r`
   (`m = min(a, b)`) yields an exact 4-way disjoint bijection `(x, y) ↦ (xᶜ, y), (y, x), (y, xᶜ)`
   giving `≤ 1/4`, plus Chebyshev on `Fin r` and the central binomial peak bound ⇒ `codeg / 2^d ≤ 0.255`.
3. Tuple coupling (`powersetCard n` vs `Fin n → Vertex d` with ratio `≤ 2` for `2^d ≥ 2 n²`):
   union bounds establish `0` edges w.h.p. for `α < 1 ∨ β < 1/2`, and quasirandomness
   (`deg ≥ 0.49 n`, `codeg ≤ 0.26 n`) w.h.p. at `(α, β) = (1, 1/2)`.
4. Deterministic quasirandomness ⇒ Hamiltonian cycle ⇒ `pathCount ≥ n^C`:
   Cauchy–Schwarz gives edges between all disjoint sets of size `≥ 0.15 n`; a 4-case
   longest-path cycle closure proves Hamiltonicity; extending each of `≥ (2n/5)^{C+2}` ordered
   `(C+2)`-paths by a Hamiltonian cycle on the remaining `n - (C+1)` vertices gives `pathCount ≥ n^C`.
5. Monotonicity in `β ∈ [1/2, 1]` and contradiction at `α = (a + 1)/2` for `hasInteriorThreshold`.
-/

namespace OMA.P_mo_338603

open OMA.S_mo_338603
open Filter
open scoped Topology BigOperators

/-! ## Section 1: Elementary Exponential, Binomial, and Product-Space Bounds -/

lemma exp_neg_le_one_sub_add_half_sq {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hderiv : ∀ t : ℝ, HasDerivAt f (-1 + t + Real.exp (-t)) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (0 - 1) t :=
      (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) ((2 * t ^ (2 - 1)) / 2) t :=
      (hasDerivAt_pow 2 t).div_const 2
    have h3 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).fun_neg
    exact ((h1.fun_add h2).fun_sub h3).congr_deriv (by ring)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt) ?_
    intro t _
    rw [(hderiv t).deriv]
    have hle := Real.add_one_le_exp (-t)
    linarith
  have h0 : f 0 ≤ f u := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  dsimp only [f] at h0
  simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
    neg_zero, Real.exp_zero, sub_self] at h0
  linarith

lemma cosh_le_exp_half_sq {u : ℝ} (hu : 0 ≤ u) :
    (Real.exp u + Real.exp (-u)) / 2 ≤ Real.exp (u ^ 2 / 2) := by
  let h : ℝ → ℝ := fun t => (1 + t) * Real.exp (-t) - (1 - t) * Real.exp t
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (t * (Real.exp t - Real.exp (-t))) t := by
    intro t
    have he_neg : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).fun_neg
    have h1 : HasDerivAt (fun x : ℝ => (1 + x) * Real.exp (-x))
        ((0 + 1) * Real.exp (-t) + (1 + t) * (Real.exp (-t) * (-1))) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)).fun_mul he_neg
    have h2 : HasDerivAt (fun x : ℝ => (1 - x) * Real.exp x)
        ((0 - 1) * Real.exp t + (1 - t) * Real.exp t) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).fun_mul (Real.hasDerivAt_exp t)
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hh_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ h t := by
    have hmono : MonotoneOn h (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hh_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => (hh_deriv t).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
      rw [(hh_deriv t).deriv]
      have hexp : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
      exact mul_nonneg ht0 (sub_nonneg.mpr hexp)
    intro t ht
    have h0 : h 0 ≤ h t := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    have hz : h 0 = 0 := by simp [h]
    linarith
  let g : ℝ → ℝ := fun t => Real.exp (-(t ^ 2 / 2)) * ((Real.exp t + Real.exp (-t)) / 2)
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt g (-(Real.exp (-(t ^ 2 / 2)) / 2 * h t)) t := by
    intro t
    have ha : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-((2 * t ^ (2 - 1)) / 2)) t :=
      ((hasDerivAt_pow 2 t).div_const 2).fun_neg
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2 / 2)))
        (Real.exp (-(t ^ 2 / 2)) * (-((2 * t ^ (2 - 1)) / 2))) t :=
      ha.exp
    have hn : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).fun_neg
    have h2 : HasDerivAt (fun x : ℝ => (Real.exp x + Real.exp (-x)) / 2)
        ((Real.exp t + Real.exp (-t) * (-1)) / 2) t :=
      ((Real.hasDerivAt_exp t).fun_add hn).div_const 2
    exact (h1.fun_mul h2).congr_deriv (by dsimp only [h]; ring)
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
    rw [(hg_deriv t).deriv]
    have hpos : 0 ≤ Real.exp (-(t ^ 2 / 2)) / 2 := by positivity
    linarith [mul_nonneg hpos (hh_nonneg t ht0)]
  have hgu : g u ≤ g 0 := hg_anti (Set.mem_Ici.mpr le_rfl) hu hu
  have hg0 : g 0 = 1 := by simp [g]
  rw [hg0] at hgu
  dsimp only [g] at hgu
  have hpos : 0 < Real.exp (u ^ 2 / 2) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hgu (le_of_lt hpos)
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hmul
  exact hmul

lemma binom_lower_tail (d : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    ∑ k ∈ (Finset.range (d + 1)).filter (fun k : ℕ => (k : ℝ) ≤ (1 / 2 - ε) * d),
        (Nat.choose d k : ℝ) ≤
      (2 : ℝ) ^ d * Real.exp (-2 * ε ^ 2 * d) := by
  let x : ℝ := 4 * ε
  have hx : 0 ≤ x := by positivity
  let t : ℝ := Real.exp (-x)
  have ht_pos : 0 < t := Real.exp_pos _
  have hstep1 :
      ∑ k ∈ (Finset.range (d + 1)).filter (fun k : ℕ => (k : ℝ) ≤ (1 / 2 - ε) * d),
          (Nat.choose d k : ℝ) ≤
      Real.exp (x * (1 / 2 - ε) * d) *
        ∑ k ∈ Finset.range (d + 1), (Nat.choose d k : ℝ) * t ^ k := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ (Finset.range (d + 1)).filter (fun k : ℕ => (k : ℝ) ≤ (1 / 2 - ε) * d),
            (Nat.choose d k : ℝ)
        ≤ ∑ k ∈ (Finset.range (d + 1)).filter (fun k : ℕ => (k : ℝ) ≤ (1 / 2 - ε) * d),
            Real.exp (x * (1 / 2 - ε) * d) * ((Nat.choose d k : ℝ) * t ^ k) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' : (k : ℝ) ≤ (1 / 2 - ε) * d := (Finset.mem_filter.mp hk).2
          have hpow : t ^ k = Real.exp (-(x * k)) := by
            dsimp only [t]; rw [← Real.exp_nat_mul]; congr 1; ring
          have hexp_ge : 1 ≤ Real.exp (x * (1 / 2 - ε) * d) * t ^ k := by
            rw [hpow, ← Real.exp_add, Real.one_le_exp_iff]
            have : x * ((1 / 2 - ε) * d - k) ≥ 0 := mul_nonneg hx (sub_nonneg.mpr hk')
            linarith
          have hc_nn : (0 : ℝ) ≤ Nat.choose d k := Nat.cast_nonneg _
          have := mul_le_mul_of_nonneg_left hexp_ge hc_nn
          linarith
      _ ≤ ∑ k ∈ Finset.range (d + 1),
            Real.exp (x * (1 / 2 - ε) * d) * ((Nat.choose d k : ℝ) * t ^ k) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
          intro k _ _
          positivity
  have hbinom : ∑ k ∈ Finset.range (d + 1), (Nat.choose d k : ℝ) * t ^ k = (t + 1) ^ d := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  rw [hbinom] at hstep1
  have h1t : t + 1 ≤ 2 * Real.exp (-2 * ε + 2 * ε ^ 2) := by
    have hcosh := cosh_le_exp_half_sq (u := 2 * ε) (by positivity)
    have heq : t + 1 = 2 * Real.exp (-2 * ε) * ((Real.exp (2 * ε) + Real.exp (-(2 * ε))) / 2) := by
      dsimp only [t, x]
      have h1 : Real.exp (-2 * ε) * Real.exp (2 * ε) = 1 := by
        rw [← Real.exp_add]; simp
      have h2 : Real.exp (-2 * ε) * Real.exp (-(2 * ε)) = Real.exp (-(4 * ε)) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    rw [heq]
    calc 2 * Real.exp (-2 * ε) * ((Real.exp (2 * ε) + Real.exp (-(2 * ε))) / 2)
        ≤ 2 * Real.exp (-2 * ε) * Real.exp ((2 * ε) ^ 2 / 2) := by
          exact mul_le_mul_of_nonneg_left hcosh (by positivity)
      _ = 2 * Real.exp (-2 * ε + 2 * ε ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hpow_le : (t + 1) ^ d ≤ (2 * Real.exp (-2 * ε + 2 * ε ^ 2)) ^ d :=
    pow_le_pow_left₀ (by positivity) h1t d
  calc ∑ k ∈ (Finset.range (d + 1)).filter (fun k : ℕ => (k : ℝ) ≤ (1 / 2 - ε) * d),
          (Nat.choose d k : ℝ)
      ≤ Real.exp (x * (1 / 2 - ε) * d) * (t + 1) ^ d := hstep1
    _ ≤ Real.exp (x * (1 / 2 - ε) * d) * (2 * Real.exp (-2 * ε + 2 * ε ^ 2)) ^ d :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = (2 : ℝ) ^ d * Real.exp (-2 * ε ^ 2 * d) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        have : Real.exp (x * (1 / 2 - ε) * d) * ((2 : ℝ) ^ d * Real.exp (d * (-2 * ε + 2 * ε ^ 2))) =
            (2 : ℝ) ^ d * (Real.exp (x * (1 / 2 - ε) * d) * Real.exp (d * (-2 * ε + 2 * ε ^ 2))) := by ring
        rw [this, ← Real.exp_add]
        congr 2; dsimp only [x]; ring

lemma binom_upper_tail (d : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    ∑ k ∈ (Finset.range (d + 1)).filter (fun k : ℕ => (1 / 2 + ε) * d ≤ (k : ℝ)),
        (Nat.choose d k : ℝ) ≤
      (2 : ℝ) ^ d * Real.exp (-2 * ε ^ 2 * d) := by
  have heq :
      ∑ k ∈ (Finset.range (d + 1)).filter (fun k : ℕ => (1 / 2 + ε) * d ≤ (k : ℝ)),
          (Nat.choose d k : ℝ) =
      ∑ k ∈ (Finset.range (d + 1)).filter (fun k : ℕ => (k : ℝ) ≤ (1 / 2 - ε) * d),
          (Nat.choose d k : ℝ) := by
    refine Finset.sum_bij (fun k _ => d - k) ?_ ?_ ?_ ?_
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hr, hge⟩
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rw [Nat.cast_sub hkd]; linarith
    · intro k₁ hk₁ k₂ hk₂ h
      have h1 : k₁ ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk₁).1)
      have h2 : k₂ ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk₂).1)
      omega
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hr, hle⟩
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      refine ⟨d - k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
      rw [Nat.cast_sub hkd]; linarith
    · intro k hk
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
      rw [Nat.choose_symm hkd]
  rw [heq]
  exact binom_lower_tail d ε hε

lemma central_binom_sq_mul_le (m : ℕ) :
    (Nat.choose (2 * m) m) ^ 2 * (2 * m + 1) ≤ (4 ^ m) ^ 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h1 : (k + 1) * Nat.choose (2 * k + 2) (k + 1) =
        2 * (2 * k + 1) * Nat.choose (2 * k) k := by
      have ha : (k + 1) * Nat.choose (2 * k + 2) (k + 1) =
          (2 * k + 2) * Nat.choose (2 * k + 1) k :=
        (mul_comm _ _).trans (Nat.add_one_mul_choose_eq (2 * k + 1) k).symm
      have hb : Nat.choose (2 * k + 1) k = Nat.choose (2 * k + 1) (k + 1) := by
        have := Nat.choose_symm (n := 2 * k + 1) (k := k) (by omega)
        simpa [show 2 * k + 1 - k = k + 1 by omega] using this.symm
      have hc : (k + 1) * Nat.choose (2 * k + 1) (k + 1) =
          (2 * k + 1) * Nat.choose (2 * k) k :=
        (mul_comm _ _).trans (Nat.add_one_mul_choose_eq (2 * k) k).symm
      have h2k2 : 2 * k + 2 = 2 * (k + 1) := by ring
      rw [ha, hb, h2k2, mul_assoc, hc]
      ring
    have hmul : (k + 1) ^ 2 * ((Nat.choose (2 * (k + 1)) (k + 1)) ^ 2 * (2 * (k + 1) + 1)) ≤
        (k + 1) ^ 2 * (4 ^ (k + 1)) ^ 2 := by
      have hsq : (k + 1) ^ 2 * (Nat.choose (2 * (k + 1)) (k + 1)) ^ 2 =
          4 * (2 * k + 1) ^ 2 * (Nat.choose (2 * k) k) ^ 2 := by
        have := congrArg (fun x => x ^ 2) h1
        simpa [show 2 * (k + 1) = 2 * k + 2 by ring, mul_pow] using this
      calc (k + 1) ^ 2 * ((Nat.choose (2 * (k + 1)) (k + 1)) ^ 2 * (2 * (k + 1) + 1))
          = ((k + 1) ^ 2 * (Nat.choose (2 * (k + 1)) (k + 1)) ^ 2) * (2 * k + 3) := by ring
        _ = (4 * (2 * k + 1) ^ 2 * (Nat.choose (2 * k) k) ^ 2) * (2 * k + 3) := by rw [hsq]
        _ = (4 * ((2 * k + 1) * (2 * k + 3))) * ((Nat.choose (2 * k) k) ^ 2 * (2 * k + 1)) := by ring
        _ ≤ (4 * (4 * (k + 1) ^ 2)) * (4 ^ k) ^ 2 := by
            have hq : (2 * k + 1) * (2 * k + 3) ≤ 4 * (k + 1) ^ 2 := by nlinarith
            exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 hq) ih
        _ = (k + 1) ^ 2 * (4 ^ (k + 1)) ^ 2 := by
            rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

lemma central_binom_div_le (m : ℕ) :
    (Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m ≤ 1 / Real.sqrt (2 * m + 1) := by
  have h1 : ((Nat.choose (2 * m) m : ℝ) * Real.sqrt (2 * m + 1)) ^ 2 ≤ ((4 : ℝ) ^ m) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact_mod_cast central_binom_sq_mul_le m
  have h2 : (Nat.choose (2 * m) m : ℝ) * Real.sqrt (2 * m + 1) ≤ (4 : ℝ) ^ m := by
    nlinarith [sq_nonneg ((Nat.choose (2 * m) m : ℝ) * Real.sqrt (2 * m + 1) - (4 : ℝ) ^ m),
      show (0 : ℝ) ≤ (4 : ℝ) ^ m by positivity]
  rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr (by positivity)), one_mul]
  exact h2

/-- Hamming weight of a Boolean vector in `Fin r → Bool`. -/
def wt {r : ℕ} (x : Fin r → Bool) : ℕ :=
  (Finset.univ.filter fun i => x i = true).card

lemma wt_le {r : ℕ} (x : Fin r → Bool) : wt x ≤ r := by
  calc wt x ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_filter_le _ _
    _ = r := by simp

lemma wt_compl {r : ℕ} (x : Fin r → Bool) : wt (fun i => !(x i)) = r - wt x := by
  have hpart : (Finset.univ.filter fun i : Fin r => (!x i) = true).card +
      (Finset.univ.filter fun i : Fin r => x i = true).card = r := by
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin r => (!x i) = true)
        (Finset.univ.filter fun i : Fin r => x i = true) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have hb1 := (Finset.mem_filter.mp h1).2
      have hb2 := (Finset.mem_filter.mp h2).2
      rw [hb2] at hb1; simp at hb1
    have hunion : (Finset.univ.filter fun i : Fin r => (!x i) = true) ∪
        (Finset.univ.filter fun i : Fin r => x i = true) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases x i <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  change (Finset.univ.filter fun i : Fin r => (!x i) = true).card =
    r - (Finset.univ.filter fun i : Fin r => x i = true).card
  omega

lemma card_wt_eq (r k : ℕ) :
    (Finset.univ.filter fun x : Fin r → Bool => wt x = k).card = Nat.choose r k := by
  have h1 : ((Finset.univ : Finset (Fin r)).powersetCard k).card = Nat.choose r k := by
    simp
  rw [← h1]
  refine Finset.card_bij (fun x _ => Finset.univ.filter fun i => x i = true) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
  · intro x₁ _ x₂ _ heq
    funext i
    have hi : i ∈ Finset.univ.filter (fun j => x₁ j = true) ↔
        i ∈ Finset.univ.filter (fun j => x₂ j = true) := by rw [heq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    cases h1 : x₁ i <;> cases h2 : x₂ i <;> simp_all
  · intro s hs
    refine ⟨fun i => decide (i ∈ s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have hfilt : (Finset.univ.filter fun i : Fin r => decide (i ∈ s) = true) = s := by
        ext i; simp
      rw [wt, hfilt, (Finset.mem_powersetCard.mp hs).2]
    · ext i; simp

lemma sum_wt_sq_centered (r : ℕ) :
    ∑ x : Fin r → Bool, ((2 * (wt x : ℤ) - (r : ℤ)) ^ 2) = (r : ℤ) * 2 ^ r := by
  induction r with
  | zero => simp [wt]
  | succ k ih =>
    let e : (Bool × (Fin k → Bool)) ≃ (Fin (k + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun x => (x 0, Fin.tail x)
        left_inv := fun ⟨b, x⟩ => by simp [Fin.tail_cons]
        right_inv := fun x => by simp [Fin.cons_self_tail] }
    have hwt : ∀ (b : Bool) (x : Fin k → Bool),
        wt (Fin.cons b x) = (if b = true then 1 else 0) + wt x := by
      intro b x
      dsimp only [wt]
      rw [Fin.card_filter_univ_succ]
      cases b <;> simp [Fin.cons_zero, Fin.cons_succ, add_comm]
    rw [← Equiv.sum_comp e]
    simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fintype.sum_bool]
    have hstep : ∀ x : Fin k → Bool,
        (2 * (wt (Fin.cons true x) : ℤ) - ((k + 1 : ℕ) : ℤ)) ^ 2 +
          (2 * (wt (Fin.cons false x) : ℤ) - ((k + 1 : ℕ) : ℤ)) ^ 2 =
        2 * (2 * (wt x : ℤ) - (k : ℤ)) ^ 2 + 2 := by
      intro x
      rw [hwt true x, hwt false x]
      simp only [↓reduceIte, Bool.false_eq_true, zero_add]
      push_cast; ring
    rw [← Finset.sum_add_distrib]
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, ih, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast; rw [pow_succ]; ring

lemma card_wt_centered_ge (r K : ℕ) (hK : 0 < K) :
    ((Finset.univ.filter fun x : Fin r → Bool =>
        (2 * K : ℤ) ≤ |2 * (wt x : ℤ) - (r : ℤ)|).card : ℝ) ≤
      (r : ℝ) / (4 * (K : ℝ) ^ 2) * (2 : ℝ) ^ r := by
  have hsum_le :
      ((Finset.univ.filter fun x : Fin r → Bool =>
          (2 * K : ℤ) ≤ |2 * (wt x : ℤ) - (r : ℤ)|).card : ℤ) * (4 * (K : ℤ) ^ 2) ≤
      (r : ℤ) * 2 ^ r := by
    rw [← sum_wt_sq_centered r]
    calc ((Finset.univ.filter fun x : Fin r → Bool =>
              (2 * K : ℤ) ≤ |2 * (wt x : ℤ) - (r : ℤ)|).card : ℤ) * (4 * (K : ℤ) ^ 2)
        = ∑ _x ∈ Finset.univ.filter (fun x : Fin r → Bool =>
              (2 * K : ℤ) ≤ |2 * (wt x : ℤ) - (r : ℤ)|), (4 * (K : ℤ) ^ 2) := by
            simp [Finset.sum_const]
      _ ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin r → Bool =>
              (2 * K : ℤ) ≤ |2 * (wt x : ℤ) - (r : ℤ)|), (2 * (wt x : ℤ) - (r : ℤ)) ^ 2 := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hge := (Finset.mem_filter.mp hx).2
            have hsq : (2 * (K : ℤ)) ^ 2 ≤ |2 * (wt x : ℤ) - (r : ℤ)| ^ 2 :=
              pow_le_pow_left₀ (by positivity) hge 2
            rw [sq_abs] at hsq
            linarith
      _ ≤ ∑ x : Fin r → Bool, (2 * (wt x : ℤ) - (r : ℤ)) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg _
  have hreal : ((Finset.univ.filter fun x : Fin r → Bool =>
        (2 * K : ℤ) ≤ |2 * (wt x : ℤ) - (r : ℤ)|).card : ℝ) * (4 * (K : ℝ) ^ 2) ≤
      (r : ℝ) * (2 : ℝ) ^ r := by
    exact_mod_cast hsum_le
  have h4K : (0 : ℝ) < 4 * (K : ℝ) ^ 2 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ h4K]
  exact hreal

/-- Product-space MGF identity for hit counts in a subset `S ⊆ α`. -/
lemma sum_pow_hit_count {α : Type*} [Fintype α] [DecidableEq α]
    (m : ℕ) (S : Finset α) (t : ℝ) :
    ∑ g : Fin m → α, t ^ (Finset.univ.filter fun j : Fin m => g j ∈ S).card =
      ((S.card : ℝ) * t + ((Fintype.card α - S.card : ℕ) : ℝ)) ^ m := by
  have hterm : ∀ g : Fin m → α,
      t ^ (Finset.univ.filter fun j : Fin m => g j ∈ S).card =
        ∏ j : Fin m, (if g j ∈ S then t else 1) := by
    intro g
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (a : α) => if a ∈ S then t else (1 : ℝ))]
  have hinner : ∑ a : α, (if a ∈ S then t else (1 : ℝ)) =
      (S.card : ℝ) * t + ((Fintype.card α - S.card : ℕ) : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have h1 : (Finset.univ.filter fun a : α => a ∈ S) = S := by ext a; simp
    have h2 : (Finset.univ.filter fun a : α => a ∉ S).card = Fintype.card α - S.card := by
      have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
        (p := fun a => a ∈ S)
      rw [h1, Finset.card_univ] at hcard
      omega
    rw [h1, h2]
  simp [hinner]

/-- Exponential lower-tail bound for independent uniform samples hitting `S` (`|S|/|α| ≥ 0.499`). -/
lemma bernoulli_lower_tail {α : Type*} [Fintype α] [DecidableEq α]
    (hcard_pos : 0 < Fintype.card α) (m : ℕ) (S : Finset α)
    (hp : (499 / 1000 : ℝ) * Fintype.card α ≤ S.card) :
    ((Finset.univ.filter fun g : Fin m → α =>
        ((Finset.univ.filter fun j : Fin m => g j ∈ S).card : ℝ) ≤ (491 / 1000 : ℝ) * m).card : ℝ) ≤
      (Fintype.card α : ℝ) ^ m * Real.exp (-(4 / 100000 : ℝ) * m) := by
  let u : ℝ := 1 / 100
  let t : ℝ := Real.exp (-u)
  have ht_pos : 0 < t := Real.exp_pos _
  have hmarkov :
      ((Finset.univ.filter fun g : Fin m → α =>
          ((Finset.univ.filter fun j : Fin m => g j ∈ S).card : ℝ) ≤ (491 / 1000 : ℝ) * m).card : ℝ) ≤
      Real.exp (u * (491 / 1000 : ℝ) * m) *
        ∑ g : Fin m → α, t ^ (Finset.univ.filter fun j : Fin m => g j ∈ S).card := by
    rw [Finset.mul_sum]
    calc ((Finset.univ.filter fun g : Fin m → α =>
            ((Finset.univ.filter fun j : Fin m => g j ∈ S).card : ℝ) ≤ (491 / 1000 : ℝ) * m).card : ℝ)
        = ∑ _g ∈ Finset.univ.filter (fun g : Fin m → α =>
            ((Finset.univ.filter fun j : Fin m => g j ∈ S).card : ℝ) ≤ (491 / 1000 : ℝ) * m), (1 : ℝ) := by
          simp
      _ ≤ ∑ g ∈ Finset.univ.filter (fun g : Fin m → α =>
            ((Finset.univ.filter fun j : Fin m => g j ∈ S).card : ℝ) ≤ (491 / 1000 : ℝ) * m),
            Real.exp (u * (491 / 1000 : ℝ) * m) *
              t ^ (Finset.univ.filter fun j : Fin m => g j ∈ S).card := by
          refine Finset.sum_le_sum fun g hg => ?_
          have hle := (Finset.mem_filter.mp hg).2
          have hpow : t ^ (Finset.univ.filter fun j : Fin m => g j ∈ S).card =
              Real.exp (-(u * (Finset.univ.filter fun j : Fin m => g j ∈ S).card)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          rw [hpow, ← Real.exp_add, Real.one_le_exp_iff]
          dsimp only [u]; linarith
      _ ≤ ∑ g : Fin m → α,
            Real.exp (u * (491 / 1000 : ℝ) * m) *
              t ^ (Finset.univ.filter fun j : Fin m => g j ∈ S).card :=
          Finset.sum_le_univ_sum_of_nonneg fun g => by positivity
  rw [sum_pow_hit_count] at hmarkov
  have hN : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr hcard_pos
  let p : ℝ := (S.card : ℝ) / Fintype.card α
  have hp_ge : (499 / 1000 : ℝ) ≤ p := by
    dsimp only [p]; rw [le_div_iff₀ hN]; exact hp
  have hp_le : p ≤ 1 := by
    dsimp only [p]; rw [div_le_one hN]
    exact_mod_cast Finset.card_le_univ S
  have hS_le : S.card ≤ Fintype.card α := Finset.card_le_univ S
  have hbase : (S.card : ℝ) * t + ((Fintype.card α - S.card : ℕ) : ℝ) ≤
      (Fintype.card α : ℝ) * Real.exp (-p * u + p * u ^ 2 / 2) := by
    rw [Nat.cast_sub hS_le]
    have hfac : (S.card : ℝ) * t + ((Fintype.card α : ℝ) - S.card) =
        (Fintype.card α : ℝ) * (p * t + (1 - p)) := by
      dsimp only [p]; field_simp [ne_of_gt hN]
    rw [hfac]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hN)
    have ht_le : t ≤ 1 - u + u ^ 2 / 2 := exp_neg_le_one_sub_add_half_sq (by norm_num [u])
    have hp0 : 0 ≤ p := by linarith
    calc p * t + (1 - p) ≤ p * (1 - u + u ^ 2 / 2) + (1 - p) := by
            linarith [mul_le_mul_of_nonneg_left ht_le hp0]
      _ = (-p * u + p * u ^ 2 / 2) + 1 := by ring
      _ ≤ Real.exp (-p * u + p * u ^ 2 / 2) := Real.add_one_le_exp _
  have hpow_le : ((S.card : ℝ) * t + ((Fintype.card α - S.card : ℕ) : ℝ)) ^ m ≤
      ((Fintype.card α : ℝ) * Real.exp (-p * u + p * u ^ 2 / 2)) ^ m :=
    pow_le_pow_left₀ (by positivity) hbase m
  calc ((Finset.univ.filter fun g : Fin m → α =>
          ((Finset.univ.filter fun j : Fin m => g j ∈ S).card : ℝ) ≤ (491 / 1000 : ℝ) * m).card : ℝ)
      ≤ Real.exp (u * (491 / 1000 : ℝ) * m) *
          ((Fintype.card α : ℝ) * Real.exp (-p * u + p * u ^ 2 / 2)) ^ m :=
        le_trans hmarkov (mul_le_mul_of_nonneg_left hpow_le (by positivity))
    _ = (Fintype.card α : ℝ) ^ m *
          Real.exp ((u * (491 / 1000 : ℝ) + (-p * u + p * u ^ 2 / 2)) * m) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        have : Real.exp (u * (491 / 1000 : ℝ) * m) *
            ((Fintype.card α : ℝ) ^ m * Real.exp (m * (-p * u + p * u ^ 2 / 2))) =
            (Fintype.card α : ℝ) ^ m *
            (Real.exp (u * (491 / 1000 : ℝ) * m) * Real.exp (m * (-p * u + p * u ^ 2 / 2))) := by ring
        rw [this, ← Real.exp_add]; congr 2; ring
    _ ≤ (Fintype.card α : ℝ) ^ m * Real.exp (-(4 / 100000 : ℝ) * m) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hcoef : u * (491 / 1000 : ℝ) + (-p * u + p * u ^ 2 / 2) ≤ -(4 / 100000 : ℝ) := by
          dsimp only [u]; nlinarith
        nlinarith [Nat.cast_nonneg (α := ℝ) m]

/-- Exponential upper-tail bound for independent uniform samples hitting `S` (`|S|/|α| ≤ 0.255`). -/
lemma bernoulli_upper_tail {α : Type*} [Fintype α] [DecidableEq α]
    (hcard_pos : 0 < Fintype.card α) (m : ℕ) (S : Finset α)
    (hp : (S.card : ℝ) ≤ (255 / 1000 : ℝ) * Fintype.card α) :
    ((Finset.univ.filter fun g : Fin m → α =>
        (26 / 100 : ℝ) * m ≤ (Finset.univ.filter fun j : Fin m => g j ∈ S).card).card : ℝ) ≤
      (Fintype.card α : ℝ) ^ m * Real.exp (-(2 / 100000 : ℝ) * m) := by
  let u : ℝ := 1 / 100
  let t : ℝ := Real.exp u
  have ht_pos : 0 < t := Real.exp_pos _
  have hmarkov :
      ((Finset.univ.filter fun g : Fin m → α =>
          (26 / 100 : ℝ) * m ≤ (Finset.univ.filter fun j : Fin m => g j ∈ S).card).card : ℝ) ≤
      Real.exp (-(u * (26 / 100 : ℝ) * m)) *
        ∑ g : Fin m → α, t ^ (Finset.univ.filter fun j : Fin m => g j ∈ S).card := by
    rw [Finset.mul_sum]
    calc ((Finset.univ.filter fun g : Fin m → α =>
            (26 / 100 : ℝ) * m ≤ (Finset.univ.filter fun j : Fin m => g j ∈ S).card).card : ℝ)
        = ∑ _g ∈ Finset.univ.filter (fun g : Fin m → α =>
            (26 / 100 : ℝ) * m ≤ (Finset.univ.filter fun j : Fin m => g j ∈ S).card), (1 : ℝ) := by
          simp
      _ ≤ ∑ g ∈ Finset.univ.filter (fun g : Fin m → α =>
            (26 / 100 : ℝ) * m ≤ (Finset.univ.filter fun j : Fin m => g j ∈ S).card),
            Real.exp (-(u * (26 / 100 : ℝ) * m)) *
              t ^ (Finset.univ.filter fun j : Fin m => g j ∈ S).card := by
          refine Finset.sum_le_sum fun g hg => ?_
          have hge := (Finset.mem_filter.mp hg).2
          have hpow : t ^ (Finset.univ.filter fun j : Fin m => g j ∈ S).card =
              Real.exp (u * (Finset.univ.filter fun j : Fin m => g j ∈ S).card) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          rw [hpow, ← Real.exp_add, Real.one_le_exp_iff]
          dsimp only [u]; linarith
      _ ≤ ∑ g : Fin m → α,
            Real.exp (-(u * (26 / 100 : ℝ) * m)) *
              t ^ (Finset.univ.filter fun j : Fin m => g j ∈ S).card :=
          Finset.sum_le_univ_sum_of_nonneg fun g => by positivity
  rw [sum_pow_hit_count] at hmarkov
  have hN : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr hcard_pos
  let p : ℝ := (S.card : ℝ) / Fintype.card α
  have hp_le : p ≤ (255 / 1000 : ℝ) := by
    dsimp only [p]; rw [div_le_iff₀ hN]; exact hp
  have hp_nn : 0 ≤ p := by positivity
  have hS_le : S.card ≤ Fintype.card α := Finset.card_le_univ S
  have ht_le : t ≤ 100 / 99 := by
    have h1 : (99 / 100 : ℝ) ≤ Real.exp (-u) := by
      have := Real.add_one_le_exp (-u)
      dsimp only [u] at this ⊢; linarith
    have h2 : Real.exp u = (Real.exp (-u))⁻¹ := by rw [Real.exp_neg, inv_inv]
    rw [show t = Real.exp u from rfl, h2]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 99 / 100) h1
    norm_num at this ⊢; exact this
  have hbase : (S.card : ℝ) * t + ((Fintype.card α - S.card : ℕ) : ℝ) ≤
      (Fintype.card α : ℝ) * Real.exp (p / 99) := by
    rw [Nat.cast_sub hS_le]
    have hfac : (S.card : ℝ) * t + ((Fintype.card α : ℝ) - S.card) =
        (Fintype.card α : ℝ) * (p * t + (1 - p)) := by
      dsimp only [p]; field_simp [ne_of_gt hN]
    rw [hfac]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hN)
    calc p * t + (1 - p) ≤ p * (100 / 99 : ℝ) + (1 - p) := by
            linarith [mul_le_mul_of_nonneg_left ht_le hp_nn]
      _ = p / 99 + 1 := by ring
      _ ≤ Real.exp (p / 99) := Real.add_one_le_exp _
  have hpow_le : ((S.card : ℝ) * t + ((Fintype.card α - S.card : ℕ) : ℝ)) ^ m ≤
      ((Fintype.card α : ℝ) * Real.exp (p / 99)) ^ m :=
    pow_le_pow_left₀ (by positivity) hbase m
  calc ((Finset.univ.filter fun g : Fin m → α =>
          (26 / 100 : ℝ) * m ≤ (Finset.univ.filter fun j : Fin m => g j ∈ S).card).card : ℝ)
      ≤ Real.exp (-(u * (26 / 100 : ℝ) * m)) *
          ((Fintype.card α : ℝ) * Real.exp (p / 99)) ^ m :=
        le_trans hmarkov (mul_le_mul_of_nonneg_left hpow_le (by positivity))
    _ = (Fintype.card α : ℝ) ^ m *
          Real.exp ((-(u * (26 / 100 : ℝ)) + p / 99) * m) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        have : Real.exp (-(u * (26 / 100 : ℝ) * m)) *
            ((Fintype.card α : ℝ) ^ m * Real.exp (m * (p / 99))) =
            (Fintype.card α : ℝ) ^ m *
            (Real.exp (-(u * (26 / 100 : ℝ) * m)) * Real.exp (m * (p / 99))) := by ring
        rw [this, ← Real.exp_add]; congr 2; ring
    _ ≤ (Fintype.card α : ℝ) ^ m * Real.exp (-(2 / 100000 : ℝ) * m) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hcoef : -(u * (26 / 100 : ℝ)) + p / 99 ≤ -(2 / 100000 : ℝ) := by
          dsimp only [u]; linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) m]

/-! ## Section 2: Degree and Codegree Counts on `Vertex d` at `(α, β) = (1, 1/2)` -/

def AdjHalf {d : ℕ} (v w : Vertex d) : Prop :=
  0 < hammingDist v w ∧ 2 * hammingDist v w < d

instance instDecidableAdjHalf {d : ℕ} (v w : Vertex d) : Decidable (AdjHalf v w) := by
  unfold AdjHalf; infer_instance

lemma adj_one_half_iff {d : ℕ} (v w : Vertex d) :
    Adj 1 (1 / 2) v w ↔ AdjHalf v w := by
  unfold Adj AdjHalf
  rw [Real.rpow_one]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have : (2 * hammingDist v w : ℝ) < (d : ℝ) := by linarith
    exact_mod_cast this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have : (2 * hammingDist v w : ℝ) < (d : ℝ) := by exact_mod_cast h2
    linarith

lemma hammingDist_eq_wt_xor {d : ℕ} (u v : Vertex d) :
    hammingDist u v = wt (fun i => xor (u i) (v i)) := by
  unfold hammingDist wt
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases u i <;> cases v i <;> decide

/-- Number of vertices `u` with `hammingDist v u = k` equals `Nat.choose d k`. -/
lemma card_hammingDist_eq {d : ℕ} (v : Vertex d) (k : ℕ) :
    (Finset.univ.filter fun u : Vertex d => hammingDist v u = k).card = Nat.choose d k := by
  rw [← card_wt_eq d k]
  refine Finset.card_bij (fun u _ => fun i => xor (u i) (v i)) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter] at hu ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← hammingDist_eq_wt_xor, hammingDist_comm]
    exact hu.2
  · intro u₁ _ u₂ _ h
    funext i
    have hi := congrFun h i
    cases h1 : u₁ i <;> cases h2 : u₂ i <;> cases hv : v i <;> simp_all
  · intro x hx
    refine ⟨fun i => xor (x i) (v i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [hammingDist_comm, hammingDist_eq_wt_xor]
      have hxx : (fun i => xor (xor (x i) (v i)) (v i)) = x := by
        funext i; cases x i <;> cases v i <;> decide
      rw [hxx]
      exact (Finset.mem_filter.mp hx).2
    · funext i; dsimp only; cases x i <;> cases v i <;> decide

lemma card_hammingDist_le_tail {d : ℕ} (v : Vertex d) (ε : ℝ) (hε : 0 ≤ ε) :
    ((Finset.univ.filter fun u : Vertex d =>
        (hammingDist v u : ℝ) ≤ (1 / 2 - ε) * d).card : ℝ) ≤
      (2 : ℝ) ^ d * Real.exp (-2 * ε ^ 2 * d) := by
  have hpart :
      (Finset.univ.filter fun u : Vertex d =>
        (hammingDist v u : ℝ) ≤ (1 / 2 - ε) * d).card =
      ∑ k ∈ (Finset.range (d + 1)).filter (fun k : ℕ => (k : ℝ) ≤ (1 / 2 - ε) * d),
        Nat.choose d k := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun u => hammingDist v u)
      (t := (Finset.range (d + 1)).filter (fun k : ℕ => (k : ℝ) ≤ (1 / 2 - ε) * d))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [← card_hammingDist_eq v k]
      congr 1; ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hkle := (Finset.mem_filter.mp hk).2
      constructor
      · intro ⟨_, heq⟩; exact heq
      · intro heq; exact ⟨by rw [heq]; exact hkle, heq⟩
    · intro u hu
      have hle := (Finset.mem_filter.mp hu).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hle⟩
      have hbd : hammingDist v u ≤ d := by
        simpa using hammingDist_le_card_fintype (x := v) (y := u)
      dsimp only; omega
  rw [hpart, Nat.cast_sum]
  exact binom_lower_tail d ε hε

lemma card_hammingDist_ge_tail {d : ℕ} (v : Vertex d) (ε : ℝ) (hε : 0 ≤ ε) :
    ((Finset.univ.filter fun u : Vertex d =>
        (1 / 2 + ε) * d ≤ (hammingDist v u : ℝ)).card : ℝ) ≤
      (2 : ℝ) ^ d * Real.exp (-2 * ε ^ 2 * d) := by
  have hpart :
      (Finset.univ.filter fun u : Vertex d =>
        (1 / 2 + ε) * d ≤ (hammingDist v u : ℝ)).card =
      ∑ k ∈ (Finset.range (d + 1)).filter (fun k : ℕ => (1 / 2 + ε) * d ≤ (k : ℝ)),
        Nat.choose d k := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun u => hammingDist v u)
      (t := (Finset.range (d + 1)).filter (fun k : ℕ => (1 / 2 + ε) * d ≤ (k : ℝ)))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [← card_hammingDist_eq v k]
      congr 1; ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hkge := (Finset.mem_filter.mp hk).2
      constructor
      · intro ⟨_, heq⟩; exact heq
      · intro heq; exact ⟨by rw [heq]; exact hkge, heq⟩
    · intro u hu
      have hge := (Finset.mem_filter.mp hu).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hge⟩
      have hbd : hammingDist v u ≤ d := by
        simpa using hammingDist_le_card_fintype (x := v) (y := u)
      dsimp only; omega
  rw [hpart, Nat.cast_sum]
  exact binom_upper_tail d ε hε

/-- Lower bound on the neighborhood fraction at `(1, 1/2)`: `|N(v)| ≥ 0.499 * 2^d` for `d ≥ 10^7`. -/
lemma deg_card_lower {d : ℕ} (hd : 10000000 ≤ d) (v : Vertex d) :
    (499 / 1000 : ℝ) * (Fintype.card (Vertex d) : ℝ) ≤
      ((Finset.univ.filter fun u : Vertex d => AdjHalf v u).card : ℝ) := by
  have hcardV : Fintype.card (Vertex d) = 2 ^ d := by simp
  rw [hcardV]
  have hlt : (Finset.univ.filter fun u : Vertex d => 2 * hammingDist v u < d).card =
      (Finset.univ.filter fun u : Vertex d => AdjHalf v u).card + 1 := by
    have h1 : (Finset.univ.filter fun u : Vertex d => 2 * hammingDist v u < d) =
        insert v (Finset.univ.filter fun u : Vertex d => AdjHalf v u) := by
      ext u
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      unfold AdjHalf
      constructor
      · intro h
        by_cases huv : u = v
        · exact Or.inl huv
        · exact Or.inr ⟨hammingDist_pos.mpr (Ne.symm huv), h⟩
      · rintro (rfl | ⟨_, h⟩)
        · simp; omega
        · exact h
    have hnot : v ∉ Finset.univ.filter (fun u : Vertex d => AdjHalf v u) := by
      simp [AdjHalf]
    rw [h1, Finset.card_insert_of_notMem hnot]
  have hgt_eq : (Finset.univ.filter fun u : Vertex d => d < 2 * hammingDist v u).card =
      (Finset.univ.filter fun u : Vertex d => 2 * hammingDist v u < d).card := by
    refine Finset.card_bij (fun u _ => fun i => !(u i)) ?_ ?_ ?_
    · intro u hu
      have hlt' := (Finset.mem_filter.mp hu).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hdist : hammingDist v (fun i => !(u i)) = d - hammingDist v u := by
        rw [hammingDist_comm, hammingDist_eq_wt_xor, hammingDist_comm, hammingDist_eq_wt_xor]
        have hfun : (fun i => xor (!(u i)) (v i)) = fun i => !(xor (u i) (v i)) := by
          funext i; cases u i <;> cases v i <;> decide
        rw [hfun, wt_compl]
      have hle : hammingDist v u ≤ d := by
        simpa using hammingDist_le_card_fintype (x := v) (y := u)
      rw [hdist]; omega
    · intro u₁ _ u₂ _ h
      funext i
      have hi := congrFun h i
      cases h1 : u₁ i <;> cases h2 : u₂ i <;> simp_all
    · intro u hu
      refine ⟨fun i => !(u i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hgt' := (Finset.mem_filter.mp hu).2
        have hdist : hammingDist v (fun i => !(u i)) = d - hammingDist v u := by
          rw [hammingDist_comm, hammingDist_eq_wt_xor, hammingDist_comm, hammingDist_eq_wt_xor]
          have hfun : (fun i => xor (!(u i)) (v i)) = fun i => !(xor (u i) (v i)) := by
            funext i; cases u i <;> cases v i <;> decide
          rw [hfun, wt_compl]
        have hle : hammingDist v u ≤ d := by
          simpa using hammingDist_le_card_fintype (x := v) (y := u)
        rw [hdist]; omega
      · funext i; dsimp only; cases u i <;> decide
  have hsum_all :
      (Finset.univ.filter fun u : Vertex d => 2 * hammingDist v u < d).card +
      (Finset.univ.filter fun u : Vertex d => 2 * hammingDist v u = d).card +
      (Finset.univ.filter fun u : Vertex d => d < 2 * hammingDist v u).card = 2 ^ d := by
    let S1 := Finset.univ.filter fun u : Vertex d => 2 * hammingDist v u < d
    let S2 := Finset.univ.filter fun u : Vertex d => 2 * hammingDist v u = d
    let S3 := Finset.univ.filter fun u : Vertex d => d < 2 * hammingDist v u
    have hd12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro u h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hd123 : Disjoint (S1 ∪ S2) S3 := by
      rw [Finset.disjoint_left]; intro u h1 h2
      have h3 := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h | h
      · have := (Finset.mem_filter.mp h).2; omega
      · have := (Finset.mem_filter.mp h).2; omega
    have hunion : (S1 ∪ S2) ∪ S3 = Finset.univ := by
      ext u; simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      omega
    rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd123, hunion,
      Finset.card_univ, hcardV]
  have heq_le : ((Finset.univ.filter fun u : Vertex d => 2 * hammingDist v u = d).card : ℝ) ≤
      (2 : ℝ) ^ d / 1000 := by
    by_cases hev : 2 ∣ d
    · rcases hev with ⟨m, rfl⟩
      have hfilt : (Finset.univ.filter fun u : Vertex (2 * m) => 2 * hammingDist v u = 2 * m) =
          Finset.univ.filter (fun u : Vertex (2 * m) => hammingDist v u = m) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hfilt, card_hammingDist_eq]
      have hcb := central_binom_div_le m
      have h4m : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by
        rw [pow_mul]; norm_num
      rw [h4m] at hcb
      have hsqrt : (1000 : ℝ) ≤ Real.sqrt (2 * m + 1) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        have : (10000000 : ℝ) ≤ 2 * m := by exact_mod_cast hd
        linarith
      have hdiv : (Nat.choose (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m) ≤ 1 / 1000 := by
        calc (Nat.choose (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m)
            ≤ 1 / Real.sqrt (2 * m + 1) := hcb
          _ ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num) hsqrt
      rw [div_le_iff₀ (by positivity)] at hdiv
      linarith
    · have hfilt : (Finset.univ.filter fun u : Vertex d => 2 * hammingDist v u = d) = ∅ := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro h; exact hev ⟨hammingDist v u, h.symm⟩
      rw [hfilt, Finset.card_empty, Nat.cast_zero]
      positivity
  have h2d_big : (10000 : ℝ) ≤ (2 : ℝ) ^ d := by
    have h14 : (10000 : ℝ) ≤ (2 : ℝ) ^ 14 := by norm_num
    have hpow : (2 : ℝ) ^ 14 ≤ (2 : ℝ) ^ d :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hsum_real : 2 * (((Finset.univ.filter fun u : Vertex d => AdjHalf v u).card : ℝ) + 1) +
      ((Finset.univ.filter fun u : Vertex d => 2 * hammingDist v u = d).card : ℝ) = (2 : ℝ) ^ d := by
    have : 2 * ((Finset.univ.filter fun u : Vertex d => AdjHalf v u).card + 1) +
        (Finset.univ.filter fun u : Vertex d => 2 * hammingDist v u = d).card = 2 ^ d := by
      omega
    exact_mod_cast this
  push_cast at *
  linarith

/-- Exact 4-fold disjoint symmetry bound on `(Fin m → Bool) × (Fin m → Bool)`:
at most `1/4` of all pairs satisfy `wt x + wt y < m ∧ wt x + (m - wt y) < m`. -/
lemma four_fold_symmetry_bound (m : ℕ) :
    4 * (Finset.univ.filter fun p : (Fin m → Bool) × (Fin m → Bool) =>
        wt p.1 + wt p.2 < m ∧ wt p.1 + (m - wt p.2) < m).card ≤ 4 ^ m := by
  let R1 := Finset.univ.filter fun p : (Fin m → Bool) × (Fin m → Bool) =>
    wt p.1 < wt p.2 ∧ wt p.1 + wt p.2 < m
  let R2 := Finset.univ.filter fun p : (Fin m → Bool) × (Fin m → Bool) =>
    wt p.2 < wt p.1 ∧ m < wt p.1 + wt p.2
  let R3 := Finset.univ.filter fun p : (Fin m → Bool) × (Fin m → Bool) =>
    wt p.2 < wt p.1 ∧ wt p.1 + wt p.2 < m
  let R4 := Finset.univ.filter fun p : (Fin m → Bool) × (Fin m → Bool) =>
    wt p.1 < wt p.2 ∧ m < wt p.1 + wt p.2
  have hR1_eq : (Finset.univ.filter fun p : (Fin m → Bool) × (Fin m → Bool) =>
      wt p.1 + wt p.2 < m ∧ wt p.1 + (m - wt p.2) < m) = R1 := by
    ext p
    simp only [R1, Finset.mem_filter, Finset.mem_univ, true_and]
    have h2 : wt p.2 ≤ m := wt_le p.2
    omega
  rw [hR1_eq]
  have hc2 : R1.card = R2.card := by
    refine Finset.card_bij (fun p _ => (fun i => !(p.1 i), p.2)) ?_ ?_ ?_
    · intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only
      rw [wt_compl]
      have := wt_le p.1
      omega
    · intro p₁ _ p₂ _ h
      have h2 : p₁.2 = p₂.2 := (Prod.mk.inj h).2
      refine Prod.ext ?_ h2
      funext i
      have hi := congrFun (Prod.mk.inj h).1 i
      cases h1 : p₁.1 i <;> cases h2' : p₂.1 i <;> simp_all
    · intro q hq
      rcases (Finset.mem_filter.mp hq).2 with ⟨h1, h2⟩
      refine ⟨(fun i => !(q.1 i), q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · dsimp only; rw [wt_compl]; have := wt_le q.1; omega
      · refine Prod.ext (funext fun i => by dsimp only; cases q.1 i <;> decide) rfl
  have hc3 : R1.card = R3.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, by dsimp only; omega⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      rcases (Finset.mem_filter.mp hq).2 with ⟨h1, h2⟩
      exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, by dsimp only; omega⟩, rfl⟩
  have hc4 : R1.card = R4.card := by
    refine Finset.card_bij (fun p _ => (p.2, fun i => !(p.1 i))) ?_ ?_ ?_
    · intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only; rw [wt_compl]; have := wt_le p.1; omega
    · intro p₁ _ p₂ _ h
      have h2 : p₁.2 = p₂.2 := congrArg (fun p : (Fin m → Bool) × (Fin m → Bool) => p.1) h
      refine Prod.ext ?_ h2
      funext i
      have hi := congrFun (congrArg (fun p : (Fin m → Bool) × (Fin m → Bool) => p.2) h) i
      cases h1 : p₁.1 i <;> cases h2' : p₂.1 i <;> simp_all
    · intro q hq
      rcases (Finset.mem_filter.mp hq).2 with ⟨h1, h2⟩
      refine ⟨(fun i => !(q.2 i), q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · dsimp only; rw [wt_compl]; have := wt_le q.2; omega
      · refine Prod.ext rfl (funext fun i => by dsimp only; cases q.2 i <;> decide)
  have hd12 : Disjoint R1 R2 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
  have hd34 : Disjoint R3 R4 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
  have hd1234 : Disjoint (R1 ∪ R2) (R3 ∪ R4) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    rcases Finset.mem_union.mp h1 with h1 | h1 <;>
    rcases Finset.mem_union.mp h2 with h2 | h2
    · have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
    · have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
    · have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
    · have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
  have htot : ((R1 ∪ R2) ∪ (R3 ∪ R4)).card ≤ 4 ^ m := by
    calc ((R1 ∪ R2) ∪ (R3 ∪ R4)).card
        ≤ (Finset.univ : Finset ((Fin m → Bool) × (Fin m → Bool))).card := Finset.card_le_univ _
      _ = 2 ^ m * 2 ^ m := by simp
      _ = 4 ^ m := by rw [← mul_pow]; norm_num
  rw [Finset.card_union_of_disjoint hd1234, Finset.card_union_of_disjoint hd12,
    Finset.card_union_of_disjoint hd34, ← hc2, ← hc3, ← hc4] at htot
  omega

/-- Number of pairs `(x, y)` in `(Fin m → Bool)²` with `m ≤ wt x + wt y < m + K` is at most
`K * Nat.choose (2 * m) m`. -/
lemma card_sum_wt_band (m K : ℕ) :
    (Finset.univ.filter fun p : (Fin m → Bool) × (Fin m → Bool) =>
        m ≤ wt p.1 + wt p.2 ∧ wt p.1 + wt p.2 < m + K).card ≤
      K * Nat.choose (2 * m) m := by
  let e : (Fin m → Bool) × (Fin m → Bool) ≃ (Fin (2 * m) → Bool) :=
    (Equiv.sumArrowEquivProdArrow (Fin m) (Fin m) Bool).symm.trans
      (Equiv.arrowCongr (finSumFinEquiv.trans (finCongr (by omega))) (Equiv.refl Bool))
  have hwt_e : ∀ p : (Fin m → Bool) × (Fin m → Bool), wt (e p) = wt p.1 + wt p.2 := by
    intro p
    dsimp only [wt, e]
    let f : Fin m ⊕ Fin m ≃ Fin (2 * m) := finSumFinEquiv.trans (finCongr (by omega))
    have hbij : (Finset.univ.filter fun i : Fin (2 * m) =>
        (Sum.elim p.1 p.2 (f.symm i)) = true).card =
        (Finset.univ.filter fun s : Fin m ⊕ Fin m => Sum.elim p.1 p.2 s = true).card := by
      refine Finset.card_bij (fun i _ => f.symm i) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ h; exact f.symm.injective h
      · intro s hs
        refine ⟨f s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        simpa using (Finset.mem_filter.mp hs).2
    change (Finset.univ.filter fun i : Fin (2 * m) =>
        (Sum.elim p.1 p.2 (f.symm i)) = true).card = _
    rw [hbij]
    have hsplit : (Finset.univ.filter fun s : Fin m ⊕ Fin m => Sum.elim p.1 p.2 s = true) =
        ((Finset.univ.filter fun i : Fin m => p.1 i = true).map ⟨Sum.inl, Sum.inl_injective⟩) ∪
        ((Finset.univ.filter fun i : Fin m => p.2 i = true).map ⟨Sum.inr, Sum.inr_injective⟩) := by
      ext s
      cases s with
      | inl i => simp
      | inr j => simp
    have hdisj : Disjoint
        ((Finset.univ.filter fun i : Fin m => p.1 i = true).map ⟨Sum.inl, Sum.inl_injective⟩)
        ((Finset.univ.filter fun i : Fin m => p.2 i = true).map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]; intro s h1 h2
      rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp h2 with ⟨_, _, h⟩
      exact Sum.inl_ne_inr h.symm
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  have hcard_eq :
      (Finset.univ.filter fun p : (Fin m → Bool) × (Fin m → Bool) =>
        m ≤ wt p.1 + wt p.2 ∧ wt p.1 + wt p.2 < m + K).card =
      (Finset.univ.filter fun z : Fin (2 * m) → Bool =>
        m ≤ wt z ∧ wt z < m + K).card := by
    refine Finset.card_bij (fun p _ => e p) ?_ ?_ ?_
    · intro p hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hwt_e]; exact (Finset.mem_filter.mp hp).2
    · intro p₁ _ p₂ _ h; exact e.injective h
    · intro z hz
      refine ⟨e.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply z⟩
      have := hwt_e (e.symm z)
      rw [e.apply_symm_apply] at this
      rw [← this]; exact (Finset.mem_filter.mp hz).2
  rw [hcard_eq]
  rw [Finset.card_eq_sum_card_fiberwise (f := wt) (t := Finset.Ico m (m + K))]
  · calc ∑ j ∈ Finset.Ico m (m + K),
            ((Finset.univ.filter fun z : Fin (2 * m) → Bool => m ≤ wt z ∧ wt z < m + K).filter
              fun z => wt z = j).card
        ≤ ∑ j ∈ Finset.Ico m (m + K), Nat.choose (2 * m) m := by
          refine Finset.sum_le_sum fun j _ => ?_
          calc ((Finset.univ.filter fun z : Fin (2 * m) → Bool => m ≤ wt z ∧ wt z < m + K).filter
                  fun z => wt z = j).card
              ≤ (Finset.univ.filter fun z : Fin (2 * m) → Bool => wt z = j).card := by
                refine Finset.card_le_card fun z hz => ?_
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
            _ = Nat.choose (2 * m) j := card_wt_eq (2 * m) j
            _ ≤ Nat.choose (2 * m) m := by
                simpa [show 2 * m / 2 = m by omega] using Nat.choose_le_middle j (2 * m)
      _ = K * Nat.choose (2 * m) m := by
          rw [Finset.sum_const, Nat.card_Ico, show m + K - m = K by omega, smul_eq_mul]
  · intro z hz
    rcases (Finset.mem_filter.mp hz).2 with ⟨h1, h2⟩
    exact Finset.mem_Ico.mpr ⟨h1, h2⟩

/-- Core counting step of `codeg_card_upper` with opaque `(m, r)` coordinate decomposition. -/
lemma codeg_card_upper_of_decomp {d m r : ℕ} (hd : 10000000000 ≤ d) (v w : Vertex d)
    (h2mr : 2 * m + r = d)
    (hr_le : (r : ℝ) ≤ (2 / 1000000000000 : ℝ) * d)
    (hm_ge : (49 / 100 : ℝ) * d ≤ (m : ℝ))
    (e : Fin m ⊕ Fin m ⊕ Fin r ≃ Fin d)
    (he1 : ∀ i : Fin m, v (e (Sum.inl i)) = w (e (Sum.inl i)))
    (he2 : ∀ j : Fin m, v (e (Sum.inr (Sum.inl j))) ≠ w (e (Sum.inr (Sum.inl j))))
    (he3 : (∀ k : Fin r, v (e (Sum.inr (Sum.inr k))) = w (e (Sum.inr (Sum.inr k)))) ∨
           (∀ k : Fin r, v (e (Sum.inr (Sum.inr k))) ≠ w (e (Sum.inr (Sum.inr k))))) :
    ((Finset.univ.filter fun u : Vertex d => AdjHalf v u ∧ AdjHalf w u).card : ℝ) ≤
      (255 / 1000 : ℝ) * (2 : ℝ) ^ d := by
  let Φ : Vertex d ≃ ((Fin m → Bool) × (Fin m → Bool)) × (Fin r → Bool) :=
    { toFun := fun u =>
        let x := fun i => xor (u i) (v i)
        ((fun i => x (e (Sum.inl i)), fun j => x (e (Sum.inr (Sum.inl j)))),
          fun k => x (e (Sum.inr (Sum.inr k))))
      invFun := fun p => fun idx =>
        let b_val := match e.symm idx with
          | Sum.inl i => p.1.1 i
          | Sum.inr (Sum.inl j) => p.1.2 j
          | Sum.inr (Sum.inr k) => p.2 k
        xor b_val (v idx)
      left_inv := fun u => by
        funext idx
        dsimp only
        cases h : e.symm idx with
        | inl i =>
          have hi : e (Sum.inl i) = idx := by rw [← h, e.apply_symm_apply]
          dsimp only; rw [hi]; cases u idx <;> cases v idx <;> decide
        | inr s =>
          cases s with
          | inl j =>
            have hj : e (Sum.inr (Sum.inl j)) = idx := by rw [← h, e.apply_symm_apply]
            dsimp only; rw [hj]; cases u idx <;> cases v idx <;> decide
          | inr k =>
            have hk : e (Sum.inr (Sum.inr k)) = idx := by rw [← h, e.apply_symm_apply]
            dsimp only; rw [hk]; cases u idx <;> cases v idx <;> decide
      right_inv := fun ⟨⟨x, y⟩, z⟩ => by
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · funext i; simp only [Equiv.symm_apply_apply]
          cases x i <;> cases v (e (Sum.inl i)) <;> decide
        · funext j; simp only [Equiv.symm_apply_apply]
          cases y j <;> cases v (e (Sum.inr (Sum.inl j))) <;> decide
        · funext k; simp only [Equiv.symm_apply_apply]
          cases z k <;> cases v (e (Sum.inr (Sum.inr k))) <;> decide }
  -- Express `hammingDist v u` and `hammingDist w u` via `Φ u = ((x, y), z)`.
  have hwt_sum : ∀ f : Fin d → Bool,
      wt f = wt (fun i => f (e (Sum.inl i))) +
             wt (fun j => f (e (Sum.inr (Sum.inl j)))) +
             wt (fun k => f (e (Sum.inr (Sum.inr k)))) := by
    intro f
    dsimp only [wt]
    have hbij : (Finset.univ.filter fun idx : Fin d => f idx = true).card =
        (Finset.univ.filter fun s : Fin m ⊕ Fin m ⊕ Fin r => f (e s) = true).card := by
      refine Finset.card_bij (fun idx _ => e.symm idx) ?_ ?_ ?_
      · intro idx hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa using (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h; exact e.symm.injective h
      · intro s hs
        exact ⟨e s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩, by simp⟩
    rw [hbij]
    let emb1 : Fin m ↪ Fin m ⊕ Fin m ⊕ Fin r :=
      ⟨fun i => Sum.inl i, Sum.inl_injective⟩
    let emb2 : Fin m ↪ Fin m ⊕ Fin m ⊕ Fin r :=
      ⟨fun j => Sum.inr (Sum.inl j), fun _ _ h => Sum.inl_injective (Sum.inr_injective h)⟩
    let emb3 : Fin r ↪ Fin m ⊕ Fin m ⊕ Fin r :=
      ⟨fun k => Sum.inr (Sum.inr k), fun _ _ h => Sum.inr_injective (Sum.inr_injective h)⟩
    let S1 : Finset (Fin m ⊕ Fin m ⊕ Fin r) :=
      (Finset.univ.filter fun i : Fin m => f (e (Sum.inl i)) = true).map emb1
    let S2 : Finset (Fin m ⊕ Fin m ⊕ Fin r) :=
      (Finset.univ.filter fun j : Fin m => f (e (Sum.inr (Sum.inl j))) = true).map emb2
    let S3 : Finset (Fin m ⊕ Fin m ⊕ Fin r) :=
      (Finset.univ.filter fun k : Fin r => f (e (Sum.inr (Sum.inr k))) = true).map emb3
    have hun : (Finset.univ.filter fun s : Fin m ⊕ Fin m ⊕ Fin r => f (e s) = true) =
        (S1 ∪ S2) ∪ S3 := by
      ext s
      rcases s with i | (j | k)
      · constructor
        · intro hs
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩, rfl⟩))
        · intro hs
          rcases Finset.mem_union.mp hs with h12 | h3
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · rcases Finset.mem_map.mp h1 with ⟨a, ha, heq⟩
              have := Sum.inl_injective heq; subst this
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
            · rcases Finset.mem_map.mp h2 with ⟨_, _, heq⟩; exact (Sum.inl_ne_inr heq.symm).elim
          · rcases Finset.mem_map.mp h3 with ⟨_, _, heq⟩; exact (Sum.inl_ne_inr heq.symm).elim
      · constructor
        · intro hs
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩, rfl⟩))
        · intro hs
          rcases Finset.mem_union.mp hs with h12 | h3
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · rcases Finset.mem_map.mp h1 with ⟨_, _, heq⟩; exact (Sum.inl_ne_inr heq).elim
            · rcases Finset.mem_map.mp h2 with ⟨a, ha, heq⟩
              have := Sum.inl_injective (Sum.inr_injective heq); subst this
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
          · rcases Finset.mem_map.mp h3 with ⟨_, _, heq⟩
            exact (Sum.inl_ne_inr (Sum.inr_injective heq).symm).elim
      · constructor
        · intro hs
          exact Finset.mem_union_right _
            (Finset.mem_map.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩, rfl⟩)
        · intro hs
          rcases Finset.mem_union.mp hs with h12 | h3
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · rcases Finset.mem_map.mp h1 with ⟨_, _, heq⟩; exact (Sum.inl_ne_inr heq).elim
            · rcases Finset.mem_map.mp h2 with ⟨_, _, heq⟩
              exact (Sum.inl_ne_inr (Sum.inr_injective heq)).elim
          · rcases Finset.mem_map.mp h3 with ⟨a, ha, heq⟩
            have := Sum.inr_injective (Sum.inr_injective heq); subst this
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
    have hd12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro s h1 h2
      rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp h2 with ⟨_, _, h⟩
      exact Sum.inl_ne_inr h.symm
    have hd123 : Disjoint (S1 ∪ S2) S3 := by
      rw [Finset.disjoint_left]; intro s h1 h2
      rcases Finset.mem_map.mp h2 with ⟨_, _, rfl⟩
      rcases Finset.mem_union.mp h1 with h | h
      · rcases Finset.mem_map.mp h with ⟨_, _, h'⟩; exact Sum.inl_ne_inr h'
      · rcases Finset.mem_map.mp h with ⟨_, _, h'⟩; exact Sum.inl_ne_inr (Sum.inr_injective h')
    rw [hun, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
      Finset.card_map, Finset.card_map, Finset.card_map]
  have hdv : ∀ u : Vertex d,
      hammingDist v u = wt (Φ u).1.1 + wt (Φ u).1.2 + wt (Φ u).2 := by
    intro u
    rw [hammingDist_comm, hammingDist_eq_wt_xor, hwt_sum]
    rfl
  have hdw : ∀ u : Vertex d,
      (hammingDist w u = wt (Φ u).1.1 + (m - wt (Φ u).1.2) + wt (Φ u).2) ∨
      (hammingDist w u = wt (Φ u).1.1 + (m - wt (Φ u).1.2) + (r - wt (Φ u).2)) := by
    intro u
    rw [hammingDist_comm, hammingDist_eq_wt_xor, hwt_sum]
    have hx1 : (fun i => xor (u (e (Sum.inl i))) (w (e (Sum.inl i)))) = (Φ u).1.1 := by
      funext i
      simp [Φ, he1 i]
    have hx2 : (fun j => xor (u (e (Sum.inr (Sum.inl j)))) (w (e (Sum.inr (Sum.inl j))))) =
        fun j => !((Φ u).1.2 j) := by
      funext j
      have hvw := he2 j
      dsimp only [Φ]
      cases h1 : u (e (Sum.inr (Sum.inl j))) <;>
      cases h2 : v (e (Sum.inr (Sum.inl j))) <;>
      cases h3 : w (e (Sum.inr (Sum.inl j))) <;> simp_all
    rw [hx1, hx2, wt_compl]
    rcases he3 with he3A | he3B
    · left
      have hx3 : (fun k => xor (u (e (Sum.inr (Sum.inr k)))) (w (e (Sum.inr (Sum.inr k))))) =
          (Φ u).2 := by
        funext k
        simp [Φ, he3A k]
      rw [hx3]
    · right
      have hx3 : (fun k => xor (u (e (Sum.inr (Sum.inr k)))) (w (e (Sum.inr (Sum.inr k))))) =
          fun k => !((Φ u).2 k) := by
        funext k
        have hvw := he3B k
        dsimp only [Φ]
        cases h1 : u (e (Sum.inr (Sum.inr k))) <;>
        cases h2 : v (e (Sum.inr (Sum.inr k))) <;>
        cases h3 : w (e (Sum.inr (Sum.inr k))) <;> simp_all
      rw [hx3, wt_compl]
  -- Choose integer band width `K = ⌈10^{-4} √d⌉`.
  let K : ℕ := Nat.ceil ((1 / 10000 : ℝ) * Real.sqrt d)
  have hK_ge : (1 / 10000 : ℝ) * Real.sqrt d ≤ K := Nat.le_ceil _
  have hK_pos : 0 < K := by
    have hsqrt : (100000 : ℝ) ≤ Real.sqrt d := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      exact_mod_cast hd
    have : (10 : ℝ) ≤ K := by linarith
    have : (0 : ℝ) < K := by linarith
    exact_mod_cast this
  have hK_le : (K : ℝ) ≤ (2 / 10000 : ℝ) * Real.sqrt d := by
    have hsqrt : (100000 : ℝ) ≤ Real.sqrt d := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      exact_mod_cast hd
    have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (1 / 10000 : ℝ) * Real.sqrt d)
    linarith
  -- Cover the image under `Φ` by four product sets.
  let E1 : Finset (((Fin m → Bool) × (Fin m → Bool)) × (Fin r → Bool)) :=
    Finset.univ.filter fun q => (2 * K : ℤ) ≤ |2 * (wt q.2 : ℤ) - (r : ℤ)|
  let E2 : Finset (((Fin m → Bool) × (Fin m → Bool)) × (Fin r → Bool)) :=
    Finset.univ.filter fun q => wt q.1.1 + wt q.1.2 < m ∧ wt q.1.1 + (m - wt q.1.2) < m
  let E3 : Finset (((Fin m → Bool) × (Fin m → Bool)) × (Fin r → Bool)) :=
    Finset.univ.filter fun q => m ≤ wt q.1.1 + wt q.1.2 ∧ wt q.1.1 + wt q.1.2 < m + K
  let E4 : Finset (((Fin m → Bool) × (Fin m → Bool)) × (Fin r → Bool)) :=
    Finset.univ.filter fun q => m ≤ wt q.1.1 + (m - wt q.1.2) ∧ wt q.1.1 + (m - wt q.1.2) < m + K
  have hcover :
      (Finset.univ.filter fun u : Vertex d => AdjHalf v u ∧ AdjHalf w u).card ≤
      E1.card + E2.card + E3.card + E4.card := by
    have hinj : (Finset.univ.filter fun u : Vertex d => AdjHalf v u ∧ AdjHalf w u).card ≤
        (((E1 ∪ E2) ∪ E3) ∪ E4).card := by
      refine Finset.card_le_card_of_injOn Φ ?_ (fun _ _ _ _ h => Φ.injective h)
      intro u hu
      rcases (Finset.mem_filter.mp hu).2 with ⟨⟨_, hv2⟩, ⟨_, hw2⟩⟩
      rw [hdv u] at hv2
      simp only [Finset.mem_coe, Finset.mem_union, E1, E2, E3, E4, Finset.mem_filter,
        Finset.mem_univ, true_and]
      by_cases hz : (2 * K : ℤ) ≤ |2 * (wt (Φ u).2 : ℤ) - (r : ℤ)|
      · exact Or.inl (Or.inl (Or.inl hz))
      · push Not at hz
        have hz_lt : |2 * (wt (Φ u).2 : ℤ) - (r : ℤ)| < 2 * (K : ℤ) := hz
        have hz_bounds := abs_lt.mp hz_lt
        have h1_lt : wt (Φ u).1.1 + wt (Φ u).1.2 < m + K := by
          have : 2 * (wt (Φ u).1.1 + wt (Φ u).1.2 + wt (Φ u).2) < 2 * m + r := by omega
          omega
        have h2_lt : wt (Φ u).1.1 + (m - wt (Φ u).1.2) < m + K := by
          rcases hdw u with hdw1 | hdw2
          · rw [hdw1] at hw2; omega
          · rw [hdw2] at hw2
            have hwz : wt (Φ u).2 ≤ r := wt_le (Φ u).2
            omega
        by_cases hlt1 : wt (Φ u).1.1 + wt (Φ u).1.2 < m
        · by_cases hlt2 : wt (Φ u).1.1 + (m - wt (Φ u).1.2) < m
          · exact Or.inl (Or.inl (Or.inr ⟨hlt1, hlt2⟩))
          · exact Or.inr ⟨by omega, h2_lt⟩
        · exact Or.inl (Or.inr ⟨by omega, h1_lt⟩)
    calc (Finset.univ.filter fun u : Vertex d => AdjHalf v u ∧ AdjHalf w u).card
        ≤ (((E1 ∪ E2) ∪ E3) ∪ E4).card := hinj
      _ ≤ ((E1 ∪ E2) ∪ E3).card + E4.card := Finset.card_union_le _ _
      _ ≤ (E1 ∪ E2).card + E3.card + E4.card := by linarith [Finset.card_union_le (E1 ∪ E2) E3]
      _ ≤ E1.card + E2.card + E3.card + E4.card := by linarith [Finset.card_union_le E1 E2]
  -- Bound each of `E1, E2, E3, E4`.
  have h2pow : (4 : ℝ) ^ m * (2 : ℝ) ^ r = (2 : ℝ) ^ d := by
    have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by rw [pow_mul]; norm_num
    rw [h4, ← pow_add, h2mr]
  have hE1 : (E1.card : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ d := by
    have hprod : E1 = Finset.univ ×ˢ (Finset.univ.filter fun z : Fin r → Bool =>
        (2 * K : ℤ) ≤ |2 * (wt z : ℤ) - (r : ℤ)|) := by
      ext q; simp only [E1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    rw [hprod, Finset.card_product, Nat.cast_mul]
    have hc1 : ((Finset.univ : Finset ((Fin m → Bool) × (Fin m → Bool))).card : ℝ) = (4 : ℝ) ^ m := by
      have : (Finset.univ : Finset ((Fin m → Bool) × (Fin m → Bool))).card = 4 ^ m := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, ← mul_pow]
        rfl
      exact_mod_cast this
    rw [hc1]
    calc (4 : ℝ) ^ m * ((Finset.univ.filter fun z : Fin r → Bool =>
            (2 * K : ℤ) ≤ |2 * (wt z : ℤ) - (r : ℤ)|).card : ℝ)
        ≤ (4 : ℝ) ^ m * ((r : ℝ) / (4 * (K : ℝ) ^ 2) * (2 : ℝ) ^ r) :=
          mul_le_mul_of_nonneg_left (card_wt_centered_ge r K hK_pos) (by positivity)
      _ = (r : ℝ) / (4 * (K : ℝ) ^ 2) * (2 : ℝ) ^ d := by
          rw [← h2pow]; ring
      _ ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ d := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hKsq : (1 / 100000000 : ℝ) * d ≤ (K : ℝ) ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) hK_ge 2
            rw [mul_pow, Real.sq_sqrt (by positivity)] at this
            linarith
          rw [div_le_iff₀ (by positivity)]
          linarith
  have hE2 : (E2.card : ℝ) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ d := by
    have hprod : E2 = (Finset.univ.filter fun p : (Fin m → Bool) × (Fin m → Bool) =>
        wt p.1 + wt p.2 < m ∧ wt p.1 + (m - wt p.2) < m) ×ˢ Finset.univ := by
      ext q; simp only [E2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, and_true]
    rw [hprod, Finset.card_product, Nat.cast_mul]
    have h4 : ((Finset.univ.filter fun p : (Fin m → Bool) × (Fin m → Bool) =>
        wt p.1 + wt p.2 < m ∧ wt p.1 + (m - wt p.2) < m).card : ℝ) ≤ (1 / 4 : ℝ) * (4 : ℝ) ^ m := by
      have : 4 * ((Finset.univ.filter fun p : (Fin m → Bool) × (Fin m → Bool) =>
          wt p.1 + wt p.2 < m ∧ wt p.1 + (m - wt p.2) < m).card : ℝ) ≤ (4 : ℝ) ^ m := by
        exact_mod_cast four_fold_symmetry_bound m
      linarith
    have hc2 : ((Finset.univ : Finset (Fin r → Bool)).card : ℝ) = (2 : ℝ) ^ r := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      norm_cast
    rw [hc2]
    calc ((Finset.univ.filter fun p : (Fin m → Bool) × (Fin m → Bool) =>
            wt p.1 + wt p.2 < m ∧ wt p.1 + (m - wt p.2) < m).card : ℝ) * (2 : ℝ) ^ r
        ≤ ((1 / 4 : ℝ) * (4 : ℝ) ^ m) * (2 : ℝ) ^ r :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (1 / 4 : ℝ) * (2 : ℝ) ^ d := by rw [← h2pow]; ring
  have hband_bound : (K : ℝ) * (Nat.choose (2 * m) m : ℝ) ≤ (1 / 1000 : ℝ) * (4 : ℝ) ^ m := by
    have hcb := central_binom_div_le m
    have hsqrt_le : (9 / 10 : ℝ) * Real.sqrt d ≤ Real.sqrt (2 * m + 1) := by
      rw [Real.le_sqrt (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    have hcb' : (Nat.choose (2 * m) m : ℝ) ≤ (4 : ℝ) ^ m / ((9 / 10 : ℝ) * Real.sqrt d) := by
      rw [div_le_iff₀ (by positivity)] at hcb
      have hdiv : 1 / Real.sqrt (2 * m + 1) ≤ 1 / ((9 / 10 : ℝ) * Real.sqrt d) :=
        one_div_le_one_div_of_le (by positivity) hsqrt_le
      calc (Nat.choose (2 * m) m : ℝ)
          ≤ 1 / Real.sqrt (2 * m + 1) * (4 : ℝ) ^ m := hcb
        _ ≤ 1 / ((9 / 10 : ℝ) * Real.sqrt d) * (4 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = (4 : ℝ) ^ m / ((9 / 10 : ℝ) * Real.sqrt d) := by ring
    have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
    calc (K : ℝ) * (Nat.choose (2 * m) m : ℝ)
        ≤ ((2 / 10000 : ℝ) * Real.sqrt d) * ((4 : ℝ) ^ m / ((9 / 10 : ℝ) * Real.sqrt d)) :=
          mul_le_mul hK_le hcb' (Nat.cast_nonneg _) (by positivity)
      _ = (2 / 9000 : ℝ) * (4 : ℝ) ^ m := by field_simp [ne_of_gt hsqrt_pos]; ring
      _ ≤ (1 / 1000 : ℝ) * (4 : ℝ) ^ m := by nlinarith [show (0 : ℝ) ≤ (4 : ℝ) ^ m by positivity]
  have hE3 : (E3.card : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ d := by
    have hprod : E3 = (Finset.univ.filter fun p : (Fin m → Bool) × (Fin m → Bool) =>
        m ≤ wt p.1 + wt p.2 ∧ wt p.1 + wt p.2 < m + K) ×ˢ Finset.univ := by
      ext q; simp only [E3, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, and_true]
    rw [hprod, Finset.card_product, Nat.cast_mul]
    have hc2 : ((Finset.univ : Finset (Fin r → Bool)).card : ℝ) = (2 : ℝ) ^ r := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      norm_cast
    have hle : ((Finset.univ.filter fun p : (Fin m → Bool) × (Fin m → Bool) =>
        m ≤ wt p.1 + wt p.2 ∧ wt p.1 + wt p.2 < m + K).card : ℝ) ≤
        (K : ℝ) * (Nat.choose (2 * m) m : ℝ) := by
      exact_mod_cast card_sum_wt_band m K
    rw [hc2]
    calc ((Finset.univ.filter fun p : (Fin m → Bool) × (Fin m → Bool) =>
            m ≤ wt p.1 + wt p.2 ∧ wt p.1 + wt p.2 < m + K).card : ℝ) * (2 : ℝ) ^ r
        ≤ ((K : ℝ) * (Nat.choose (2 * m) m : ℝ)) * (2 : ℝ) ^ r :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ ≤ ((1 / 1000 : ℝ) * (4 : ℝ) ^ m) * (2 : ℝ) ^ r :=
          mul_le_mul_of_nonneg_right hband_bound (by positivity)
      _ = (1 / 1000 : ℝ) * (2 : ℝ) ^ d := by rw [← h2pow]; ring
  have hE4 : (E4.card : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ d := by
    have hcard4 : E4.card = E3.card := by
      refine Finset.card_bij (fun q _ => ((q.1.1, fun j => !(q.1.2 j)), q.2)) ?_ ?_ ?_
      · intro q hq
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only; rw [wt_compl]; exact (Finset.mem_filter.mp hq).2
      · intro q₁ _ q₂ _ h
        have h1 := Prod.mk.inj (Prod.mk.inj h).1
        have h2 : q₁.2 = q₂.2 := (Prod.mk.inj h).2
        refine Prod.ext (Prod.ext h1.1 ?_) h2
        funext j
        have hj := congrFun h1.2 j
        cases ha : q₁.1.2 j <;> cases hb : q₂.1.2 j <;> simp_all
      · intro q hq
        refine ⟨((q.1.1, fun j => !(q.1.2 j)), q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · dsimp only; rw [wt_compl]
          have hq2 := (Finset.mem_filter.mp hq).2
          have hle := wt_le q.1.2
          omega
        · refine Prod.ext (Prod.ext rfl (funext fun j => by dsimp only; cases q.1.2 j <;> decide)) rfl
    rw [hcard4]; exact hE3
  have hcover_r : ((Finset.univ.filter fun u : Vertex d => AdjHalf v u ∧ AdjHalf w u).card : ℝ) ≤
      (E1.card : ℝ) + (E2.card : ℝ) + (E3.card : ℝ) + (E4.card : ℝ) := by
    exact_mod_cast hcover
  linarith

/-- Upper bound on the common-neighbor fraction at `(1, 1/2)`:
when `|hammingDist v w - d/2| ≤ 10^{-12} d` and `d ≥ 10^{10}`, `|N(v) ∩ N(w)| ≤ 0.255 * 2^d`. -/
lemma codeg_card_upper {d : ℕ} (hd : 10000000000 ≤ d) (v w : Vertex d)
    (hdist : |(hammingDist v w : ℝ) - (d : ℝ) / 2| ≤ (1 / 1000000000000 : ℝ) * d) :
    ((Finset.univ.filter fun u : Vertex d => AdjHalf v u ∧ AdjHalf w u).card : ℝ) ≤
      (255 / 1000 : ℝ) * (Fintype.card (Vertex d) : ℝ) := by
  have hcardV : Fintype.card (Vertex d) = 2 ^ d := by simp
  rw [hcardV, Nat.cast_pow, Nat.cast_ofNat]
  let A : Finset (Fin d) := Finset.univ.filter fun i => v i = w i
  let B : Finset (Fin d) := Finset.univ.filter fun i => v i ≠ w i
  have hB_eq : B.card = hammingDist v w := rfl
  have hAB_sum : A.card + B.card = d := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
      (p := fun i => v i = w i)
    simpa [A, B] using this
  let a := A.card
  let b := B.card
  let m := min a b
  let r := max a b - min a b
  have h2mr : 2 * m + r = d := by omega
  have hr_le : (r : ℝ) ≤ (2 / 1000000000000 : ℝ) * d := by
    have hab : |((a : ℝ) - (b : ℝ))| = (r : ℝ) := by
      rcases le_total a b with h | h
      · have hr' : r = b - a := by omega
        have hle : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
        rw [hr', Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
      · have hr' : r = a - b := by omega
        have hle : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
        rw [hr', Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr hle)]
    rw [← hab]
    have hsum_r : (a : ℝ) + (b : ℝ) = (d : ℝ) := by exact_mod_cast hAB_sum
    have hdiff : (a : ℝ) - (b : ℝ) = -2 * ((b : ℝ) - (d : ℝ) / 2) := by linarith
    rw [hdiff, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← hB_eq] at hdist
    linarith
  have hm_ge : (49 / 100 : ℝ) * d ≤ (m : ℝ) := by
    have hsum_r : 2 * (m : ℝ) + (r : ℝ) = (d : ℝ) := by exact_mod_cast h2mr
    linarith
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hAB_univ : ∀ i : Fin d, i ∈ A ∨ i ∈ B := fun i => by
    by_cases h : v i = w i
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  let eAB : ↥A ⊕ ↥B ≃ Fin d :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun i => if h : i ∈ A then Sum.inl ⟨i, h⟩
          else Sum.inr ⟨i, (hAB_univ i).resolve_left h⟩
      left_inv := fun s => by
        cases s with
        | inl x => simp [x.2]
        | inr y =>
          have hnot : y.1 ∉ A := fun h => Finset.disjoint_left.mp hAB_disj h y.2
          simp [hnot]
      right_inv := fun i => by by_cases h : i ∈ A <;> simp [h] }
  let eA : Fin a ≃ ↥A := A.equivFin.symm
  let eB : Fin b ≃ ↥B := B.equivFin.symm
  by_cases hab : b ≤ a
  · have ha_eq : a = m + r := by omega
    have hb_eq : b = m := by omega
    let e1 : Fin m ⊕ Fin r ≃ ↥A :=
      (finSumFinEquiv.trans (finCongr ha_eq.symm)).trans eA
    let e2 : Fin m ≃ ↥B := (finCongr hb_eq.symm).trans eB
    let eswap : Fin m ⊕ Fin m ⊕ Fin r ≃ (Fin m ⊕ Fin r) ⊕ Fin m :=
      { toFun := fun s => match s with
          | Sum.inl i => Sum.inl (Sum.inl i)
          | Sum.inr (Sum.inl j) => Sum.inr j
          | Sum.inr (Sum.inr k) => Sum.inl (Sum.inr k)
        invFun := fun s => match s with
          | Sum.inl (Sum.inl i) => Sum.inl i
          | Sum.inl (Sum.inr k) => Sum.inr (Sum.inr k)
          | Sum.inr j => Sum.inr (Sum.inl j)
        left_inv := fun s => by rcases s with i | (j | k) <;> rfl
        right_inv := fun s => by rcases s with (i | k) | j <;> rfl }
    refine codeg_card_upper_of_decomp hd v w h2mr hr_le hm_ge
      ((eswap.trans (Equiv.sumCongr e1 e2)).trans eAB) ?_ ?_ (Or.inl ?_)
    · intro i; exact (Finset.mem_filter.mp (e1 (Sum.inl i)).2).2
    · intro j; exact (Finset.mem_filter.mp (e2 j).2).2
    · intro k; exact (Finset.mem_filter.mp (e1 (Sum.inr k)).2).2
  · have ha_eq : a = m := by omega
    have hb_eq : b = m + r := by omega
    let e1 : Fin m ≃ ↥A := (finCongr ha_eq.symm).trans eA
    let e2 : Fin m ⊕ Fin r ≃ ↥B :=
      (finSumFinEquiv.trans (finCongr hb_eq.symm)).trans eB
    refine codeg_card_upper_of_decomp hd v w h2mr hr_le hm_ge
      ((Equiv.sumCongr e1 e2).trans eAB) ?_ ?_ (Or.inr ?_)
    · intro i; exact (Finset.mem_filter.mp (e1 i).2).2
    · intro j; exact (Finset.mem_filter.mp (e2 (Sum.inl j)).2).2
    · intro k; exact (Finset.mem_filter.mp (e2 (Sum.inr k)).2).2

/-! ## Section 3: Tuple Coupling (`powersetCard n` vs `Fin n → Vertex d`) -/

lemma descFactorial_ge_sub_pow (N n : ℕ) : (N - n) ^ n ≤ Nat.descFactorial N n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, pow_succ, mul_comm (N - k)]
    have h1 : (N - (k + 1)) ^ k ≤ (N - k) ^ k := Nat.pow_le_pow_left (by omega) k
    have h2 : N - (k + 1) ≤ N - k := by omega
    exact Nat.mul_le_mul (le_trans h1 ih) h2

lemma powersetCard_prob_le_two_mul_tuple_prob {α : Type*} [Fintype α] [DecidableEq α]
    (n : ℕ) (hn : 2 * n ^ 2 ≤ Fintype.card α)
    (P : Finset α → Prop) [DecidablePred P]
    (Q : (Fin n → α) → Prop) [DecidablePred Q]
    (hPQ : ∀ f : Fin n → α, Function.Injective f → P (Finset.univ.image f) → Q f) :
    ((((Finset.univ : Finset α).powersetCard n).filter P).card : ℝ) /
        (((Finset.univ : Finset α).powersetCard n).card : ℝ) ≤
      2 * ((Finset.univ.filter Q).card : ℝ) / (Fintype.card α : ℝ) ^ n := by
  let N := Fintype.card α
  have hN_ge_n : n ≤ N := by nlinarith
  by_cases hn0 : n = 0
  · subst hn0
    have h1 : (((Finset.univ : Finset α).powersetCard 0).filter P).card ≤ (Finset.univ.filter Q).card := by
      by_cases hP : P ∅
      · have hQ : Q Fin.elim0 := hPQ Fin.elim0 (fun i => i.elim0) (by simpa using hP)
        have hL : (((Finset.univ : Finset α).powersetCard 0).filter P).card = 1 := by
          rw [Finset.powersetCard_zero, Finset.filter_singleton, if_pos hP, Finset.card_singleton]
        have hR : (Finset.univ.filter Q).card = 1 := by
          have : Finset.univ.filter Q = {Fin.elim0} := by
            ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            have hf : f = Fin.elim0 := funext fun i => i.elim0
            subst hf; simp [hQ]
          rw [this, Finset.card_singleton]
        rw [hL, hR]
      · have hL : (((Finset.univ : Finset α).powersetCard 0).filter P).card = 0 := by
          rw [Finset.powersetCard_zero, Finset.filter_singleton, if_neg hP, Finset.card_empty]
        rw [hL]; exact Nat.zero_le _
    simp only [Finset.card_powersetCard, Finset.card_univ, Nat.choose_zero_right, Nat.cast_one,
      div_one, pow_zero]
    have : ((((Finset.univ : Finset α).powersetCard 0).filter P).card : ℝ) ≤ ((Finset.univ.filter Q).card : ℝ) := by
      exact_mod_cast h1
    linarith [Nat.cast_nonneg (α := ℝ) (Finset.univ.filter Q).card]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hN_pos : 0 < N := by nlinarith
  -- Count fibers over `s ∈ powersetCard n`: each `s` has `n!` injective enumerations `Fin n → α`.
  let Inj : Finset (Fin n → α) := Finset.univ.filter Function.Injective
  have hfiber : ∀ s : Finset α, s.card = n →
      (Inj.filter fun f => Finset.univ.image f = s).card = Nat.factorial n := by
    intro s hs
    have hcard_equiv : Fintype.card (Fin n ≃ ↥s) = Nat.factorial n := by
      have he : (Fin n ≃ ↥s) ≃ (Fin n ≃ Fin n) :=
        Equiv.equivCongr (Equiv.refl (Fin n)) (Fintype.equivFinOfCardEq (by simp [hs]))
      rw [Fintype.card_congr he, Fintype.card_perm, Fintype.card_fin]
    rw [← hcard_equiv]
    symm
    refine Finset.card_bij (fun (e : Fin n ≃ ↥s) _ => fun i => (e i).val) ?_ ?_ ?_
    · intro e _
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · intro i j h; exact e.injective (Subtype.ext h)
      · ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩; exact (e i).2
        · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp⟩
    · intro e₁ _ e₂ _ h
      ext i; exact congrFun h i
    · intro f hf
      rcases Finset.mem_filter.mp hf with ⟨hfinj, himg⟩
      have hinj : Function.Injective f := (Finset.mem_filter.mp hfinj).2
      have hmem : ∀ i : Fin n, f i ∈ s := fun i => by
        rw [← himg]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)
      let g : Fin n → ↥s := fun i => ⟨f i, hmem i⟩
      have hg_inj : Function.Injective g := fun i j h => hinj (congrArg Subtype.val h)
      have hg_bij : Function.Bijective g :=
        (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by simp [hs]⟩
      exact ⟨Equiv.ofBijective g hg_bij, Finset.mem_univ _, rfl⟩
  have hmul_P : ((Finset.univ.powersetCard n).filter P).card * Nat.factorial n ≤
      (Finset.univ.filter Q).card := by
    have h1 : ((Finset.univ.powersetCard n).filter P).card * Nat.factorial n =
        (Inj.filter fun f => P (Finset.univ.image f)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun f => Finset.univ.image f)
        (t := (Finset.univ.powersetCard n).filter P)]
      · have hcongr : ∑ s ∈ (Finset.univ.powersetCard n).filter P,
            ((Inj.filter fun f => P (Finset.univ.image f)).filter
              fun f => Finset.univ.image f = s).card =
            ∑ _s ∈ (Finset.univ.powersetCard n).filter P, Nat.factorial n := by
          refine Finset.sum_congr rfl fun s hs => ?_
          rcases Finset.mem_filter.mp hs with ⟨hsp, hPs⟩
          have hcard_s : s.card = n := (Finset.mem_powersetCard.mp hsp).2
          rw [← hfiber s hcard_s]
          congr 1; ext f
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
          · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3.symm ▸ hPs⟩, h3⟩
        rw [hcongr, Finset.sum_const, smul_eq_mul]
      · intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hfinj, hPf⟩
        have hinj : Function.Injective f := (Finset.mem_filter.mp hfinj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hPf⟩
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    rw [h1]
    refine Finset.card_le_card fun f hf => ?_
    rcases Finset.mem_filter.mp hf with ⟨hfinj, hPf⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPQ f (Finset.mem_filter.mp hfinj).2 hPf⟩
  have hchoose_step : ∀ a k : ℕ, a.choose (k + 1) * (k + 1) = a.choose k * (a - k) := by
    intro a
    induction a with
    | zero => intro k; simp
    | succ m ih =>
      intro k
      cases k with
      | zero => simp
      | succ j =>
        by_cases hmj : m ≤ j
        · have h1 : (m + 1).choose (j + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          have h2 : (m + 1) - (j + 1) = 0 := by omega
          rw [h1, h2, zero_mul, mul_zero]
        · rw [Nat.choose_succ_succ m (j + 1), add_mul]
          have hA : m.choose (j + 1) * (j + 2) = m.choose (j + 1) * (j + 1) + m.choose (j + 1) := by ring
          rw [hA, ih j, ih (j + 1)]
          have hsub : m - (j + 1) + 1 = m - j := by omega
          have hsub2 : m + 1 - (j + 1) = m - j := by omega
          rw [hsub2, Nat.choose_succ_succ m j]
          calc m.choose j * (m - j) + m.choose (j + 1) + m.choose (j + 1) * (m - (j + 1))
              = m.choose j * (m - j) + m.choose (j + 1) * (m - (j + 1) + 1) := by ring
            _ = (m.choose j + m.choose (j + 1)) * (m - j) := by rw [hsub]; ring
  have hchoose_desc : ∀ a b : ℕ, a.choose b * b.factorial = a.descFactorial b := by
    intro a b
    induction b with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ, Nat.descFactorial_succ, ← ih]
      calc a.choose (k + 1) * ((k + 1) * k.factorial)
          = (a.choose (k + 1) * (k + 1)) * k.factorial := by ring
        _ = (a.choose k * (a - k)) * k.factorial := by rw [hchoose_step]
        _ = (a - k) * (a.choose k * k.factorial) := by ring
  have hdenom : ((Finset.univ : Finset α).powersetCard n).card * Nat.factorial n = Nat.descFactorial N n := by
    rw [Finset.card_powersetCard, Finset.card_univ]
    exact hchoose_desc N n
  have hdesc_ge : ((N : ℝ) ^ n) / 2 ≤ (Nat.descFactorial N n : ℝ) := by
    have h1 : ((N - n : ℕ) : ℝ) ^ n ≤ (Nat.descFactorial N n : ℝ) := by
      exact_mod_cast descFactorial_ge_sub_pow N n
    have h2 : (1 - (n : ℝ) / N) ^ n ≥ 1 - (n : ℝ) * ((n : ℝ) / N) := by
      have hlt : (-2 : ℝ) ≤ -((n : ℝ) / N) := by
        have : (n : ℝ) / N ≤ 1 := by rw [div_le_one (by exact_mod_cast hN_pos)]; exact_mod_cast hN_ge_n
        linarith
      simpa [sub_eq_add_neg] using one_add_mul_le_pow hlt n
    have h3 : (1 / 2 : ℝ) ≤ 1 - (n : ℝ) * ((n : ℝ) / N) := by
      have hnn : (2 * n ^ 2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
      have : (n : ℝ) * ((n : ℝ) / N) ≤ 1 / 2 := by
        rw [mul_div_assoc', div_le_iff₀ (by exact_mod_cast hN_pos)]
        nlinarith
      linarith
    have h4 : ((N : ℝ) ^ n) * (1 - (n : ℝ) / N) ^ n = ((N - n : ℕ) : ℝ) ^ n := by
      rw [← mul_pow, Nat.cast_sub hN_ge_n]
      congr 1; field_simp [ne_of_gt (show (0 : ℝ) < N by exact_mod_cast hN_pos)]
    have h5 : (N : ℝ) ^ n / 2 ≤ ((N - n : ℕ) : ℝ) ^ n := by
      rw [← h4]; nlinarith [show (0 : ℝ) ≤ (N : ℝ) ^ n by positivity]
    linarith
  have hfac_pos : (0 : ℝ) < Nat.factorial n := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hch_pos : (0 : ℝ) < ((Finset.univ : Finset α).powersetCard n).card := by
    rw [Finset.card_powersetCard, Finset.card_univ]
    exact Nat.cast_pos.mpr (Nat.choose_pos hN_ge_n)
  have hmul_P_r : ((((Finset.univ : Finset α).powersetCard n).filter P).card : ℝ) * (Nat.factorial n : ℝ) ≤
      ((Finset.univ.filter Q).card : ℝ) := by
    exact_mod_cast hmul_P
  have hdenom_r : (((Finset.univ : Finset α).powersetCard n).card : ℝ) * (Nat.factorial n : ℝ) =
      (Nat.descFactorial N n : ℝ) := by
    exact_mod_cast hdenom
  rw [div_le_div_iff₀ hch_pos (by positivity)]
  have hstep : ((((Finset.univ : Finset α).powersetCard n).filter P).card : ℝ) * (Nat.factorial n : ℝ) *
      (N : ℝ) ^ n ≤ 2 * ((Finset.univ.filter Q).card : ℝ) *
      ((((Finset.univ : Finset α).powersetCard n).card : ℝ) * (Nat.factorial n : ℝ)) := by
    rw [hdenom_r]
    calc ((((Finset.univ : Finset α).powersetCard n).filter P).card : ℝ) * (Nat.factorial n : ℝ) * (N : ℝ) ^ n
        ≤ ((Finset.univ.filter Q).card : ℝ) * (N : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right hmul_P_r (by positivity)
      _ ≤ ((Finset.univ.filter Q).card : ℝ) * (2 * (Nat.descFactorial N n : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ = 2 * ((Finset.univ.filter Q).card : ℝ) * (Nat.descFactorial N n : ℝ) := by ring
  refine le_of_mul_le_mul_right ?_ hfac_pos
  calc ((((Finset.univ : Finset α).powersetCard n).filter P).card : ℝ) *
        (Fintype.card α : ℝ) ^ n * (Nat.factorial n : ℝ)
      = ((((Finset.univ : Finset α).powersetCard n).filter P).card : ℝ) *
        (Nat.factorial n : ℝ) * (N : ℝ) ^ n := by dsimp only [N]; ring
    _ ≤ 2 * ((Finset.univ.filter Q).card : ℝ) *
        ((((Finset.univ : Finset α).powersetCard n).card : ℝ) * (Nat.factorial n : ℝ)) := hstep
    _ = 2 * ((Finset.univ.filter Q).card : ℝ) *
        (((Finset.univ : Finset α).powersetCard n).card : ℝ) * (Nat.factorial n : ℝ) := by ring

/-! ## Section 4: Deterministic Quasirandomness ⇒ Hamiltonian Cycle ⇒ `pathCount ≥ n^C` -/

lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  have h : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have hexp : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * ((s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 - (∑ x ∈ s, f x) ^ 2) := by
    have h1 : ∀ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
        (s.card : ℝ) * (f x) ^ 2 - 2 * f x * (∑ y ∈ s, f y) + ∑ y ∈ s, (f y) ^ 2 := by
      intro x _
      have hsub : ∀ y : ι, (f x - f y) ^ 2 = (f x) ^ 2 - 2 * f x * f y + (f y) ^ 2 :=
        fun y => by ring
      simp_rw [hsub]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

lemma quasirandom_has_edge {V : Type*} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) [DecidableRel E] (hE_symm : ∀ u v, E u v → E v u)
    (hn : 1000 ≤ Fintype.card V)
    (hdeg : ∀ v : V, 97 * Fintype.card V ≤ 200 * (Finset.univ.filter fun u => E v u).card)
    (hcodeg : ∀ u v : V, u ≠ v →
      200 * (Finset.univ.filter fun w => E u w ∧ E v w).card ≤ 53 * Fintype.card V)
    (S T : Finset V) (_hdisj : Disjoint S T)
    (hS : 15 * Fintype.card V ≤ 100 * S.card)
    (hT : 15 * Fintype.card V ≤ 100 * T.card) :
    ∃ u ∈ S, ∃ w ∈ T, E u w := by
  by_contra hno
  push Not at hno
  let n : ℕ := Fintype.card V
  let dS : V → ℝ := fun w => ((S.filter fun u => E u w).card : ℝ)
  have hdS_zero : ∀ w ∈ T, dS w = 0 := by
    intro w hw
    have hfilt : S.filter (fun u => E u w) = ∅ := by
      ext u; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hu; exact hno u hu w hw
    simp [dS, hfilt]
  have hsum1 : ∑ w ∈ Finset.univ \ T, dS w = ∑ u ∈ S, ((Finset.univ.filter fun w => E u w).card : ℝ) := by
    have htot : ∑ w ∈ Finset.univ \ T, dS w = ∑ w : V, dS w := by
      have hpart := Finset.sum_sdiff (s₁ := T) (s₂ := Finset.univ) (f := dS) (Finset.subset_univ T)
      have hT0 : ∑ w ∈ T, dS w = 0 := Finset.sum_eq_zero hdS_zero
      linarith
    rw [htot]
    dsimp only [dS]
    simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Finset.sum_comm
  have hsum1_ge : (97 / 200 : ℝ) * n * S.card ≤ ∑ w ∈ Finset.univ \ T, dS w := by
    rw [hsum1]
    calc (97 / 200 : ℝ) * n * S.card
        = ∑ _u ∈ S, (97 / 200 : ℝ) * n := by simp [Finset.sum_const]; ring
      _ ≤ ∑ u ∈ S, ((Finset.univ.filter fun w => E u w).card : ℝ) := by
          refine Finset.sum_le_sum fun u _ => ?_
          have hdu : (97 * n : ℝ) ≤ 200 * ((Finset.univ.filter fun w => E u w).card : ℝ) := by
            exact_mod_cast hdeg u
          linarith
  have hsum2 : ∑ w : V, (dS w) ^ 2 =
      ∑ u ∈ S, ∑ v ∈ S, ((Finset.univ.filter fun w => E u w ∧ E v w).card : ℝ) := by
    have hterm : ∀ w : V, (dS w) ^ 2 =
        ∑ u ∈ S, ∑ v ∈ S, (if E u w ∧ E v w then (1 : ℝ) else 0) := by
      intro w
      dsimp only [dS]
      rw [sq, Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> simp_all
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hsum2_le : ∑ w ∈ Finset.univ \ T, (dS w) ^ 2 ≤
      (S.card : ℝ) * n + (53 / 200 : ℝ) * (S.card : ℝ) ^ 2 * n := by
    calc ∑ w ∈ Finset.univ \ T, (dS w) ^ 2
        ≤ ∑ w : V, (dS w) ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun w => sq_nonneg _
      _ = ∑ u ∈ S, ∑ v ∈ S, ((Finset.univ.filter fun w => E u w ∧ E v w).card : ℝ) := hsum2
      _ ≤ ∑ u ∈ S, ((n : ℝ) + ∑ _v ∈ S, (53 / 200 : ℝ) * n) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hsplit : ∑ v ∈ S, ((Finset.univ.filter fun w => E u w ∧ E v w).card : ℝ) =
              ((Finset.univ.filter fun w => E u w ∧ E u w).card : ℝ) +
              ∑ v ∈ S.erase u, ((Finset.univ.filter fun w => E u w ∧ E v w).card : ℝ) :=
            (Finset.add_sum_erase _ _ hu).symm
          rw [hsplit]
          have hdiag : ((Finset.univ.filter fun w => E u w ∧ E u w).card : ℝ) ≤ n := by
            exact_mod_cast Finset.card_le_univ _
          have hoff : ∑ v ∈ S.erase u, ((Finset.univ.filter fun w => E u w ∧ E v w).card : ℝ) ≤
              ∑ _v ∈ S, (53 / 200 : ℝ) * n := by
            calc ∑ v ∈ S.erase u, ((Finset.univ.filter fun w => E u w ∧ E v w).card : ℝ)
                ≤ ∑ _v ∈ S.erase u, (53 / 200 : ℝ) * n := by
                  refine Finset.sum_le_sum fun v hv => ?_
                  have hne : u ≠ v := (Finset.mem_erase.mp hv).1.symm
                  have hcd : 200 * ((Finset.univ.filter fun w => E u w ∧ E v w).card : ℝ) ≤
                      53 * n := by exact_mod_cast hcodeg u v hne
                  linarith
              _ ≤ ∑ _v ∈ S, (53 / 200 : ℝ) * n :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset u S) (fun _ _ _ => by positivity)
          linarith
      _ = (S.card : ℝ) * n + (53 / 200 : ℝ) * (S.card : ℝ) ^ 2 * n := by
          simp [Finset.sum_const]; ring
  have hCS := sq_sum_le_card_mul_sum_sq (Finset.univ \ T) dS
  have hcard_sdiff : ((Finset.univ \ T).card : ℝ) = (n : ℝ) - T.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Nat.cast_sub (Finset.card_le_univ T)]
  rw [hcard_sdiff] at hCS
  have hsq_ge : ((97 / 200 : ℝ) * n * S.card) ^ 2 ≤ (∑ w ∈ Finset.univ \ T, dS w) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsum1_ge 2
  have hprod_le : ((n : ℝ) - T.card) * (∑ w ∈ Finset.univ \ T, (dS w) ^ 2) ≤
      ((n : ℝ) - T.card) * ((S.card : ℝ) * n + (53 / 200 : ℝ) * (S.card : ℝ) ^ 2 * n) := by
    refine mul_le_mul_of_nonneg_left hsum2_le ?_
    have : (T.card : ℝ) ≤ n := by exact_mod_cast Finset.card_le_univ T
    linarith
  have hcomb : ((97 / 200 : ℝ) * n * S.card) ^ 2 ≤
      ((n : ℝ) - T.card) * ((S.card : ℝ) * n + (53 / 200 : ℝ) * (S.card : ℝ) ^ 2 * n) :=
    le_trans hsq_ge (le_trans hCS hprod_le)
  have hn_r : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have hS_r : (15 / 100 : ℝ) * n ≤ S.card := by
    have : (15 * n : ℝ) ≤ 100 * S.card := by exact_mod_cast hS
    linarith
  have hT_r : (15 / 100 : ℝ) * n ≤ T.card := by
    have : (15 * n : ℝ) ≤ 100 * T.card := by exact_mod_cast hT
    linarith
  have hS_ge150 : (150 : ℝ) ≤ S.card := by linarith
  -- Divide out `n * S.card > 0` by checking `(97/200)^2 * n * S.card > 0.85 * n * (1 + 53/200 * S.card)`.
  have hbound1 : (n : ℝ) - T.card ≤ (85 / 100 : ℝ) * n := by linarith
  have hbound2 : ((n : ℝ) - T.card) * ((S.card : ℝ) * n + (53 / 200 : ℝ) * (S.card : ℝ) ^ 2 * n) ≤
      ((85 / 100 : ℝ) * n) * ((S.card : ℝ) * n + (53 / 200 : ℝ) * (S.card : ℝ) ^ 2 * n) :=
    mul_le_mul_of_nonneg_right hbound1 (by positivity)
  have hcontra : ((97 / 200 : ℝ) * n * S.card) ^ 2 ≤
      ((85 / 100 : ℝ) * n) * ((S.card : ℝ) * n + (53 / 200 : ℝ) * (S.card : ℝ) ^ 2 * n) :=
    le_trans hcomb hbound2
  have hfactor : (0 : ℝ) < (n : ℝ) ^ 2 * (S.card : ℝ) := by positivity
  have hdiv : ((97 / 200 : ℝ) ^ 2 * (S.card : ℝ)) ≤
      (85 / 100 : ℝ) * (1 + (53 / 200 : ℝ) * (S.card : ℝ)) := by
    nlinarith
  linarith

/-- Cycle-closing permutation 1 (Dirac): `0..i, L-1..i+1`. -/
noncomputable def cyclePerm1 (L i : ℕ) (hi : i + 1 < L) : Fin L ≃ Fin L := by
  let f : Fin L → Fin L := fun t =>
    if h : t.1 ≤ i then ⟨t.1, t.2⟩
    else ⟨L - 1 - (t.1 - (i + 1)), by omega⟩
  have hinj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    split_ifs at hab with ha hb hb
    · exact Fin.ext (congrArg Fin.val hab)
    · have := congrArg Fin.val hab; dsimp at this; omega
    · have := congrArg Fin.val hab; dsimp at this; omega
    · have := congrArg Fin.val hab; dsimp at this; omega
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)

lemma cyclePerm1_apply (L i : ℕ) (hi : i + 1 < L) (t : Fin L) :
    cyclePerm1 L i hi t =
      if _ : t.1 ≤ i then ⟨t.1, t.2⟩ else ⟨L - 1 - (t.1 - (i + 1)), by omega⟩ := rfl

/-- Cycle-closing permutation 2: `0..i, j+1..L-1, j..i+1` (`i + 1 ≤ j`, `j + 1 < L`). -/
noncomputable def cyclePerm2 (L i j : ℕ) (hij : i + 1 ≤ j) (hj : j + 1 < L) : Fin L ≃ Fin L := by
  let f : Fin L → Fin L := fun t =>
    if h1 : t.1 ≤ i then ⟨t.1, t.2⟩
    else if h2 : t.1 ≤ i + (L - 1 - j) then ⟨j + 1 + (t.1 - (i + 1)), by omega⟩
    else ⟨j - (t.1 - (i + L - j)), by omega⟩
  have hinj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    split_ifs at hab <;> (have := congrArg Fin.val hab; dsimp at this; exact Fin.ext (by omega))
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)

lemma cyclePerm2_apply (L i j : ℕ) (hij : i + 1 ≤ j) (hj : j + 1 < L) (t : Fin L) :
    cyclePerm2 L i j hij hj t =
      if h1 : t.1 ≤ i then ⟨t.1, t.2⟩
      else if h2 : t.1 ≤ i + (L - 1 - j) then ⟨j + 1 + (t.1 - (i + 1)), by omega⟩
      else ⟨j - (t.1 - (i + L - j)), by omega⟩ := rfl

/-- Cycle-closing permutation 3: `0..a, b..L-1, a+1..b-1` (`a + 2 ≤ b`, `b < L`). -/
noncomputable def cyclePerm3 (L a b : ℕ) (hab : a + 2 ≤ b) (hb : b < L) : Fin L ≃ Fin L := by
  let f : Fin L → Fin L := fun t =>
    if h1 : t.1 ≤ a then ⟨t.1, t.2⟩
    else if h2 : t.1 ≤ a + (L - b) then ⟨b + (t.1 - (a + 1)), by omega⟩
    else ⟨a + 1 + (t.1 - (a + L - b + 1)), by omega⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    dsimp only [f] at hxy
    split_ifs at hxy <;> (have := congrArg Fin.val hxy; dsimp at this; exact Fin.ext (by omega))
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)

lemma cyclePerm3_apply (L a b : ℕ) (hab : a + 2 ≤ b) (hb : b < L) (t : Fin L) :
    cyclePerm3 L a b hab hb t =
      if h1 : t.1 ≤ a then ⟨t.1, t.2⟩
      else if h2 : t.1 ≤ a + (L - b) then ⟨b + (t.1 - (a + 1)), by omega⟩
      else ⟨a + 1 + (t.1 - (a + L - b + 1)), by omega⟩ := rfl

/-- Deterministic Hamiltonicity: every sufficiently large quasirandom graph has a Hamiltonian cycle. -/
lemma exists_hamCycle {V : Type*} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) [DecidableRel E]
    (hE_symm : ∀ u v, E u v → E v u) (hE_irrefl : ∀ v, ¬ E v v)
    (hn : 1000 ≤ Fintype.card V)
    (hdeg : ∀ v : V, 97 * Fintype.card V ≤ 200 * (Finset.univ.filter fun u => E v u).card)
    (hcodeg : ∀ u v : V, u ≠ v →
      200 * (Finset.univ.filter fun w => E u w ∧ E v w).card ≤ 53 * Fintype.card V) :
    ∃ c : Fin (Fintype.card V) ≃ V,
      ∀ i : Fin (Fintype.card V),
        E (c i) (c ⟨(i.1 + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩) := by
  classical
  let n := Fintype.card V
  let IsPath (L : ℕ) (p : Fin L ↪ V) : Prop :=
    ∀ (i : ℕ) (hi : i + 1 < L), E (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)
  let validL : Finset ℕ := (Finset.range (n + 1)).filter fun L => ∃ p : Fin L ↪ V, IsPath L p
  have hvalid_ne : validL.Nonempty := by
    have hVne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    rcases hVne with ⟨v0⟩
    refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    exact ⟨⟨fun _ => v0, fun a b _ => Subsingleton.elim a b⟩, fun i hi => by omega⟩
  let L := validL.max' hvalid_ne
  have hL_mem : L ∈ validL := Finset.max'_mem validL hvalid_ne
  have hL_le : L ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hL_mem).1)
  have hL_max : ∀ L' ≤ n, (∃ p : Fin L' ↪ V, IsPath L' p) → L' ≤ L := fun L' hle hex =>
    Finset.le_max' validL L' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hex⟩)
  rcases (Finset.mem_filter.mp hL_mem).2 with ⟨p, hp⟩
  have hL_pos : 0 < L := by
    have h1 : 1 ∈ validL := by
      have hVne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      rcases hVne with ⟨v0⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        ⟨⟨fun _ => v0, fun a b _ => Subsingleton.elim a b⟩, fun i hi => by omega⟩⟩
    have := Finset.le_max' validL 1 h1
    omega
  -- All neighbors of `p 0` and `p (L - 1)` lie on `p`.
  have hnbr_first : ∀ w : V, E (p ⟨0, hL_pos⟩) w → ∃ k : Fin L, p k = w := by
    intro w hw
    by_contra hnot
    push Not at hnot
    have hL1_le : L + 1 ≤ n := by
      have hcard_lt : (Finset.univ.image p).card < Fintype.card V := by
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, fun heq => ?_⟩
        have hw_mem : w ∈ Finset.univ.image p := by rw [heq]; exact Finset.mem_univ w
        rcases Finset.mem_image.mp hw_mem with ⟨k, _, hk⟩
        exact hnot k hk
      rw [Finset.card_image_of_injective _ p.injective, Finset.card_univ, Fintype.card_fin] at hcard_lt
      omega
    let p' : Fin (L + 1) ↪ V :=
      ⟨fun t => if h : t.1 = 0 then w else p ⟨t.1 - 1, by omega⟩, by
        intro a b hab
        dsimp only at hab
        split_ifs at hab with ha hb hb
        · exact Fin.ext (by omega)
        · exact (hnot ⟨b.1 - 1, by omega⟩ hab.symm).elim
        · exact (hnot ⟨a.1 - 1, by omega⟩ hab).elim
        · have := p.injective hab
          exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)⟩
    have hp'_apply : ∀ t : Fin (L + 1),
        p' t = if h : t.1 = 0 then w else p ⟨t.1 - 1, by omega⟩ := fun _ => rfl
    have hp' : IsPath (L + 1) p' := by
      intro i hi
      rw [hp'_apply, hp'_apply]
      dsimp only
      by_cases hi0 : i = 0
      · subst hi0
        rw [dif_pos rfl, dif_neg (by omega)]
        exact hE_symm _ _ hw
      · rw [dif_neg hi0, dif_neg (by omega)]
        have hstep := hp (i - 1) (by omega)
        convert hstep using 2
        exact Fin.ext (by dsimp only; omega)
    have := hL_max (L + 1) hL1_le ⟨p', hp'⟩
    omega
  have hnbr_last : ∀ w : V, E (p ⟨L - 1, by omega⟩) w → ∃ k : Fin L, p k = w := by
    intro w hw
    by_contra hnot
    push Not at hnot
    have hL1_le : L + 1 ≤ n := by
      have hcard_lt : (Finset.univ.image p).card < Fintype.card V := by
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, fun heq => ?_⟩
        have hw_mem : w ∈ Finset.univ.image p := by rw [heq]; exact Finset.mem_univ w
        rcases Finset.mem_image.mp hw_mem with ⟨k, _, hk⟩
        exact hnot k hk
      rw [Finset.card_image_of_injective _ p.injective, Finset.card_univ, Fintype.card_fin] at hcard_lt
      omega
    let p' : Fin (L + 1) ↪ V :=
      ⟨fun t => if h : t.1 < L then p ⟨t.1, h⟩ else w, by
        intro a b hab
        dsimp only at hab
        split_ifs at hab with ha hb hb
        · have := congrArg Fin.val (p.injective hab); dsimp at this; exact Fin.ext this
        · exact (hnot ⟨a.1, ha⟩ hab).elim
        · exact (hnot ⟨b.1, hb⟩ hab.symm).elim
        · exact Fin.ext (by omega)⟩
    have hp'_apply : ∀ t : Fin (L + 1),
        p' t = if h : t.1 < L then p ⟨t.1, h⟩ else w := fun _ => rfl
    have hp' : IsPath (L + 1) p' := by
      intro i hi
      rw [hp'_apply, hp'_apply]
      dsimp only
      by_cases hiL : i + 1 < L
      · have hi' : i < L := by omega
        rw [dif_pos hi', dif_pos hiL]
        exact hp i hiL
      · have hi_eq : i = L - 1 := by omega
        have hi' : i < L := by omega
        rw [dif_pos hi', dif_neg hiL]
        convert hw using 2; exact Fin.ext hi_eq
    have := hL_max (L + 1) hL1_le ⟨p', hp'⟩
    omega
  -- Bound `L` from below using `deg (p 0)`.
  have hL_ge : 97 * n ≤ 200 * L := by
    have hsub : (Finset.univ.filter fun w => E (p ⟨0, hL_pos⟩) w) ⊆ Finset.univ.image p := by
      intro w hw
      rcases hnbr_first w (Finset.mem_filter.mp hw).2 with ⟨k, rfl⟩
      exact Finset.mem_image_of_mem p (Finset.mem_univ k)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ p.injective, Finset.card_univ, Fintype.card_fin] at hcard
    have := hdeg (p ⟨0, hL_pos⟩)
    omega
  -- Prove there exists a cycle permutation `π : Fin L ≃ Fin L` of the `L` vertices of `p`.
  have hcycle : ∃ π : Fin L ≃ Fin L,
      ∀ t : Fin L, E (p (π t)) (p (π ⟨(t.1 + 1) % L, Nat.mod_lt _ hL_pos⟩)) := by
    let M : ℕ := L / 2
    let L1 : Finset (Fin L) := Finset.univ.filter fun i =>
      i.1 < M ∧ ∃ hi : i.1 + 1 < L, E (p ⟨0, hL_pos⟩) (p ⟨i.1 + 1, hi⟩)
    let R1 : Finset (Fin L) := Finset.univ.filter fun i =>
      M ≤ i.1 ∧ i.1 + 1 < L ∧ ∃ hi : i.1 + 1 < L, E (p ⟨0, hL_pos⟩) (p ⟨i.1 + 1, hi⟩)
    let L2 : Finset (Fin L) := Finset.univ.filter fun i =>
      i.1 < M ∧ E (p ⟨L - 1, by omega⟩) (p i)
    let R2 : Finset (Fin L) := Finset.univ.filter fun i =>
      M ≤ i.1 ∧ i.1 + 1 < L ∧ E (p ⟨L - 1, by omega⟩) (p i)
    have hL1R1_disj : Disjoint L1 R1 := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
    have hL2R2_disj : Disjoint L2 R2 := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
    have hdeg1_eq : (Finset.univ.filter fun w => E (p ⟨0, hL_pos⟩) w).card ≤ L1.card + R1.card := by
      rw [← Finset.card_union_of_disjoint hL1R1_disj]
      refine Finset.card_le_card_of_injOn (fun w =>
          if h : ∃ k : Fin L, p k = w then
            let k := Classical.choose h
            ⟨k.1 - 1, by omega⟩
          else ⟨0, hL_pos⟩) ?_ ?_
      · intro w hw
        have hwE : E (p ⟨0, hL_pos⟩) w := (Finset.mem_filter.mp hw).2
        have hex := hnbr_first w hwE
        dsimp only
        rw [dif_pos hex]
        set k := Classical.choose hex
        have hk : p k = w := Classical.choose_spec hex
        have hk_pos : 0 < k.1 := by
          by_contra h0
          have hk0 : k = ⟨0, hL_pos⟩ := Fin.ext (by dsimp only; omega)
          rw [hk0] at hk; rw [← hk] at hwE; exact hE_irrefl _ hwE
        have hstep : E (p ⟨0, hL_pos⟩) (p ⟨(k.1 - 1) + 1, by omega⟩) := by
          have heq : (⟨(k.1 - 1) + 1, by omega⟩ : Fin L) = k := Fin.ext (by dsimp only; omega)
          rw [heq, hk]; exact hwE
        by_cases hkM : k.1 - 1 < M
        · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, hstep⟩)
          · exact hkM
          · dsimp only; omega
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, hstep⟩)
          · dsimp only; omega
          · dsimp only; omega
          · dsimp only; omega
      · intro w₁ hw₁ w₂ hw₂ heq
        have hex₁ := hnbr_first w₁ (Finset.mem_filter.mp hw₁).2
        have hex₂ := hnbr_first w₂ (Finset.mem_filter.mp hw₂).2
        dsimp only at heq
        rw [dif_pos hex₁, dif_pos hex₂] at heq
        set k₁ := Classical.choose hex₁
        set k₂ := Classical.choose hex₂
        have hk₁ : p k₁ = w₁ := Classical.choose_spec hex₁
        have hk₂ : p k₂ = w₂ := Classical.choose_spec hex₂
        have hk1_pos : 0 < k₁.1 := by
          by_contra h0
          have : k₁ = ⟨0, hL_pos⟩ := Fin.ext (by dsimp only; omega)
          rw [this] at hk₁; exact hE_irrefl _ (hk₁ ▸ (Finset.mem_filter.mp hw₁).2)
        have hk2_pos : 0 < k₂.1 := by
          by_contra h0
          have : k₂ = ⟨0, hL_pos⟩ := Fin.ext (by dsimp only; omega)
          rw [this] at hk₂; exact hE_irrefl _ (hk₂ ▸ (Finset.mem_filter.mp hw₂).2)
        have hv : k₁.1 - 1 = k₂.1 - 1 := congrArg Fin.val heq
        have hk_eq : k₁ = k₂ := Fin.ext (by omega)
        rw [← hk₁, ← hk₂, hk_eq]
    have hdeg2_eq : (Finset.univ.filter fun w => E (p ⟨L - 1, by omega⟩) w).card ≤ L2.card + R2.card := by
      rw [← Finset.card_union_of_disjoint hL2R2_disj]
      refine Finset.card_le_card_of_injOn (fun w =>
          if h : ∃ k : Fin L, p k = w then Classical.choose h else ⟨0, hL_pos⟩) ?_ ?_
      · intro w hw
        have hwE : E (p ⟨L - 1, by omega⟩) w := (Finset.mem_filter.mp hw).2
        have hex := hnbr_last w hwE
        dsimp only
        rw [dif_pos hex]
        set k := Classical.choose hex
        have hk : p k = w := Classical.choose_spec hex
        have hk_lt : k.1 + 1 < L := by
          by_contra h0
          have : k = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [this] at hk; exact hE_irrefl _ (hk ▸ hwE)
        by_cases hkM : k.1 < M
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkM, hk ▸ hwE⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hk_lt, hk ▸ hwE⟩)
      · intro w₁ hw₁ w₂ hw₂ heq
        have hex₁ := hnbr_last w₁ (Finset.mem_filter.mp hw₁).2
        have hex₂ := hnbr_last w₂ (Finset.mem_filter.mp hw₂).2
        dsimp only at heq
        rw [dif_pos hex₁, dif_pos hex₂] at heq
        rw [← Classical.choose_spec hex₁, ← Classical.choose_spec hex₂, heq]
    have hsum1_ge : 97 * n ≤ 200 * (L1.card + R1.card) := by
      have := hdeg (p ⟨0, hL_pos⟩); omega
    have hsum2_ge : 97 * n ≤ 200 * (L2.card + R2.card) := by
      have := hdeg (p ⟨L - 1, by omega⟩); omega
    -- Subcase A: `L1 ∩ L2 ≠ ∅` or `R1 ∩ R2 ≠ ∅` gives an immediate Dirac cycle.
    by_cases hdirac : (L1 ∩ L2).Nonempty ∨ (R1 ∩ R2).Nonempty
    · have hex_i : ∃ i : Fin L, ∃ hi : i.1 + 1 < L,
          E (p ⟨0, hL_pos⟩) (p ⟨i.1 + 1, hi⟩) ∧ E (p ⟨L - 1, by omega⟩) (p i) := by
        rcases hdirac with ⟨i, hi⟩ | ⟨i, hi⟩
        · rcases Finset.mem_inter.mp hi with ⟨h1, h2⟩
          rcases (Finset.mem_filter.mp h1).2 with ⟨_, hi', hE1⟩
          exact ⟨i, hi', hE1, (Finset.mem_filter.mp h2).2.2⟩
        · rcases Finset.mem_inter.mp hi with ⟨h1, h2⟩
          rcases (Finset.mem_filter.mp h1).2 with ⟨_, _, hi', hE1⟩
          exact ⟨i, hi', hE1, (Finset.mem_filter.mp h2).2.2.2⟩
      rcases hex_i with ⟨i, hi, hE1, hE2⟩
      refine ⟨cyclePerm1 L i.1 hi, fun t => ?_⟩
      rw [cyclePerm1_apply, cyclePerm1_apply]
      dsimp only
      by_cases ht1 : t.1 < i.1
      · have htn : (t.1 + 1) % L = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
        rw [dif_pos (by omega), dif_pos (by omega)]
        convert hp t.1 (by omega) using 2; exact Fin.ext htn
      · by_cases ht2 : t.1 = i.1
        · have htn : (t.1 + 1) % L = i.1 + 1 := by rw [ht2]; exact Nat.mod_eq_of_lt hi
          rw [dif_pos (by omega), dif_neg (by omega)]
          have heq1 : (⟨t.1, t.2⟩ : Fin L) = i := Fin.ext ht2
          have heq2 : (⟨L - 1 - ((t.1 + 1) % L - (i.1 + 1)), by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [heq1, heq2]; exact hE_symm _ _ hE2
        · by_cases ht3 : t.1 + 1 < L
          · have htn : (t.1 + 1) % L = t.1 + 1 := Nat.mod_eq_of_lt ht3
            rw [dif_neg (by omega), dif_neg (by omega)]
            have hidx : L - 1 - (t.1 - (i.1 + 1)) = (L - 1 - ((t.1 + 1) % L - (i.1 + 1))) + 1 := by omega
            have hstep := hp (L - 1 - ((t.1 + 1) % L - (i.1 + 1))) (by omega)
            refine hE_symm _ _ ?_
            convert hstep using 2; exact Fin.ext (by dsimp only; exact hidx)
          · have ht_last : t.1 = L - 1 := by omega
            have htn : (t.1 + 1) % L = 0 := by rw [show t.1 + 1 = L by omega, Nat.mod_self]
            rw [dif_neg (by omega), dif_pos (by omega)]
            have heq1 : (⟨L - 1 - (t.1 - (i.1 + 1)), by omega⟩ : Fin L) = ⟨i.1 + 1, hi⟩ :=
              Fin.ext (by dsimp only; omega)
            have heq2 : (⟨(t.1 + 1) % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = ⟨0, hL_pos⟩ :=
              Fin.ext htn
            rw [heq1, heq2]; exact hE_symm _ _ hE1
    · -- Subcase B: `L1 ∩ L2 = ∅` and `R1 ∩ R2 = ∅`.
      push Not at hdirac
      have hdisjL : Disjoint L1 L2 := Finset.disjoint_iff_inter_eq_empty.mpr hdirac.1
      have hdisjR : Disjoint R1 R2 := Finset.disjoint_iff_inter_eq_empty.mpr hdirac.2
      have hL_cap : L1.card + L2.card ≤ M := by
        rw [← Finset.card_union_of_disjoint hdisjL]
        calc (L1 ∪ L2).card ≤ (Finset.univ.filter fun i : Fin L => i.1 < M).card := by
              refine Finset.card_le_card fun i hi => ?_
              rcases Finset.mem_union.mp hi with h | h
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.1⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.1⟩
          _ = M := by
              have hbij : (Finset.univ.filter fun i : Fin L => i.1 < M).card = (Finset.range M).card := by
                refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
                · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
                · intro i₁ _ i₂ _ h; exact Fin.ext h
                · intro k hk
                  have hlt := Finset.mem_range.mp hk
                  exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
              rw [hbij, Finset.card_range]
      have hR_cap : R1.card + R2.card ≤ L - M := by
        rw [← Finset.card_union_of_disjoint hdisjR]
        calc (R1 ∪ R2).card ≤ (Finset.univ.filter fun i : Fin L => M ≤ i.1).card := by
              refine Finset.card_le_card fun i hi => ?_
              rcases Finset.mem_union.mp hi with h | h
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.1⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.1⟩
          _ = L - M := by
              have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin L)))
                (p := fun i : Fin L => i.1 < M)
              have hltM : (Finset.univ.filter fun i : Fin L => i.1 < M).card = M := by
                have hbij : (Finset.univ.filter fun i : Fin L => i.1 < M).card = (Finset.range M).card := by
                  refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
                  · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
                  · intro i₁ _ i₂ _ h; exact Fin.ext h
                  · intro k hk
                    have hlt := Finset.mem_range.mp hk
                    exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
                rw [hbij, Finset.card_range]
              have hnot_eq : (Finset.univ.filter fun i : Fin L => ¬ i.1 < M) =
                  Finset.univ.filter (fun i : Fin L => M ≤ i.1) := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
              rw [hnot_eq, hltM, Finset.card_univ, Fintype.card_fin] at hpart
              omega
      by_cases hL1_big : 20 * n ≤ 100 * L1.card
      · -- Subcase B1: `|L1| ≥ 0.20 n` and `|R2| ≥ 0.18 n`.
        have hR2_big : 15 * n ≤ 100 * R2.card := by omega
        let S : Finset V := L1.image p
        let T : Finset V := R2.image (fun j => if hj : j.1 + 1 < L then p ⟨j.1 + 1, hj⟩ else p ⟨0, hL_pos⟩)
        have hS_card : S.card = L1.card := Finset.card_image_of_injective L1 p.injective
        have hT_card : T.card = R2.card := by
          refine Finset.card_image_of_injOn ?_
          intro j₁ hj₁ j₂ hj₂ heq
          have h1 : j₁.1 + 1 < L := (Finset.mem_filter.mp hj₁).2.2.1
          have h2 : j₂.1 + 1 < L := (Finset.mem_filter.mp hj₂).2.2.1
          dsimp only at heq
          rw [dif_pos h1, dif_pos h2] at heq
          have := congrArg Fin.val (p.injective heq)
          dsimp at this; exact Fin.ext (by omega)
        have hST_disj : Disjoint S T := by
          rw [Finset.disjoint_left]; intro v hvS hvT
          rcases Finset.mem_image.mp hvS with ⟨i, hi, rfl⟩
          rcases Finset.mem_image.mp hvT with ⟨j, hj, hjeq⟩
          have hiM : i.1 < M := (Finset.mem_filter.mp hi).2.1
          have hjM : M ≤ j.1 := (Finset.mem_filter.mp hj).2.1
          have hjL : j.1 + 1 < L := (Finset.mem_filter.mp hj).2.2.1
          rw [dif_pos hjL] at hjeq
          have := congrArg Fin.val (p.injective hjeq); dsimp at this; omega
        obtain ⟨u, huS, w, hwT, huw⟩ :=
          quasirandom_has_edge E hE_symm hn hdeg hcodeg S T hST_disj (by omega) (by omega)
        rcases Finset.mem_image.mp huS with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp hwT with ⟨j, hj, rfl⟩
        have hiM : i.1 < M := (Finset.mem_filter.mp hi).2.1
        rcases (Finset.mem_filter.mp hi).2.2 with ⟨hiL, hE_0i⟩
        have hjM : M ≤ j.1 := (Finset.mem_filter.mp hj).2.1
        have hjL : j.1 + 1 < L := (Finset.mem_filter.mp hj).2.2.1
        have hE_Lj : E (p ⟨L - 1, by omega⟩) (p j) := (Finset.mem_filter.mp hj).2.2.2
        rw [dif_pos hjL] at huw
        refine ⟨cyclePerm2 L i.1 j.1 (by omega) hjL, fun t => ?_⟩
        rw [cyclePerm2_apply, cyclePerm2_apply]
        dsimp only
        by_cases ht1 : t.1 < i.1
        · have htn : (t.1 + 1) % L = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
          rw [dif_pos (by omega), dif_pos (by omega)]
          convert hp t.1 (by omega) using 2; exact Fin.ext htn
        · by_cases ht2 : t.1 = i.1
          · have htn : (t.1 + 1) % L = i.1 + 1 := by rw [ht2]; exact Nat.mod_eq_of_lt (by omega)
            rw [dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
            have heq1 : (⟨t.1, t.2⟩ : Fin L) = i := Fin.ext ht2
            have heq2 : (⟨j.1 + 1 + ((t.1 + 1) % L - (i.1 + 1)), by omega⟩ : Fin L) = ⟨j.1 + 1, hjL⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [heq1, heq2]; exact huw
          · by_cases ht3 : t.1 < i.1 + (L - 1 - j.1)
            · have htn : (t.1 + 1) % L = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
              rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
              have hstep := hp (j.1 + 1 + (t.1 - (i.1 + 1))) (by omega)
              convert hstep using 2; exact Fin.ext (by dsimp only; omega)
            · by_cases ht4 : t.1 = i.1 + (L - 1 - j.1)
              · have htn : (t.1 + 1) % L = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
                rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_neg (by omega)]
                have heq1 : (⟨j.1 + 1 + (t.1 - (i.1 + 1)), by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                have heq2 : (⟨j.1 - ((t.1 + 1) % L - (i.1 + L - j.1)), by omega⟩ : Fin L) = j :=
                  Fin.ext (by dsimp only; omega)
                rw [heq1, heq2]; exact hE_Lj
              · by_cases ht5 : t.1 + 1 < L
                · have htn : (t.1 + 1) % L = t.1 + 1 := Nat.mod_eq_of_lt ht5
                  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
                  have hstep := hp (j.1 - ((t.1 + 1) % L - (i.1 + L - j.1))) (by omega)
                  refine hE_symm _ _ ?_
                  convert hstep using 2; exact Fin.ext (by dsimp only; omega)
                · have htn : (t.1 + 1) % L = 0 := by rw [show t.1 + 1 = L by omega, Nat.mod_self]
                  rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
                  have heq1 : (⟨j.1 - (t.1 - (i.1 + L - j.1)), by omega⟩ : Fin L) = ⟨i.1 + 1, hiL⟩ :=
                    Fin.ext (by dsimp only; omega)
                  have heq2 : (⟨(t.1 + 1) % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = ⟨0, hL_pos⟩ :=
                    Fin.ext htn
                  rw [heq1, heq2]; exact hE_symm _ _ hE_0i
      · -- Subcase B2: `|L1| < 0.20 n` ⇒ `|R1| ≥ 0.285 n` and `|L2| ≥ 0.270 n`.
        let L2' : Finset (Fin L) := L2.filter fun x => 0 < x.1
        let R1' : Finset (Fin L) := R1.filter fun y => y.1 + 2 < L
        have hL2'_ge : L2.card - 1 ≤ L2'.card := by
          have hsub : L2.erase ⟨0, hL_pos⟩ ⊆ L2' := by
            intro x hx
            rcases Finset.mem_erase.mp hx with ⟨hne, hx2⟩
            exact Finset.mem_filter.mpr ⟨hx2, by
              by_contra h0; exact hne (Fin.ext (by dsimp only; omega))⟩
          have := Finset.card_le_card hsub
          have := Finset.card_erase_le (s := L2) (a := ⟨0, hL_pos⟩)
          have hle := Finset.pred_card_le_card_erase (s := L2) (a := ⟨0, hL_pos⟩)
          omega
        have hR1'_ge : R1.card - 1 ≤ R1'.card := by
          have hsub : R1.erase ⟨L - 2, by omega⟩ ⊆ R1' := by
            intro y hy
            rcases Finset.mem_erase.mp hy with ⟨hne, hy1⟩
            have hyL : y.1 + 1 < L := (Finset.mem_filter.mp hy1).2.2.1
            exact Finset.mem_filter.mpr ⟨hy1, by
              by_contra h0; exact hne (Fin.ext (by dsimp only; omega))⟩
          have := Finset.card_le_card hsub
          have hle := Finset.pred_card_le_card_erase (s := R1) (a := ⟨L - 2, by omega⟩)
          omega
        let S : Finset V := L2'.image (fun x => p ⟨x.1 - 1, by omega⟩)
        let T : Finset V := R1'.image (fun y => if hy : y.1 + 2 < L then p ⟨y.1 + 2, hy⟩ else p ⟨0, hL_pos⟩)
        have hS_card : S.card = L2'.card := by
          refine Finset.card_image_of_injOn ?_
          intro x₁ hx₁ x₂ hx₂ heq
          have h1 : 0 < x₁.1 := (Finset.mem_filter.mp hx₁).2
          have h2 : 0 < x₂.1 := (Finset.mem_filter.mp hx₂).2
          have := congrArg Fin.val (p.injective heq); dsimp at this; exact Fin.ext (by omega)
        have hT_card : T.card = R1'.card := by
          refine Finset.card_image_of_injOn ?_
          intro y₁ hy₁ y₂ hy₂ heq
          have h1 : y₁.1 + 2 < L := (Finset.mem_filter.mp hy₁).2
          have h2 : y₂.1 + 2 < L := (Finset.mem_filter.mp hy₂).2
          dsimp only at heq
          rw [dif_pos h1, dif_pos h2] at heq
          have := congrArg Fin.val (p.injective heq); dsimp at this; exact Fin.ext (by omega)
        have hST_disj : Disjoint S T := by
          rw [Finset.disjoint_left]; intro v hvS hvT
          rcases Finset.mem_image.mp hvS with ⟨x, hx, rfl⟩
          rcases Finset.mem_image.mp hvT with ⟨y, hy, hyeq⟩
          have hxM : x.1 < M := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1
          have hyM : M ≤ y.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2.1
          have hyL : y.1 + 2 < L := (Finset.mem_filter.mp hy).2
          rw [dif_pos hyL] at hyeq
          have := congrArg Fin.val (p.injective hyeq); dsimp at this; omega
        obtain ⟨u, huS, w, hwT, huw⟩ :=
          quasirandom_has_edge E hE_symm hn hdeg hcodeg S T hST_disj (by omega) (by omega)
        rcases Finset.mem_image.mp huS with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp hwT with ⟨y, hy, rfl⟩
        have hx0 : 0 < x.1 := (Finset.mem_filter.mp hx).2
        have hxM : x.1 < M := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1
        have hE_Lx : E (p ⟨L - 1, by omega⟩) (p x) :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.2
        have hyL2 : y.1 + 2 < L := (Finset.mem_filter.mp hy).2
        have hyM : M ≤ y.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2.1
        rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2.2.2 with ⟨hyL1, hE_0y⟩
        rw [dif_pos hyL2] at huw
        let a : ℕ := x.1 - 1
        let b : ℕ := y.1 + 2
        refine ⟨cyclePerm3 L a b (by omega) hyL2, fun t => ?_⟩
        rw [cyclePerm3_apply, cyclePerm3_apply]
        dsimp only
        by_cases ht1 : t.1 < a
        · have htn : (t.1 + 1) % L = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
          rw [dif_pos (by omega), dif_pos (by omega)]
          convert hp t.1 (by omega) using 2; exact Fin.ext htn
        · by_cases ht2 : t.1 = a
          · have htn : (t.1 + 1) % L = a + 1 := by rw [ht2]; exact Nat.mod_eq_of_lt (by omega)
            rw [dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
            have heq1 : (⟨t.1, t.2⟩ : Fin L) = ⟨x.1 - 1, by omega⟩ := Fin.ext ht2
            have heq2 : (⟨b + ((t.1 + 1) % L - (a + 1)), by omega⟩ : Fin L) = ⟨y.1 + 2, hyL2⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [heq1, heq2]; exact huw
          · by_cases ht3 : t.1 < a + (L - b)
            · have htn : (t.1 + 1) % L = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
              rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
              have hstep := hp (b + (t.1 - (a + 1))) (by omega)
              convert hstep using 2; exact Fin.ext (by dsimp only; omega)
            · by_cases ht4 : t.1 = a + (L - b)
              · have htn : (t.1 + 1) % L = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
                rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_neg (by omega)]
                have heq1 : (⟨b + (t.1 - (a + 1)), by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                have heq2 : (⟨a + 1 + ((t.1 + 1) % L - (a + L - b + 1)), by omega⟩ : Fin L) = x :=
                  Fin.ext (by dsimp only; omega)
                rw [heq1, heq2]; exact hE_Lx
              · by_cases ht5 : t.1 + 1 < L
                · have htn : (t.1 + 1) % L = t.1 + 1 := Nat.mod_eq_of_lt ht5
                  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
                  have hstep := hp (a + 1 + (t.1 - (a + L - b + 1))) (by omega)
                  convert hstep using 2; exact Fin.ext (by dsimp only; omega)
                · have htn : (t.1 + 1) % L = 0 := by rw [show t.1 + 1 = L by omega, Nat.mod_self]
                  rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
                  have heq1 : (⟨a + 1 + (t.1 - (a + L - b + 1)), by omega⟩ : Fin L) = ⟨y.1 + 1, hyL1⟩ :=
                    Fin.ext (by dsimp only; omega)
                  have heq2 : (⟨(t.1 + 1) % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = ⟨0, hL_pos⟩ :=
                    Fin.ext htn
                  rw [heq1, heq2]; exact hE_symm _ _ hE_0y
  -- Prove `L = n`: otherwise an outside vertex has a neighbor on the cycle, giving a path of length `L + 1`.
  rcases hcycle with ⟨π, hπ⟩
  have hLn : L = n := by
    by_contra hne
    have hL_lt : L < n := by omega
    let A : Finset V := Finset.univ.image p
    let B : Finset V := Finset.univ \ A
    have hA_card : A.card = L := by
      rw [Finset.card_image_of_injective _ p.injective, Finset.card_univ, Fintype.card_fin]
    have hB_card : B.card = n - L := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hA_card]
    have hex_edge : ∃ w ∈ B, ∃ r : Fin L, E w (p (π r)) := by
      by_cases hB_big : 15 * n ≤ 100 * B.card
      · have hAB_disj : Disjoint A B := Finset.disjoint_sdiff
        obtain ⟨u, huA, w, hwB, huw⟩ :=
          quasirandom_has_edge E hE_symm hn hdeg hcodeg A B hAB_disj (by omega) hB_big
        rcases Finset.mem_image.mp huA with ⟨k, _, rfl⟩
        exact ⟨w, hwB, π.symm k, by simpa using hE_symm _ _ huw⟩
      · have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
        rcases hB_ne with ⟨w, hwB⟩
        have hnot_sub : ¬ (Finset.univ.filter fun u => E w u) ⊆ B := by
          intro hsub
          have := Finset.card_le_card hsub
          have := hdeg w
          omega
        rcases Finset.not_subset.mp hnot_sub with ⟨u, huN, hu_notB⟩
        have huA : u ∈ A := by
          by_contra hnotA
          exact hu_notB (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnotA⟩)
        rcases Finset.mem_image.mp huA with ⟨k, _, rfl⟩
        exact ⟨w, hwB, π.symm k, by simpa using (Finset.mem_filter.mp huN).2⟩
    rcases hex_edge with ⟨w, hwB, r, hwr⟩
    have hw_notA : ∀ k : Fin L, p k ≠ w := fun k hk =>
      (Finset.mem_sdiff.mp hwB).2 (hk ▸ Finset.mem_image_of_mem p (Finset.mem_univ k))
    let q : Fin (L + 1) ↪ V :=
      ⟨fun t => if h : t.1 = 0 then w else p (π ⟨(r.1 + (t.1 - 1)) % L, Nat.mod_lt _ hL_pos⟩), by
        intro a b hab
        dsimp only at hab
        split_ifs at hab with ha hb hb
        · exact Fin.ext (by omega)
        · exact (hw_notA _ hab.symm).elim
        · exact (hw_notA _ hab).elim
        · have := congrArg Fin.val (π.injective (p.injective hab))
          dsimp at this
          have ha1 : a.1 - 1 < L := by omega
          have hb1 : b.1 - 1 < L := by omega
          have hmod : (r.1 + (a.1 - 1)) % L = (r.1 + (b.1 - 1)) % L := this
          have hdiv : a.1 - 1 = b.1 - 1 := by
            by_cases h1 : r.1 + (a.1 - 1) < L <;> by_cases h2 : r.1 + (b.1 - 1) < L
            · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
            · rw [Nat.mod_eq_of_lt h1,
                Nat.mod_eq_sub_mod (by omega : L ≤ r.1 + (b.1 - 1)),
                Nat.mod_eq_of_lt (by omega)] at hmod; omega
            · rw [Nat.mod_eq_of_lt h2,
                Nat.mod_eq_sub_mod (by omega : L ≤ r.1 + (a.1 - 1)),
                Nat.mod_eq_of_lt (by omega)] at hmod; omega
            · rw [Nat.mod_eq_sub_mod (by omega : L ≤ r.1 + (a.1 - 1)),
                Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_sub_mod (by omega : L ≤ r.1 + (b.1 - 1)),
                Nat.mod_eq_of_lt (by omega)] at hmod; omega
          exact Fin.ext (by omega)⟩
    have hq_apply : ∀ t : Fin (L + 1),
        q t = if h : t.1 = 0 then w else p (π ⟨(r.1 + (t.1 - 1)) % L, Nat.mod_lt _ hL_pos⟩) := fun _ => rfl
    have hq : IsPath (L + 1) q := by
      intro i hi
      rw [hq_apply, hq_apply]
      dsimp only
      by_cases hi0 : i = 0
      · subst hi0
        rw [dif_pos rfl, dif_neg (by omega)]
        have : (⟨(r.1 + (0 + 1 - 1)) % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = r :=
          Fin.ext (by simp [Nat.mod_eq_of_lt r.2])
        rw [this]; exact hwr
      · rw [dif_neg hi0, dif_neg (by omega)]
        have hstep := hπ ⟨(r.1 + (i - 1)) % L, Nat.mod_lt _ hL_pos⟩
        have hidx : (⟨((r.1 + (i - 1)) % L + 1) % L, Nat.mod_lt _ hL_pos⟩ : Fin L) =
            ⟨(r.1 + (i + 1 - 1)) % L, Nat.mod_lt _ hL_pos⟩ := by
          refine Fin.ext ?_
          dsimp only
          rw [Nat.mod_add_mod, show r.1 + (i - 1) + 1 = r.1 + (i + 1 - 1) by omega]
        rwa [hidx] at hstep
    have := hL_max (L + 1) (by omega) ⟨q, hq⟩
    omega
  -- Transport `p ∘ π` along `L = n`.
  let c_fn : Fin n → V := fun i => p (π ⟨i.1, by omega⟩)
  have hc_inj : Function.Injective c_fn := fun i j h => by
    have := congrArg Fin.val (π.injective (p.injective h))
    dsimp at this; exact Fin.ext this
  let c : Fin n ≃ V :=
    Equiv.ofBijective c_fn ((Fintype.bijective_iff_injective_and_card c_fn).mpr ⟨hc_inj, by simp [n]⟩)
  have hc_apply : ∀ i : Fin n, c i = p (π ⟨i.1, by omega⟩) := fun _ => rfl
  refine ⟨c, fun i => ?_⟩
  rw [hc_apply, hc_apply]
  have hstep := hπ ⟨i.1, by omega⟩
  have hidx : (⟨(i.1 + 1) % L, Nat.mod_lt _ hL_pos⟩ : Fin L) =
      ⟨(i.1 + 1) % n, by rw [hLn]; exact Nat.mod_lt _ (by omega)⟩ :=
    Fin.ext (by simp [hLn])
  rwa [hidx] at hstep

/-- Quasirandomness on an `n`-element subset `s` forces `pathCount 1 (1/2) s ≥ n ^ C`. -/
lemma pathCount_ge_of_quasirandom {d n C : ℕ} (s : Finset (Vertex d)) (hs : s.card = n)
    (hn : 1000 + 200 * (C + 1) ≤ n) (hnC : 2 * 3 ^ (C + 2) ≤ n)
    (hdeg : ∀ v ∈ s, 49 * n ≤ 100 * (s.filter fun u => AdjHalf v u).card)
    (hcodeg : ∀ u ∈ s, ∀ v ∈ s, u ≠ v →
      100 * (s.filter fun w => AdjHalf u w ∧ AdjHalf v w).card ≤ 26 * n) :
    n ^ C ≤ pathCount 1 (1 / 2) s := by
  classical
  let k : ℕ := C + 1
  -- Count ordered `(m + 1)`-paths in `s`.
  let Paths (m : ℕ) : Finset (Fin (m + 1) → ↥s) :=
    Finset.univ.filter fun t =>
      Function.Injective t ∧ ∀ i : Fin m, AdjHalf (t i.castSucc).val (t i.succ).val
  have hPaths_card : ∀ m ≤ k, (2 * n / 5) ^ (m + 1) ≤ (Paths m).card := by
    intro m hm
    induction m with
    | zero =>
      have h0 : (Paths 0).card = n := by
        have hall : Paths 0 = Finset.univ := by
          ext t; simp only [Paths, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact ⟨fun a b _ => Fin.ext (by omega), fun i => i.elim0⟩
        rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hs, pow_one]
      rw [h0, pow_one]; omega
    | succ r ih =>
      have hih := ih (by omega)
      -- Each `t ∈ Paths r` extends in at least `2 * n / 5` ways via `Fin.snoc`.
      let extSet (t : Fin (r + 1) → ↥s) : Finset ↥s :=
        Finset.univ.filter fun x : ↥s =>
          AdjHalf (t (Fin.last r)).val x.val ∧ ∀ i : Fin (r + 1), x ≠ t i
      have hext_card : ∀ t ∈ Paths r, 2 * n / 5 ≤ (extSet t).card := by
        intro t _
        have hnbr : (Finset.univ.filter fun x : ↥s => AdjHalf (t (Fin.last r)).val x.val).card =
            (s.filter fun u => AdjHalf (t (Fin.last r)).val u).card := by
          refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
          · intro x hx; exact Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩
          · intro x₁ _ x₂ _ h; exact Subtype.ext h
          · intro u hu
            rcases Finset.mem_filter.mp hu with ⟨hus, hAdj⟩
            exact ⟨⟨u, hus⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAdj⟩, rfl⟩
        have hdiff : (Finset.univ.filter fun x : ↥s => AdjHalf (t (Fin.last r)).val x.val) \
            Finset.univ.image t ⊆ extSet t := by
          intro x hx
          rcases Finset.mem_sdiff.mp hx with ⟨hAdj, hnot⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hAdj).2, fun i hi => ?_⟩
          exact hnot (hi ▸ Finset.mem_image_of_mem t (Finset.mem_univ i))
        have hc1 := Finset.card_le_card hdiff
        have hc2 := Finset.le_card_sdiff (Finset.univ.image t)
          (Finset.univ.filter fun x : ↥s => AdjHalf (t (Fin.last r)).val x.val)
        have himg : (Finset.univ.image t).card ≤ r + 1 := by
          calc (Finset.univ.image t).card ≤ (Finset.univ : Finset (Fin (r + 1))).card :=
                Finset.card_image_le
            _ = r + 1 := by simp
        have hd := hdeg (t (Fin.last r)).val (t (Fin.last r)).2
        omega
      have htot : (Paths r).card * (2 * n / 5) ≤ (Paths (r + 1)).card := by
        calc (Paths r).card * (2 * n / 5)
            = ∑ _t ∈ Paths r, (2 * n / 5) := by simp [Finset.sum_const]
          _ ≤ ∑ t ∈ Paths r, (extSet t).card := Finset.sum_le_sum hext_card
          _ = ((Paths r).sigma extSet).card := by rw [Finset.card_sigma]
          _ ≤ (Paths (r + 1)).card := by
              refine Finset.card_le_card_of_injOn (fun p => Fin.snoc p.1 p.2) ?_ ?_
              · rintro ⟨t, x⟩ hp
                rcases Finset.mem_sigma.mp hp with ⟨ht, hx⟩
                rcases (Finset.mem_filter.mp ht).2 with ⟨ht_inj, ht_adj⟩
                rcases (Finset.mem_filter.mp hx).2 with ⟨hx_adj, hx_ne⟩
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
                · intro a b
                  refine Fin.lastCases ?_ (fun a' => ?_) a <;>
                  refine Fin.lastCases ?_ (fun b' => ?_) b <;>
                  intro hab
                  · rfl
                  · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
                    exact (hx_ne b' hab).elim
                  · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
                    exact (hx_ne a' hab.symm).elim
                  · simp only [Fin.snoc_castSucc] at hab
                    exact congrArg Fin.castSucc (ht_inj hab)
                · intro i
                  refine Fin.lastCases ?_ (fun i' => ?_) i
                  · simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
                    exact hx_adj
                  · have h2 : i'.castSucc.succ = (i'.succ).castSucc := by
                      ext; simp
                    dsimp only
                    rw [h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
                    exact ht_adj i'
              · rintro ⟨t₁, x₁⟩ _ ⟨t₂, x₂⟩ _ h
                have hx : x₁ = x₂ := by
                  have := congrFun h (Fin.last (r + 1))
                  simpa using this
                have ht : t₁ = t₂ := by
                  funext i
                  have := congrFun h i.castSucc
                  simpa using this
                exact Sigma.ext ht (heq_of_eq hx)
      calc (2 * n / 5) ^ (r + 1 + 1) = (2 * n / 5) ^ (r + 1) * (2 * n / 5) := pow_succ _ _
        _ ≤ (Paths r).card * (2 * n / 5) := Nat.mul_le_mul_right _ hih
        _ ≤ (Paths (r + 1)).card := htot
  -- Extend every `t ∈ Paths k` to an oriented Hamilton path on `s`.
  have hextend : ∀ t ∈ Paths k,
      ∃ p : Fin s.card ≃ ↥s, pathOrdering 1 (1 / 2) s p ∧
        ∀ i : Fin (k + 1), p ⟨i.1, by omega⟩ = t i := by
    intro t ht
    rcases (Finset.mem_filter.mp ht).2 with ⟨ht_inj, ht_adj⟩
    let Del : Finset ↥s := Finset.univ.image (fun i : Fin k => t i.castSucc)
    have hDel_card : Del.card = k := by
      rw [Finset.card_image_of_injective _ (fun a b h => Fin.castSucc_injective _ (ht_inj h)),
        Finset.card_univ, Fintype.card_fin]
    let V' := {x : ↥s // x ∉ Del}
    have hV'_card : Fintype.card V' = n - k := by
      have h1 : Fintype.card V' = (Finset.univ.filter fun x : ↥s => x ∉ Del).card :=
        Fintype.card_subtype _
      have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ↥s))
        (p := fun x : ↥s => x ∈ Del)
      have h3 : (Finset.univ.filter fun x : ↥s => x ∈ Del) = Del := by ext x; simp
      rw [h3, hDel_card, Finset.card_univ, Fintype.card_coe, hs] at h2
      omega
    let E' : V' → V' → Prop := fun x y => AdjHalf x.val.val y.val.val
    have hE'_symm : ∀ x y : V', E' x y → E' y x := fun x y ⟨h1, h2⟩ =>
      ⟨by rw [hammingDist_comm]; exact h1, by rw [hammingDist_comm]; exact h2⟩
    have hE'_irrefl : ∀ x : V', ¬ E' x x := fun x ⟨h1, _⟩ => by simp at h1
    have hdeg' : ∀ x : V', 97 * Fintype.card V' ≤ 200 * (Finset.univ.filter fun y : V' => E' x y).card := by
      intro x
      have hfull := hdeg x.val.val x.val.2
      have hcard_s : (s.filter fun u => AdjHalf x.val.val u).card ≤
          (Finset.univ.filter fun y : V' => E' x y).card + k := by
        have h1 : (s.filter fun u => AdjHalf x.val.val u).card =
            (Finset.univ.filter fun y : ↥s => AdjHalf x.val.val y.val).card := by
          symm
          refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
          · intro y hy; exact Finset.mem_filter.mpr ⟨y.2, (Finset.mem_filter.mp hy).2⟩
          · intro y₁ _ y₂ _ h; exact Subtype.ext h
          · intro u hu
            rcases Finset.mem_filter.mp hu with ⟨hus, hA⟩
            exact ⟨⟨u, hus⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩, rfl⟩
        have h2 : (Finset.univ.filter fun y : ↥s => AdjHalf x.val.val y.val).card ≤
            ((Finset.univ.filter fun y : ↥s => AdjHalf x.val.val y.val) \ Del).card + Del.card := by
          have := Finset.le_card_sdiff Del (Finset.univ.filter fun y : ↥s => AdjHalf x.val.val y.val)
          omega
        have h3 : ((Finset.univ.filter fun y : ↥s => AdjHalf x.val.val y.val) \ Del).card =
            (Finset.univ.filter fun y : V' => E' x y).card := by
          symm
          refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
          · intro y hy
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩, y.2⟩
          · intro y₁ _ y₂ _ h; exact Subtype.ext h
          · intro y hy
            rcases Finset.mem_sdiff.mp hy with ⟨hA, hnot⟩
            exact ⟨⟨y, hnot⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hA).2⟩, rfl⟩
        rw [h1, ← h3, ← hDel_card]; exact h2
      rw [hV'_card]; omega
    have hcodeg' : ∀ x y : V', x ≠ y →
        200 * (Finset.univ.filter fun z : V' => E' x z ∧ E' y z).card ≤ 53 * Fintype.card V' := by
      intro x y hxy
      have hne : x.val.val ≠ y.val.val := fun h => hxy (Subtype.ext (Subtype.ext h))
      have hfull := hcodeg x.val.val x.val.2 y.val.val y.val.2 hne
      have hle : (Finset.univ.filter fun z : V' => E' x z ∧ E' y z).card ≤
          (s.filter fun w => AdjHalf x.val.val w ∧ AdjHalf y.val.val w).card := by
        refine Finset.card_le_card_of_injOn (fun z => z.val.val) ?_ ?_
        · intro z hz
          exact Finset.mem_filter.mpr ⟨z.val.2, (Finset.mem_filter.mp hz).2⟩
        · intro z₁ _ z₂ _ h; exact Subtype.ext (Subtype.ext h)
      rw [hV'_card]; omega
    obtain ⟨c, hc⟩ := exists_hamCycle E' hE'_symm hE'_irrefl (by omega) hdeg' hcodeg'
    -- `t (Fin.last k)` belongs to `V'`.
    have hlast_notDel : t (Fin.last k) ∉ Del := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
      have := ht_inj hi
      have hval := congrArg Fin.val this
      simp at hval; omega
    let xlast : V' := ⟨t (Fin.last k), hlast_notDel⟩
    let r0 : Fin (Fintype.card V') := c.symm xlast
    have hn' : Fintype.card V' = n - k := hV'_card
    have hposV' : 0 < Fintype.card V' := by omega
    let p_fn : Fin s.card → ↥s := fun i =>
      if h : i.1 < k then t ⟨i.1, by omega⟩
      else (c ⟨(r0.1 + (i.1 - k)) % Fintype.card V', Nat.mod_lt _ hposV'⟩).val
    have hp_inj : Function.Injective p_fn := by
      intro a b hab
      dsimp only [p_fn] at hab
      split_ifs at hab with ha hb hb
      · have := congrArg Fin.val (ht_inj hab); dsimp at this; exact Fin.ext this
      · have hmem : t ⟨a.1, by omega⟩ ∈ Del :=
          Finset.mem_image.mpr ⟨⟨a.1, ha⟩, Finset.mem_univ _, rfl⟩
        exact ((c _).2 (hab ▸ hmem)).elim
      · have hmem : t ⟨b.1, by omega⟩ ∈ Del :=
          Finset.mem_image.mpr ⟨⟨b.1, hb⟩, Finset.mem_univ _, rfl⟩
        exact ((c _).2 (hab.symm ▸ hmem)).elim
      · have := congrArg Fin.val (c.injective (Subtype.ext hab))
        dsimp at this
        have ha' : a.1 - k < Fintype.card V' := by omega
        have hb' : b.1 - k < Fintype.card V' := by omega
        have hmod : (r0.1 + (a.1 - k)) % Fintype.card V' = (r0.1 + (b.1 - k)) % Fintype.card V' := this
        have heq : a.1 - k = b.1 - k := by
          by_cases h1 : r0.1 + (a.1 - k) < Fintype.card V' <;>
          by_cases h2 : r0.1 + (b.1 - k) < Fintype.card V'
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
          · rw [Nat.mod_eq_of_lt h1,
              Nat.mod_eq_sub_mod (by omega : Fintype.card V' ≤ r0.1 + (b.1 - k)),
              Nat.mod_eq_of_lt (by omega)] at hmod; omega
          · rw [Nat.mod_eq_of_lt h2,
              Nat.mod_eq_sub_mod (by omega : Fintype.card V' ≤ r0.1 + (a.1 - k)),
              Nat.mod_eq_of_lt (by omega)] at hmod; omega
          · rw [Nat.mod_eq_sub_mod (by omega : Fintype.card V' ≤ r0.1 + (a.1 - k)),
              Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega : Fintype.card V' ≤ r0.1 + (b.1 - k)),
              Nat.mod_eq_of_lt (by omega)] at hmod; omega
        exact Fin.ext (by omega)
    let p : Fin s.card ≃ ↥s :=
      Equiv.ofBijective p_fn ((Fintype.bijective_iff_injective_and_card p_fn).mpr ⟨hp_inj, by simp⟩)
    have hp_apply : ∀ i : Fin s.card,
        p i = if h : i.1 < k then t ⟨i.1, by omega⟩
              else (c ⟨(r0.1 + (i.1 - k)) % Fintype.card V', Nat.mod_lt _ hposV'⟩).val := fun _ => rfl
    refine ⟨p, ?_, ?_⟩
    · intro i hi
      rw [adj_one_half_iff, hp_apply, hp_apply]
      dsimp only
      by_cases hi1 : i + 1 < k
      · rw [dif_pos (by omega : i < k), dif_pos hi1]
        exact ht_adj ⟨i, by omega⟩
      · by_cases hi2 : i < k
        · have hik : i = k - 1 := by omega
          rw [dif_pos hi2, dif_neg hi1]
          have hzero : i + 1 - k = 0 := by omega
          have hc0 : (c ⟨(r0.1 + (i + 1 - k)) % Fintype.card V', Nat.mod_lt _ hposV'⟩).val = t (Fin.last k) := by
            have : (⟨(r0.1 + (i + 1 - k)) % Fintype.card V', Nat.mod_lt _ hposV'⟩ : Fin (Fintype.card V')) = r0 :=
              Fin.ext (by rw [hzero, add_zero]; exact Nat.mod_eq_of_lt r0.2)
            rw [this]; simp [r0, xlast]
          rw [hc0]
          have hstep := ht_adj ⟨k - 1, by omega⟩
          have hi_fin : (⟨i, by omega⟩ : Fin (k + 1)) = (⟨k - 1, by omega⟩ : Fin k).castSucc :=
            Fin.ext (by simp [hik])
          have hlast_fin : Fin.last k = (⟨k - 1, by omega⟩ : Fin k).succ :=
            Fin.ext (by simp; omega)
          rw [hi_fin, hlast_fin]
          exact hstep
        · rw [dif_neg hi2, dif_neg hi1]
          have hstep := hc ⟨(r0.1 + (i - k)) % Fintype.card V', Nat.mod_lt _ hposV'⟩
          have hidx : (⟨((r0.1 + (i - k)) % Fintype.card V' + 1) % Fintype.card V',
                Nat.mod_lt _ hposV'⟩ : Fin (Fintype.card V')) =
              ⟨(r0.1 + (i + 1 - k)) % Fintype.card V', Nat.mod_lt _ hposV'⟩ := by
            refine Fin.ext ?_
            dsimp only
            rw [Nat.mod_add_mod, show r0.1 + (i - k) + 1 = r0.1 + (i + 1 - k) by omega]
          rwa [hidx] at hstep
    · intro i
      rw [hp_apply]
      dsimp only
      by_cases hik : i.1 < k
      · rw [dif_pos hik]
      · rw [dif_neg hik]
        have hi_eq : i = Fin.last k := Fin.ext (by simp; omega)
        subst hi_eq
        have : (⟨(r0.1 + ((Fin.last k).1 - k)) % Fintype.card V', Nat.mod_lt _ hposV'⟩ : Fin (Fintype.card V')) = r0 :=
          Fin.ext (by simp [Nat.mod_eq_of_lt r0.2])
        rw [this]; simp [r0, xlast]
  -- Injection from `↥(Paths k)` to oriented Hamilton paths.
  have horiented : (Paths k).card ≤
      Nat.card {p : Fin s.card ≃ ↥s // pathOrdering 1 (1 / 2) s p} := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    let f : ↥(Paths k) → {p : Fin s.card ≃ ↥s // pathOrdering 1 (1 / 2) s p} := fun t =>
      ⟨Classical.choose (hextend t.val t.property), (Classical.choose_spec (hextend t.val t.property)).1⟩
    have hf_inj : Function.Injective f := by
      intro t₁ t₂ heq
      apply Subtype.ext
      funext i
      have h1 := (Classical.choose_spec (hextend t₁.val t₁.property)).2 i
      have h2 := (Classical.choose_spec (hextend t₂.val t₂.property)).2 i
      have hp : Classical.choose (hextend t₁.val t₁.property) =
          Classical.choose (hextend t₂.val t₂.property) := congrArg Subtype.val heq
      rw [← h1, ← h2, hp]
    exact Fintype.card_le_of_injective f hf_inj
  have hge_pow : 2 * n ^ C ≤ (2 * n / 5) ^ (k + 1) := by
    have h3 : n ≤ 3 * (2 * n / 5) := by omega
    have hpow : n ^ (k + 1) ≤ (3 * (2 * n / 5)) ^ (k + 1) := Nat.pow_le_pow_left h3 (k + 1)
    rw [mul_pow] at hpow
    have h2n : 3 ^ (k + 1) * (2 * n ^ C) ≤ n ^ (k + 1) := by
      have hkp : k + 1 = C + 2 := rfl
      rw [hkp]
      calc 3 ^ (C + 2) * (2 * n ^ C) = (2 * 3 ^ (C + 2)) * n ^ C := by ring
        _ ≤ n * n ^ C := Nat.mul_le_mul_right _ hnC
        _ ≤ n * (n * n ^ C) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
        _ = n ^ (C + 2) := by rw [pow_succ, pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left (le_trans h2n hpow) (by positivity)
  have hge_ori : 2 * n ^ C ≤ Nat.card {p : Fin s.card ≃ ↥s // pathOrdering 1 (1 / 2) s p} :=
    le_trans hge_pow (le_trans (hPaths_card k le_rfl) horiented)
  unfold pathCount
  have hgt1 : ¬ s.card ≤ 1 := by omega
  rw [if_neg hgt1]
  omega

/-! ## Section 5: Asymptotic Limits and Final Assembly -/

lemma growsFasterThanLog_eventually_ge {d : ℕ → ℕ} (hd : growsFasterThanLog d) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, M * Real.log (n : ℝ) ≤ (d n : ℝ) := by
  have h1 := hd.eventually (Filter.eventually_ge_atTop M)
  filter_upwards [h1, Filter.eventually_ge_atTop 2] with n hn hn2
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  exact (le_div_iff₀ hlog).mp hn

lemma growsFasterThanLog_tendsto_atTop {d : ℕ → ℕ} (hd : growsFasterThanLog d) :
    Tendsto d atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  have h1 := growsFasterThanLog_eventually_ge hd (B : ℝ)
  rcases Filter.eventually_atTop.mp h1 with ⟨N, hN⟩
  refine ⟨max N 3, fun n hn => ?_⟩
  have hlog : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have : Real.exp 1 ≤ (n : ℝ) := by
      have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (le_max_right N 3) hn)
      linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
  have hle := hN n (le_trans (le_max_left N 3) hn)
  have : (B : ℝ) ≤ (d n : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) B]
  exact_mod_cast this

lemma growsFasterThanLog_exp_tail_tendsto_zero {d : ℕ → ℕ} (hd : growsFasterThanLog d)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * Real.exp (-c * (d n : ℝ))) atTop (𝓝 0) := by
  have h1 := growsFasterThanLog_eventually_ge hd (3 / c)
  have hbound : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ 2 * Real.exp (-c * (d n : ℝ)) ≤ (n : ℝ)⁻¹ := by
    filter_upwards [h1, Filter.eventually_ge_atTop 2] with n hn hn2
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hexp_le : Real.exp (-c * (d n : ℝ)) ≤ Real.exp (-3 * Real.log (n : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hmul : c * ((3 / c) * Real.log (n : ℝ)) ≤ c * (d n : ℝ) :=
        mul_le_mul_of_nonneg_left hn (le_of_lt hc)
      have hsimp : c * ((3 / c) * Real.log (n : ℝ)) = 3 * Real.log (n : ℝ) := by
        field_simp [ne_of_gt hc]
      linarith
    have heval : Real.exp (-3 * Real.log (n : ℝ)) = ((n : ℝ) ^ 3)⁻¹ := by
      rw [show (-3 : ℝ) * Real.log (n : ℝ) = -((3 : ℕ) * Real.log (n : ℝ)) by push_cast; ring,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos]
    calc (n : ℝ) ^ 2 * Real.exp (-c * (d n : ℝ))
        ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 3)⁻¹ := by
          rw [← heval]; exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (n : ℝ)⁻¹ := by field_simp [ne_of_gt hn_pos]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    (Filter.Eventually.of_forall fun n => by positivity) hbound

lemma growsFasterThanLog_two_pow_ge {d : ℕ → ℕ} (hd : growsFasterThanLog d) :
    ∀ᶠ n : ℕ in atTop, 2 * n ^ 2 ≤ 2 ^ (d n) := by
  have h1 := growsFasterThanLog_eventually_ge hd 6
  filter_upwards [h1, Filter.eventually_ge_atTop 4] with n hn hn4
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hexp : Real.exp (3 * Real.log (n : ℝ)) ≤ (2 : ℝ) ^ (d n) := by
    rw [show (2 : ℝ) ^ (d n) = Real.exp ((d n : ℝ) * Real.log 2) by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]]
    refine Real.exp_le_exp.mpr ?_
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    nlinarith
  have hpow3 : Real.exp (3 * Real.log (n : ℝ)) = (n : ℝ) ^ 3 := by
    rw [show (3 : ℝ) * Real.log (n : ℝ) = (3 : ℕ) * Real.log (n : ℝ) by norm_num,
      Real.exp_nat_mul, Real.exp_log hn_pos]
  rw [hpow3] at hexp
  have h2n2 : (2 * n ^ 2 : ℝ) ≤ (n : ℝ) ^ 3 := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
    nlinarith
  have hreal : (2 * n ^ 2 : ℝ) ≤ (2 : ℝ) ^ (d n) := le_trans h2n2 hexp
  exact_mod_cast hreal

lemma poly_mul_exp_neg_tendsto_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * Real.exp (-c * (n : ℝ))) atTop (𝓝 0) := by
  have hbound : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ 2 * Real.exp (-c * (n : ℝ)) ≤ (6 / c ^ 3) * (n : ℝ)⁻¹ := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hcn_nn : 0 ≤ c * (n : ℝ) := by positivity
    have hexp_ge : (c * (n : ℝ)) ^ 3 / 6 ≤ Real.exp (c * (n : ℝ)) := by
      have h3 := Real.sum_le_exp_of_nonneg hcn_nn 4
      simp [Finset.sum_range_succ, Nat.factorial] at h3
      have h1 : 0 ≤ 1 + c * (n : ℝ) + (c * (n : ℝ)) ^ 2 / 2 := by positivity
      linarith
    have hinv : Real.exp (-c * (n : ℝ)) ≤ 6 / (c * (n : ℝ)) ^ 3 := by
      rw [show -c * (n : ℝ) = -(c * (n : ℝ)) by ring, Real.exp_neg]
      have := inv_anti₀ (by positivity : (0 : ℝ) < (c * (n : ℝ)) ^ 3 / 6) hexp_ge
      rwa [inv_div] at this
    calc (n : ℝ) ^ 2 * Real.exp (-c * (n : ℝ))
        ≤ (n : ℝ) ^ 2 * (6 / (c * (n : ℝ)) ^ 3) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (6 / c ^ 3) * (n : ℝ)⁻¹ := by field_simp [ne_of_gt hc, ne_of_gt hn_pos]
  have hlim : Tendsto (fun n : ℕ => (6 / c ^ 3) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (6 / c ^ 3)
    rwa [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun n => by positivity) hbound

/-- Sparse regime: when `α < 1 ∨ β < 1/2`, `pathProbability α β (d n) n 1 → 0`. -/
lemma pathProbability_tendsto_zero_of_sparse {d : ℕ → ℕ} (hd : growsFasterThanLog d)
    {α β : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (hsparse : ¬(α = 1 ∧ 1 / 2 ≤ β)) :
    Tendsto (fun n ↦ pathProbability α β (d n) n 1) atTop (𝓝 0) := by
  classical
  -- Extract a fixed `ε > 0` such that eventually `β * (d n)^α ≤ (1/2 - ε) * d n`.
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, β * (d n : ℝ) ^ α ≤ (1 / 2 - ε) * (d n : ℝ) := by
    by_cases hα1 : α = 1
    · have hβlt : β < 1 / 2 := by
        by_contra hge; exact hsparse ⟨hα1, not_lt.mp hge⟩
      refine ⟨(1 / 2 - β) / 2, by linarith, ?_⟩
      filter_upwards with n
      rw [hα1, Real.rpow_one]
      nlinarith [Nat.cast_nonneg (α := ℝ) (d n)]
    · have hαlt : α < 1 := lt_of_le_of_ne hα.2 hα1
      refine ⟨1 / 4, by norm_num, ?_⟩
      have hlim : Tendsto (fun n : ℕ => (d n : ℝ) ^ (α - 1)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ => x ^ (α - 1)) atTop (𝓝 0) :=
          tendsto_rpow_neg_atTop (by linarith : 0 < -(α - 1)) |>.congr (fun x => by ring_nf)
        exact h1.comp (tendsto_natCast_atTop_atTop.comp (growsFasterThanLog_tendsto_atTop hd))
      have hsmall := hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
      have hdpos := (growsFasterThanLog_tendsto_atTop hd).eventually (Filter.eventually_ge_atTop 1)
      filter_upwards [hsmall, hdpos] with n hn hdp
      have hd_pos : (0 : ℝ) < d n := by exact_mod_cast (by omega : 0 < d n)
      have hpow : (d n : ℝ) ^ α = (d n : ℝ) ^ (α - 1) * (d n : ℝ) := by
        rw [← Real.rpow_add_one (ne_of_gt hd_pos)]; ring_nf
      rw [hpow]
      have hβle : β ≤ 1 := hβ.2
      have hβnn : 0 ≤ β := le_of_lt hβ.1
      have hnn : 0 ≤ (d n : ℝ) ^ (α - 1) := Real.rpow_nonneg (le_of_lt hd_pos) _
      have h1 : β * (d n : ℝ) ^ (α - 1) ≤ 1 / 4 := by nlinarith
      nlinarith
  rcases hex_eps with ⟨ε, hε, hcut⟩
  have hbound : ∀ᶠ n : ℕ in atTop,
      pathProbability α β (d n) n 1 ≤ 2 * ((n : ℝ) ^ 2 * Real.exp (-2 * ε ^ 2 * (d n : ℝ))) := by
    filter_upwards [hcut, growsFasterThanLog_two_pow_ge hd, Filter.eventually_ge_atTop 2] with n hcn h2pow hn2
    unfold pathProbability
    let P : Finset (Vertex (d n)) → Prop := fun s => 1 ≤ pathCount α β s
    let Q : (Fin n → Vertex (d n)) → Prop := fun f =>
      ∃ i j : Fin n, i ≠ j ∧ (hammingDist (f i) (f j) : ℝ) ≤ (1 / 2 - ε) * (d n : ℝ)
    have hPQ : ∀ f : Fin n → Vertex (d n), Function.Injective f →
        P (Finset.univ.image f) → Q f := by
      intro f hfinj hP
      have hcard_img : (Finset.univ.image f).card = n := by
        rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
      dsimp only [P, pathCount] at hP
      have hgt1 : ¬ (Finset.univ.image f).card ≤ 1 := by omega
      rw [if_neg hgt1] at hP
      have hori_pos : 0 < Nat.card {p : Fin (Finset.univ.image f).card ≃ ↥(Finset.univ.image f) //
          pathOrdering α β (Finset.univ.image f) p} := by omega
      have hne : Nonempty {p : Fin (Finset.univ.image f).card ≃ ↥(Finset.univ.image f) //
          pathOrdering α β (Finset.univ.image f) p} := Nat.card_pos_iff.mp hori_pos |>.1
      rcases hne with ⟨⟨p, hp⟩⟩
      have hadj := hp 0 (by omega)
      rcases Finset.mem_image.mp (p ⟨0, by omega⟩).2 with ⟨i, _, hi⟩
      rcases Finset.mem_image.mp (p ⟨1, by omega⟩).2 with ⟨j, _, hj⟩
      have hij : i ≠ j := by
        intro heq; subst heq
        have hpeq : p ⟨0, by omega⟩ = p ⟨1, by omega⟩ := Subtype.ext (hi.symm.trans hj)
        have := congrArg Fin.val (p.injective hpeq)
        simp at this
      refine ⟨i, j, hij, ?_⟩
      rw [hi, hj]
      exact le_trans (le_of_lt hadj.2) hcn
    have hcardV : Fintype.card (Vertex (d n)) = 2 ^ (d n) := by simp
    have hcoup := powersetCard_prob_le_two_mul_tuple_prob n (by rw [hcardV]; exact h2pow) P Q hPQ
    -- Bound `(Finset.univ.filter Q).card` by union bound over `(i, j)`.
    have hQ_card : ((Finset.univ.filter Q).card : ℝ) ≤
        (n : ℝ) ^ 2 * ((2 : ℝ) ^ (d n)) ^ n * Real.exp (-2 * ε ^ 2 * (d n : ℝ)) := by
      let B (i j : Fin n) : Finset (Fin n → Vertex (d n)) :=
        Finset.univ.filter fun f => (hammingDist (f i) (f j) : ℝ) ≤ (1 / 2 - ε) * (d n : ℝ)
      have hsub : Finset.univ.filter Q ⊆
          (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2).biUnion (fun p => B p.1 p.2) := by
        intro f hf
        rcases (Finset.mem_filter.mp hf).2 with ⟨i, j, hij, hd_le⟩
        exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_le⟩⟩
      have hB_le : ∀ i j : Fin n, i ≠ j →
          ((B i j).card : ℝ) ≤ ((2 : ℝ) ^ (d n)) ^ n * Real.exp (-2 * ε ^ 2 * (d n : ℝ)) := by
        intro i j hij
        -- Split `Fin n → Vertex (d n)` into `f j` and `f` on `Fin n \ {j}`.
        let rest := {r : Fin n // r ≠ j}
        let e : (Fin n → Vertex (d n)) ≃ Vertex (d n) × (rest → Vertex (d n)) :=
          { toFun := fun f => (f j, fun r => f r.val)
            invFun := fun p r => if h : r = j then p.1 else p.2 ⟨r, h⟩
            left_inv := fun f => funext fun r => by by_cases h : r = j <;> simp [h]
            right_inv := fun ⟨v, g⟩ => Prod.ext (by simp) (funext fun r => by simp [r.2]) }
        have hcard_Bij : (B i j).card =
            ∑ g : rest → Vertex (d n),
              (Finset.univ.filter fun u : Vertex (d n) =>
                (hammingDist (g ⟨i, hij⟩) u : ℝ) ≤ (1 / 2 - ε) * (d n : ℝ)).card := by
          have h1 : (B i j).card =
              (Finset.univ.filter fun p : Vertex (d n) × (rest → Vertex (d n)) =>
                (hammingDist (p.2 ⟨i, hij⟩) p.1 : ℝ) ≤ (1 / 2 - ε) * (d n : ℝ)).card := by
            refine Finset.card_bij (fun f _ => e f) ?_ ?_ ?_
            · intro f hf
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩
            · intro f₁ _ f₂ _ h; exact e.injective h
            · intro p hp
              refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
              dsimp only [e, Equiv.coe_fn_symm_mk]
              simp only [hij, ↓reduceDIte]
              exact (Finset.mem_filter.mp hp).2
          rw [h1, Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)]
          · refine Finset.sum_congr rfl fun g _ => ?_
            refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
            · intro p hp
              rcases Finset.mem_filter.mp hp with ⟨hp1, rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp1).2⟩
            · intro p₁ hp₁ p₂ hp₂ h
              exact Prod.ext h ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
            · intro u hu
              exact ⟨(u, g), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp hu).2⟩, rfl⟩, rfl⟩
          · intro _ _; exact Finset.mem_univ _
        rw [hcard_Bij, Nat.cast_sum]
        have hrest_card : Fintype.card rest = n - 1 := by
          have := Fintype.card_subtype_compl (fun r : Fin n => r = j)
          simp only [Fintype.card_fin, Fintype.card_unique] at this
          exact this
        calc ∑ g : rest → Vertex (d n),
                ((Finset.univ.filter fun u : Vertex (d n) =>
                  (hammingDist (g ⟨i, hij⟩) u : ℝ) ≤ (1 / 2 - ε) * (d n : ℝ)).card : ℝ)
            ≤ ∑ _g : rest → Vertex (d n),
                (2 : ℝ) ^ (d n) * Real.exp (-2 * ε ^ 2 * (d n : ℝ)) :=
              Finset.sum_le_sum fun g _ => card_hammingDist_le_tail (g ⟨i, hij⟩) ε (le_of_lt hε)
          _ = ((2 : ℝ) ^ (d n)) ^ (n - 1) * ((2 : ℝ) ^ (d n) * Real.exp (-2 * ε ^ 2 * (d n : ℝ))) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, hcardV, hrest_card,
                nsmul_eq_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
          _ = ((2 : ℝ) ^ (d n)) ^ n * Real.exp (-2 * ε ^ 2 * (d n : ℝ)) := by
              rw [← mul_assoc, ← pow_succ, show n - 1 + 1 = n by omega]
      have hcard_le : ((Finset.univ.filter Q).card : ℝ) ≤
          ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2), ((B p.1 p.2).card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      calc ((Finset.univ.filter Q).card : ℝ)
          ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2),
              ((2 : ℝ) ^ (d n)) ^ n * Real.exp (-2 * ε ^ 2 * (d n : ℝ)) :=
            le_trans hcard_le (Finset.sum_le_sum fun p hp => hB_le p.1 p.2 (Finset.mem_filter.mp hp).2)
        _ ≤ ∑ _p : Fin n × Fin n,
              ((2 : ℝ) ^ (d n)) ^ n * Real.exp (-2 * ε ^ 2 * (d n : ℝ)) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
        _ = (n : ℝ) ^ 2 * ((2 : ℝ) ^ (d n)) ^ n * Real.exp (-2 * ε ^ 2 * (d n : ℝ)) := by
            simp [Finset.sum_const, sq]; ring
    have hpow_pos : (0 : ℝ) < ((2 : ℝ) ^ (d n)) ^ n := by positivity
    calc (((Finset.univ : Finset (Vertex (d n))).powersetCard n |>.filter P).card : ℝ) /
            ((Finset.univ : Finset (Vertex (d n))).powersetCard n).card
        ≤ 2 * ((Finset.univ.filter Q).card : ℝ) / (Fintype.card (Vertex (d n)) : ℝ) ^ n := hcoup
      _ ≤ 2 * ((n : ℝ) ^ 2 * ((2 : ℝ) ^ (d n)) ^ n * Real.exp (-2 * ε ^ 2 * (d n : ℝ))) /
            ((2 : ℝ) ^ (d n)) ^ n := by
          rw [hcardV, Nat.cast_pow, Nat.cast_ofNat]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQ_card (by norm_num))
            (le_of_lt hpow_pos)
      _ = 2 * ((n : ℝ) ^ 2 * Real.exp (-2 * ε ^ 2 * (d n : ℝ))) := by
          field_simp [ne_of_gt hpow_pos]
  have hlim : Tendsto (fun n : ℕ => 2 * ((n : ℝ) ^ 2 * Real.exp (-2 * ε ^ 2 * (d n : ℝ)))) atTop (𝓝 0) := by
    simpa [mul_zero] using
      (growsFasterThanLog_exp_tail_tendsto_zero hd (c := 2 * ε ^ 2) (by positivity)).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun n => ?_) hbound
  unfold pathProbability; positivity

lemma pathProbability_le_one (α β : ℝ) (d n t : ℕ) :
    pathProbability α β d n t ≤ 1 := by
  classical
  dsimp only [pathProbability]
  by_cases h0 : (((Finset.univ : Finset (Vertex d)).powersetCard n).card : ℝ) = 0
  · rw [h0, div_zero]; norm_num
  · rw [div_le_one (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h0))]
    exact_mod_cast Finset.card_filter_le _ _

/-- Critical regime: for any `C > 0`, `pathProbability 1 (1/2) (d n) n (n ^ C) → 1`. -/
lemma pathProbability_one_half_tendsto_one {d : ℕ → ℕ} (hd : growsFasterThanLog d)
    (C : ℕ) (hC : 0 < C) :
    Tendsto (fun n ↦ pathProbability 1 (1 / 2) (d n) n (n ^ C)) atTop (𝓝 1) := by
  classical
  let ε0 : ℝ := 1 / 1000000000000
  have hε0 : 0 < ε0 := by positivity
  have hbound : ∀ᶠ n : ℕ in atTop,
      1 - (4 * ((n : ℝ) ^ 2 * Real.exp (-2 * ε0 ^ 2 * (d n : ℝ))) +
           2 * ((n : ℝ) ^ 2 * Real.exp (-(4 / 100000 : ℝ) * (n - 1 : ℕ))) +
           2 * ((n : ℝ) ^ 2 * Real.exp (-(2 / 100000 : ℝ) * (n - 2 : ℕ)))) ≤
      pathProbability 1 (1 / 2) (d n) n (n ^ C) := by
    filter_upwards [growsFasterThanLog_two_pow_ge hd,
      (growsFasterThanLog_tendsto_atTop hd).eventually (Filter.eventually_ge_atTop 10000000000),
      Filter.eventually_ge_atTop (max (1000 + 200 * (C + 1)) (2 * 3 ^ (C + 2)))]
      with n h2pow hd_big hn_big
    have hn_1000 : 1000 + 200 * (C + 1) ≤ n := le_trans (le_max_left _ _) hn_big
    have hn_C : 2 * 3 ^ (C + 2) ≤ n := le_trans (le_max_right _ _) hn_big
    have hcardV : Fintype.card (Vertex (d n)) = 2 ^ (d n) := by simp
    have hN_ge_n : n ≤ Fintype.card (Vertex (d n)) := by rw [hcardV]; nlinarith
    have hch_pos : (0 : ℝ) < ((Finset.univ : Finset (Vertex (d n))).powersetCard n).card := by
      rw [Finset.card_powersetCard, Finset.card_univ]
      exact Nat.cast_pos.mpr (Nat.choose_pos hN_ge_n)
    -- Complement probability = fraction of `n`-subsets with `pathCount < n ^ C`.
    let samples := (Finset.univ : Finset (Vertex (d n))).powersetCard n
    let P_bad : Finset (Vertex (d n)) → Prop := fun s => ¬ (n ^ C ≤ pathCount 1 (1 / 2) s)
    have hcomp : pathProbability 1 (1 / 2) (d n) n (n ^ C) =
        1 - ((samples.filter P_bad).card : ℝ) / (samples.card : ℝ) := by
      dsimp only [pathProbability, samples]
      have hsum := Finset.card_filter_add_card_filter_not (s := samples)
        (p := fun s => n ^ C ≤ pathCount 1 (1 / 2) s)
      have hsum_r : ((samples.filter fun s => n ^ C ≤ pathCount 1 (1 / 2) s).card : ℝ) +
          ((samples.filter P_bad).card : ℝ) = (samples.card : ℝ) := by exact_mod_cast hsum
      dsimp only [samples] at hsum_r
      field_simp [ne_of_gt hch_pos]
      linarith
    rw [hcomp]
    -- Lift `P_bad` to three tuple events: `Q_dist ∨ Q_deg ∨ Q_codeg`.
    let Q_dist : (Fin n → Vertex (d n)) → Prop := fun f =>
      ∃ i j : Fin n, i ≠ j ∧ ε0 * (d n : ℝ) < |(hammingDist (f i) (f j) : ℝ) - (d n : ℝ) / 2|
    let Q_deg : (Fin n → Vertex (d n)) → Prop := fun f =>
      ∃ i : Fin n, ((Finset.univ.filter fun j : Fin n => j ≠ i ∧ AdjHalf (f i) (f j)).card : ℝ) ≤
        (491 / 1000 : ℝ) * (n - 1 : ℕ)
    let Q_codeg : (Fin n → Vertex (d n)) → Prop := fun f =>
      ∃ i j : Fin n, i ≠ j ∧ |(hammingDist (f i) (f j) : ℝ) - (d n : ℝ) / 2| ≤ ε0 * (d n : ℝ) ∧
        (26 / 100 : ℝ) * (n - 2 : ℕ) ≤
          ((Finset.univ.filter fun r : Fin n => r ≠ i ∧ r ≠ j ∧
            AdjHalf (f i) (f r) ∧ AdjHalf (f j) (f r)).card : ℝ)
    let Q_all : (Fin n → Vertex (d n)) → Prop := fun f => Q_dist f ∨ Q_deg f ∨ Q_codeg f
    have hPQ : ∀ f : Fin n → Vertex (d n), Function.Injective f →
        P_bad (Finset.univ.image f) → Q_all f := by
      intro f hfinj hbad
      by_contra hgood
      dsimp only [Q_all, Q_dist, Q_deg, Q_codeg] at hgood
      push Not at hgood
      rcases hgood with ⟨hndist, hndeg, hncodeg⟩
      apply hbad
      have hcard_img : (Finset.univ.image f).card = n := by
        rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
      refine pathCount_ge_of_quasirandom (Finset.univ.image f) hcard_img hn_1000 hn_C ?_ ?_
      · intro v hv
        rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
        have hgt := hndeg i
        have hcard_eq : ((Finset.univ.image f).filter fun u => AdjHalf (f i) u).card =
            (Finset.univ.filter fun j : Fin n => j ≠ i ∧ AdjHalf (f i) (f j)).card := by
          symm
          refine Finset.card_bij (fun j _ => f j) ?_ ?_ ?_
          · intro j hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ j),
              (Finset.mem_filter.mp hj).2.2⟩
          · intro j₁ _ j₂ _ h; exact hfinj h
          · intro u hu
            rcases Finset.mem_filter.mp hu with ⟨huimg, hA⟩
            rcases Finset.mem_image.mp huimg with ⟨j, _, rfl⟩
            have hji : j ≠ i := fun h => by subst h; simp [AdjHalf] at hA
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, hA⟩, rfl⟩
        rw [hcard_eq]
        have h1 : (491 / 1000 : ℝ) * (n - 1 : ℕ) <
            ((Finset.univ.filter fun j : Fin n => j ≠ i ∧ AdjHalf (f i) (f j)).card : ℝ) := hgt
        have h2 : (49 * n : ℝ) ≤ 100 * ((491 / 1000 : ℝ) * (n - 1 : ℕ)) := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast
          have : (1000 : ℝ) ≤ n := by exact_mod_cast (by omega : 1000 ≤ n)
          linarith
        have h3 : (49 * n : ℝ) ≤
            100 * ((Finset.univ.filter fun j : Fin n => j ≠ i ∧ AdjHalf (f i) (f j)).card : ℝ) := by
          linarith
        exact_mod_cast h3
      · intro u hu v hv huv
        rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
        have hij : i ≠ j := fun h => huv (congrArg f h)
        have hdist_le : |(hammingDist (f i) (f j) : ℝ) - (d n : ℝ) / 2| ≤ ε0 * (d n : ℝ) :=
          hndist i j hij
        have hlt := hncodeg i j hij hdist_le
        have hcard_eq : ((Finset.univ.image f).filter fun w => AdjHalf (f i) w ∧ AdjHalf (f j) w).card =
            (Finset.univ.filter fun r : Fin n => r ≠ i ∧ r ≠ j ∧
              AdjHalf (f i) (f r) ∧ AdjHalf (f j) (f r)).card := by
          symm
          refine Finset.card_bij (fun r _ => f r) ?_ ?_ ?_
          · intro r hr
            rcases (Finset.mem_filter.mp hr).2 with ⟨_, _, hAi, hAj⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ r), hAi, hAj⟩
          · intro r₁ _ r₂ _ h; exact hfinj h
          · intro w hw
            rcases Finset.mem_filter.mp hw with ⟨hwimg, hAi, hAj⟩
            rcases Finset.mem_image.mp hwimg with ⟨r, _, rfl⟩
            have hri : r ≠ i := fun h => by subst h; simp [AdjHalf] at hAi
            have hrj : r ≠ j := fun h => by subst h; simp [AdjHalf] at hAj
            exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hri, hrj, hAi, hAj⟩, rfl⟩
        rw [hcard_eq]
        have hle : ((Finset.univ.filter fun r : Fin n => r ≠ i ∧ r ≠ j ∧
            AdjHalf (f i) (f r) ∧ AdjHalf (f j) (f r)).card : ℝ) < (26 / 100 : ℝ) * (n - 2 : ℕ) := hlt
        have hle2 : (26 / 100 : ℝ) * (n - 2 : ℕ) ≤ (26 / 100 : ℝ) * n := by
          have : ((n - 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (Nat.sub_le n 2)
          linarith
        have h3 : (100 * ((Finset.univ.filter fun r : Fin n => r ≠ i ∧ r ≠ j ∧
            AdjHalf (f i) (f r) ∧ AdjHalf (f j) (f r)).card : ℝ)) ≤ 26 * n := by linarith
        exact_mod_cast h3
    have hcoup := powersetCard_prob_le_two_mul_tuple_prob n (by rw [hcardV]; exact h2pow) P_bad Q_all hPQ
    -- Bound each of `Q_dist`, `Q_deg`, `Q_codeg` by `Finset` fiberwise counting.
    have hQ_union : ((Finset.univ.filter Q_all).card : ℝ) ≤
        ((Finset.univ.filter Q_dist).card : ℝ) +
        ((Finset.univ.filter Q_deg).card : ℝ) +
        ((Finset.univ.filter Q_codeg).card : ℝ) := by
      have hsub : Finset.univ.filter Q_all ⊆
          (Finset.univ.filter Q_dist) ∪ ((Finset.univ.filter Q_deg) ∪ (Finset.univ.filter Q_codeg)) := by
        intro f hf
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (Finset.mem_filter.mp hf).2
      have hc1 := Finset.card_le_card hsub
      have hc2 := Finset.card_union_le (Finset.univ.filter Q_dist)
        ((Finset.univ.filter Q_deg) ∪ (Finset.univ.filter Q_codeg))
      have hc3 := Finset.card_union_le (Finset.univ.filter Q_deg) (Finset.univ.filter Q_codeg)
      exact_mod_cast (by omega : (Finset.univ.filter Q_all).card ≤
        (Finset.univ.filter Q_dist).card + (Finset.univ.filter Q_deg).card +
          (Finset.univ.filter Q_codeg).card)
    -- 1. `Q_dist` bound.
    have hQ_dist : ((Finset.univ.filter Q_dist).card : ℝ) ≤
        2 * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (d n)) ^ n * Real.exp (-2 * ε0 ^ 2 * (d n : ℝ)) := by
      let B (i j : Fin n) : Finset (Fin n → Vertex (d n)) :=
        Finset.univ.filter fun f => ε0 * (d n : ℝ) < |(hammingDist (f i) (f j) : ℝ) - (d n : ℝ) / 2|
      have hsub : Finset.univ.filter Q_dist ⊆
          (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2).biUnion (fun p => B p.1 p.2) := by
        intro f hf
        rcases (Finset.mem_filter.mp hf).2 with ⟨i, j, hij, hd_gt⟩
        exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_gt⟩⟩
      have hB_le : ∀ i j : Fin n, i ≠ j →
          ((B i j).card : ℝ) ≤ 2 * ((2 : ℝ) ^ (d n)) ^ n * Real.exp (-2 * ε0 ^ 2 * (d n : ℝ)) := by
        intro i j hij
        let rest := {r : Fin n // r ≠ j}
        let e : (Fin n → Vertex (d n)) ≃ Vertex (d n) × (rest → Vertex (d n)) :=
          { toFun := fun f => (f j, fun r => f r.val)
            invFun := fun p r => if h : r = j then p.1 else p.2 ⟨r, h⟩
            left_inv := fun f => funext fun r => by by_cases h : r = j <;> simp [h]
            right_inv := fun ⟨v, g⟩ => Prod.ext (by simp) (funext fun r => by simp [r.2]) }
        have hcard_Bij : (B i j).card =
            ∑ g : rest → Vertex (d n),
              (Finset.univ.filter fun u : Vertex (d n) =>
                ε0 * (d n : ℝ) < |(hammingDist (g ⟨i, hij⟩) u : ℝ) - (d n : ℝ) / 2|).card := by
          have h1 : (B i j).card =
              (Finset.univ.filter fun p : Vertex (d n) × (rest → Vertex (d n)) =>
                ε0 * (d n : ℝ) < |(hammingDist (p.2 ⟨i, hij⟩) p.1 : ℝ) - (d n : ℝ) / 2|).card := by
            refine Finset.card_bij (fun f _ => e f) ?_ ?_ ?_
            · intro f hf; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩
            · intro f₁ _ f₂ _ h; exact e.injective h
            · intro p hp
              refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
              dsimp only [e, Equiv.coe_fn_symm_mk]; simp only [hij, ↓reduceDIte]
              exact (Finset.mem_filter.mp hp).2
          rw [h1, Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)]
          · refine Finset.sum_congr rfl fun g _ => ?_
            refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
            · intro p hp
              rcases Finset.mem_filter.mp hp with ⟨hp1, rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp1).2⟩
            · intro p₁ hp₁ p₂ hp₂ h
              exact Prod.ext h ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
            · intro u hu
              exact ⟨(u, g), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp hu).2⟩, rfl⟩, rfl⟩
          · intro _ _; exact Finset.mem_univ _
        rw [hcard_Bij, Nat.cast_sum]
        have hrest_card : Fintype.card rest = n - 1 := by
          have := Fintype.card_subtype_compl (fun r : Fin n => r = j)
          simp only [Fintype.card_fin, Fintype.card_unique] at this
          exact this
        have htail_two : ∀ v : Vertex (d n),
            ((Finset.univ.filter fun u : Vertex (d n) =>
              ε0 * (d n : ℝ) < |(hammingDist v u : ℝ) - (d n : ℝ) / 2|).card : ℝ) ≤
            2 * ((2 : ℝ) ^ (d n) * Real.exp (-2 * ε0 ^ 2 * (d n : ℝ))) := by
          intro v
          have hsub_u : (Finset.univ.filter fun u : Vertex (d n) =>
              ε0 * (d n : ℝ) < |(hammingDist v u : ℝ) - (d n : ℝ) / 2|) ⊆
              (Finset.univ.filter fun u : Vertex (d n) => (hammingDist v u : ℝ) ≤ (1 / 2 - ε0) * (d n : ℝ)) ∪
              (Finset.univ.filter fun u : Vertex (d n) => (1 / 2 + ε0) * (d n : ℝ) ≤ (hammingDist v u : ℝ)) := by
            intro u hu
            have hgt := (Finset.mem_filter.mp hu).2
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            rcases lt_abs.mp hgt with h | h
            · right; linarith
            · left; linarith
          have hc : ((Finset.univ.filter fun u : Vertex (d n) =>
              ε0 * (d n : ℝ) < |(hammingDist v u : ℝ) - (d n : ℝ) / 2|).card : ℝ) ≤
              ((Finset.univ.filter fun u : Vertex (d n) =>
                (hammingDist v u : ℝ) ≤ (1 / 2 - ε0) * (d n : ℝ)).card : ℝ) +
              ((Finset.univ.filter fun u : Vertex (d n) =>
                (1 / 2 + ε0) * (d n : ℝ) ≤ (hammingDist v u : ℝ)).card : ℝ) := by
            exact_mod_cast le_trans (Finset.card_le_card hsub_u) (Finset.card_union_le _ _)
          linarith [card_hammingDist_le_tail v ε0 (le_of_lt hε0),
            card_hammingDist_ge_tail v ε0 (le_of_lt hε0)]
        calc ∑ g : rest → Vertex (d n),
                ((Finset.univ.filter fun u : Vertex (d n) =>
                  ε0 * (d n : ℝ) < |(hammingDist (g ⟨i, hij⟩) u : ℝ) - (d n : ℝ) / 2|).card : ℝ)
            ≤ ∑ _g : rest → Vertex (d n),
                2 * ((2 : ℝ) ^ (d n) * Real.exp (-2 * ε0 ^ 2 * (d n : ℝ))) :=
              Finset.sum_le_sum fun g _ => htail_two (g ⟨i, hij⟩)
          _ = ((2 : ℝ) ^ (d n)) ^ (n - 1) * (2 * ((2 : ℝ) ^ (d n) * Real.exp (-2 * ε0 ^ 2 * (d n : ℝ)))) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, hcardV, hrest_card,
                nsmul_eq_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
          _ = 2 * ((2 : ℝ) ^ (d n)) ^ n * Real.exp (-2 * ε0 ^ 2 * (d n : ℝ)) := by
              have hmul : ((2 : ℝ) ^ (d n)) ^ (n - 1) * (2 : ℝ) ^ (d n) = ((2 : ℝ) ^ (d n)) ^ n := by
                rw [← pow_succ, show n - 1 + 1 = n by omega]
              calc ((2 : ℝ) ^ (d n)) ^ (n - 1) * (2 * ((2 : ℝ) ^ (d n) * Real.exp (-2 * ε0 ^ 2 * (d n : ℝ))))
                  = 2 * (((2 : ℝ) ^ (d n)) ^ (n - 1) * (2 : ℝ) ^ (d n)) * Real.exp (-2 * ε0 ^ 2 * (d n : ℝ)) := by ring
                _ = 2 * ((2 : ℝ) ^ (d n)) ^ n * Real.exp (-2 * ε0 ^ 2 * (d n : ℝ)) := by rw [hmul]
      have hcard_le : ((Finset.univ.filter Q_dist).card : ℝ) ≤
          ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2), ((B p.1 p.2).card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      calc ((Finset.univ.filter Q_dist).card : ℝ)
          ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2),
              2 * ((2 : ℝ) ^ (d n)) ^ n * Real.exp (-2 * ε0 ^ 2 * (d n : ℝ)) :=
            le_trans hcard_le (Finset.sum_le_sum fun p hp => hB_le p.1 p.2 (Finset.mem_filter.mp hp).2)
        _ ≤ ∑ _p : Fin n × Fin n,
              2 * ((2 : ℝ) ^ (d n)) ^ n * Real.exp (-2 * ε0 ^ 2 * (d n : ℝ)) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
        _ = 2 * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (d n)) ^ n * Real.exp (-2 * ε0 ^ 2 * (d n : ℝ)) := by
            simp [Finset.sum_const, sq]; ring
    -- 2. `Q_deg` bound via `bernoulli_lower_tail`.
    have hQ_deg : ((Finset.univ.filter Q_deg).card : ℝ) ≤
        (n : ℝ) ^ 2 * ((2 : ℝ) ^ (d n)) ^ n * Real.exp (-(4 / 100000 : ℝ) * (n - 1 : ℕ)) := by
      let B (i : Fin n) : Finset (Fin n → Vertex (d n)) :=
        Finset.univ.filter fun f =>
          ((Finset.univ.filter fun j : Fin n => j ≠ i ∧ AdjHalf (f i) (f j)).card : ℝ) ≤
            (491 / 1000 : ℝ) * (n - 1 : ℕ)
      have hsub : Finset.univ.filter Q_deg ⊆ Finset.univ.biUnion B := by
        intro f hf
        rcases (Finset.mem_filter.mp hf).2 with ⟨i, hi⟩
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      have hB_le : ∀ i : Fin n,
          ((B i).card : ℝ) ≤ ((2 : ℝ) ^ (d n)) ^ n * Real.exp (-(4 / 100000 : ℝ) * (n - 1 : ℕ)) := by
        intro i
        let rest := {j : Fin n // j ≠ i}
        have hrest_card : Fintype.card rest = n - 1 := by
          have := Fintype.card_subtype_compl (fun j : Fin n => j = i)
          simp only [Fintype.card_fin, Fintype.card_unique] at this
          exact this
        let eRest : Fin (n - 1) ≃ rest := (Fintype.equivFinOfCardEq hrest_card).symm
        let e : (Fin n → Vertex (d n)) ≃ Vertex (d n) × (Fin (n - 1) → Vertex (d n)) :=
          { toFun := fun f => (f i, fun k => f (eRest k).val)
            invFun := fun p j => if h : j = i then p.1 else p.2 (eRest.symm ⟨j, h⟩)
            left_inv := fun f => funext fun j => by
              by_cases h : j = i
              · simp [h]
              · simp [h]
            right_inv := fun ⟨v, g⟩ => Prod.ext (by simp) (funext fun k => by
              simp [(eRest k).2]) }
        have hcard_Bi : (B i).card =
            ∑ v : Vertex (d n),
              (Finset.univ.filter fun g : Fin (n - 1) → Vertex (d n) =>
                ((Finset.univ.filter fun k : Fin (n - 1) =>
                  g k ∈ Finset.univ.filter (fun u => AdjHalf v u)).card : ℝ) ≤
                  (491 / 1000 : ℝ) * (n - 1 : ℕ)).card := by
          have hcnt : ∀ f : Fin n → Vertex (d n),
              (Finset.univ.filter fun j : Fin n => j ≠ i ∧ AdjHalf (f i) (f j)).card =
              (Finset.univ.filter fun k : Fin (n - 1) =>
                (e f).2 k ∈ Finset.univ.filter (fun u => AdjHalf (f i) u)).card := by
            intro f
            symm
            refine Finset.card_bij (fun k _ => (eRest k).val) ?_ ?_ ?_
            · intro k hk
              have hA := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).2).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eRest k).2, hA⟩
            · intro k₁ _ k₂ _ h; exact eRest.injective (Subtype.ext h)
            · intro j hj
              rcases (Finset.mem_filter.mp hj).2 with ⟨hji, hA⟩
              refine ⟨eRest.symm ⟨j, hji⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [e] using hA⟩
          have h1 : (B i).card =
              (Finset.univ.filter fun p : Vertex (d n) × (Fin (n - 1) → Vertex (d n)) =>
                ((Finset.univ.filter fun k : Fin (n - 1) =>
                  p.2 k ∈ Finset.univ.filter (fun u => AdjHalf p.1 u)).card : ℝ) ≤
                  (491 / 1000 : ℝ) * (n - 1 : ℕ)).card := by
            refine Finset.card_bij (fun f _ => e f) ?_ ?_ ?_
            · intro f hf
              have hle := (Finset.mem_filter.mp hf).2
              rw [hcnt f] at hle
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
            · intro f₁ _ f₂ _ h; exact e.injective h
            · intro p hp
              refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
              rw [hcnt (e.symm p), e.apply_symm_apply]
              have hv : (e.symm p) i = p.1 := by simp [e]
              rw [hv]
              exact (Finset.mem_filter.mp hp).2
          rw [h1, Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)]
          · refine Finset.sum_congr rfl fun v _ => ?_
            refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
            · intro p hp
              rcases Finset.mem_filter.mp hp with ⟨hp1, rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp1).2⟩
            · intro p₁ hp₁ p₂ hp₂ h
              exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h
            · intro g hg
              exact ⟨(v, g), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp hg).2⟩, rfl⟩, rfl⟩
          · intro _ _; exact Finset.mem_univ _
        rw [hcard_Bi, Nat.cast_sum]
        calc ∑ v : Vertex (d n),
                ((Finset.univ.filter fun g : Fin (n - 1) → Vertex (d n) =>
                  ((Finset.univ.filter fun k : Fin (n - 1) =>
                    g k ∈ Finset.univ.filter (fun u => AdjHalf v u)).card : ℝ) ≤
                    (491 / 1000 : ℝ) * (n - 1 : ℕ)).card : ℝ)
            ≤ ∑ _v : Vertex (d n),
                (Fintype.card (Vertex (d n)) : ℝ) ^ (n - 1) * Real.exp (-(4 / 100000 : ℝ) * (n - 1 : ℕ)) :=
              Finset.sum_le_sum fun v _ =>
                bernoulli_lower_tail (by rw [hcardV]; positivity) (n - 1)
                  (Finset.univ.filter fun u => AdjHalf v u) (deg_card_lower (by omega) v)
          _ = ((2 : ℝ) ^ (d n)) ^ n * Real.exp (-(4 / 100000 : ℝ) * (n - 1 : ℕ)) := by
              rw [Finset.sum_const, Finset.card_univ, hcardV, nsmul_eq_mul, Nat.cast_pow,
                Nat.cast_ofNat, ← mul_assoc, ← pow_succ', show n - 1 + 1 = n by omega]
      have hcard_le : ((Finset.univ.filter Q_deg).card : ℝ) ≤ ∑ i : Fin n, ((B i).card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      calc ((Finset.univ.filter Q_deg).card : ℝ)
          ≤ ∑ _i : Fin n, ((2 : ℝ) ^ (d n)) ^ n * Real.exp (-(4 / 100000 : ℝ) * (n - 1 : ℕ)) :=
            le_trans hcard_le (Finset.sum_le_sum fun i _ => hB_le i)
        _ = (n : ℝ) * (((2 : ℝ) ^ (d n)) ^ n * Real.exp (-(4 / 100000 : ℝ) * (n - 1 : ℕ))) := by
            simp [Finset.sum_const]
        _ ≤ (n : ℝ) ^ 2 * ((2 : ℝ) ^ (d n)) ^ n * Real.exp (-(4 / 100000 : ℝ) * (n - 1 : ℕ)) := by
            have hn1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
              have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
              nlinarith
            have hnn : 0 ≤ ((2 : ℝ) ^ (d n)) ^ n * Real.exp (-(4 / 100000 : ℝ) * (n - 1 : ℕ)) := by
              positivity
            nlinarith
    -- 3. `Q_codeg` bound via `bernoulli_upper_tail` + `codeg_card_upper`.
    have hQ_codeg : ((Finset.univ.filter Q_codeg).card : ℝ) ≤
        (n : ℝ) ^ 2 * ((2 : ℝ) ^ (d n)) ^ n * Real.exp (-(2 / 100000 : ℝ) * (n - 2 : ℕ)) := by
      let B (i j : Fin n) : Finset (Fin n → Vertex (d n)) :=
        Finset.univ.filter fun f =>
          |(hammingDist (f i) (f j) : ℝ) - (d n : ℝ) / 2| ≤ ε0 * (d n : ℝ) ∧
          (26 / 100 : ℝ) * (n - 2 : ℕ) ≤
            ((Finset.univ.filter fun r : Fin n => r ≠ i ∧ r ≠ j ∧
              AdjHalf (f i) (f r) ∧ AdjHalf (f j) (f r)).card : ℝ)
      have hsub : Finset.univ.filter Q_codeg ⊆
          (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2).biUnion (fun p => B p.1 p.2) := by
        intro f hf
        rcases (Finset.mem_filter.mp hf).2 with ⟨i, j, hij, h1, h2⟩
        exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
      have hB_le : ∀ i j : Fin n, i ≠ j →
          ((B i j).card : ℝ) ≤ ((2 : ℝ) ^ (d n)) ^ n * Real.exp (-(2 / 100000 : ℝ) * (n - 2 : ℕ)) := by
        intro i j hij
        let rest := {r : Fin n // r ≠ i ∧ r ≠ j}
        have hrest_card : Fintype.card rest = n - 2 := by
          have h1 : Fintype.card rest = (Finset.univ.filter fun r : Fin n => r ≠ i ∧ r ≠ j).card :=
            Fintype.card_subtype _
          have h2 : (Finset.univ.filter fun r : Fin n => r ≠ i ∧ r ≠ j) =
              (Finset.univ.erase i).erase j := by
            ext r; simp [and_comm]
          rw [h1, h2, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          omega
        let eRest : Fin (n - 2) ≃ rest := (Fintype.equivFinOfCardEq hrest_card).symm
        let e : (Fin n → Vertex (d n)) ≃ (Vertex (d n) × Vertex (d n)) × (Fin (n - 2) → Vertex (d n)) :=
          { toFun := fun f => ((f i, f j), fun k => f (eRest k).val)
            invFun := fun p r =>
              if h1 : r = i then p.1.1
              else if h2 : r = j then p.1.2
              else p.2 (eRest.symm ⟨r, h1, h2⟩)
            left_inv := fun f => funext fun r => by
              by_cases h1 : r = i
              · simp [h1]
              · by_cases h2 : r = j
                · subst h2; simp [h1]
                · simp [h1, h2]
            right_inv := fun ⟨⟨v, w⟩, g⟩ => Prod.ext (Prod.ext (by simp) (by simp [hij.symm]))
              (funext fun k => by simp [(eRest k).2.1, (eRest k).2.2]) }
        have hcnt : ∀ f : Fin n → Vertex (d n),
            (Finset.univ.filter fun r : Fin n => r ≠ i ∧ r ≠ j ∧
              AdjHalf (f i) (f r) ∧ AdjHalf (f j) (f r)).card =
            (Finset.univ.filter fun k : Fin (n - 2) =>
              (e f).2 k ∈ Finset.univ.filter (fun u => AdjHalf (f i) u ∧ AdjHalf (f j) u)).card := by
          intro f
          symm
          refine Finset.card_bij (fun k _ => (eRest k).val) ?_ ?_ ?_
          · intro k hk
            have hA := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).2).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eRest k).2.1, (eRest k).2.2, hA⟩
          · intro k₁ _ k₂ _ h; exact eRest.injective (Subtype.ext h)
          · intro r hr
            rcases (Finset.mem_filter.mp hr).2 with ⟨hri, hrj, hAi, hAj⟩
            refine ⟨eRest.symm ⟨r, hri, hrj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [e] using And.intro hAi hAj⟩
        have hcard_Bij : (B i j).card =
            ∑ vw : Vertex (d n) × Vertex (d n),
              if |(hammingDist vw.1 vw.2 : ℝ) - (d n : ℝ) / 2| ≤ ε0 * (d n : ℝ) then
                (Finset.univ.filter fun g : Fin (n - 2) → Vertex (d n) =>
                  (26 / 100 : ℝ) * (n - 2 : ℕ) ≤
                    ((Finset.univ.filter fun k : Fin (n - 2) =>
                      g k ∈ Finset.univ.filter (fun u => AdjHalf vw.1 u ∧ AdjHalf vw.2 u)).card : ℝ)).card
              else 0 := by
          have h1 : (B i j).card =
              (Finset.univ.filter fun p : (Vertex (d n) × Vertex (d n)) × (Fin (n - 2) → Vertex (d n)) =>
                |(hammingDist p.1.1 p.1.2 : ℝ) - (d n : ℝ) / 2| ≤ ε0 * (d n : ℝ) ∧
                (26 / 100 : ℝ) * (n - 2 : ℕ) ≤
                  ((Finset.univ.filter fun k : Fin (n - 2) =>
                    p.2 k ∈ Finset.univ.filter (fun u => AdjHalf p.1.1 u ∧ AdjHalf p.1.2 u)).card : ℝ)).card := by
            refine Finset.card_bij (fun f _ => e f) ?_ ?_ ?_
            · intro f hf
              rcases (Finset.mem_filter.mp hf).2 with ⟨h1, h2⟩
              rw [hcnt f] at h2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
            · intro f₁ _ f₂ _ h; exact e.injective h
            · intro p hp
              refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
              have hfi : (e.symm p) i = p.1.1 := by simp [e]
              have hfj : (e.symm p) j = p.1.2 := by simp [e, hij.symm]
              rw [hcnt (e.symm p), e.apply_symm_apply, hfi, hfj]
              exact (Finset.mem_filter.mp hp).2
          rw [h1, Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)]
          · refine Finset.sum_congr rfl fun vw _ => ?_
            by_cases hdist : |(hammingDist vw.1 vw.2 : ℝ) - (d n : ℝ) / 2| ≤ ε0 * (d n : ℝ)
            · rw [if_pos hdist]
              refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
              · intro p hp
                rcases Finset.mem_filter.mp hp with ⟨hp1, rfl⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp1).2.2⟩
              · intro p₁ hp₁ p₂ hp₂ h
                exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h
              · intro g hg
                exact ⟨(vw, g), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  hdist, (Finset.mem_filter.mp hg).2⟩, rfl⟩, rfl⟩
            · rw [if_neg hdist]
              have hemp : (Finset.univ.filter fun p : (Vertex (d n) × Vertex (d n)) × (Fin (n - 2) → Vertex (d n)) =>
                  |(hammingDist p.1.1 p.1.2 : ℝ) - (d n : ℝ) / 2| ≤ ε0 * (d n : ℝ) ∧
                  (26 / 100 : ℝ) * (n - 2 : ℕ) ≤
                    ((Finset.univ.filter fun k : Fin (n - 2) =>
                      p.2 k ∈ Finset.univ.filter (fun u => AdjHalf p.1.1 u ∧ AdjHalf p.1.2 u)).card : ℝ)).filter
                  (fun p => p.1 = vw) = ∅ := by
                ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                  iff_false, not_and]
                rintro ⟨h1, _⟩ rfl; exact hdist h1
              rw [hemp, Finset.card_empty]
          · intro _ _; exact Finset.mem_univ _
        rw [hcard_Bij, Nat.cast_sum]
        calc ∑ vw : Vertex (d n) × Vertex (d n),
                ((if |(hammingDist vw.1 vw.2 : ℝ) - (d n : ℝ) / 2| ≤ ε0 * (d n : ℝ) then
                  (Finset.univ.filter fun g : Fin (n - 2) → Vertex (d n) =>
                    (26 / 100 : ℝ) * (n - 2 : ℕ) ≤
                      ((Finset.univ.filter fun k : Fin (n - 2) =>
                        g k ∈ Finset.univ.filter (fun u => AdjHalf vw.1 u ∧ AdjHalf vw.2 u)).card : ℝ)).card
                else 0 : ℕ) : ℝ)
            ≤ ∑ _vw : Vertex (d n) × Vertex (d n),
                (Fintype.card (Vertex (d n)) : ℝ) ^ (n - 2) * Real.exp (-(2 / 100000 : ℝ) * (n - 2 : ℕ)) := by
              refine Finset.sum_le_sum fun vw _ => ?_
              by_cases hdist : |(hammingDist vw.1 vw.2 : ℝ) - (d n : ℝ) / 2| ≤ ε0 * (d n : ℝ)
              · rw [if_pos hdist]
                exact bernoulli_upper_tail (by rw [hcardV]; positivity) (n - 2)
                  (Finset.univ.filter fun u => AdjHalf vw.1 u ∧ AdjHalf vw.2 u)
                  (codeg_card_upper hd_big vw.1 vw.2 hdist)
              · rw [if_neg hdist, Nat.cast_zero]; positivity
          _ = ((2 : ℝ) ^ (d n)) ^ n * Real.exp (-(2 / 100000 : ℝ) * (n - 2 : ℕ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, hcardV, nsmul_eq_mul,
                Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc]
              have hpow : (2 : ℝ) ^ (d n) * (2 : ℝ) ^ (d n) * ((2 : ℝ) ^ (d n)) ^ (n - 2) =
                  ((2 : ℝ) ^ (d n)) ^ n := by
                calc (2 : ℝ) ^ (d n) * (2 : ℝ) ^ (d n) * ((2 : ℝ) ^ (d n)) ^ (n - 2)
                    = ((2 : ℝ) ^ (d n)) ^ 2 * ((2 : ℝ) ^ (d n)) ^ (n - 2) := by ring
                  _ = ((2 : ℝ) ^ (d n)) ^ (2 + (n - 2)) := (pow_add _ _ _).symm
                  _ = ((2 : ℝ) ^ (d n)) ^ n := by congr 1; omega
              rw [hpow]
      have hcard_le : ((Finset.univ.filter Q_codeg).card : ℝ) ≤
          ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2), ((B p.1 p.2).card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      calc ((Finset.univ.filter Q_codeg).card : ℝ)
          ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2),
              ((2 : ℝ) ^ (d n)) ^ n * Real.exp (-(2 / 100000 : ℝ) * (n - 2 : ℕ)) :=
            le_trans hcard_le (Finset.sum_le_sum fun p hp => hB_le p.1 p.2 (Finset.mem_filter.mp hp).2)
        _ ≤ ∑ _p : Fin n × Fin n,
              ((2 : ℝ) ^ (d n)) ^ n * Real.exp (-(2 / 100000 : ℝ) * (n - 2 : ℕ)) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
        _ = (n : ℝ) ^ 2 * ((2 : ℝ) ^ (d n)) ^ n * Real.exp (-(2 / 100000 : ℝ) * (n - 2 : ℕ)) := by
            simp [Finset.sum_const, sq]; ring
    -- Combine coupling + three union bounds.
    have hpow_pos : (0 : ℝ) < ((2 : ℝ) ^ (d n)) ^ n := by positivity
    have hbad_le : ((samples.filter P_bad).card : ℝ) / (samples.card : ℝ) ≤
        4 * ((n : ℝ) ^ 2 * Real.exp (-2 * ε0 ^ 2 * (d n : ℝ))) +
        2 * ((n : ℝ) ^ 2 * Real.exp (-(4 / 100000 : ℝ) * (n - 1 : ℕ))) +
        2 * ((n : ℝ) ^ 2 * Real.exp (-(2 / 100000 : ℝ) * (n - 2 : ℕ))) := by
      have hsum_Q : ((Finset.univ.filter Q_all).card : ℝ) ≤
          ((2 : ℝ) ^ (d n)) ^ n *
            (2 * (n : ℝ) ^ 2 * Real.exp (-2 * ε0 ^ 2 * (d n : ℝ)) +
             (n : ℝ) ^ 2 * Real.exp (-(4 / 100000 : ℝ) * (n - 1 : ℕ)) +
             (n : ℝ) ^ 2 * Real.exp (-(2 / 100000 : ℝ) * (n - 2 : ℕ))) := by
        linarith
      calc ((samples.filter P_bad).card : ℝ) / (samples.card : ℝ)
          ≤ 2 * ((Finset.univ.filter Q_all).card : ℝ) / (Fintype.card (Vertex (d n)) : ℝ) ^ n := hcoup
        _ ≤ 2 * (((2 : ℝ) ^ (d n)) ^ n *
              (2 * (n : ℝ) ^ 2 * Real.exp (-2 * ε0 ^ 2 * (d n : ℝ)) +
               (n : ℝ) ^ 2 * Real.exp (-(4 / 100000 : ℝ) * (n - 1 : ℕ)) +
               (n : ℝ) ^ 2 * Real.exp (-(2 / 100000 : ℝ) * (n - 2 : ℕ)))) / ((2 : ℝ) ^ (d n)) ^ n := by
            rw [hcardV, Nat.cast_pow, Nat.cast_ofNat]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_Q (by norm_num))
              (le_of_lt hpow_pos)
        _ = 4 * ((n : ℝ) ^ 2 * Real.exp (-2 * ε0 ^ 2 * (d n : ℝ))) +
            2 * ((n : ℝ) ^ 2 * Real.exp (-(4 / 100000 : ℝ) * (n - 1 : ℕ))) +
            2 * ((n : ℝ) ^ 2 * Real.exp (-(2 / 100000 : ℝ) * (n - 2 : ℕ))) := by
            field_simp [ne_of_gt hpow_pos]; ring
    linarith
  -- Show the lower bound tends to `1` and the upper bound is `1`.
  have hlim1 : Tendsto (fun n : ℕ => 4 * ((n : ℝ) ^ 2 * Real.exp (-2 * ε0 ^ 2 * (d n : ℝ)))) atTop (𝓝 0) := by
    simpa [mul_zero] using
      (growsFasterThanLog_exp_tail_tendsto_zero hd (c := 2 * ε0 ^ 2) (by positivity)).const_mul 4
  have hlim2 : Tendsto (fun n : ℕ => 2 * ((n : ℝ) ^ 2 * Real.exp (-(4 / 100000 : ℝ) * (n - 1 : ℕ)))) atTop (𝓝 0) := by
    have hbase := (poly_mul_exp_neg_tendsto_zero (c := 4 / 100000) (by norm_num)).const_mul
      (2 * Real.exp (4 / 100000))
    have hzero : 2 * Real.exp (4 / 100000) * 0 = 0 := mul_zero _
    rw [hzero] at hbase
    refine hbase.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [Nat.cast_sub hn, Nat.cast_one]
    have : Real.exp (4 / 100000 : ℝ) * Real.exp (-(4 / 100000 : ℝ) * (n : ℝ)) =
        Real.exp (-(4 / 100000 : ℝ) * ((n : ℝ) - 1)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hmul : 2 * Real.exp (4 / 100000) * ((n : ℝ) ^ 2 * Real.exp (-(4 / 100000 : ℝ) * (n : ℝ))) =
        2 * ((n : ℝ) ^ 2 * (Real.exp (4 / 100000) * Real.exp (-(4 / 100000 : ℝ) * (n : ℝ)))) := by ring
    rw [hmul, this]
  have hlim3 : Tendsto (fun n : ℕ => 2 * ((n : ℝ) ^ 2 * Real.exp (-(2 / 100000 : ℝ) * (n - 2 : ℕ)))) atTop (𝓝 0) := by
    have hbase := (poly_mul_exp_neg_tendsto_zero (c := 2 / 100000) (by norm_num)).const_mul
      (2 * Real.exp (4 / 100000))
    have hzero : 2 * Real.exp (4 / 100000) * 0 = 0 := mul_zero _
    rw [hzero] at hbase
    refine hbase.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    rw [Nat.cast_sub hn, Nat.cast_ofNat]
    have : Real.exp (4 / 100000 : ℝ) * Real.exp (-(2 / 100000 : ℝ) * (n : ℝ)) =
        Real.exp (-(2 / 100000 : ℝ) * ((n : ℝ) - 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hmul : 2 * Real.exp (4 / 100000) * ((n : ℝ) ^ 2 * Real.exp (-(2 / 100000 : ℝ) * (n : ℝ))) =
        2 * ((n : ℝ) ^ 2 * (Real.exp (4 / 100000) * Real.exp (-(2 / 100000 : ℝ) * (n : ℝ)))) := by ring
    rw [hmul, this]
  have hlim_lb : Tendsto (fun n : ℕ =>
      1 - (4 * ((n : ℝ) ^ 2 * Real.exp (-2 * ε0 ^ 2 * (d n : ℝ))) +
           2 * ((n : ℝ) ^ 2 * Real.exp (-(4 / 100000 : ℝ) * (n - 1 : ℕ))) +
           2 * ((n : ℝ) ^ 2 * Real.exp (-(2 / 100000 : ℝ) * (n - 2 : ℕ))))) atTop (𝓝 1) := by
    have hsum := (hlim1.add hlim2).add hlim3
    simpa using tendsto_const_nhds.sub hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lb tendsto_const_nhds hbound
    (Filter.Eventually.of_forall fun n => pathProbability_le_one 1 (1 / 2) (d n) n (n ^ C))

lemma pathProbability_mono_beta {α β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) (d n t : ℕ) :
    pathProbability α β₁ d n t ≤ pathProbability α β₂ d n t := by
  classical
  unfold pathProbability
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : ((Finset.univ : Finset (Vertex d)).powersetCard n).filter (fun s => t ≤ pathCount α β₁ s) ⊆
      ((Finset.univ : Finset (Vertex d)).powersetCard n).filter (fun s => t ≤ pathCount α β₂ s) := by
    intro s hs
    rcases Finset.mem_filter.mp hs with ⟨hsp, ht⟩
    refine Finset.mem_filter.mpr ⟨hsp, le_trans ht ?_⟩
    unfold pathCount
    have hori : Nat.card {p : Fin s.card ≃ ↥s // pathOrdering α β₁ s p} ≤
        Nat.card {p : Fin s.card ≃ ↥s // pathOrdering α β₂ s p} := by
      have hinj : Function.Injective (fun (q : {p : Fin s.card ≃ ↥s // pathOrdering α β₁ s p}) =>
          (⟨q.val, fun i hi => ⟨(q.property i hi).1,
            lt_of_lt_of_le (q.property i hi).2 (mul_le_mul_of_nonneg_right hβ (by positivity))⟩⟩ :
            {p : Fin s.card ≃ ↥s // pathOrdering α β₂ s p})) := by
        intro q₁ q₂ h; exact Subtype.ext (congrArg (fun x => x.val) h)
      exact Nat.card_le_card_of_injective _ hinj
    split_ifs
    · exact hori
    · exact Nat.div_le_div_right hori
  exact_mod_cast Finset.card_le_card hsub

lemma pathProbability_anti_t {α β : ℝ} {d n t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    pathProbability α β d n t₂ ≤ pathProbability α β d n t₁ := by
  classical
  unfold pathProbability
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun s hs =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1, le_trans ht (Finset.mem_filter.mp hs).2⟩

lemma solution_main :
    ∀ (d : ℕ → ℕ), growsFasterThanLog d →
    ∀ β ∈ Set.Ioc (0 : ℝ) 1,
      (∀ α ∈ Set.Ioc (0 : ℝ) 1,
        let q : ℝ := if α = 1 ∧ 1 / 2 ≤ β then 1 else 0
        Tendsto (fun n ↦ pathProbability α β (d n) n 1) atTop (𝓝 q) ∧
        ∀ C : ℕ, 0 < C →
          Tendsto (fun n ↦ pathProbability α β (d n) n (n ^ C)) atTop (𝓝 q)) ∧
      ¬hasInteriorThreshold d β := by
  intro d hd β hβ
  have hmain_alpha : ∀ α ∈ Set.Ioc (0 : ℝ) 1,
      let q : ℝ := if α = 1 ∧ 1 / 2 ≤ β then 1 else 0
      Tendsto (fun n ↦ pathProbability α β (d n) n 1) atTop (𝓝 q) ∧
      ∀ C : ℕ, 0 < C →
        Tendsto (fun n ↦ pathProbability α β (d n) n (n ^ C)) atTop (𝓝 q) := by
    intro α hα
    by_cases hcrit : α = 1 ∧ 1 / 2 ≤ β
    · simp only [if_pos hcrit]
      rcases hcrit with ⟨rfl, hβge⟩
      have hC : ∀ C : ℕ, 0 < C →
          Tendsto (fun n ↦ pathProbability 1 β (d n) n (n ^ C)) atTop (𝓝 1) := by
        intro C hCpos
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (pathProbability_one_half_tendsto_one hd C hCpos) tendsto_const_nhds
          (Filter.Eventually.of_forall fun n => pathProbability_mono_beta hβge (d n) n (n ^ C))
          (Filter.Eventually.of_forall fun n => pathProbability_le_one 1 β (d n) n (n ^ C))
      refine ⟨?_, hC⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (hC 1 one_pos) tendsto_const_nhds ?_
        (Filter.Eventually.of_forall fun n => pathProbability_le_one 1 β (d n) n 1)
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      exact pathProbability_anti_t (by simpa using hn)
    · simp only [if_neg hcrit]
      have h1 := pathProbability_tendsto_zero_of_sparse hd hα hβ hcrit
      refine ⟨h1, fun C hCpos => ?_⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
        (Filter.Eventually.of_forall fun n => by unfold pathProbability; positivity) ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      exact pathProbability_anti_t (Nat.one_le_pow C n hn)
  refine ⟨hmain_alpha, ?_⟩
  rintro ⟨a, ⟨ha0, ha1⟩, _, hright⟩
  let α0 : ℝ := (a + 1) / 2
  have hα0_Ioc : α0 ∈ Set.Ioc a 1 := ⟨by dsimp [α0]; linarith, by dsimp [α0]; linarith⟩
  have hα0_01 : α0 ∈ Set.Ioc (0 : ℝ) 1 := ⟨by dsimp [α0]; linarith, by dsimp [α0]; linarith⟩
  have hlim1 : Tendsto (fun n ↦ pathProbability α0 β (d n) n 1) atTop (𝓝 1) := hright α0 hα0_Ioc
  have hnot1 : ¬(α0 = 1 ∧ 1 / 2 ≤ β) := fun ⟨h, _⟩ => by dsimp [α0] at h; linarith
  have hlim0 : Tendsto (fun n ↦ pathProbability α0 β (d n) n 1) atTop (𝓝 0) :=
    pathProbability_tendsto_zero_of_sparse hd hα0_01 hβ hnot1
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hlim0 hlim1
  norm_num at h01

end OMA.P_mo_338603

theorem OMA.solution : type_of% @OMA.S_mo_338603.main :=
  OMA.P_mo_338603.solution_main
