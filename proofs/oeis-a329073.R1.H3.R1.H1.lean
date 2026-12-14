import OMAReductions.R_oeis_a329073_R1_H3_R1

-- Step oeis-a329073.R1.H3.R1.H1: Ramanujan's series
--   sum_k (20k+3) C(4k,2k) C(2k,k)^2 / (-1024)^k = 8/pi.
-- Credit: @MK-Henry
--
-- Attribution. The Legendre relation, Clausen's formula and the pullback lemma in this file are
-- adapted from facebookresearch/atlas-lean, MathlibExt/Analysis/Ramanujan/ReciprocalPi1103
-- (commit 1ee9d39b38b745e434e2322439e2528fcabf6004); the lemma quarter_pochhammer_product is taken from
-- MathlibExt/Analysis/Ramanujan/ReciprocalPiSeries.lean of the same commit.
-- Copyright (c) Meta Platforms, Inc. and affiliates. Licensed under the Apache License 2.0
-- (http://www.apache.org/licenses/LICENSE-2.0).
-- Modifications: ported to the pinned Mathlib, generalised to negative arguments, namespaces
-- changed, combined into one file. The per-section notes below give the details.

-- ===== RamLegendre =====
section
/-
Derived from facebookresearch/atlas-lean, commit 1ee9d39b38b745e434e2322439e2528fcabf6004,
file MathlibExt/Analysis/Ramanujan/ReciprocalPi1103/Legendre.lean.
Copyright (c) Meta Platforms, Inc. and affiliates. Licensed under the Apache License 2.0.
Modified for the A329073 project: converted to an ordinary Lean file, namespace changed,
an equation-lemma tag removed, the power series lemmas made public.
-/
/-!
# The Legendre (Wronskian) relation for `₂F₁(1/4, 3/4; 1; x)`

Let `F(x) = ₂F₁(1/4, 3/4; 1; x) = ∑ aₙ xⁿ`, `aₙ = (1/4)ₙ (3/4)ₙ / (n!)²`. Here `₂F₁` is Mathlib's
`ordinaryHypergeometric` and `aₙ` its `ordinaryHypergeometricCoefficient`; `F` and `a` are local
names, definitionally equal to them. `legendre_relation_ordinaryHypergeometric`: for `0 < x < 1`,

  `x (1 - x) (F(x) F'(1 - x) + F(1 - x) F'(x)) = 1 / (√2 π)`.

Proof outline.
* `g(x) := x (1 - x) F'(x)` satisfies `g' = (3/16) F` (the Gauss ODE in self-adjoint form),
  proved coefficientwise from `(n+1)² aₙ₊₁ = (n² + n + 3/16) aₙ`.
* `W(x) := F(x) g(1-x) + F(1-x) g(x)` therefore has `W' = 0` on `(0,1)`, so `W` is constant.
* As `x → 0⁺`: `F(x) → 1`, `g(1-x) → L`, `x F(1-x) → 0`, so `W → L`, where
  `L = lim (n+1) aₙ₊₁ = 1/(Γ(1/4) Γ(3/4)) = 1/(√2 π)` (Euler's limit formula for `Γ` and the
  reflection formula), and the two boundary limits come from Abel's limit theorem.
-/


open Filter Topology Finset Real

noncomputable section

namespace A329073.Ram

-- Mathlib's ordinary hypergeometric coefficient at the parameters of the quarter period.
abbrev a := ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 4) 1

lemma a_eq_ordinaryHypergeometricCoefficient :
    a = ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 4) 1 := rfl

private lemma ascPochhammer_eval_eq_prod (s : ℝ) (n : ℕ) :
    (ascPochhammer ℝ n).eval s = ∏ j ∈ range n, (s + j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]

-- Product form of the coefficients: `aₙ = (1/4)ₙ (3/4)ₙ / (n!)²`.
lemma a_eq_prod (n : ℕ) :
    a n = (∏ j ∈ range n, ((1 / 4 : ℝ) + j)) * (∏ j ∈ range n, ((3 / 4 : ℝ) + j)) /
      ((Nat.factorial n : ℝ) ^ 2) := by
  change (n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (1 / 4) * (ascPochhammer ℝ n).eval (3 / 4) *
    ((ascPochhammer ℝ n).eval 1)⁻¹ = _
  rw [ascPochhammer_eval_eq_prod, ascPochhammer_eval_eq_prod, ascPochhammer_eval_one]
  have hf : (Nat.factorial n : ℝ) ≠ 0 := by positivity
  field_simp

-- `F = ₂F₁(1/4, 3/4; 1; ·)`, Mathlib's `ordinaryHypergeometric` (`F_eq_ordinaryHypergeometric`
-- is `rfl`).
def F (x : ℝ) : ℝ := ordinaryHypergeometric (1 / 4 : ℝ) (3 / 4 : ℝ) (1 : ℝ) x

-- `F` as the power series `∑ aₙ xⁿ`; `rw [F]` uses this equation.
lemma F_eq_tsum (x : ℝ) : F x = ∑' n : ℕ, a n * x ^ n := by
  change ordinaryHypergeometric (1 / 4 : ℝ) (3 / 4 : ℝ) (1 : ℝ) x = _
  rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq]
  exact tsum_congr fun n => smul_eq_mul _ _


-- The series `∑ aₙ xⁿ` folds back to `F x`.
@[simp] lemma tsum_a_mul_pow (x : ℝ) : ∑' n : ℕ, a n * x ^ n = F x := (F_eq_tsum x).symm

/- The termwise derivative series of `F`. -/
def F1 (x : ℝ) : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) * a (n + 1) * x ^ n

lemma a_zero : a 0 = 1 := by simp [a_eq_prod]

lemma a_succ (n : ℕ) :
    a (n + 1) = a n * (((1 / 4 : ℝ) + n) * ((3 / 4 : ℝ) + n) / ((n : ℝ) + 1) ^ 2) := by
  simp only [a_eq_prod, prod_range_succ, Nat.factorial_succ]
  push_cast
  have h1 : (Nat.factorial n : ℝ) ≠ 0 := by positivity
  have h2 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp

lemma a_rec (n : ℕ) : ((n : ℝ) + 1) ^ 2 * a (n + 1) = ((n : ℝ) ^ 2 + n + 3 / 16) * a n := by
  rw [a_succ]
  have h2 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

lemma a_nonneg (n : ℕ) : 0 ≤ a n := by
  rw [a_eq_prod]
  apply div_nonneg _ (by positivity)
  apply mul_nonneg <;> apply prod_nonneg <;> intro j _ <;> positivity

private lemma a_le_one (n : ℕ) : a n ≤ 1 := by
  induction n with
  | zero => simp [a_zero]
  | succ n ih =>
    rw [a_succ]
    have hq0 : 0 ≤ ((1 / 4 : ℝ) + n) * ((3 / 4 : ℝ) + n) / ((n : ℝ) + 1) ^ 2 := by positivity
    have hq1 : ((1 / 4 : ℝ) + n) * ((3 / 4 : ℝ) + n) / ((n : ℝ) + 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    calc a n * _ ≤ 1 * 1 := mul_le_mul ih hq1 hq0 zero_le_one
      _ = 1 := by norm_num

/-! ### Generic facts on real power series with linearly bounded coefficients -/

lemma ps_summable (c : ℕ → ℝ) (C : ℝ) (hc : ∀ n, |c n| ≤ C * ((n : ℝ) + 1)) {x : ℝ}
    (hx : |x| < 1) : Summable (fun n => c n * x ^ n) := by
  have hx' : ‖|x|‖ < 1 := by simpa using hx
  have hs : Summable (fun n : ℕ => C * ((n : ℝ) ^ 1 * |x| ^ n) + C * ((n : ℝ) ^ 0 * |x| ^ n)) :=
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hx').mul_left C).add
      ((summable_pow_mul_geometric_of_norm_lt_one 0 hx').mul_left C)
  refine Summable.of_norm_bounded hs (fun n => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have := mul_le_mul_of_nonneg_right (hc n) (pow_nonneg (abs_nonneg x) n)
  calc |c n| * |x| ^ n ≤ C * ((n : ℝ) + 1) * |x| ^ n := this
    _ = _ := by ring

lemma ps_hasDerivAt (c : ℕ → ℝ) (C : ℝ) (hc : ∀ n, |c n| ≤ C * ((n : ℝ) + 1)) {x : ℝ}
    (hx : |x| < 1) :
    HasDerivAt (fun y => ∑' n : ℕ, c n * y ^ n)
      (∑' n : ℕ, ((n : ℝ) + 1) * c (n + 1) * x ^ n) x := by
  have hC : 0 ≤ C := by
    have := hc 0
    simp only [CharP.cast_eq_zero, zero_add, mul_one] at this
    exact (abs_nonneg _).trans this
  set r : ℝ := (|x| + 1) / 2 with hr
  have hr0 : 0 ≤ r := by positivity
  have hxr : |x| < r := by rw [hr]; linarith
  have hr1 : r < 1 := by rw [hr]; linarith
  have hr' : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1
  set t : Set ℝ := Set.Ioo (-r) r
  have hxt : x ∈ t := ⟨by linarith [neg_abs_le x], lt_of_le_of_lt (le_abs_self x) hxr⟩
  set u : ℕ → ℝ := fun n => C * ((n : ℝ) + 1) * (n * r ^ (n - 1))
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    have hs : Summable (fun n : ℕ => C * ((n : ℝ) ^ 2 * r ^ n) + 3 * C * ((n : ℝ) ^ 1 * r ^ n)
        + 2 * C * ((n : ℝ) ^ 0 * r ^ n)) :=
      (((summable_pow_mul_geometric_of_norm_lt_one 2 hr').mul_left C).add
        ((summable_pow_mul_geometric_of_norm_lt_one 1 hr').mul_left (3 * C))).add
        ((summable_pow_mul_geometric_of_norm_lt_one 0 hr').mul_left (2 * C))
    refine hs.congr (fun n => ?_)
    simp only [u, Nat.add_sub_cancel]
    push_cast
    ring
  have hg : ∀ n y, y ∈ t → HasDerivAt (fun z => c n * z ^ n) (c n * ((n : ℝ) * y ^ (n - 1))) y :=
    fun n y _ => (hasDerivAt_pow n y).const_mul (c n)
  have hg' : ∀ n y, y ∈ t → ‖c n * ((n : ℝ) * y ^ (n - 1))‖ ≤ u n := by
    intro n y hy
    have hy' : |y| ≤ r := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    have h1 : |y| ^ (n - 1) ≤ r ^ (n - 1) := pow_le_pow_left₀ (abs_nonneg y) hy' _
    have h2 : (n : ℝ) * |y| ^ (n - 1) ≤ n * r ^ (n - 1) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
    exact mul_le_mul (hc n) h2 (by positivity) (by positivity)
  have hg0 : Summable (fun n => c n * x ^ n) := ps_summable c C hc hx
  have key := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg' hxt hg0
    hxt
  have hsum : Summable (fun n => c n * ((n : ℝ) * x ^ (n - 1))) :=
    Summable.of_norm_bounded hu (fun n => hg' n x hxt)
  rw [hsum.tsum_eq_zero_add] at key
  refine key.congr_deriv ?_
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
  refine tsum_congr fun n => ?_
  push_cast
  ring

/-! ### Derivative of `F` -/

lemma abs_a_le (n : ℕ) : |a n| ≤ 1 * ((n : ℝ) + 1) := by
  rw [abs_of_nonneg (a_nonneg n)]
  have := a_le_one n
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith

lemma F_hasDerivAt {x : ℝ} (hx : |x| < 1) : HasDerivAt F (F1 x) x := by
  rw [show F = fun y => ∑' n : ℕ, a n * y ^ n from funext F_eq_tsum]
  exact ps_hasDerivAt a 1 abs_a_le hx

private lemma abs_b_le (n : ℕ) : |((n : ℝ) + 1) * a (n + 1)| ≤ 1 * ((n : ℝ) + 1) := by
  rw [abs_of_nonneg (by have := a_nonneg (n + 1); positivity)]
  have := a_le_one (n + 1)
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith

lemma F1_hasDerivAt {x : ℝ} (hx : |x| < 1) :
    HasDerivAt F1
      (∑' n : ℕ, ((n : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) + 1) * a (n + 1 + 1) * x ^ n) x := by
  have := ps_hasDerivAt (fun n => ((n : ℝ) + 1) * a (n + 1)) 1 abs_b_le hx
  exact this.congr_deriv (tsum_congr fun n => by ring)

lemma F_zero : F 0 = 1 := by
  rw [F_eq_tsum]
  rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
  simp [a_zero]

/-! ### The self-adjoint Gauss ODE: `(x(1-x)F')' = (3/16) F` -/

/- `e n = n aₙ`. -/
def e (n : ℕ) : ℝ := n * a n

/- coefficients of `x (1 - x) F'(x)`. -/
private def d : ℕ → ℝ
  | 0 => 0
  | n + 1 => e (n + 1) - e n

private lemma d_zero : d 0 = 0 := rfl

private lemma d_succ (n : ℕ) : d (n + 1) = e (n + 1) - e n := rfl

private lemma abs_e_le (n : ℕ) : |e n| ≤ 1 * ((n : ℝ) + 1) := by
  unfold e
  rw [abs_of_nonneg (by have := a_nonneg n; positivity)]
  have := a_le_one n
  have := a_nonneg n
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith

private lemma abs_d_le (n : ℕ) : |d n| ≤ 2 * ((n : ℝ) + 1) := by
  cases n with
  | zero => simp [d]
  | succ n =>
    rw [d_succ]
    have h1 := abs_e_le (n + 1)
    have h2 := abs_e_le n
    push_cast at h1 ⊢
    calc |e (n + 1) - e n| ≤ |e (n + 1)| + |e n| := abs_sub _ _
      _ ≤ 2 * ((n : ℝ) + 1 + 1) := by linarith

private lemma tsum_e {x : ℝ} (hx : |x| < 1) : ∑' n : ℕ, e n * x ^ n = x * F1 x := by
  have hs : Summable (fun n => e n * x ^ n) := ps_summable e 1 abs_e_le hx
  rw [hs.tsum_eq_zero_add, F1, ← tsum_mul_left]
  simp only [e, Nat.cast_zero, zero_mul, pow_zero, mul_one, zero_add]
  congr 1
  ext n
  push_cast
  ring

private lemma g_eq {x : ℝ} (hx : |x| < 1) : x * (1 - x) * F1 x = ∑' n : ℕ, d n * x ^ n := by
  have hs : Summable (fun n => d n * x ^ n) := ps_summable d 2 abs_d_le hx
  have hse : Summable (fun n => e n * x ^ n) := ps_summable e 1 abs_e_le hx
  have hse1 : Summable (fun n => e (n + 1) * x ^ (n + 1)) :=
    (summable_nat_add_iff (f := fun n => e n * x ^ n) 1).mpr hse
  have hse2 : Summable (fun n => x * (e n * x ^ n)) := hse.mul_left x
  have h1 : ∑' n : ℕ, e (n + 1) * x ^ (n + 1) = x * F1 x := by
    rw [← tsum_e hx, hse.tsum_eq_zero_add]
    simp [e]
  rw [hs.tsum_eq_zero_add, d_zero, zero_mul, zero_add]
  have : (fun n : ℕ => d (n + 1) * x ^ (n + 1)) =
      fun n : ℕ => e (n + 1) * x ^ (n + 1) - x * (e n * x ^ n) := by
    funext n; rw [d_succ]; ring
  rw [this, hse1.tsum_sub hse2, h1, tsum_mul_left, tsum_e hx]
  ring

private lemma d_succ_mul (n : ℕ) : ((n : ℝ) + 1) * d (n + 1) = 3 / 16 * a n := by
  rw [d_succ]
  simp only [e]
  have := a_rec n
  push_cast
  nlinarith

/- `g(x) = x (1 - x) F'(x)`. -/
def g (x : ℝ) : ℝ := x * (1 - x) * F1 x

lemma g_hasDerivAt {x : ℝ} (hx : |x| < 1) : HasDerivAt g (3 / 16 * F x) x := by
  have hd := ps_hasDerivAt d 2 abs_d_le hx
  have heq : (fun y => ∑' n : ℕ, d n * y ^ n) =ᶠ[𝓝 x] g := by
    have hopen : IsOpen {y : ℝ | |y| < 1} := isOpen_lt continuous_abs continuous_const
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact (g_eq hy).symm
  have hd' := hd.congr_of_eventuallyEq heq.symm
  refine hd'.congr_deriv ?_
  rw [F_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [d_succ_mul]
  ring

/-! ### The Wronskian is constant on `(0,1)` -/

/- `W(x) = F(x) g(1-x) + F(1-x) g(x)`. -/
private def W (x : ℝ) : ℝ := F x * g (1 - x) + F (1 - x) * g x

lemma abs_lt_one_of_mem {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : |x| < 1 :=
  abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩

lemma abs_one_sub_lt_one_of_mem {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : |1 - x| < 1 :=
  abs_lt.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩

private lemma W_hasDerivAt {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : HasDerivAt W 0 x := by
  have h1 := F_hasDerivAt (abs_lt_one_of_mem hx)
  have h2 := (g_hasDerivAt (abs_one_sub_lt_one_of_mem hx)).comp_const_sub 1 x
  have h3 := (F_hasDerivAt (abs_one_sub_lt_one_of_mem hx)).comp_const_sub 1 x
  have h4 := g_hasDerivAt (abs_lt_one_of_mem hx)
  have := (h1.mul h2).add (h3.mul h4)
  have hfun : W = ((F * fun x => g (1 - x)) + (fun x => F (1 - x)) * g) := by
    funext y; simp [W]
  rw [hfun]
  refine this.congr_deriv ?_
  simp only [g]
  ring

private lemma W_const {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    W x = W y := by
  refine isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun z hz => (W_hasDerivAt hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (W_hasDerivAt hz).deriv) hx hy

/-! ### The constant: `(n+1) aₙ₊₁ → 1/(√2 π)` -/

private lemma Gamma_quarter_mul_Gamma_three_quarter :
    Real.Gamma (1 / 4) * Real.Gamma (3 / 4) = √2 * π := by
  have h := Real.Gamma_mul_Gamma_one_sub (1 / 4)
  have h34 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
  have hpi : π * (1 / 4) = π / 4 := by ring
  rw [h34, hpi, Real.sin_pi_div_four] at h
  rw [h]
  have hs : (√2 : ℝ) ≠ 0 := by positivity
  have hs2 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp
  linarith [hs2]

private lemma prod_pos_of_pos {s : ℝ} (hs : 0 < s) (m : ℕ) : 0 < ∏ j ∈ range m, (s + j) :=
  prod_pos (fun j _ => by positivity)

private lemma b_eq (n : ℕ) (hn : n ≠ 0) :
    ((n : ℝ) + 1) * a (n + 1) =
      ((n : ℝ) / (n + 1)) / (Real.GammaSeq (1 / 4) n * Real.GammaSeq (3 / 4) n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hP1 := prod_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4) (n + 1)
  have hP3 := prod_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4) (n + 1)
  have hrp : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) = n := by
    rw [← Real.rpow_add hn']
    norm_num
  have h14 : (0 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn' _
  have h34 : (0 : ℝ) < (n : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hn' _
  have hf : (0 : ℝ) < (Nat.factorial n : ℝ) := by positivity
  simp only [a_eq_prod, Real.GammaSeq, Nat.factorial_succ]
  push_cast
  field_simp
  exact hrp

/- `L = 1/(√2 π)`. -/
lemma tendsto_b :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * a (n + 1)) atTop (𝓝 (1 / (√2 * π))) := by
  have hG1 := Real.GammaSeq_tendsto_Gamma (1 / 4)
  have hG3 := Real.GammaSeq_tendsto_Gamma (3 / 4)
  have hq : Tendsto (fun n : ℕ => (n : ℝ) / (n + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop (1 : ℝ)
  have hne : Real.Gamma (1 / 4) * Real.Gamma (3 / 4) ≠ 0 := by
    rw [Gamma_quarter_mul_Gamma_three_quarter]; positivity
  have hlim := hq.div (hG1.mul hG3) hne
  rw [Gamma_quarter_mul_Gamma_three_quarter] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact (b_eq n hn).symm

private lemma tendsto_a : Tendsto a atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h := tendsto_b.mul (tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
  rw [mul_zero] at h
  refine h.congr (fun n => ?_)
  simp only [Function.comp_apply]
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-! ### Abel's limit in the form `(1 - y) ∑ bₙ yⁿ → lim bₙ` -/

private lemma abel_mul_one_sub (b : ℕ → ℝ) {L : ℝ} (hb : Tendsto b atTop (𝓝 L)) :
    Tendsto (fun y => (1 - y) * ∑' n : ℕ, b n * y ^ n) (𝓝[<] 1) (𝓝 L) := by
  obtain ⟨B, hB⟩ := (isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto b hb))
  have hB' : ∀ n, |b n| ≤ B * ((n : ℝ) + 1) := by
    intro n
    have h := hB (b n) ⟨n, rfl⟩
    rw [Real.norm_eq_abs] at h
    have hB0 : 0 ≤ B := (abs_nonneg _).trans h
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith
  set f : ℕ → ℝ := fun n => b n - (if n = 0 then 0 else b (n - 1))
  have hf0 : f 0 = b 0 := by simp [f]
  have hf_succ : ∀ n, f (n + 1) = b (n + 1) - b n := fun n => by simp [f]
  have hpart : ∀ n, ∑ i ∈ range (n + 1), f i = b n := by
    intro n
    induction n with
    | zero => simp [f]
    | succ n ih => rw [sum_range_succ, ih]; simp [f]
  have hf : Tendsto (fun n => ∑ i ∈ range n, f i) atTop (𝓝 L) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simpa [hpart] using hb
  have habel := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hf
  refine habel.congr' ?_
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
  filter_upwards [hmem] with y hy
  have hy1 : |y| < 1 := abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩
  have hs : Summable (fun n => b n * y ^ n) := ps_summable b B hB' hy1
  -- `∑ f n yⁿ = (1 - y) ∑ b n yⁿ`
  have hS := hs.hasSum
  set S := ∑' n : ℕ, b n * y ^ n
  have h1 : HasSum (fun n => b (n + 1) * y ^ (n + 1)) (S - b 0) := by
    have := (hasSum_nat_add_iff' (f := fun n => b n * y ^ n) 1).mpr hS
    rw [Finset.sum_range_one, pow_zero, mul_one] at this
    exact this
  have h2 : HasSum (fun n => y * (b n * y ^ n)) (y * S) := hS.mul_left y
  have h3 : HasSum (fun n => f (n + 1) * y ^ (n + 1)) (S - b 0 - y * S) := by
    have hfe : (fun n => f (n + 1) * y ^ (n + 1)) =
        (fun n => b (n + 1) * y ^ (n + 1) - y * (b n * y ^ n)) := by
      funext n
      rw [hf_succ]
      ring
    rw [hfe]
    exact h1.sub h2
  have h3' : HasSum (fun n => f (n + 1) * y ^ (n + 1))
      ((1 - y) * S - ∑ i ∈ range 1, f i * y ^ i) := by
    rw [Finset.sum_range_one, pow_zero, mul_one, hf0]
    have e : (1 - y) * S - b 0 = S - b 0 - y * S := by ring
    rw [e]
    exact h3
  exact ((hasSum_nat_add_iff' (f := fun n => f n * y ^ n) 1).mp h3').tsum_eq

/-! ### Boundary behaviour at `x → 0⁺` -/

lemma tendsto_one_sub : Tendsto (fun x : ℝ => 1 - x) (𝓝[>] 0) (𝓝[<] 1) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have : Tendsto (fun x : ℝ => 1 - x) (𝓝 0) (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_id
    rw [sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [Set.mem_Iio]
    have : (0 : ℝ) < x := hx
    linarith

lemma tendsto_W : Tendsto W (𝓝[>] 0) (𝓝 (1 / (√2 * π))) := by
  have hF0 : Tendsto F (𝓝[>] 0) (𝓝 1) := by
    have := (F_hasDerivAt (x := 0) (by simp)).continuousAt.tendsto
    rw [F_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hF10 : Tendsto (fun x => (1 - x) * F1 x) (𝓝[>] 0) (𝓝 ((1 - 0) * F1 0)) := by
    have h := (F1_hasDerivAt (x := 0) (by simp)).continuousAt.tendsto
    exact ((tendsto_const_nhds.sub tendsto_id).mul h).mono_left nhdsWithin_le_nhds
  -- `(1 - y) F'(y) → L` and `(1 - y) F(y) → 0` as `y → 1⁻`
  have hAb := abel_mul_one_sub _ tendsto_b
  have hAa := abel_mul_one_sub _ tendsto_a
  have hg1 : Tendsto (fun y => g y) (𝓝[<] 1) (𝓝 (1 * (1 / (√2 * π)))) := by
    have hy : Tendsto (fun y : ℝ => y) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
    refine (hy.mul hAb).congr (fun y => ?_)
    simp only [g, F1]
    ring
  have hA := hg1.comp tendsto_one_sub
  have hB := hAa.comp tendsto_one_sub
  have hlim := (hF0.mul hA).add (hB.mul hF10)
  simp only [one_mul, zero_mul, add_zero] at hlim
  refine hlim.congr (fun x => ?_)
  simp only [Function.comp_apply, W, g, F_eq_tsum]
  ring

/-! ### Main theorem -/

private lemma W_eq {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : W x = 1 / (√2 * π) := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hev : (fun _ : ℝ => W (1 / 2)) =ᶠ[𝓝[>] 0] W := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with y hy
    exact W_const hhalf hy
  have h := tendsto_W.congr' hev.symm
  rw [W_const hx hhalf]
  exact tendsto_nhds_unique tendsto_const_nhds h

private lemma deriv_F {x : ℝ} (hx : |x| < 1) : deriv F x = F1 x := (F_hasDerivAt hx).deriv

-- Legendre's relation in terms of `F`; see `legendre_relation_ordinaryHypergeometric`.
lemma legendre_relation {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x * (1 - x) * (F x * deriv F (1 - x) + F (1 - x) * deriv F x) = 1 / (√2 * π) := by
  have hx : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
  rw [deriv_F (abs_lt_one_of_mem hx), deriv_F (abs_one_sub_lt_one_of_mem hx), ← W_eq hx]
  simp only [W, g]
  ring

/-! ### Agreement with Mathlib's definition -/

lemma F_eq_ordinaryHypergeometric :
    F = fun x : ℝ => ordinaryHypergeometric (1 / 4 : ℝ) (3 / 4 : ℝ) (1 : ℝ) x := rfl

end A329073.Ram
end
end

-- ===== RamHyper =====
section
/-
Derived from facebookresearch/atlas-lean, commit 1ee9d39b38b745e434e2322439e2528fcabf6004,
files MathlibExt/Analysis/Ramanujan/ReciprocalPi1103/HypergeometricCoefficients.lean and
HypergeometricReduction.lean.
Copyright (c) Meta Platforms, Inc. and affiliates. Licensed under the Apache License 2.0.
Modified for the A329073 project: the generalized hypergeometric series is replaced by
`FormalMultilinearSeries.ofScalars` of an explicit coefficient, and the termwise derivative
is proved on the whole interval `(-1, 1)`.
-/
open Filter Topology

noncomputable section

namespace A329073.Ram

/-- `c n = (1/4)ₙ (1/2)ₙ (3/4)ₙ / (n!)³`, the coefficients of `₃F₂(1/2, 1/4, 3/4; 1, 1; ·)`. -/
def c (n : ℕ) : ℝ := (ascPochhammer ℝ n).eval (1 / 4) * (ascPochhammer ℝ n).eval (1 / 2) *
      (ascPochhammer ℝ n).eval (3 / 4) / (n.factorial : ℝ) ^ 3

/-- The formal series of `₃F₂(1/2, 1/4, 3/4; 1, 1; ·)`. -/
def Gs : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c

/-- `P z = ₃F₂(1/2, 1/4, 3/4; 1, 1; z)`. -/
def P (z : ℝ) : ℝ := Gs.sum z

private lemma ascPochhammer_eval_pos_le {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval a ∧ (ascPochhammer ℝ n).eval a ≤ n.factorial := by
  refine ⟨ascPochhammer_pos n a ha0, ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      mul_comm ((n : ℝ) + 1)]
    exact mul_le_mul ih (by linarith) (by positivity) (by positivity)

lemma c_nonneg (n : ℕ) : 0 ≤ c n := by
  unfold c
  have h1 := (ascPochhammer_eval_pos_le (a := 1 / 4) (by norm_num) (by norm_num) n).1
  have h2 := (ascPochhammer_eval_pos_le (a := 1 / 2) (by norm_num) (by norm_num) n).1
  have h3 := (ascPochhammer_eval_pos_le (a := 3 / 4) (by norm_num) (by norm_num) n).1
  positivity

lemma c_le_one (n : ℕ) : c n ≤ 1 := by
  unfold c
  obtain ⟨h1, h1'⟩ := ascPochhammer_eval_pos_le (a := 1 / 4) (by norm_num) (by norm_num) n
  obtain ⟨h2, h2'⟩ := ascPochhammer_eval_pos_le (a := 1 / 2) (by norm_num) (by norm_num) n
  obtain ⟨h3, h3'⟩ := ascPochhammer_eval_pos_le (a := 3 / 4) (by norm_num) (by norm_num) n
  rw [div_le_one (by positivity)]
  calc _ ≤ (n.factorial : ℝ) * n.factorial * n.factorial := by gcongr
    _ = (n.factorial : ℝ) ^ 3 := by ring

lemma P_eq_tsum (z : ℝ) : P z = ∑' n : ℕ, c n * z ^ n := by
  refine tsum_congr fun n => ?_
  rw [Gs, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

private lemma abs_c_le (n : ℕ) : |c n| ≤ 1 * ((n : ℝ) + 1) := by
  rw [abs_of_nonneg (c_nonneg n)]
  have := c_le_one n
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith

/-- The termwise derivative of `P`. -/
def P1 (x : ℝ) : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) * c (n + 1) * x ^ n

lemma P_hasDerivAt {x : ℝ} (hx : |x| < 1) : HasDerivAt P (P1 x) x := by
  rw [show P = fun y => ∑' n : ℕ, c n * y ^ n from funext P_eq_tsum]
  exact ps_hasDerivAt c 1 abs_c_le hx

/-- Applying `a + b z d/dz` multiplies the `n`th coefficient by `a + b n`. -/
lemma hasSum_weighted {x : ℝ} (hx : |x| < 1) (a b : ℝ) :
    HasSum (fun n : ℕ => (a + b * n) * c n * x ^ n) (a * P x + b * x * P1 x) := by
  have h0 : Summable (fun n => c n * x ^ n) := ps_summable c 1 abs_c_le hx
  have hb : ∀ n : ℕ, |(n : ℝ) * c n| ≤ 1 * ((n : ℝ) + 1) := by
    intro n
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (c_nonneg n)]
    have := c_le_one n
    have := c_nonneg n
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith
  have h1 : Summable (fun n : ℕ => ((n : ℝ) * c n) * x ^ n) :=
    ps_summable (fun n : ℕ => (n : ℝ) * c n) 1 hb hx
  have hP1 : x * P1 x = ∑' n : ℕ, ((n : ℝ) * c n) * x ^ n := by
    rw [h1.tsum_eq_zero_add, P1, ← tsum_mul_left]
    simp only [Nat.cast_zero, zero_mul, pow_zero, mul_one, zero_add]
    congr 1
    ext n
    push_cast
    ring
  have h := (h0.hasSum.mul_left a).add (h1.hasSum.mul_left b)
  rw [P_eq_tsum, mul_assoc b, hP1]
  have hfe : (fun n : ℕ => (a + b * n) * c n * x ^ n) =
      (fun n : ℕ => a * (c n * x ^ n) + b * (((n : ℝ) * c n) * x ^ n)) := by
    funext n
    ring
  rw [hfe]
  exact h

end A329073.Ram
end
end

-- ===== RamClausenFormal =====
section
/-
Derived from facebookresearch/atlas-lean, commit 1ee9d39b38b745e434e2322439e2528fcabf6004,
file MathlibExt/Analysis/Ramanujan/ReciprocalPi1103/ClausenFormal.lean.
Copyright (c) Meta Platforms, Inc. and affiliates. Licensed under the Apache License 2.0.
Modified for the A329073 project: converted to an ordinary Lean file, namespace changed,
the local abbreviation Xp expanded, the coefficients replaced by `A329073.Ram.c`.
-/
/-!
# Clausen's relation for `₂F₁(1/4, 3/4; 1; ·)` as an identity of formal power series

Let `f = ∑ aₙ Xⁿ` with `aₙ = (1/4)ₙ (3/4)ₙ / (n!)²` (Mathlib's
`ordinaryHypergeometricCoefficient (1/4) (3/4) 1`) and `G = ∑ cₙ Xⁿ` with
`cₙ = (1/2)ₙ (1/4)ₙ (3/4)ₙ / (n!)³` (`generalizedHypergeometricCoefficient {1/2, 1/4, 3/4} {1, 1}`).
`powerSeries_clausen` proves `f² = G(4X(1 - X))` in `ℝ⟦X⟧`.

The proof works with the Euler operator `θ = X · d/dX`. The series `f` satisfies
`θ² f = X (θ + 1/4)(θ + 3/4) f` and `G` satisfies `θ³ G = X (θ + 1/4)(θ + 1/2)(θ + 3/4) G`.
A third order operator `T` with triple indicial root `0` at `X = 0` annihilates `f²` (symmetric
square of the equation for `f`) and `G(4X(1 - X))` (chain rule for substitution), and a power
series annihilated by `T` is determined by its constant coefficient.
-/


open PowerSeries Nat
namespace A329073.Ram

noncomputable section

/- The Euler operator `θ = X · d/dX` on `ℝ⟦X⟧`. -/
private def th (f : ℝ⟦X⟧) : ℝ⟦X⟧ := PowerSeries.X * PowerSeries.derivative ℝ f


private lemma th_add (f g : ℝ⟦X⟧) : th (f + g) = th f + th g := by
  simp [th, mul_add]

private lemma th_sub (f g : ℝ⟦X⟧) : th (f - g) = th f - th g := by
  simp [th, mul_sub]

private lemma th_neg (f : ℝ⟦X⟧) : th (-f) = -th f := by
  simp [th]

private lemma th_mul (f g : ℝ⟦X⟧) : th (f * g) = th f * g + f * th g := by
  simp only [th, Derivation.leibniz, smul_eq_mul]; ring

private lemma th_C_mul (r : ℝ) (f : ℝ⟦X⟧) : th (PowerSeries.C r * f) = PowerSeries.C r * th f := by
  rw [th_mul]; simp [th]

private lemma th_ofNat_mul (k : ℕ) [k.AtLeastTwo] (f : ℝ⟦X⟧) :
    th ((no_index (OfNat.ofNat k : ℝ⟦X⟧)) * f) = (OfNat.ofNat k : ℝ⟦X⟧) * th f := by
  rw [← map_ofNat (PowerSeries.C (R := ℝ)) k, th_C_mul]


private lemma th_one : th 1 = 0 := by simp [th]

private lemma th_X : th (PowerSeries.X : ℝ⟦X⟧) = (PowerSeries.X : ℝ⟦X⟧) := by simp [th]

private lemma th_X_mul (f : ℝ⟦X⟧) : th ((PowerSeries.X : ℝ⟦X⟧) * f) = (PowerSeries.X : ℝ⟦X⟧) * f + (PowerSeries.X : ℝ⟦X⟧) * th f := by
  rw [th_mul, th_X]

private lemma th_ofNat (k : ℕ) [k.AtLeastTwo] : th (no_index (OfNat.ofNat k : ℝ⟦X⟧)) = 0 := by
  have := th_ofNat_mul k 1
  rwa [mul_one, th_one, mul_zero] at this

private lemma coeff_th (f : ℝ⟦X⟧) (n : ℕ) : coeff n (th f) = (n : ℝ) * coeff n f := by
  cases n with
  | zero => simp [th]
  | succ m =>
    simp only [th, coeff_succ_X_mul, coeff_derivative]
    push_cast; ring

private lemma coeff_ofNat_mul (k : ℕ) [k.AtLeastTwo] (n : ℕ) (f : ℝ⟦X⟧) :
    coeff n ((no_index (OfNat.ofNat k : ℝ⟦X⟧)) * f) = (OfNat.ofNat k : ℝ) * coeff n f := by
  rw [← map_ofNat (PowerSeries.C (R := ℝ)) k, coeff_C_mul]

/-! ### The two series -/

/- The power series of `₂F₁(1/4, 3/4; 1; ·)`. -/
private def fSerF : ℝ⟦X⟧ := PowerSeries.mk (ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 4) 1)

/- The power series `∑ cₙ Xⁿ` of `₃F₂(1/2, 1/4, 3/4; 1, 1; ·)`. -/
private def GSer : ℝ⟦X⟧ := PowerSeries.mk c

private lemma A_succ (n : ℕ) :
    ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 4) 1 (n + 1) * ((n : ℝ) + 1) ^ 2 =
      ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 4) 1 n *
        (((n : ℝ) + 1 / 4) * ((n : ℝ) + 3 / 4)) := by
  have h1 : (ascPochhammer ℝ n).eval (1 : ℝ) = (n ! : ℝ) := by
    rw [ascPochhammer_eval_one]
  have hn : (n ! : ℝ) ≠ 0 := by positivity
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval, h1,
    Nat.factorial_succ]
  push_cast
  field_simp
  ring

private lemma c_succ (n : ℕ) :
    c (n + 1) * ((n : ℝ) + 1) ^ 3 =
      c n * (((n : ℝ) + 1 / 2) * ((n : ℝ) + 1 / 4) * ((n : ℝ) + 3 / 4)) := by
  have hn : (n ! : ℝ) ≠ 0 := by positivity
  simp only [c]
  simp only [ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/- The hypergeometric equation, scaled to integer coefficients:
`16 θ² f = X (16 θ² f + 16 θ f + 3 f)`. -/
private lemma fSerF_ode :
    16 * th (th fSerF) = (PowerSeries.X : ℝ⟦X⟧) * (16 * th (th fSerF) + 16 * th fSerF + 3 * fSerF) := by
  ext n
  cases n with
  | zero => rw [coeff_zero_X_mul, coeff_ofNat_mul, coeff_th]; simp
  | succ m =>
    simp only [coeff_succ_X_mul, coeff_ofNat_mul, coeff_th, map_add, fSerF, coeff_mk]
    have := A_succ m
    push_cast
    linear_combination 16 * this

/- The `₃F₂` equation, scaled to integer coefficients:
`32 θ³ G = X (32 θ³ G + 48 θ² G + 22 θ G + 3 G)`. -/
private lemma GSer_ode :
    32 * th (th (th GSer)) =
      (PowerSeries.X : ℝ⟦X⟧) * (32 * th (th (th GSer)) + 48 * th (th GSer) + 22 * th GSer + 3 * GSer) := by
  ext n
  cases n with
  | zero => rw [coeff_zero_X_mul, coeff_ofNat_mul, coeff_th]; simp
  | succ m =>
    simp only [coeff_succ_X_mul, coeff_ofNat_mul, coeff_th, map_add, GSer, coeff_mk]
    have := c_succ m
    push_cast
    linear_combination 32 * this

/-! ### The third order operator and uniqueness -/

/- Eight times the operator `θ³ - X (2θ³ + 3θ² + 7/4 θ + 3/8) + X² (θ³ + 3θ² + 11/4 θ + 3/4)`.
On coefficients it reads `8 n³ wₙ - (lower order terms in wₙ₋₁, wₙ₋₂)`, so its indicial roots
at `X = 0` are `0, 0, 0`. -/
private def T (w : ℝ⟦X⟧) : ℝ⟦X⟧ :=
  8 * th (th (th w)) -
    (PowerSeries.X : ℝ⟦X⟧) * (16 * th (th (th w)) + 24 * th (th w) + 14 * th w + 3 * w) +
    (PowerSeries.X : ℝ⟦X⟧) * ((PowerSeries.X : ℝ⟦X⟧) * (8 * th (th (th w)) + 24 * th (th w) + 22 * th w + 6 * w))

private lemma T_sub (a b : ℝ⟦X⟧) : T (a - b) = T a - T b := by
  simp only [T, th_sub]; ring

/- A power series annihilated by `T` with zero constant term vanishes. -/
private lemma eq_zero_of_T (w : ℝ⟦X⟧) (h : T w = 0) (h0 : coeff 0 w = 0) : w = 0 := by
  have key : ∀ n, coeff n w = 0 ∧ coeff (n + 1) w = 0 := by
    intro n
    induction n with
    | zero =>
      refine ⟨h0, ?_⟩
      have := congrArg (coeff 1) h
      simp only [T, map_add, map_sub, coeff_ofNat_mul, coeff_th, coeff_succ_X_mul,
        coeff_zero_X_mul, map_zero, h0] at this
      push_cast at this
      linarith
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have := congrArg (coeff (m + 2)) h
      simp only [T, map_add, map_sub, coeff_ofNat_mul, coeff_th, coeff_succ_X_mul,
        map_zero, ih.1, ih.2] at this
      push_cast at this
      have hm : ((m : ℝ) + 2) ^ 3 ≠ 0 := by positivity
      have : coeff (m + 2) w * (8 * ((m : ℝ) + 2) ^ 3) = 0 := by linear_combination this
      rcases mul_eq_zero.1 this with h' | h'
      · exact h'
      · exact absurd h' (by positivity)
  ext n
  simpa using (key n).1

/-! ### `T` kills `f²` -/

private lemma T_fSerF_sq : T (fSerF * fSerF) = 0 := by
  set f := fSerF with hf
  have E1 := fSerF_ode
  rw [← hf] at E1
  have E2 := congrArg th E1
  simp only [th_ofNat_mul, th_X_mul, th_add] at E2
  have g1 : th (f * f) = 2 * f * th f := by rw [th_mul]; ring
  have g2 : th (th (f * f)) = 2 * th f * th f + 2 * f * th (th f) := by
    rw [g1]; simp only [th_mul, th_ofNat]; ring
  have g3 : th (th (th (f * f))) = 6 * th f * th (th f) + 2 * f * th (th (th f)) := by
    rw [g2]; simp only [th_add, th_mul, th_ofNat]; ring
  simp only [T]
  rw [g3, g2, g1]
  linear_combination f * (1 - (PowerSeries.X : ℝ⟦X⟧)) * E2 - ((PowerSeries.X : ℝ⟦X⟧) * f + 3 * (PowerSeries.X : ℝ⟦X⟧) * th f - 3 * th f) * E1

/-! ### `T` kills `G ∘ (4X(1-X))` -/

/- The substituted polynomial `y = 4X - 4X²`. -/
private def ySerF : ℝ⟦X⟧ := 4 * (PowerSeries.X : ℝ⟦X⟧) - 4 * (PowerSeries.X : ℝ⟦X⟧) ^ 2

private lemma hasSubst_yF : HasSubst ySerF :=
  HasSubst.of_constantCoeff_zero' (by simp [ySerF])

/- The pulled back series `V = G(4X - 4X²)`. -/
private def VSerF : ℝ⟦X⟧ := GSer.subst ySerF

private lemma derivative_y : PowerSeries.derivative ℝ ySerF = 4 - 8 * (PowerSeries.X : ℝ⟦X⟧) := by
  have h4 : PowerSeries.derivative ℝ (4 : ℝ⟦X⟧) = 0 := by
    rw [← map_ofNat (PowerSeries.C (R := ℝ)) 4]; simp
  simp only [ySerF, map_sub, Derivation.leibniz, smul_eq_mul, h4, derivative_X, pow_two]
  ring

private lemma subst_y_X : ((PowerSeries.X : ℝ⟦X⟧)).subst ySerF = ySerF := subst_X hasSubst_yF

/- Chain rule for `θ` along `y = 4X(1 - X)`: `(1 - X) θ (H ∘ y) = (1 - 2X) (θ H) ∘ y`. -/
private lemma th_subst_aux (H : ℝ⟦X⟧) :
    (1 - (PowerSeries.X : ℝ⟦X⟧)) * th (H.subst ySerF) = (1 - 2 * (PowerSeries.X : ℝ⟦X⟧)) * (th H).subst ySerF := by
  have hc := derivative_subst (f := H) hasSubst_yF
  rw [th, th, hc, derivative_y, subst_mul hasSubst_yF, subst_y_X]
  simp only [ySerF]
  ring

private lemma one_sub_X_ne : (1 - (PowerSeries.X : ℝ⟦X⟧)) ≠ 0 := by
  intro h
  have := congrArg PowerSeries.constantCoeff h
  simp at this

private lemma constantCoeff_one_sub_X : PowerSeries.constantCoeff (1 - (PowerSeries.X : ℝ⟦X⟧)) ≠ 0 := by simp

/- `ρ = (1 - 2X)/(1 - X)`. -/
private def rho : ℝ⟦X⟧ := (1 - 2 * (PowerSeries.X : ℝ⟦X⟧)) * (1 - (PowerSeries.X : ℝ⟦X⟧))⁻¹

private lemma rho_spec : (1 - (PowerSeries.X : ℝ⟦X⟧)) * rho = 1 - 2 * (PowerSeries.X : ℝ⟦X⟧) := by
  rw [rho, mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ constantCoeff_one_sub_X, mul_one]

private lemma th_subst (H : ℝ⟦X⟧) : th (H.subst ySerF) = rho * (th H).subst ySerF := by
  apply mul_left_cancel₀ one_sub_X_ne
  rw [th_subst_aux, ← mul_assoc, rho_spec]

private lemma T_VSerF : T VSerF = 0 := by
  set W0 := GSer.subst ySerF
  set W1 := (th GSer).subst ySerF
  set W2 := (th (th GSer)).subst ySerF
  set W3 := (th (th (th GSer))).subst ySerF
  set r0 := rho
  set r1 := th rho
  set r2 := th (th rho)
  have d0 : th W0 = r0 * W1 := th_subst _
  have d1 : th W1 = r0 * W2 := th_subst _
  have d2 : th W2 = r0 * W3 := th_subst _
  have hS0 : (1 - (PowerSeries.X : ℝ⟦X⟧)) * r0 = 1 - 2 * (PowerSeries.X : ℝ⟦X⟧) := rho_spec
  have hS1' := congrArg th hS0
  simp only [th_mul, th_sub, th_one, th_X, th_ofNat] at hS1'
  have hS1 : -((PowerSeries.X : ℝ⟦X⟧) * r0) + (1 - (PowerSeries.X : ℝ⟦X⟧)) * r1 = -(2 * (PowerSeries.X : ℝ⟦X⟧)) := by linear_combination hS1'
  have hS2' := congrArg th hS1
  simp only [th_mul, th_sub, th_one, th_X, th_ofNat, th_add, th_neg] at hS2'
  have hS2 : -((PowerSeries.X : ℝ⟦X⟧) * r0) - 2 * (PowerSeries.X : ℝ⟦X⟧) * r1 + (1 - (PowerSeries.X : ℝ⟦X⟧)) * r2 = -(2 * (PowerSeries.X : ℝ⟦X⟧)) := by
    linear_combination hS2'
  have hGO' := congrArg (substAlgHom hasSubst_yF) GSer_ode
  simp only [map_mul, map_add, map_ofNat, coe_substAlgHom, subst_y_X] at hGO'
  have hGO : 32 * W3 = ySerF * (32 * W3 + 48 * W2 + 22 * W1 + 3 * W0) := hGO'
  have hy : ySerF = 4 * (PowerSeries.X : ℝ⟦X⟧) - 4 * (PowerSeries.X : ℝ⟦X⟧) ^ 2 := rfl
  rw [hy] at hGO
  have hV1 : th VSerF = r0 * W1 := d0
  have hV2 : th (th VSerF) = r1 * W1 + r0 ^ 2 * W2 := by
    rw [hV1, th_mul, d1]; ring
  have hV3 : th (th (th VSerF)) = r2 * W1 + 3 * r0 * r1 * W2 + r0 ^ 3 * W3 := by
    rw [hV2, th_add, th_mul, th_mul, d1, pow_two, th_mul, d2]; ring
  have hne : (1 - (PowerSeries.X : ℝ⟦X⟧)) ^ 5 * (32 * (1 - 2 * (PowerSeries.X : ℝ⟦X⟧)) ^ 2) ≠ 0 := by
    intro h
    rw [show (32 : ℝ⟦X⟧) = PowerSeries.C 32 from (map_ofNat _ 32).symm] at h
    have := congrArg PowerSeries.constantCoeff h
    simp at this
  apply (_root_.mul_eq_zero.1 ?_).resolve_left hne
  simp only [T]
  rw [hV3, hV2, hV1]
  have hW0 : VSerF = W0 := rfl
  rw [hW0]
  linear_combination (-8 * r0 ^ 3 * ((PowerSeries.X : ℝ⟦X⟧) - 1) ^ 7) * hGO
    + (256 * W1 * ((PowerSeries.X : ℝ⟦X⟧) - 1) ^ 6 * (2 * (PowerSeries.X : ℝ⟦X⟧) - 1) ^ 2) * hS2
    + (256 * ((PowerSeries.X : ℝ⟦X⟧) - 1) ^ 5 * (2 * (PowerSeries.X : ℝ⟦X⟧) - 1) ^ 2 * (W1 * (PowerSeries.X : ℝ⟦X⟧) + 3 * W2 * (PowerSeries.X : ℝ⟦X⟧) * r0 - 3 * W2 * r0)) * hS1
    + (-32 * (PowerSeries.X : ℝ⟦X⟧) * ((PowerSeries.X : ℝ⟦X⟧) - 1) ^ 5 * (3 * W0 * (PowerSeries.X : ℝ⟦X⟧) ^ 2 * r0 ^ 2 + 6 * W0 * (PowerSeries.X : ℝ⟦X⟧) ^ 2 * r0 + 12 * W0 * (PowerSeries.X : ℝ⟦X⟧) ^ 2
        - 6 * W0 * (PowerSeries.X : ℝ⟦X⟧) * r0 ^ 2 - 9 * W0 * (PowerSeries.X : ℝ⟦X⟧) * r0 - 12 * W0 * (PowerSeries.X : ℝ⟦X⟧) + 3 * W0 * r0 ^ 2 + 3 * W0 * r0
        + 3 * W0 + 22 * W1 * (PowerSeries.X : ℝ⟦X⟧) ^ 2 * r0 ^ 2 + 44 * W1 * (PowerSeries.X : ℝ⟦X⟧) ^ 2 * r0 + 64 * W1 * (PowerSeries.X : ℝ⟦X⟧) ^ 2
        - 44 * W1 * (PowerSeries.X : ℝ⟦X⟧) * r0 ^ 2 - 66 * W1 * (PowerSeries.X : ℝ⟦X⟧) * r0 - 64 * W1 * (PowerSeries.X : ℝ⟦X⟧) + 22 * W1 * r0 ^ 2
        + 22 * W1 * r0 + 16 * W1 + 48 * W2 * (PowerSeries.X : ℝ⟦X⟧) ^ 2 * r0 ^ 2 + 96 * W2 * (PowerSeries.X : ℝ⟦X⟧) ^ 2 * r0
        - 96 * W2 * (PowerSeries.X : ℝ⟦X⟧) * r0 ^ 2 - 144 * W2 * (PowerSeries.X : ℝ⟦X⟧) * r0 + 48 * W2 * r0 ^ 2 + 48 * W2 * r0)) * hS0

/-! ### The formal Clausen identity -/

/- `f² = G(4X - 4X²)` in `ℝ⟦X⟧`. -/
private lemma fSerF_sq_eq : fSerF * fSerF = VSerF := by
  have h := eq_zero_of_T (fSerF * fSerF - VSerF) (by rw [T_sub, T_fSerF_sq, T_VSerF, sub_zero]) ?_
  · exact sub_eq_zero.1 h
  · have hv : coeff 0 VSerF = 1 := by
      rw [VSerF, coeff_subst' hasSubst_yF, finsum_eq_single _ 0]
      · simp [GSer, c]
      · intro d hd
        simp [coeff_zero_eq_constantCoeff_apply, ySerF, zero_pow hd]
    rw [map_sub, hv]
    simp [coeff_mul, fSerF, ordinaryHypergeometricCoefficient]

/- **Clausen's relation for $_2F_1(1/4, 3/4; 1)$ as formal power series.** Let
$$
f = \sum_{n \ge 0} \frac{(1/4)_n (3/4)_n}{(n!)^2} X^n, \qquad
G = \sum_{n \ge 0} \frac{(1/2)_n (1/4)_n (3/4)_n}{(n!)^3} X^n
$$
in $\mathbb{R}[[X]]$, where $(x)_n = x(x+1)\cdots(x+n-1)$ is the rising factorial; these are the
coefficient series of ${}_2F_1(\tfrac14, \tfrac34; 1; \cdot)$ and
${}_3F_2(\tfrac12, \tfrac14, \tfrac34; 1, 1; \cdot)$. Then
$$
f^2 = G\bigl(4X(1 - X)\bigr),
$$
where the right side is the substitution of the power series $4X(1-X)$, which has zero constant
term, into $G$.

Source: J. Guillera, The fastest series for 1/π due to Ramanujan. Proofs from modular
polynomials, arXiv:1911.03968v13, §1.2 (Clausen's relation, case $s = 4$). -/
lemma powerSeries_clausen :
    PowerSeries.mk (ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 4) 1) ^ 2 =
      (PowerSeries.mk c).subst
        ((4 : ℝ⟦X⟧) * PowerSeries.X * (1 - PowerSeries.X)) := by
  have hy : (4 : ℝ⟦X⟧) * PowerSeries.X * (1 - PowerSeries.X) = ySerF := by
    simp only [ySerF]; ring
  rw [hy, sq]
  exact fSerF_sq_eq

end

end A329073.Ram
end

-- ===== RamClausen =====
section
/-
Derived from facebookresearch/atlas-lean, commit 1ee9d39b38b745e434e2322439e2528fcabf6004,
file MathlibExt/Analysis/Ramanujan/ReciprocalPi1103/ClausenAnalytic.lean.
Copyright (c) Meta Platforms, Inc. and affiliates. Licensed under the Apache License 2.0.
Modified for the A329073 project: converted to an ordinary Lean file, namespace changed,
the coefficients replaced by `A329073.Ram.c` and the series by `A329073.Ram.P`.
-/
/-!
# Clausen's relation for `₂F₁(1/4, 3/4; 1; x)` on the real line

For real `x` with `(1 - √2)/2 < x < 1/2`,
`₂F₁(1/4, 3/4; 1; x)² = ₃F₂(1/2, 1/4, 3/4; 1, 1; 4x(1 - x))`
(`clausen_relation`). Here `₂F₁` is Mathlib's `ordinaryHypergeometric` and `₃F₂` is the sum of
the generalized hypergeometric series `generalizedHypergeometricSeries {1/2, 1/4, 3/4} {1, 1}`;
on this interval `|x| < 1` and `|4x(1 - x)| < 1`, so both are sums of absolutely convergent
series.

The formal identity `powerSeries_clausen` gives the equality for `0 < x < 1/5`, where the
double series is absolutely convergent; the identity theorem for real analytic functions then
extends it to the whole interval.
-/


open PowerSeries Nat Filter Topology Set
namespace A329073.Ram

noncomputable section

/-! ### The power series of the formal identity -/

/- The power series of `₂F₁(1/4, 3/4; 1; ·)`. -/
private def fSer : ℝ⟦X⟧ := PowerSeries.mk (ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 4) 1)

/- The substituted polynomial `y = 4X(1 - X)`. -/
private def ySer : ℝ⟦X⟧ := 4 * PowerSeries.X * (1 - PowerSeries.X)

private lemma hasSubst_y : HasSubst ySer :=
  HasSubst.of_constantCoeff_zero' (by simp [ySer])

/- The pulled back series `G(4X(1 - X))`. -/
private def VSer : ℝ⟦X⟧ := (PowerSeries.mk c).subst ySer

private lemma fSer_sq_eqA : fSer * fSer = VSer := by
  rw [← sq]
  exact powerSeries_clausen

/-! ### The series of `₂F₁(1/4, 3/4; 1; ·)` -/

/- Mathlib's hypergeometric series for the parameters `1/4, 3/4, 1`. -/
private abbrev Fp : FormalMultilinearSeries ℝ ℝ ℝ :=
  ordinaryHypergeometricSeries ℝ (1 / 4 : ℝ) (3 / 4) 1

private lemma Fp_radius : Fp.radius = 1 := by
  apply ordinaryHypergeometricSeries_radius_eq_one
  intro k
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> linarith

private lemma Fp_apply (x : ℝ) (n : ℕ) :
    (Fp n fun _ => x) = ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 4) 1 n * x ^ n := by
  rw [Fp, ordinaryHypergeometricSeries_apply_eq, smul_eq_mul]

private lemma mem_eball_of_abs_lt {x : ℝ} {r : ENNReal} (hr : 1 ≤ r) (hx : |x| < 1) :
    x ∈ Metric.eball (0 : ℝ) r := by
  rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero]
  exact lt_of_lt_of_le (by rwa [ENNReal.ofReal_lt_one]) hr

private lemma F_eq_tsumA (x : ℝ) :
    ordinaryHypergeometric (1 / 4 : ℝ) (3 / 4) 1 x =
      ∑' n, ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 4) 1 n * x ^ n := by
  change Fp.sum x = _
  simp only [FormalMultilinearSeries.sum, Fp_apply]

private lemma summable_norm_A (x : ℝ) (hx : |x| < 1) :
    Summable fun n => ‖ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 4) 1 n * x ^ n‖ := by
  have := Fp.summable_norm_apply (x := x) (mem_eball_of_abs_lt (by rw [Fp_radius]) hx)
  simpa only [Fp_apply] using this

private lemma F_sq_eq_tsum (x : ℝ) (hx : |x| < 1) :
    ordinaryHypergeometric (1 / 4 : ℝ) (3 / 4) 1 x ^ 2 =
      ∑' m, coeff m (fSer * fSer) * x ^ m := by
  rw [F_eq_tsumA, sq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable_norm_A x hx)
      (summable_norm_A x hx)]
  refine tsum_congr fun m => ?_
  rw [coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp : p.1 + p.2 = m := by simpa using hp
  simp only [fSer, coeff_mk]
  rw [← hp, pow_add]
  ring

/-! ### Polynomials evaluated through their coefficients -/

private lemma hasSum_coe_poly (P : Polynomial ℝ) (x : ℝ) :
    HasSum (fun m => coeff m (P : ℝ⟦X⟧) * x ^ m) (P.eval x) := by
  rw [Polynomial.eval_eq_sum_range]
  have : HasSum (fun m => coeff m (P : ℝ⟦X⟧) * x ^ m)
      (∑ m ∈ Finset.range (P.natDegree + 1), coeff m (P : ℝ⟦X⟧) * x ^ m) :=
    hasSum_sum_of_ne_finset_zero ?_
  · simpa only [Polynomial.coeff_coe] using this
  · intro m hm
    simp only [Finset.mem_range, not_lt] at hm
    simp [Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < m)]

/- `4X - 4X²` as a polynomial (it equals `4X(1 - X)`). -/
private def yPoly : Polynomial ℝ :=
  Polynomial.C 4 * Polynomial.X - Polynomial.C 4 * Polynomial.X ^ 2

/- `4X + 4X²` as a polynomial (coefficientwise absolute value of `yPoly`). -/
private def yAbsPoly : Polynomial ℝ :=
  Polynomial.C 4 * Polynomial.X + Polynomial.C 4 * Polynomial.X ^ 2

private lemma yPoly_coe : (yPoly : ℝ⟦X⟧) = ySer := by
  simp only [yPoly, ySer, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_X, Polynomial.coe_pow]
  rw [map_ofNat]
  ring

private lemma abs_coeff_y_le (n : ℕ) : |coeff n ySer| ≤ coeff n (yAbsPoly : ℝ⟦X⟧) := by
  rw [← yPoly_coe, Polynomial.coeff_coe, Polynomial.coeff_coe]
  rcases n with _ | _ | _ | n <;>
    simp [yPoly, yAbsPoly, Polynomial.coeff_X, Polynomial.coeff_X_pow]

/- Coefficients of powers are dominated by the powers of a dominating series. -/
private lemma abs_coeff_pow_le (p q : ℝ⟦X⟧) (h : ∀ n, |coeff n p| ≤ coeff n q) (d : ℕ) :
    ∀ m, |coeff m (p ^ d)| ≤ coeff m (q ^ d) := by
  induction d with
  | zero =>
    intro m
    simp only [pow_zero, coeff_one]
    split_ifs <;> simp
  | succ d ih =>
    intro m
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (ih _) (h _) (abs_nonneg _) ((abs_nonneg _).trans (ih _))

private lemma coeff_ySer_pow_eq_zero {d m : ℕ} (h : m < d) : coeff m (ySer ^ d) = 0 := by
  have : ySer = PowerSeries.X * (4 - 4 * PowerSeries.X) := by simp only [ySer]; ring
  rw [this, mul_pow, coeff_X_pow_mul']
  split_ifs with h'
  · omega
  · rfl

/-! ### The rearrangement for small `x` -/

private lemma rhs_small (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 5) :
    ∑' d, c d * (4 * x * (1 - x)) ^ d = ∑' m, coeff m VSer * x ^ m := by
  set s : ℕ → ℕ → ℝ := fun d m => c d * (coeff m (ySer ^ d) * x ^ m) with hs
  set g : ℕ → ℕ → ℝ :=
    fun d m => c d * (coeff m ((yAbsPoly : ℝ⟦X⟧) ^ d) * x ^ m) with hg
  have hrow : ∀ d, HasSum (s d) (c d * (4 * x * (1 - x)) ^ d) := by
    intro d
    have := (hasSum_coe_poly (yPoly ^ d) x).mul_left (c d)
    simp only [Polynomial.coe_pow, yPoly_coe, Polynomial.eval_pow] at this
    have e : Polynomial.eval x yPoly = 4 * x * (1 - x) := by
      simp [yPoly]
      try ring
    rw [e] at this
    exact this
  have hgrow : ∀ d, HasSum (g d) (c d * (4 * x + 4 * x ^ 2) ^ d) := by
    intro d
    have := (hasSum_coe_poly (yAbsPoly ^ d) x).mul_left (c d)
    simp only [Polynomial.coe_pow, Polynomial.eval_pow] at this
    have e : Polynomial.eval x yAbsPoly = 4 * x + 4 * x ^ 2 := by
      simp [yAbsPoly]
    rw [e] at this
    exact this
  have hbound : ∀ d m, ‖s d m‖ ≤ g d m := by
    intro d m
    simp only [hs, hg, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (c_nonneg d),
      abs_of_nonneg (pow_nonneg hx0.le m)]
    gcongr
    · exact c_nonneg d
    · exact abs_coeff_pow_le _ _ abs_coeff_y_le d m
  have hg0 : 0 ≤ Function.uncurry g := by
    intro p
    exact (norm_nonneg _).trans (hbound p.1 p.2)
  have hr0 : 0 ≤ 4 * x + 4 * x ^ 2 := by positivity
  have hr1 : 4 * x + 4 * x ^ 2 < 1 := by nlinarith
  have hgsum : Summable (Function.uncurry g) := by
    rw [summable_prod_of_nonneg hg0]
    refine ⟨fun d => (hgrow d).summable, ?_⟩
    simp only [Function.uncurry_apply_pair, fun d => (hgrow d).tsum_eq]
    refine Summable.of_nonneg_of_le
      (fun d => mul_nonneg (c_nonneg d) (pow_nonneg hr0 d))
      (fun d => ?_) (summable_geometric_of_lt_one hr0 hr1)
    calc c d * (4 * x + 4 * x ^ 2) ^ d ≤ 1 * (4 * x + 4 * x ^ 2) ^ d :=
          mul_le_mul_of_nonneg_right (c_le_one d) (pow_nonneg hr0 d)
      _ = _ := one_mul _
  have hssum : Summable (Function.uncurry s) :=
    Summable.of_norm_bounded hgsum (fun p => hbound p.1 p.2)
  calc ∑' d, c d * (4 * x * (1 - x)) ^ d = ∑' d, ∑' m, s d m :=
        tsum_congr fun d => (hrow d).tsum_eq.symm
    _ = ∑' m, ∑' d, s d m := (hssum.tsum_comm).symm
    _ = ∑' m, coeff m VSer * x ^ m := by
      refine tsum_congr fun m => ?_
      have hz : ∀ d ∉ Finset.range (m + 1), s d m = 0 := by
        intro d hd
        simp only [Finset.mem_range, not_lt] at hd
        simp [hs, coeff_ySer_pow_eq_zero (by omega : m < d)]
      rw [tsum_eq_sum hz, VSer, coeff_subst' hasSubst_y,
        finsum_eq_sum_of_support_subset (s := Finset.range (m + 1)), Finset.sum_mul]
      · refine Finset.sum_congr rfl fun d _ => ?_
        simp [hs, smul_eq_mul]; ring
      · intro d hd
        simp only [Function.mem_support] at hd
        simp only [Finset.coe_range, Set.mem_Iio]
        by_contra hcon
        exact hd (by rw [coeff_ySer_pow_eq_zero (by omega), smul_zero])

/- Clausen's relation near `0`. -/
private lemma clausen_small (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 5) :
    ordinaryHypergeometric (1 / 4 : ℝ) (3 / 4) 1 x ^ 2 =
      ∑' d, c d * (4 * x * (1 - x)) ^ d := by
  rw [F_sq_eq_tsum x (by rw [abs_lt]; constructor <;> linarith), fSer_sq_eqA, rhs_small x hx0 hx1]

/-! ### Analytic continuation -/

/- The series of `₃F₂(1/2, 1/4, 3/4; 1, 1; ·)`. -/
private abbrev Gp : FormalMultilinearSeries ℝ ℝ ℝ := Gs

private lemma one_le_Gp_radius : 1 ≤ Gp.radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
  refine FormalMultilinearSeries.le_radius_of_bound _ 1 fun n => ?_
  rw [Gp, Gs, FormalMultilinearSeries.ofScalars_norm,
    Real.norm_eq_abs, abs_of_nonneg (c_nonneg n)]
  have hr' : (r : ℝ) < 1 := by exact_mod_cast (ENNReal.coe_lt_one_iff.mp hr)
  calc c n * (r : ℝ) ^ n ≤ 1 * 1 :=
        mul_le_mul (c_le_one n) (pow_le_one₀ r.2 hr'.le)
          (by positivity) zero_le_one
    _ = 1 := one_mul 1

/-- **Clausen's relation for $_2F_1(1/4, 3/4; 1)$.** For every real $x$ with
$(1 - \sqrt{2})/2 < x < 1/2$,
$$
{}_2F_1\Bigl(\tfrac14, \tfrac34; 1; x\Bigr)^2
  = {}_3F_2\Bigl(\tfrac12, \tfrac14, \tfrac34; 1, 1; 4x(1-x)\Bigr).
$$
Here ${}_2F_1$ is `ordinaryHypergeometric`, and ${}_3F_2(a; b; z)$ is the sum at $z$ of the
generalized hypergeometric series with upper parameters $a$ and lower parameters $b$, that is,
$$
{}_3F_2\Bigl(\tfrac12, \tfrac14, \tfrac34; 1, 1; z\Bigr)
  = \sum_{n \ge 0} \frac{(1/2)_n (1/4)_n (3/4)_n}{(n!)^3} z^n,
$$
with $(y)_n = y(y+1)\cdots(y+n-1)$ the rising factorial. On this interval $|x| < 1$ and
$|4x(1-x)| < 1$, so both sides are sums of absolutely convergent series; the interval is the set
of real $x < 1/2$ with $|4x(1-x)| < 1$.

Source: J. Guillera, The fastest series for 1/π due to Ramanujan. Proofs from modular
polynomials, arXiv:1911.03968v13, §1.2 (Clausen's relation, case $s = 4$, stated there for
$\operatorname{Re} x < 1/2$). -/
lemma clausen_relation (x : ℝ) (hx0 : (1 - Real.sqrt 2) / 2 < x) (hx1 : x < 1 / 2) :
    ordinaryHypergeometric (1 / 4 : ℝ) (3 / 4) 1 x ^ 2 =
      P (4 * x * (1 - x)) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs3 : Real.sqrt 2 < 3 := by nlinarith
  have hs1 : 1 < Real.sqrt 2 := by nlinarith
  set U := Ioo ((1 - Real.sqrt 2) / 2) (1 / 2 : ℝ) with hU
  have hyr : ∀ t ∈ U, |4 * t * (1 - t)| < 1 := by
    intro t ht
    obtain ⟨h0, h1⟩ := ht
    have hneg : (2 * t - 1 - Real.sqrt 2) * (2 * t - 1 + Real.sqrt 2) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by linarith)
    rw [abs_lt]; constructor <;> nlinarith
  have htr : ∀ t ∈ U, |t| < 1 := by
    intro t ht
    rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
  have hF :
      AnalyticOnNhd ℝ (fun t : ℝ => ordinaryHypergeometric (1 / 4 : ℝ) (3 / 4) 1 t ^ 2) U := by
    intro t ht
    have hb := Fp.hasFPowerSeriesOnBall (by rw [Fp_radius]; exact zero_lt_one)
    exact (hb.analyticAt_of_mem (mem_eball_of_abs_lt (by rw [Fp_radius]) (htr t ht))).pow 2
  have hG : AnalyticOnNhd ℝ (fun t : ℝ => Gp.sum (4 * t * (1 - t))) U := by
    intro t ht
    have hb := Gp.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one one_le_Gp_radius)
    have h1 : AnalyticAt ℝ Gp.sum (4 * t * (1 - t)) :=
      hb.analyticAt_of_mem (mem_eball_of_abs_lt one_le_Gp_radius (hyr t ht))
    have h2 : AnalyticAt ℝ (fun t : ℝ => 4 * t * (1 - t)) t := by fun_prop
    exact AnalyticAt.comp (f := fun t : ℝ => 4 * t * (1 - t)) h1 h2
  have hev : (fun t : ℝ => ordinaryHypergeometric (1 / 4 : ℝ) (3 / 4) 1 t ^ 2) =ᶠ[𝓝 (1 / 10 : ℝ)]
      (fun t : ℝ => Gp.sum (4 * t * (1 - t))) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)
      (by norm_num : (1 / 10 : ℝ) < 1 / 5)] with t ht
    rw [clausen_small t ht.1 ht.2]; exact (P_eq_tsum _).symm
  have h10 : (1 / 10 : ℝ) ∈ U := ⟨by linarith, by norm_num⟩
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG isPreconnected_Ioo h10 hev ⟨hx0, hx1⟩

end

end A329073.Ram
end

-- ===== RamPullback =====
section
/-
Derived from facebookresearch/atlas-lean, commit 1ee9d39b38b745e434e2322439e2528fcabf6004,
file MathlibExt/Analysis/Ramanujan/ReciprocalPi1103/PullbackExtension.lean.
Copyright (c) Meta Platforms, Inc. and affiliates. Licensed under the Apache License 2.0.
Modified for the A329073 project: converted to an ordinary Lean file, namespace changed, and the
pullback statement generalized to a parametrized pair `(p, A)` with multiplier `√R`.
-/
open Filter Topology Finset Real

noncomputable section

namespace A329073.Ram

lemma F_ge_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : 1 ≤ F x := by
  have hs : Summable (fun n => a n * x ^ n) :=
    ps_summable a 1 abs_a_le (abs_lt.mpr ⟨by linarith, hx1⟩)
  have h := hs.le_tsum 0 (fun n _ => mul_nonneg (a_nonneg n) (pow_nonneg hx0 n))
  rw [F_eq_tsum]
  simpa [a_zero] using h

lemma F_tendsto_zero : Tendsto F (𝓝 0) (𝓝 1) := by
  have h := (F_hasDerivAt (x := 0) (by simp)).continuousAt.tendsto
  rwa [F_zero] at h

lemma g_tendsto_zero : Tendsto g (𝓝 0) (𝓝 0) := by
  have h := (g_hasDerivAt (x := 0) (by simp)).continuousAt.tendsto
  have h0 : g 0 = 0 := by simp [g]
  rwa [h0] at h

/- A function that is constant on `(0,b)` and tends to `L` at `0⁺` equals `L` there. -/
lemma eq_of_const_of_tendsto {b L : ℝ} (f : ℝ → ℝ)
    (hc : ∀ x ∈ Set.Ioo (0 : ℝ) b, ∀ y ∈ Set.Ioo (0 : ℝ) b, f x = f y)
    (hl : Tendsto f (𝓝[>] 0) (𝓝 L)) : ∀ x ∈ Set.Ioo (0 : ℝ) b, f x = L := by
  intro x hx
  have hb : (0 : ℝ) < b := hx.1.trans hx.2
  have hev : f =ᶠ[𝓝[>] 0] fun _ => f x := by
    filter_upwards [Ioo_mem_nhdsGT hb] with y hy
    exact hc y hy x hx
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hl

lemma const_of_deriv_zero {b : ℝ} (f : ℝ → ℝ)
    (hd : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt f 0 x) :
    ∀ x ∈ Set.Ioo (0 : ℝ) b, ∀ y ∈ Set.Ioo (0 : ℝ) b, f x = f y := by
  intro x hx y hy
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) hx hy

/-- **Parametrized pullback, multiplier form.** Let `p` map `(0,b)` into `(0,1)`, `A` into
`(-1,1)`, `N ≠ 0`. If `N² p(1-p) A' = d A(1-A) p'`, `K p' = p(1-p) N'` and
`K' = (3/16)(p' N - d A'/N)` on `(0,b)`, and `p, A, K → 0`, `N → 1` at `0⁺`, then
`F(A) N = F(p)` on `(0,b)`. -/
lemma pullback_core {b d : ℝ} (p pd A Ad N Nd K Kd : ℝ → ℝ)
    (hp : ∀ x ∈ Set.Ioo (0 : ℝ) b, p x ∈ Set.Ioo (0 : ℝ) 1)
    (hA : ∀ x ∈ Set.Ioo (0 : ℝ) b, |A x| < 1)
    (hN : ∀ x ∈ Set.Ioo (0 : ℝ) b, N x ≠ 0)
    (hpd0 : ∀ x ∈ Set.Ioo (0 : ℝ) b, pd x ≠ 0)
    (hpd : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt p (pd x) x)
    (hAd : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt A (Ad x) x)
    (hNd : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt N (Nd x) x)
    (hKd : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt K (Kd x) x)
    (hrel : ∀ x ∈ Set.Ioo (0 : ℝ) b,
      N x ^ 2 * (p x * (1 - p x) * Ad x) = d * (A x * (1 - A x)) * pd x)
    (hK : ∀ x ∈ Set.Ioo (0 : ℝ) b, K x * pd x = p x * (1 - p x) * Nd x)
    (hode : ∀ x ∈ Set.Ioo (0 : ℝ) b, Kd x = 3 / 16 * (pd x * N x - d * Ad x / N x))
    (hp0 : Tendsto p (𝓝[>] 0) (𝓝 0)) (hA0 : Tendsto A (𝓝[>] 0) (𝓝 0))
    (hN0 : Tendsto N (𝓝[>] 0) (𝓝 1)) (hK0 : Tendsto K (𝓝[>] 0) (𝓝 0)) :
    ∀ x ∈ Set.Ioo (0 : ℝ) b, F (A x) * N x = F (p x) := by
  have hpabs : ∀ x ∈ Set.Ioo (0 : ℝ) b, |p x| < 1 := fun x hx =>
    abs_lt.mpr ⟨by linarith [(hp x hx).1], (hp x hx).2⟩
  have hFp : ∀ x ∈ Set.Ioo (0 : ℝ) b, 0 < F (p x) := fun x hx =>
    lt_of_lt_of_le one_pos (F_ge_one (hp x hx).1.le (hp x hx).2)
  set Φ : ℝ → ℝ := fun t => F (A t) * N t with hΦ
  set Φd : ℝ → ℝ := fun t => F1 (A t) * Ad t * N t + F (A t) * Nd t with hΦd
  set Y : ℝ → ℝ := fun t => d * g (A t) / N t + K t * F (A t) with hY
  have hΦD : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt Φ (Φd x) x := fun x hx =>
    ((F_hasDerivAt (hA x hx)).comp x (hAd x hx)).fun_mul (hNd x hx)
  -- `p' Y = p(1-p) Φ'`
  have hYΦ : ∀ x ∈ Set.Ioo (0 : ℝ) b, pd x * Y x = p x * (1 - p x) * Φd x := by
    intro x hx
    have hN0 := hN x hx
    have e : pd x * Y x - p x * (1 - p x) * Φd x =
        F1 (A x) / N x * (d * (A x * (1 - A x)) * pd x - N x ^ 2 * (p x * (1 - p x) * Ad x))
          + F (A x) * (K x * pd x - p x * (1 - p x) * Nd x) := by
      simp only [hY, hΦd, g]
      field_simp
      ring
    rw [hrel x hx, hK x hx] at e
    simp only [sub_self, mul_zero, add_zero] at e
    linarith
  -- `Y' = (3/16) p' Φ`
  have hYD : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt Y (3 / 16 * pd x * Φ x) x := by
    intro x hx
    have hN0 := hN x hx
    have h1 := (((g_hasDerivAt (hA x hx)).comp x (hAd x hx)).const_mul d).fun_div (hNd x hx) hN0
    have h2 := (hKd x hx).fun_mul ((F_hasDerivAt (hA x hx)).comp x (hAd x hx))
    refine (h1.fun_add h2).congr_deriv ?_
    have b2 : (K x * Ad x - d * (A x * (1 - A x)) * Nd x / N x ^ 2) * pd x = 0 := by
      have e : (K x * Ad x - d * (A x * (1 - A x)) * Nd x / N x ^ 2) * pd x =
          Ad x * (K x * pd x - p x * (1 - p x) * Nd x)
            - Nd x / N x ^ 2 * (d * (A x * (1 - A x)) * pd x
              - N x ^ 2 * (p x * (1 - p x) * Ad x)) := by
        field_simp
        ring
      rw [e, hrel x hx, hK x hx]
      ring
    have b2' := (mul_eq_zero.1 b2).resolve_right (hpd0 x hx)
    apply sub_eq_zero.1
    calc _ = F (A x) * (Kd x - 3 / 16 * (pd x * N x - d * Ad x / N x))
          + F1 (A x) * (K x * Ad x - d * (A x * (1 - A x)) * Nd x / N x ^ 2) := by
          simp only [g, Function.comp, hΦ]
          field_simp
          ring
      _ = 0 := by rw [hode x hx, b2']; ring
  -- the Wronskian `F(p) Y - g(p) Φ` vanishes
  set Wr : ℝ → ℝ := fun t => F (p t) * Y t - g (p t) * Φ t with hWr
  have hWd : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt Wr 0 x := by
    intro x hx
    have h1 := (F_hasDerivAt (hpabs x hx)).comp x (hpd x hx)
    have h2 := (g_hasDerivAt (hpabs x hx)).comp x (hpd x hx)
    have := (h1.fun_mul (hYD x hx)).fun_sub (h2.fun_mul (hΦD x hx))
    refine this.congr_deriv ?_
    have := hYΦ x hx
    simp only [g, Function.comp]
    linear_combination (F1 (p x)) * this
  have hlimF : Tendsto (fun t => F (A t)) (𝓝[>] 0) (𝓝 1) := F_tendsto_zero.comp hA0
  have hlimY : Tendsto Y (𝓝[>] 0) (𝓝 0) := by
    have := (((g_tendsto_zero.comp hA0).const_mul d).div hN0 one_ne_zero).add (hK0.mul hlimF)
    simpa using this
  have hlimW : Tendsto Wr (𝓝[>] 0) (𝓝 0) := by
    have := ((F_tendsto_zero.comp hp0).mul hlimY).sub ((g_tendsto_zero.comp hp0).mul
      (hlimF.mul hN0))
    simpa using this
  have hW0 := eq_of_const_of_tendsto Wr (const_of_deriv_zero Wr hWd) hlimW
  -- hence `Φ / F(p)` is constant
  have hrd : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt (fun t => Φ t / F (p t)) 0 x := by
    intro x hx
    have h := (hΦD x hx).fun_div ((F_hasDerivAt (hpabs x hx)).comp x (hpd x hx))
      (hFp x hx).ne'
    refine h.congr_deriv ?_
    have hw := hW0 x hx
    have hy := hYΦ x hx
    simp only [hWr, g] at hw
    have hpos : 0 < p x * (1 - p x) := mul_pos (hp x hx).1 (by linarith [(hp x hx).2])
    have key : p x * (1 - p x) * (Φd x * F (p x) - Φ x * (F1 (p x) * pd x)) = 0 := by
      linear_combination (-(F (p x))) * hy + pd x * hw
    have key' := (mul_eq_zero.1 key).resolve_left hpos.ne'
    show (Φd x * F (p x) - Φ x * (F1 (p x) * pd x)) / F (p x) ^ 2 = 0
    rw [key', zero_div]
  have hrl : Tendsto (fun t => Φ t / F (p t)) (𝓝[>] 0) (𝓝 1) := by
    have h : Tendsto (fun t => Φ t / F (p t)) (𝓝[>] 0) (𝓝 (1 * 1 / 1)) :=
      (hlimF.mul hN0).div (F_tendsto_zero.comp hp0) one_ne_zero
    rwa [mul_one, div_one] at h
  intro x hx
  have := eq_of_const_of_tendsto _ (const_of_deriv_zero _ hrd) hrl x hx
  have hF := (hFp x hx).ne'
  field_simp at this
  simpa [hΦ] using this

/-- **Parametrized pullback, square root form.** Let `p` map `(0,b)` into `(0,1)`, `A` into
`(-1,1)`, and `R > 0`. If `R p(1-p) A' = d A(1-A) p'`, `2 k p' = p(1-p) R'` and
`k' R - k R'/2 = (3/16)(p' R² - d A' R)` on `(0,b)`, and `p, A, k → 0`, `R → 1` at `0⁺`, then
`F(A) √R = F(p)` on `(0,b)`. -/
lemma pullback_general {b d : ℝ} (p pd A Ad R Rd k kd : ℝ → ℝ)
    (hp : ∀ x ∈ Set.Ioo (0 : ℝ) b, p x ∈ Set.Ioo (0 : ℝ) 1)
    (hA : ∀ x ∈ Set.Ioo (0 : ℝ) b, |A x| < 1)
    (hR : ∀ x ∈ Set.Ioo (0 : ℝ) b, 0 < R x)
    (hpd0 : ∀ x ∈ Set.Ioo (0 : ℝ) b, pd x ≠ 0)
    (hpd : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt p (pd x) x)
    (hAd : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt A (Ad x) x)
    (hRd : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt R (Rd x) x)
    (hkd : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt k (kd x) x)
    (hrel : ∀ x ∈ Set.Ioo (0 : ℝ) b,
      R x * (p x * (1 - p x) * Ad x) = d * (A x * (1 - A x)) * pd x)
    (hk : ∀ x ∈ Set.Ioo (0 : ℝ) b, 2 * k x * pd x = p x * (1 - p x) * Rd x)
    (hode : ∀ x ∈ Set.Ioo (0 : ℝ) b,
      kd x * R x - k x * Rd x / 2 = 3 / 16 * (pd x * R x ^ 2 - d * Ad x * R x))
    (hp0 : Tendsto p (𝓝[>] 0) (𝓝 0)) (hA0 : Tendsto A (𝓝[>] 0) (𝓝 0))
    (hR0 : Tendsto R (𝓝[>] 0) (𝓝 1)) (hk0 : Tendsto k (𝓝[>] 0) (𝓝 0)) :
    ∀ x ∈ Set.Ioo (0 : ℝ) b, F (A x) * √(R x) = F (p x) := by
  have hNpos : ∀ x ∈ Set.Ioo (0 : ℝ) b, 0 < √(R x) := fun x hx => Real.sqrt_pos.2 (hR x hx)
  have hNsq : ∀ x ∈ Set.Ioo (0 : ℝ) b, √(R x) ^ 2 = R x := fun x hx => Real.sq_sqrt (hR x hx).le
  have hN0 : Tendsto (fun t => √(R t)) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun t => √(R t)) (𝓝[>] 0) (𝓝 √1) := (Real.continuous_sqrt.tendsto 1).comp hR0
    rwa [Real.sqrt_one] at this
  refine pullback_core p pd A Ad (fun t => √(R t)) (fun t => Rd t / (2 * √(R t)))
    (fun t => k t / √(R t))
    (fun t => (kd t * √(R t) - k t * (Rd t / (2 * √(R t)))) / √(R t) ^ 2)
    hp hA (fun x hx => (hNpos x hx).ne') hpd0 hpd hAd
    (fun x hx => (hRd x hx).sqrt (hR x hx).ne')
    (fun x hx => (hkd x hx).fun_div ((hRd x hx).sqrt (hR x hx).ne') (hNpos x hx).ne')
    (fun x hx => by (try beta_reduce); rw [hNsq x hx]; exact hrel x hx) ?_ ?_ hp0 hA0 hN0 ?_
  · intro x hx
    try beta_reduce
    have h0 := (hNpos x hx).ne'
    have e : k x / √(R x) * pd x - p x * (1 - p x) * (Rd x / (2 * √(R x))) =
        (2 * k x * pd x - p x * (1 - p x) * Rd x) / (2 * √(R x)) := by
      field_simp
      try ring
    rw [hk x hx, sub_self, zero_div] at e
    linarith
  · intro x hx
    try beta_reduce
    have h0 := (hNpos x hx).ne'
    have hode' := hode x hx
    have hNsq' := hNsq x hx
    generalize √(R x) = N at h0 hNsq' ⊢
    rw [← hNsq'] at hode'
    have e : (kd x * N - k x * (Rd x / (2 * N))) / N ^ 2 -
        3 / 16 * (pd x * N - d * Ad x / N) =
        (kd x * N ^ 2 - k x * Rd x / 2 - 3 / 16 * (pd x * (N ^ 2) ^ 2 - d * Ad x * N ^ 2)) /
          N ^ 3 := by
      field_simp
      try ring
    rw [hode', sub_self, zero_div] at e
    linarith
  · have : Tendsto (fun t => k t / √(R t)) (𝓝[>] 0) (𝓝 (0 / 1)) := hk0.div hN0 one_ne_zero
    rwa [zero_div] at this

/-- First-order data of a pullback identity at an interior point. -/
lemma pullback_jet {b : ℝ} {p pd A Ad R Rd : ℝ → ℝ} {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) b)
    (hid : ∀ x ∈ Set.Ioo (0 : ℝ) b, F (A x) * √(R x) = F (p x))
    (hp : |p u| < 1) (hA : |A u| < 1) (hR : 0 < R u)
    (hpd : HasDerivAt p (pd u) u) (hAd : HasDerivAt A (Ad u) u) (hRd : HasDerivAt R (Rd u) u) :
    F (A u) * √(R u) = F (p u) ∧
      F1 (A u) * Ad u * √(R u) + F (A u) * (Rd u / (2 * √(R u))) = F1 (p u) * pd u := by
  refine ⟨hid u hu, ?_⟩
  have hl := ((F_hasDerivAt hA).comp u hAd).fun_mul (hRd.sqrt hR.ne')
  have hr := (F_hasDerivAt hp).comp u hpd
  have hev : (fun x => F (A x) * √(R x)) =ᶠ[𝓝 u] (fun x => F (p x)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with x hx
    exact hid x hx
  exact hl.unique (hr.congr_of_eventuallyEq hev)

lemma tendsto_of_hasDerivAt_zero {f : ℝ → ℝ} {f' L : ℝ} (h : HasDerivAt f f' 0) (hL : f 0 = L) :
    Tendsto f (𝓝[>] 0) (𝓝 L) :=
  hL ▸ h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

end A329073.Ram
end
end

-- ===== RamDeg2 =====
section
/-
A329073 project: the two branches of the degree-2 transformation of `₂F₁(1/4, 3/4; 1; ·)`,
  F(t²) √(1+3t) = F(8t(1+t)/(1+3t)²)  and  F(-8t(1-t)/(1-3t)²) √(1/(1-3t)) = F(t²),
proved with `pullback_general` (which is derived from facebookresearch/atlas-lean,
commit 1ee9d39b38b745e434e2322439e2528fcabf6004, Apache License 2.0).
-/
open Filter Topology Real

noncomputable section

namespace A329073.Ram

lemma hd_lin (a b t : ℝ) : HasDerivAt (fun t : ℝ => a + b * t) b t := by
  have := ((hasDerivAt_id' t).const_mul b).const_add a
  simpa using this

lemma hd_of {f g : ℝ → ℝ} {f' g' x : ℝ} (h : HasDerivAt g g' x) (hf : ∀ y, f y = g y)
    (hd : f' = g') : HasDerivAt f f' x := by
  rw [show f = g from funext hf, hd]
  exact h

lemma hd_sq (t : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t :=
  hd_of ((hasDerivAt_id' t).fun_pow 2) (fun y => rfl) (by norm_num)

/-! ### Positive branch -/

lemma hd_p2 {t : ℝ} (ht : 1 + 3 * t ≠ 0) :
    HasDerivAt (fun t : ℝ => 8 * t * (1 + t) / (1 + 3 * t) ^ 2) (8 * (1 - t) / (1 + 3 * t) ^ 3) t := by
  have h1 := ((hasDerivAt_id' t).const_mul 8).fun_mul (hd_lin 1 1 t)
  have h2 := (hd_lin 1 3 t).fun_pow 2
  refine hd_of (h1.fun_div h2 (pow_ne_zero 2 ht)) (fun y => by ring) ?_
  try simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
  rw [div_eq_div_iff (pow_ne_zero 3 ht) (pow_ne_zero 2 (pow_ne_zero 2 ht))]
  ring

lemma hd_k2 {t : ℝ} (ht : 1 + 3 * t ≠ 0) :
    HasDerivAt (fun t : ℝ => 3 * t * (1 - t ^ 2) / (2 * (1 + 3 * t)))
      (3 * (1 - 3 * t ^ 2 - 6 * t ^ 3) / (2 * (1 + 3 * t) ^ 2)) t := by
  have h1 := ((hasDerivAt_id' t).const_mul 3).fun_mul ((hd_sq t).const_sub 1)
  have h2 := (hd_lin 1 3 t).const_mul 2
  refine hd_of (h1.fun_div h2 (mul_ne_zero two_ne_zero ht)) (fun y => by ring) ?_
  try simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
  rw [div_eq_div_iff (mul_ne_zero two_ne_zero (pow_ne_zero 2 ht))
    (pow_ne_zero 2 (mul_ne_zero two_ne_zero ht))]
  ring

/-- `F(t²) √(1+3t) = F(8t(1+t)/(1+3t)²)` for `0 < t < 1/2`. -/
lemma deg2_pos : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
    F (t ^ 2) * √(1 + 3 * t) = F (8 * t * (1 + t) / (1 + 3 * t) ^ 2) := by
  have hpos : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), 1 + 3 * t ≠ 0 := fun t ht => by
    linarith [ht.1]
  refine pullback_general (b := 1 / 2) (d := 2)
    (fun t => 8 * t * (1 + t) / (1 + 3 * t) ^ 2) (fun t => 8 * (1 - t) / (1 + 3 * t) ^ 3)
    (fun t => t ^ 2) (fun t => 2 * t) (fun t => 1 + 3 * t) (fun _ => 3)
    (fun t => 3 * t * (1 - t ^ 2) / (2 * (1 + 3 * t)))
    (fun t => 3 * (1 - 3 * t ^ 2 - 6 * t ^ 3) / (2 * (1 + 3 * t) ^ 2))
    ?_ ?_ ?_ ?_ (fun t ht => hd_p2 (hpos t ht)) (fun t _ => hd_sq t) (fun t _ => hd_lin 1 3 t)
    (fun t ht => hd_k2 (hpos t ht)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro t ht
    try beta_reduce
    obtain ⟨h0, h1⟩ := ht
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    nlinarith
  · intro t ht
    try beta_reduce
    obtain ⟨h0, h1⟩ := ht
    rw [abs_lt]; constructor <;> nlinarith
  · intro t ht
    try beta_reduce
    linarith [ht.1]
  · intro t ht
    try beta_reduce
    obtain ⟨h0, h1⟩ := ht
    have : 0 < 8 * (1 - t) / (1 + 3 * t) ^ 3 := by
      apply div_pos <;> [linarith; positivity]
    exact this.ne'
  · intro t ht
    try beta_reduce
    have := hpos t ht
    field_simp
    ring
  · intro t ht
    try beta_reduce
    have := hpos t ht
    field_simp
    ring
  · intro t ht
    try beta_reduce
    have := hpos t ht
    field_simp
    ring
  · exact tendsto_of_hasDerivAt_zero (hd_p2 (by norm_num)) (by norm_num)
  · exact tendsto_of_hasDerivAt_zero (hd_sq 0) (by norm_num)
  · exact tendsto_of_hasDerivAt_zero (hd_lin 1 3 0) (by norm_num)
  · exact tendsto_of_hasDerivAt_zero (hd_k2 (by norm_num)) (by norm_num)

/-! ### Negative branch -/

lemma hd_A2m {t : ℝ} (ht : 1 - 3 * t ≠ 0) :
    HasDerivAt (fun t : ℝ => -8 * t * (1 - t) / (1 - 3 * t) ^ 2)
      (-8 * (1 + t) / (1 - 3 * t) ^ 3) t := by
  have ht' : 1 + -3 * t ≠ 0 := by intro h; apply ht; linarith
  have h1 := ((hasDerivAt_id' t).const_mul (-8)).fun_mul (hd_lin 1 (-1) t)
  have h2 := (hd_lin 1 (-3) t).fun_pow 2
  refine hd_of (h1.fun_div h2 (pow_ne_zero 2 ht')) (fun y => by ring) ?_
  try simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
  rw [div_eq_div_iff (pow_ne_zero 3 ht) (pow_ne_zero 2 (pow_ne_zero 2 ht'))]
  ring

lemma hd_R2m {t : ℝ} (ht : 1 - 3 * t ≠ 0) :
    HasDerivAt (fun t : ℝ => 1 / (1 - 3 * t)) (3 / (1 - 3 * t) ^ 2) t := by
  have ht' : 1 + -3 * t ≠ 0 := by intro h; apply ht; linarith
  refine hd_of ((hasDerivAt_const t (1 : ℝ)).fun_div (hd_lin 1 (-3) t) ht') (fun y => by ring) ?_
  rw [div_eq_div_iff (pow_ne_zero 2 ht) (pow_ne_zero 2 ht')]
  ring

lemma hd_k2m {t : ℝ} (ht : 1 - 3 * t ≠ 0) :
    HasDerivAt (fun t : ℝ => 3 * t * (1 - t ^ 2) / (4 * (1 - 3 * t) ^ 2))
      (3 * (3 * t ^ 3 - 3 * t ^ 2 + 3 * t + 1) / (4 * (1 - 3 * t) ^ 3)) t := by
  have ht' : 1 + -3 * t ≠ 0 := by intro h; apply ht; linarith
  have h1 := ((hasDerivAt_id' t).const_mul 3).fun_mul ((hd_sq t).const_sub 1)
  have h2 := ((hd_lin 1 (-3) t).fun_pow 2).const_mul 4
  refine hd_of (h1.fun_div h2 (mul_ne_zero four_ne_zero (pow_ne_zero 2 ht'))) (fun y => by ring) ?_
  try simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
  rw [div_eq_div_iff (mul_ne_zero four_ne_zero (pow_ne_zero 3 ht))
    (pow_ne_zero 2 (mul_ne_zero four_ne_zero (pow_ne_zero 2 ht')))]
  ring

/-- `F(-8t(1-t)/(1-3t)²) √(1/(1-3t)) = F(t²)` for `0 < t < 1/50`. -/
lemma deg2_neg : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 50),
    F (-8 * t * (1 - t) / (1 - 3 * t) ^ 2) * √(1 / (1 - 3 * t)) = F (t ^ 2) := by
  have hpos : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 50), 1 - 3 * t ≠ 0 := fun t ht => by
    linarith [ht.2]
  refine pullback_general (b := 1 / 50) (d := 1 / 2)
    (fun t => t ^ 2) (fun t => 2 * t)
    (fun t => -8 * t * (1 - t) / (1 - 3 * t) ^ 2) (fun t => -8 * (1 + t) / (1 - 3 * t) ^ 3)
    (fun t => 1 / (1 - 3 * t)) (fun t => 3 / (1 - 3 * t) ^ 2)
    (fun t => 3 * t * (1 - t ^ 2) / (4 * (1 - 3 * t) ^ 2))
    (fun t => 3 * (3 * t ^ 3 - 3 * t ^ 2 + 3 * t + 1) / (4 * (1 - 3 * t) ^ 3))
    ?_ ?_ ?_ ?_ (fun t _ => hd_sq t) (fun t ht => hd_A2m (hpos t ht))
    (fun t ht => hd_R2m (hpos t ht)) (fun t ht => hd_k2m (hpos t ht)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro t ht
    try beta_reduce
    obtain ⟨h0, h1⟩ := ht
    constructor <;> nlinarith
  · intro t ht
    try beta_reduce
    obtain ⟨h0, h1⟩ := ht
    have hd : 0 < (1 - 3 * t) ^ 2 := by nlinarith
    rw [abs_lt, lt_div_iff₀ hd, div_lt_iff₀ hd]
    constructor <;> nlinarith
  · intro t ht
    try beta_reduce
    obtain ⟨h0, h1⟩ := ht
    apply div_pos one_pos
    linarith
  · intro t ht
    try beta_reduce
    exact (mul_pos two_pos ht.1).ne'
  · intro t ht
    try beta_reduce
    have := hpos t ht
    field_simp
    ring
  · intro t ht
    try beta_reduce
    have := hpos t ht
    field_simp
    ring
  · intro t ht
    try beta_reduce
    have := hpos t ht
    field_simp
    ring
  · exact tendsto_of_hasDerivAt_zero (hd_sq 0) (by norm_num)
  · exact tendsto_of_hasDerivAt_zero (hd_A2m (by norm_num)) (by norm_num)
  · exact tendsto_of_hasDerivAt_zero (hd_R2m (by norm_num)) (by norm_num)
  · exact tendsto_of_hasDerivAt_zero (hd_k2m (by norm_num)) (by norm_num)

end A329073.Ram
end
end

-- ===== RamDeg5 =====
section
/-
A329073 project: the degree-5 transformation of `₂F₁(1/4, 3/4; 1; ·)` in the Hauptmodul
`w = η(2τ)η(10τ)³/(η(τ)³η(5τ))` of `Γ₀(10)`:
  F(A5 w) √(R5 w) = F(p5 w)  for `0 < w < 1`,
proved with `pullback_general` (which is derived from facebookresearch/atlas-lean,
commit 1ee9d39b38b745e434e2322439e2528fcabf6004, Apache License 2.0).
-/
open Filter Topology Real

noncomputable section

namespace A329073.Ram

def p5 (w : ℝ) : ℝ :=
  64 * w * (1 + 5 * w) ^ 5 / ((1 + 8 * w + 20 * w ^ 2) * (1 + 30 * w + 100 * w ^ 2) ^ 2)
def p5d (w : ℝ) : ℝ :=
  64 * (1 + 5 * w) ^ 4 / ((1 + 8 * w + 20 * w ^ 2) ^ 2 * (1 + 30 * w + 100 * w ^ 2) ^ 3)
def A5 (w : ℝ) : ℝ :=
  64 * w ^ 5 * (1 + 5 * w) / ((1 + 6 * w + 4 * w ^ 2) ^ 2 * (1 + 8 * w + 20 * w ^ 2))
def A5d (w : ℝ) : ℝ :=
  320 * w ^ 4 * (1 + 4 * w) ^ 4 / ((1 + 6 * w + 4 * w ^ 2) ^ 3 * (1 + 8 * w + 20 * w ^ 2) ^ 2)
def R5 (w : ℝ) : ℝ := (1 + 30 * w + 100 * w ^ 2) / (1 + 6 * w + 4 * w ^ 2)
def R5d (w : ℝ) : ℝ := 24 * (1 + 8 * w + 20 * w ^ 2) / (1 + 6 * w + 4 * w ^ 2) ^ 2
def k5 (w : ℝ) : ℝ := 12 * w * (1 + 4 * w) * (1 + 5 * w) * (1 + 8 * w + 20 * w ^ 2) /
  ((1 + 6 * w + 4 * w ^ 2) ^ 2 * (1 + 30 * w + 100 * w ^ 2))
def k5d (w : ℝ) : ℝ := -12 * (160000 * w ^ 8 + 32000 * w ^ 7 - 90400 * w ^ 6 - 63120 * w ^ 5
  - 18912 * w ^ 4 - 3276 * w ^ 3 - 374 * w ^ 2 - 28 * w - 1) /
  ((1 + 6 * w + 4 * w ^ 2) ^ 3 * (1 + 30 * w + 100 * w ^ 2) ^ 2)

lemma hd_quad (a b c w : ℝ) : HasDerivAt (fun w : ℝ => a + b * w + c * w ^ 2) (b + 2 * c * w) w := by
  refine hd_of (((hasDerivAt_id' w).const_mul b |>.const_add a).fun_add ((hd_sq w).const_mul c))
    (fun y => by ring) ?_
  try simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
  ring

/-- Nonvanishing of the quadratic factors near `[0, 1]`. -/
lemma quad_pos {a b c w : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hw : 0 ≤ w) :
    0 < a + b * w + c * w ^ 2 := by positivity

lemma hd_p5 {w : ℝ} (h6 : 1 + 8 * w + 20 * w ^ 2 ≠ 0) (h30 : 1 + 30 * w + 100 * w ^ 2 ≠ 0) :
    HasDerivAt p5 (p5d w) w := by
  have h1 := ((hasDerivAt_id' w).const_mul 64).fun_mul ((hd_lin 1 5 w).fun_pow 5)
  have h2 := (hd_quad 1 8 20 w).fun_mul ((hd_quad 1 30 100 w).fun_pow 2)
  refine hd_of (h1.fun_div h2 (mul_ne_zero h6 (pow_ne_zero 2 h30))) (fun y => by unfold p5; ring) ?_
  unfold p5d
  try simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
  rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 h6) (pow_ne_zero 3 h30))
    (pow_ne_zero 2 (mul_ne_zero h6 (pow_ne_zero 2 h30)))]
  ring

lemma hd_A5 {w : ℝ} (h4 : 1 + 6 * w + 4 * w ^ 2 ≠ 0) (h8 : 1 + 8 * w + 20 * w ^ 2 ≠ 0) :
    HasDerivAt A5 (A5d w) w := by
  have h1 := (((hasDerivAt_id' w).fun_pow 5).const_mul 64).fun_mul (hd_lin 1 5 w)
  have h2 := ((hd_quad 1 6 4 w).fun_pow 2).fun_mul (hd_quad 1 8 20 w)
  refine hd_of (h1.fun_div h2 (mul_ne_zero (pow_ne_zero 2 h4) h8)) (fun y => by unfold A5; ring) ?_
  unfold A5d
  try simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
  rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 3 h4) (pow_ne_zero 2 h8))
    (pow_ne_zero 2 (mul_ne_zero (pow_ne_zero 2 h4) h8))]
  ring

lemma hd_R5 {w : ℝ} (h4 : 1 + 6 * w + 4 * w ^ 2 ≠ 0) : HasDerivAt R5 (R5d w) w := by
  refine hd_of ((hd_quad 1 30 100 w).fun_div (hd_quad 1 6 4 w) h4) (fun y => by unfold R5; ring) ?_
  unfold R5d
  rw [div_eq_div_iff (pow_ne_zero 2 h4) (pow_ne_zero 2 h4)]
  ring

lemma hd_k5 {w : ℝ} (h4 : 1 + 6 * w + 4 * w ^ 2 ≠ 0) (h30 : 1 + 30 * w + 100 * w ^ 2 ≠ 0) :
    HasDerivAt k5 (k5d w) w := by
  have h1 := ((((hasDerivAt_id' w).const_mul 12).fun_mul (hd_lin 1 4 w)).fun_mul
    (hd_lin 1 5 w)).fun_mul (hd_quad 1 8 20 w)
  have h2 := ((hd_quad 1 6 4 w).fun_pow 2).fun_mul (hd_quad 1 30 100 w)
  refine hd_of (h1.fun_div h2 (mul_ne_zero (pow_ne_zero 2 h4) h30)) (fun y => by unfold k5; ring) ?_
  unfold k5d
  try simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
  rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 3 h4) (pow_ne_zero 2 h30))
    (pow_ne_zero 2 (mul_ne_zero (pow_ne_zero 2 h4) h30))]
  ring

set_option maxRecDepth 20000 in
/-- `F(A5 w) √(R5 w) = F(p5 w)` for `0 < w < 1`. -/
lemma deg5 : ∀ w ∈ Set.Ioo (0 : ℝ) 1, F (A5 w) * √(R5 w) = F (p5 w) := by
  have q4 : ∀ w ∈ Set.Ioo (0 : ℝ) 1, 0 < 1 + 6 * w + 4 * w ^ 2 := fun w hw =>
    quad_pos one_pos (by norm_num) (by norm_num) hw.1.le
  have q8 : ∀ w ∈ Set.Ioo (0 : ℝ) 1, 0 < 1 + 8 * w + 20 * w ^ 2 := fun w hw =>
    quad_pos one_pos (by norm_num) (by norm_num) hw.1.le
  have q30 : ∀ w ∈ Set.Ioo (0 : ℝ) 1, 0 < 1 + 30 * w + 100 * w ^ 2 := fun w hw =>
    quad_pos one_pos (by norm_num) (by norm_num) hw.1.le
  refine pullback_general (b := 1) (d := 5) p5 p5d A5 A5d R5 R5d k5 k5d ?_ ?_ ?_ ?_
    (fun w hw => hd_p5 (q8 w hw).ne' (q30 w hw).ne') (fun w hw => hd_A5 (q4 w hw).ne' (q8 w hw).ne')
    (fun w hw => hd_R5 (q4 w hw).ne') (fun w hw => hd_k5 (q4 w hw).ne' (q30 w hw).ne')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw
    try beta_reduce
    have h4 := q4 w hw; have h8 := q8 w hw; have h30 := q30 w hw
    have hw0 := hw.1
    refine ⟨by unfold p5; positivity, ?_⟩
    have e : 1 - p5 w = (1 + 4 * w) / ((1 + 8 * w + 20 * w ^ 2) * (1 + 30 * w + 100 * w ^ 2) ^ 2) := by
      unfold p5; field_simp; ring
    have : 0 < 1 - p5 w := by rw [e]; positivity
    linarith
  · intro w hw
    try beta_reduce
    have h4 := q4 w hw; have h8 := q8 w hw
    have hw0 := hw.1
    have e : 1 - A5 w = (1 + 4 * w) ^ 5 / ((1 + 6 * w + 4 * w ^ 2) ^ 2 * (1 + 8 * w + 20 * w ^ 2)) := by
      unfold A5; field_simp; ring
    have h1 : 0 < 1 - A5 w := by rw [e]; positivity
    have h2 : 0 < A5 w := by unfold A5; positivity
    rw [abs_lt]; constructor <;> linarith
  · intro w hw
    try beta_reduce
    have h4 := q4 w hw; have h30 := q30 w hw
    unfold R5; positivity
  · intro w hw
    try beta_reduce
    have h8 := q8 w hw; have h30 := q30 w hw
    have hw0 := hw.1
    have : 0 < p5d w := by unfold p5d; positivity
    exact this.ne'
  · intro w hw
    try beta_reduce
    have h4 := (q4 w hw).ne'; have h8 := (q8 w hw).ne'; have h30 := (q30 w hw).ne'
    unfold R5 p5 A5d A5 p5d
    apply sub_eq_zero.1
    refine (mul_eq_zero.1 ?_).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 h4)
      (pow_ne_zero 4 h8)) (pow_ne_zero 4 h30))
    have e4 := mul_inv_cancel₀ h4
    have e8 := mul_inv_cancel₀ h8
    have e30 := mul_inv_cancel₀ h30
    simp only [div_eq_mul_inv, mul_inv, ← inv_pow]
    generalize (1 + 6 * w + 4 * w ^ 2)⁻¹ = U4 at e4 ⊢
    generalize (1 + 8 * w + 20 * w ^ 2)⁻¹ = U8 at e8 ⊢
    generalize (1 + 30 * w + 100 * w ^ 2)⁻¹ = U30 at e30 ⊢
    linear_combination (U8^4*U30^4*(20*w^2 + 8*w + 1)^4*(100*w^2 + 30*w + 1)^4*(U4^3*(4*w^2 + 6*w + 1)^3 + U4^2*(4*w^2 + 6*w + 1)^2 + U4*(4*w^2 + 6*w + 1) + 1)*(-327680000000000000*w^22 - 1081344000000000000*w^21 - 1666252800000000000*w^20 - 1590886400000000000*w^19 - 1052968960000000000*w^18 - 512048947200000000*w^17 - 189135605760000000*w^16 - 54089777152000000*w^15 - 12092903424000000*w^14 - 2118153011200000*w^13 - 289261289472000*w^12 - 30412741017600*w^11 - 2406594641920*w^10 - 138000465920*w^9 - 5375262720*w^8 - 125829120*w^7 - 1310720*w^6) + U8^4*U30^3*(20*w^2 + 8*w + 1)^4*(100*w^2 + 30*w + 1)^4*(U4^3*(4*w^2 + 6*w + 1)^3 + U4^2*(4*w^2 + 6*w + 1)^2 + U4*(4*w^2 + 6*w + 1) + 1)*(20480000000*w^16 + 24576000000*w^15 + 12288000000*w^14 + 3276800000*w^13 + 491520000*w^12 + 39321600*w^11 + 1310720*w^10) + U8^3*U30^3*(U4*(4*w^2 + 6*w + 1) + 1)*(4*w^2 + 6*w + 1)^2*(20*w^2 + 8*w + 1)^4*(100*w^2 + 30*w + 1)^4*(-64000000*w^10 - 64000000*w^9 - 25600000*w^8 - 5120000*w^7 - 512000*w^6 - 20480*w^5) + U8^3*U30^2*(20*w^2 + 8*w + 1)^4*(100*w^2 + 30*w + 1)^4*(U4^3*(4*w^2 + 6*w + 1)^3 + U4^2*(4*w^2 + 6*w + 1)^2 + U4*(4*w^2 + 6*w + 1) + 1)*(1638400000000*w^16 + 3768320000000*w^15 + 3907584000000*w^14 + 2408448000000*w^13 + 978790400000*w^12 + 274797568000*w^11 + 54221926400*w^10 + 7486689280*w^9 + 704225280*w^8 + 42516480*w^7 + 1454080*w^6 + 20480*w^5)) * e4 + (U30^4*(100*w^2 + 30*w + 1)^4*(U8^3*(20*w^2 + 8*w + 1)^3 + U8^2*(20*w^2 + 8*w + 1)^2 + U8*(20*w^2 + 8*w + 1) + 1)*(-327680000000000000*w^22 - 1081344000000000000*w^21 - 1666252800000000000*w^20 - 1590886400000000000*w^19 - 1052968960000000000*w^18 - 512048947200000000*w^17 - 189135605760000000*w^16 - 54089777152000000*w^15 - 12092903424000000*w^14 - 2118153011200000*w^13 - 289261289472000*w^12 - 30412741017600*w^11 - 2406594641920*w^10 - 138000465920*w^9 - 5375262720*w^8 - 125829120*w^7 - 1310720*w^6) + U30^3*(4*w^2 + 6*w + 1)^2*(20*w^2 + 8*w + 1)*(100*w^2 + 30*w + 1)^4*(U8^2*(20*w^2 + 8*w + 1)^2 + U8*(20*w^2 + 8*w + 1) + 1)*(-64000000*w^10 - 64000000*w^9 - 25600000*w^8 - 5120000*w^7 - 512000*w^6 - 20480*w^5) + U30^3*(100*w^2 + 30*w + 1)^4*(U8^3*(20*w^2 + 8*w + 1)^3 + U8^2*(20*w^2 + 8*w + 1)^2 + U8*(20*w^2 + 8*w + 1) + 1)*(20480000000*w^16 + 24576000000*w^15 + 12288000000*w^14 + 3276800000*w^13 + 491520000*w^12 + 39321600*w^11 + 1310720*w^10) + U30^2*(20*w^2 + 8*w + 1)*(100*w^2 + 30*w + 1)^4*(U8^2*(20*w^2 + 8*w + 1)^2 + U8*(20*w^2 + 8*w + 1) + 1)*(1638400000000*w^16 + 3768320000000*w^15 + 3907584000000*w^14 + 2408448000000*w^13 + 978790400000*w^12 + 274797568000*w^11 + 54221926400*w^10 + 7486689280*w^9 + 704225280*w^8 + 42516480*w^7 + 1454080*w^6 + 20480*w^5)) * e8 + ((U30*(100*w^2 + 30*w + 1) + 1)*(20*w^2 + 8*w + 1)*(100*w^2 + 30*w + 1)^2*(1638400000000*w^16 + 3768320000000*w^15 + 3907584000000*w^14 + 2408448000000*w^13 + 978790400000*w^12 + 274797568000*w^11 + 54221926400*w^10 + 7486689280*w^9 + 704225280*w^8 + 42516480*w^7 + 1454080*w^6 + 20480*w^5) + (4*w^2 + 6*w + 1)^2*(20*w^2 + 8*w + 1)*(100*w^2 + 30*w + 1)*(U30^2*(100*w^2 + 30*w + 1)^2 + U30*(100*w^2 + 30*w + 1) + 1)*(-64000000*w^10 - 64000000*w^9 - 25600000*w^8 - 5120000*w^7 - 512000*w^6 - 20480*w^5) + (100*w^2 + 30*w + 1)*(U30^2*(100*w^2 + 30*w + 1)^2 + U30*(100*w^2 + 30*w + 1) + 1)*(20480000000*w^16 + 24576000000*w^15 + 12288000000*w^14 + 3276800000*w^13 + 491520000*w^12 + 39321600*w^11 + 1310720*w^10) + (U30^3*(100*w^2 + 30*w + 1)^3 + U30^2*(100*w^2 + 30*w + 1)^2 + U30*(100*w^2 + 30*w + 1) + 1)*(-327680000000000000*w^22 - 1081344000000000000*w^21 - 1666252800000000000*w^20 - 1590886400000000000*w^19 - 1052968960000000000*w^18 - 512048947200000000*w^17 - 189135605760000000*w^16 - 54089777152000000*w^15 - 12092903424000000*w^14 - 2118153011200000*w^13 - 289261289472000*w^12 - 30412741017600*w^11 - 2406594641920*w^10 - 138000465920*w^9 - 5375262720*w^8 - 125829120*w^7 - 1310720*w^6)) * e30
  · intro w hw
    try beta_reduce
    have h4 := (q4 w hw).ne'; have h8 := (q8 w hw).ne'; have h30 := (q30 w hw).ne'
    unfold k5 p5d p5 R5d
    apply sub_eq_zero.1
    refine (mul_eq_zero.1 ?_).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h4)
      (pow_ne_zero 2 h8)) (pow_ne_zero 4 h30))
    have e4 := mul_inv_cancel₀ h4
    have e8 := mul_inv_cancel₀ h8
    have e30 := mul_inv_cancel₀ h30
    simp only [div_eq_mul_inv, mul_inv, ← inv_pow]
    generalize (1 + 6 * w + 4 * w ^ 2)⁻¹ = U4 at e4 ⊢
    generalize (1 + 8 * w + 20 * w ^ 2)⁻¹ = U8 at e8 ⊢
    generalize (1 + 30 * w + 100 * w ^ 2)⁻¹ = U30 at e30 ⊢
    linear_combination (U8^2*U30^4*(U4*(4*w^2 + 6*w + 1) + 1)*(20*w^2 + 8*w + 1)^2*(100*w^2 + 30*w + 1)^4*(19200000000000*w^14 + 46080000000000*w^13 + 50880000000000*w^12 + 34176000000000*w^11 + 15552000000000*w^10 + 5050752000000*w^9 + 1200556800000*w^8 + 210585600000*w^7 + 27103680000*w^6 + 2508480000*w^5 + 160527360*w^4 + 6626304*w^3 + 155136*w^2 + 1536*w) + U8*U30^2*(U4*(4*w^2 + 6*w + 1) + 1)*(20*w^2 + 8*w + 1)^2*(100*w^2 + 30*w + 1)^4*(-96000000*w^8 - 134400000*w^7 - 81600000*w^6 - 27840000*w^5 - 5760000*w^4 - 721920*w^3 - 50688*w^2 - 1536*w)) * e4 + (U30^4*(U8*(20*w^2 + 8*w + 1) + 1)*(100*w^2 + 30*w + 1)^4*(19200000000000*w^14 + 46080000000000*w^13 + 50880000000000*w^12 + 34176000000000*w^11 + 15552000000000*w^10 + 5050752000000*w^9 + 1200556800000*w^8 + 210585600000*w^7 + 27103680000*w^6 + 2508480000*w^5 + 160527360*w^4 + 6626304*w^3 + 155136*w^2 + 1536*w) + U30^2*(20*w^2 + 8*w + 1)*(100*w^2 + 30*w + 1)^4*(-96000000*w^8 - 134400000*w^7 - 81600000*w^6 - 27840000*w^5 - 5760000*w^4 - 721920*w^3 - 50688*w^2 - 1536*w)) * e8 + ((U30*(100*w^2 + 30*w + 1) + 1)*(20*w^2 + 8*w + 1)*(100*w^2 + 30*w + 1)^2*(-96000000*w^8 - 134400000*w^7 - 81600000*w^6 - 27840000*w^5 - 5760000*w^4 - 721920*w^3 - 50688*w^2 - 1536*w) + (U30^3*(100*w^2 + 30*w + 1)^3 + U30^2*(100*w^2 + 30*w + 1)^2 + U30*(100*w^2 + 30*w + 1) + 1)*(19200000000000*w^14 + 46080000000000*w^13 + 50880000000000*w^12 + 34176000000000*w^11 + 15552000000000*w^10 + 5050752000000*w^9 + 1200556800000*w^8 + 210585600000*w^7 + 27103680000*w^6 + 2508480000*w^5 + 160527360*w^4 + 6626304*w^3 + 155136*w^2 + 1536*w)) * e30
  · intro w hw
    try beta_reduce
    have h4 := (q4 w hw).ne'; have h8 := (q8 w hw).ne'; have h30 := (q30 w hw).ne'
    unfold k5d R5 k5 R5d p5d A5d
    apply sub_eq_zero.1
    refine (mul_eq_zero.1 ?_).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 h4)
      (pow_ne_zero 2 h8)) (pow_ne_zero 3 h30))
    have e4 := mul_inv_cancel₀ h4
    have e8 := mul_inv_cancel₀ h8
    have e30 := mul_inv_cancel₀ h30
    simp only [div_eq_mul_inv, mul_inv, ← inv_pow]
    generalize (1 + 6 * w + 4 * w ^ 2)⁻¹ = U4 at e4 ⊢
    generalize (1 + 8 * w + 20 * w ^ 2)⁻¹ = U8 at e8 ⊢
    generalize (1 + 30 * w + 100 * w ^ 2)⁻¹ = U30 at e30 ⊢
    linear_combination (U8^2*U30^3*(U4*(4*w^2 + 6*w + 1) + 1)*(4*w^2 + 6*w + 1)^2*(20*w^2 + 8*w + 1)^2*(100*w^2 + 30*w + 1)^3*(-75000000*w^8 - 105000000*w^7 - 62250000*w^6 - 20250000*w^5 - 3907500*w^4 - 450000*w^3 - 29400*w^2 - 960*w - 12) + U8^2*(20*w^2 + 8*w + 1)^2*(100*w^2 + 30*w + 1)^3*(U4^3*(4*w^2 + 6*w + 1)^3 + U4^2*(4*w^2 + 6*w + 1)^2 + U4*(4*w^2 + 6*w + 1) + 1)*(7680000*w^10 + 9984000*w^9 + 5260800*w^8 + 1420800*w^7 + 202800*w^6 + 13800*w^5 + 300*w^4) + U30^2*(20*w^2 + 8*w + 1)^2*(100*w^2 + 30*w + 1)^3*(U4^3*(4*w^2 + 6*w + 1)^3 + U4^2*(4*w^2 + 6*w + 1)^2 + U4*(4*w^2 + 6*w + 1) + 1)*(-192000000*w^10 - 96000000*w^9 + 95040000*w^8 + 107904000*w^7 + 46502400*w^6 + 11496960*w^5 + 1855104*w^4 + 207552*w^3 + 15768*w^2 + 696*w + 12) + U30*(20*w^2 + 8*w + 1)^2*(100*w^2 + 30*w + 1)^3*(U4^3*(4*w^2 + 6*w + 1)^3 + U4^2*(4*w^2 + 6*w + 1)^2 + U4*(4*w^2 + 6*w + 1) + 1)*(-1152000*w^7 - 1440000*w^6 - 771840*w^5 - 226944*w^4 - 38592*w^3 - 3600*w^2 - 144*w)) * e4 + (U30^3*(U8*(20*w^2 + 8*w + 1) + 1)*(4*w^2 + 6*w + 1)^2*(100*w^2 + 30*w + 1)^3*(-75000000*w^8 - 105000000*w^7 - 62250000*w^6 - 20250000*w^5 - 3907500*w^4 - 450000*w^3 - 29400*w^2 - 960*w - 12) + (U8*(20*w^2 + 8*w + 1) + 1)*(100*w^2 + 30*w + 1)^3*(7680000*w^10 + 9984000*w^9 + 5260800*w^8 + 1420800*w^7 + 202800*w^6 + 13800*w^5 + 300*w^4)) * e8 + ((U30*(100*w^2 + 30*w + 1) + 1)*(20*w^2 + 8*w + 1)^2*(100*w^2 + 30*w + 1)*(-192000000*w^10 - 96000000*w^9 + 95040000*w^8 + 107904000*w^7 + 46502400*w^6 + 11496960*w^5 + 1855104*w^4 + 207552*w^3 + 15768*w^2 + 696*w + 12) + (4*w^2 + 6*w + 1)^2*(U30^2*(100*w^2 + 30*w + 1)^2 + U30*(100*w^2 + 30*w + 1) + 1)*(-75000000*w^8 - 105000000*w^7 - 62250000*w^6 - 20250000*w^5 - 3907500*w^4 - 450000*w^3 - 29400*w^2 - 960*w - 12) + (20*w^2 + 8*w + 1)^2*(100*w^2 + 30*w + 1)^2*(-1152000*w^7 - 1440000*w^6 - 771840*w^5 - 226944*w^4 - 38592*w^3 - 3600*w^2 - 144*w)) * e30
  · exact tendsto_of_hasDerivAt_zero (hd_p5 (by norm_num) (by norm_num)) (by norm_num [p5])
  · exact tendsto_of_hasDerivAt_zero (hd_A5 (by norm_num) (by norm_num)) (by norm_num [A5])
  · exact tendsto_of_hasDerivAt_zero (hd_R5 (by norm_num)) (by norm_num [R5])
  · exact tendsto_of_hasDerivAt_zero (hd_k5 (by norm_num) (by norm_num)) (by norm_num [k5])

end A329073.Ram
end
end

-- ===== RamAlg =====
section
/-
A329073 project: the elimination step for Ramanujan's (20k+3)-series. All quantities are
abstract reals; the hypotheses are the first-order data of the transformations, Legendre's
relation, Clausen's relation and identities among the algebraic constants.
-/
namespace A329073.Ram

lemma final_alg {Fa Da Fb Db Fg Dg F0 D0 P0 P1 σp σm σ5 Q pi : ℝ}
    {S SP2 RM cPDP cADM cRDM R5c cAD5 cRD5 cPD5 AL BE V X0 : ℝ}
    (hσp : σp ≠ 0) (hσm : σm ≠ 0) (hσ5 : σ5 ≠ 0) (hQ : Q ≠ 0) (hpi : pi ≠ 0)
    (hPDP : cPDP ≠ 0) (hADM : cADM ≠ 0) (hPD5 : cPD5 ≠ 0) (hRM : RM ≠ 0) (hR5 : R5c ≠ 0)
    (hSP2 : SP2 ≠ 0) (hV : V ≠ 0)
    (J1 : Fa * σp = Fg)
    (J2 : Da * (2 * S) * σp + Fa * (3 / (2 * σp)) = Dg * cPDP)
    (J3 : F0 * σm = Fa)
    (J4 : D0 * cADM * σm + F0 * (cRDM / (2 * σm)) = Da * (2 * S))
    (J5 : Fg * σ5 = Fb)
    (J6 : Dg * cAD5 * σ5 + Fg * (cRD5 / (2 * σ5)) = Db * cPD5)
    (Leg : AL * BE * (Fa * Db + Fb * Da) = 1 / (Q * pi))
    (C1 : F0 ^ 2 = P0) (C2 : P1 * (4 - 8 * X0) = 2 * F0 * D0)
    (s1 : σp ^ 2 = SP2) (s2 : σm ^ 2 = RM) (s3 : σ5 ^ 2 = R5c) (s4 : Q * σp * σ5 = V)
    (hX : 4 - 8 * X0 = V) (hV2 : V ^ 2 = 20)
    (e1 : 2 * S * cAD5 = cPDP * cPD5)
    (I1 : S + 16 * AL * BE * cADM * RM = 0)
    (I2 : (6 * V * cADM * RM + 10 * cRDM) * SP2 * cPDP * cPD5 * R5c =
      8 * AL * BE * V ^ 2 * cADM * RM ^ 2 * (3 * cAD5 * R5c + cRD5 * SP2 * cPDP)) :
    3 * P0 + 20 * (-1 / 4) * P1 = 8 / pi := by
  subst J1 J5
  have hDg : Dg = (Da * (2 * S) * σp + Fa * (3 / (2 * σp))) / cPDP := by
    rw [J2]; field_simp
  have hDb : Db = (Dg * cAD5 * σ5 + Fa * σp * (cRD5 / (2 * σ5))) / cPD5 := by
    rw [J6]; field_simp
  have hD0 : D0 = (Da * (2 * S) - F0 * (cRDM / (2 * σm))) / (cADM * σm) := by
    rw [← J4]; field_simp; ring
  have hF0 : F0 = Fa / σm := by
    rw [← J3]; field_simp
  have hP1 : P1 = 2 * F0 * D0 / V := by
    rw [← C2, hX]; field_simp
  set e2 := 3 * cAD5 / (2 * SP2 * cPDP * cPD5) + cRD5 / (2 * R5c * cPD5) with he2
  -- the Legendre side
  have K1 : Q * (Fa * Db + Fa * σp * σ5 * Da) = V * (2 * (Fa * Da) + e2 * Fa ^ 2) := by
    calc Q * (Fa * Db + Fa * σp * σ5 * Da)
        = (Q * σp * σ5) * (Fa * Da * (1 + 2 * S * cAD5 / (cPDP * cPD5)) +
            Fa ^ 2 * (3 * cAD5 / (2 * σp ^ 2 * cPDP * cPD5) + cRD5 / (2 * σ5 ^ 2 * cPD5))) := by
          rw [hDb, hDg]; field_simp; ring
      _ = V * (2 * (Fa * Da) + e2 * Fa ^ 2) := by
          rw [s4, s1, s3, e1, he2]; field_simp; ring
  have hinv : 8 / pi = 8 * AL * BE * (Q * (Fa * Db + Fa * σp * σ5 * Da)) := by
    have : 1 / pi = Q * (1 / (Q * pi)) := by field_simp
    rw [div_eq_mul_one_div 8 pi, this, ← Leg]; ring
  -- the Clausen side
  set c1 := 3 / RM + 10 / V * cRDM / (2 * cADM * RM ^ 2) with hc1
  set c2 := 10 / V * (2 * S) / (cADM * RM) with hc2
  have K2 : 3 * P0 + 20 * (-1 / 4) * P1 = c1 * Fa ^ 2 - c2 * (Fa * Da) := by
    calc 3 * P0 + 20 * (-1 / 4) * P1
        = 3 * Fa ^ 2 / σm ^ 2 - 10 / V * (2 * S * (Fa * Da) - Fa ^ 2 * cRDM / (2 * σm ^ 2)) /
            (cADM * σm ^ 2) := by
          rw [← C1, hP1, hD0, hF0]; field_simp; ring
      _ = c1 * Fa ^ 2 - c2 * (Fa * Da) := by
          rw [s2, hc1, hc2]; field_simp; ring
  -- the coefficients agree
  have hc2' : -c2 = 16 * AL * BE * V := by
    have e : 16 * AL * BE * V + c2 = (16 * AL * BE * cADM * RM * V ^ 2 + 20 * S) / (V * cADM * RM) := by
      rw [hc2]; field_simp; ring
    have e' : 16 * AL * BE * cADM * RM * V ^ 2 + 20 * S = 20 * (S + 16 * AL * BE * cADM * RM) := by
      rw [hV2]; ring
    rw [e', I1, mul_zero, zero_div] at e
    linarith
  have hc1' : c1 = 8 * AL * BE * V * e2 := by
    have e : c1 - 8 * AL * BE * V * e2 =
        ((6 * V * cADM * RM + 10 * cRDM) * SP2 * cPDP * cPD5 * R5c -
          8 * AL * BE * V ^ 2 * cADM * RM ^ 2 * (3 * cAD5 * R5c + cRD5 * SP2 * cPDP)) /
        (2 * V * cADM * RM ^ 2 * SP2 * cPDP * cPD5 * R5c) := by
      rw [hc1, he2]; field_simp; ring
    rw [I2, sub_self, zero_div] at e
    linarith
  rw [K2, hinv, K1, hc1']
  linear_combination (Fa * Da) * hc2'

end A329073.Ram
end

-- ===== RamFinal =====
section
/-
A329073 project: Ramanujan's series
  Σ (20k+3) C(4k,2k) C(2k,k)² / (-1024)^k = 8/π.
Uses the ports of facebookresearch/atlas-lean (commit 1ee9d39b38b745e434e2322439e2528fcabf6004,
Apache License 2.0) in RamLegendre, RamHyper, RamClausenFormal, RamClausen, RamPullback;
the lemma `quarter_pochhammer_product` below is taken from atlas-lean file
MathlibExt/Analysis/Ramanujan/ReciprocalPiSeries.lean (Copyright (c) Meta Platforms, Inc. and
affiliates, Apache License 2.0).
-/
open Filter Topology Real

noncomputable section

namespace A329073.Ram

/-! ### The algebraic numbers -/

def rr : ℝ := √(2 + √5)
def ss : ℝ := (rr - 2) / (3 * rr + 2)
def ww : ℝ := (rr + 1) * (rr ^ 2 - 2) / 10

lemma sqrt5_sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma sqrt5_bounds : 2.236 < √5 ∧ √5 < 2.237 := by
  have h0 := Real.sqrt_nonneg 5
  have h := sqrt5_sq
  constructor <;> nlinarith

lemma rr_sq : rr ^ 2 = 2 + √5 := Real.sq_sqrt (by positivity)

lemma rr_pos : 0 < rr := Real.sqrt_pos.2 (by positivity)

lemma rr4 : rr ^ 4 = 4 * rr ^ 2 + 1 := by
  linear_combination (rr ^ 2 - 2 + √5) * rr_sq + sqrt5_sq

lemma rr_bounds : 2.058 < rr ∧ rr < 2.059 := by
  have h := rr_sq
  have h5 := sqrt5_bounds
  have h0 := rr_pos
  constructor <;> nlinarith

lemma ss_pos : 0 < ss := by
  have := rr_bounds
  unfold ss
  apply div_pos <;> linarith

lemma ss_lt : ss < 1 / 50 := by
  have := rr_bounds
  unfold ss
  rw [div_lt_iff₀ (by linarith)]
  linarith

lemma one_add_3ss_pos : 0 < 1 + 3 * ss := by have := ss_pos; linarith

lemma one_sub_3ss_pos : 0 < 1 - 3 * ss := by have := ss_lt; linarith

lemma ss_poly : ss = (-101 + 256 * rr + 48 * rr ^ 2 - 72 * rr ^ 3) / 209 := by
  have := rr_bounds
  rw [ss, div_eq_div_iff (by linarith) (by norm_num)]
  linear_combination (216) * rr4

lemma ww_pos : 0 < ww := by
  have := rr_bounds
  have h := rr_sq
  have h5 := sqrt5_bounds
  unfold ww
  apply div_pos _ (by norm_num)
  apply mul_pos <;> linarith

lemma ww_lt : ww < 1 := by
  have := rr_bounds
  have h := rr_sq
  have h5 := sqrt5_bounds
  unfold ww
  rw [div_lt_iff₀ (by norm_num)]
  nlinarith

lemma q6w : 0 < 1 + 6 * ww + 4 * ww ^ 2 := quad_pos one_pos (by norm_num) (by norm_num) ww_pos.le
lemma q8w : 0 < 1 + 8 * ww + 20 * ww ^ 2 := quad_pos one_pos (by norm_num) (by norm_num) ww_pos.le
lemma q30w : 0 < 1 + 30 * ww + 100 * ww ^ 2 :=
  quad_pos one_pos (by norm_num) (by norm_num) ww_pos.le

/-! ### The algebraic constants as polynomials in `rr` (certificates modulo `rr⁴ - 4rr² - 1`) -/

lemma cPDP_eq : 8 * (1 - ss) / (1 + 3 * ss) ^ 3 = ((1995552 / 9129329) * rr ^ 3 + (4319904 / 9129329) * rr ^ 2 + (8073088 / 9129329) * rr + 15748598 / 9129329) := by
  rw [div_eq_iff (pow_ne_zero 3 one_add_3ss_pos.ne'), ss_poly]
  linear_combination ((20110566408192 / 83344647990241) * rr ^ 8 + (3313546444800 / 83344647990241) * rr ^ 7 - (112967586054144 / 83344647990241) * rr ^ 6 - (90762437716992 / 83344647990241) * rr ^ 5 - (213058210166784 / 83344647990241) * rr ^ 4 + (83591977107456 / 83344647990241) * rr ^ 3 + (1762742649883392 / 83344647990241) * rr ^ 2 + (1130604642819072 / 83344647990241) * rr - 1002050519242752 / 83344647990241) * rr4

lemma cADM_eq : -8 * (1 + ss) / (1 - 3 * ss) ^ 3 = (-(9 / 16) * rr ^ 3 - (3 / 4) * rr ^ 2 - (1 / 4) * rr) := by
  rw [div_eq_iff (pow_ne_zero 3 one_sub_3ss_pos.ne'), ss_poly]
  linear_combination ((5668704 / 9129329) * rr ^ 8 - (3779136 / 9129329) * rr ^ 7 - (42830208 / 9129329) * rr ^ 6 + (28553472 / 9129329) * rr ^ 5 + (104206176 / 9129329) * rr ^ 4 - (69470784 / 9129329) * rr ^ 3 - (83856384 / 9129329) * rr ^ 2 + (55904256 / 9129329) * rr + 864 / 209) * rr4

lemma cRDM_eq : 3 / (1 - 3 * ss) ^ 2 = ((27 / 64) * rr ^ 2 + (9 / 16) * rr + 3 / 16) := by
  rw [div_eq_iff (pow_ne_zero 2 one_sub_3ss_pos.ne'), ss_poly]
  linear_combination (-(19683 / 43681) * rr ^ 4 + (78732 / 43681) * rr ^ 2 - 81891 / 43681) * rr4

lemma RM_eq : 1 / (1 - 3 * ss) = ((3 / 8) * rr + 1 / 4) := by
  rw [div_eq_iff (one_sub_3ss_pos.ne'), ss_poly]
  linear_combination (-81 / 209) * rr4

lemma X0_eq : -8 * ss * (1 - ss) / (1 - 3 * ss) ^ 2 = (-(1 / 4) * rr ^ 2 + 1) := by
  rw [div_eq_iff (pow_ne_zero 2 one_sub_3ss_pos.ne'), ss_poly]
  linear_combination ((11664 / 43681) * rr ^ 4 - (15552 / 43681) * rr ^ 3 - (36288 / 43681) * rr ^ 2 + (55296 / 43681) * rr + 11664 / 43681) * rr4

lemma GAM_eq : 8 * ss * (1 + ss) / (1 + 3 * ss) ^ 2 = ((11472 / 43681) * rr ^ 3 - (5728 / 43681) * rr ^ 2 - (58624 / 43681) * rr + 47304 / 43681) := by
  rw [div_eq_iff (pow_ne_zero 2 one_add_3ss_pos.ne'), ss_poly]
  linear_combination (-(535237632 / 1908029761) * rr ^ 5 + (980895744 / 1908029761) * rr ^ 4 + (3806134272 / 1908029761) * rr ^ 3 - (4903690752 / 1908029761) * rr ^ 2 - (7974153216 / 1908029761) * rr + 4229756928 / 1908029761) * rr4

lemma R5c_eq : R5 ww = ((540 / 209) * rr ^ 3 + (360 / 209) * rr ^ 2 - (1920 / 209) * rr - 235 / 209) := by
  unfold R5
  rw [div_eq_iff (q6w.ne')]
  unfold ww
  linear_combination (-(108 / 1045) * rr ^ 5 - (288 / 1045) * rr ^ 4 + (12 / 95) * rr ^ 3 + (168 / 1045) * rr ^ 2 - (672 / 1045) * rr + 1092 / 1045) * rr4

lemma cAD5_eq : A5d ww = ((144435960 / 9129329) * rr ^ 3 - (22989840 / 9129329) * rr ^ 2 - (611437320 / 9129329) * rr + 98021360 / 9129329) := by
  unfold A5d
  rw [div_eq_iff ((mul_pos (pow_pos q6w 3) (pow_pos q8w 2)).ne')]
  unfold ww
  linear_combination (-(28887192 / 713228828125) * rr ^ 29 - (284273952 / 713228828125) * rr ^ 28 - (669461424 / 713228828125) * rr ^ 27 + (961077944 / 713228828125) * rr ^ 26 + (983543192 / 713228828125) * rr ^ 25 - (715568072 / 28529153125) * rr ^ 24 - (73837768 / 28529153125) * rr ^ 23 + (116534190312 / 713228828125) * rr ^ 22 - (94510613264 / 713228828125) * rr ^ 21 - (470979540032 / 713228828125) * rr ^ 20 + (202702955952 / 142645765625) * rr ^ 19 + (11232697904 / 7507671875) * rr ^ 18 - (4745927971736 / 713228828125) * rr ^ 17 + (740081216792 / 713228828125) * rr ^ 16 + (12606218584216 / 713228828125) * rr ^ 15 - (1183841323376 / 64838984375) * rr ^ 14 - (17553049351976 / 713228828125) * rr ^ 13 + (38047864547856 / 713228828125) * rr ^ 12 + (3727200350776 / 713228828125) * rr ^ 11 - (4527751515312 / 64838984375) * rr ^ 10 + (21871621589768 / 713228828125) * rr ^ 9 + (22715915281868 / 713228828125) * rr ^ 8 - (19377554838712 / 713228828125) * rr ^ 7 + (849959384552 / 142645765625) * rr ^ 6 - (108521901536 / 28529153125) * rr ^ 5 + (1715202332072 / 713228828125) * rr ^ 4 - (2917913648 / 64838984375) * rr ^ 3 - (8591427888 / 142645765625) * rr ^ 2 + (5839730184 / 713228828125) * rr - 603881328 / 713228828125) * rr4

lemma cRD5_eq : R5d ww = (-(210000 / 43681) * rr ^ 3 + (645840 / 43681) * rr ^ 2 - (535200 / 43681) * rr + 537720 / 43681) := by
  unfold R5d
  rw [div_eq_iff ((pow_pos q6w 2).ne')]
  unfold ww
  linear_combination ((336 / 43681) * rr ^ 11 + (38832 / 5460125) * rr ^ 10 - (325632 / 5460125) * rr ^ 9 + (163656 / 1092025) * rr ^ 8 + (130176 / 1092025) * rr ^ 7 - (6005136 / 5460125) * rr ^ 6 + (7090848 / 5460125) * rr ^ 5 - (2073744 / 5460125) * rr ^ 4 - (29104608 / 5460125) * rr ^ 3 + (43814208 / 5460125) * rr ^ 2 + (4624896 / 5460125) * rr - 26101056 / 5460125) * rr4

lemma cPD5_eq : p5d ww = (-(100863880 / 9129329) * rr ^ 3 - (64154320 / 9129329) * rr ^ 2 + (452091000 / 9129329) * rr + 220671280 / 9129329) := by
  unfold p5d
  rw [div_eq_iff ((mul_pos (pow_pos q8w 2) (pow_pos q30w 3)).ne')]
  unfold ww
  linear_combination ((20172776 / 45646645) * rr ^ 29 + (214558624 / 45646645) * rr ^ 28 + (622900944 / 45646645) * rr ^ 27 - (1040195048 / 45646645) * rr ^ 26 - (8200046472 / 45646645) * rr ^ 25 - (4781106408 / 45646645) * rr ^ 24 + (41720833048 / 45646645) * rr ^ 23 + (58284637768 / 45646645) * rr ^ 22 - (23855704560 / 9129329) * rr ^ 21 - (48895371136 / 9129329) * rr ^ 20 + (43393011760 / 9129329) * rr ^ 19 + (31767363376 / 2402455) * rr ^ 18 - (270742175448 / 45646645) * rr ^ 17 - (986439756168 / 45646645) * rr ^ 16 + (13375225832 / 2402455) * rr ^ 15 + (1104532810896 / 45646645) * rr ^ 14 - (201436106152 / 45646645) * rr ^ 13 - (842312393424 / 45646645) * rr ^ 12 + (12254558856 / 4149695) * rr ^ 11 + (422169586064 / 45646645) * rr ^ 10 - (11986960984 / 9129329) * rr ^ 9 - (131453255108 / 45646645) * rr ^ 8 + (8702562536 / 45646645) * rr ^ 7 + (4949354504 / 9129329) * rr ^ 6 + (821138432 / 9129329) * rr ^ 5 - (3726534808 / 45646645) * rr ^ 4 - (1175216624 / 45646645) * rr ^ 3 + (246400272 / 45646645) * rr ^ 2 + (174387336 / 45646645) * rr - 44134256 / 45646645) * rr4

lemma A5v_eq : A5 ww = ((11472 / 43681) * rr ^ 3 - (5728 / 43681) * rr ^ 2 - (58624 / 43681) * rr + 47304 / 43681) := by
  unfold A5
  rw [div_eq_iff ((mul_pos (pow_pos q6w 2) q8w).ne')]
  unfold ww
  linear_combination (-(11472 / 136503125) * rr ^ 17 - (63104 / 136503125) * rr ^ 16 + (12688 / 136503125) * rr ^ 15 + (5807 / 2481875) * rr ^ 14 - (131074 / 27300625) * rr ^ 13 - (924817 / 136503125) * rr ^ 12 + (5168246 / 136503125) * rr ^ 11 - (4333042 / 136503125) * rr ^ 10 - (4007796 / 27300625) * rr ^ 9 + (63584 / 218405) * rr ^ 8 + (32441744 / 136503125) * rr ^ 7 - (106808432 / 136503125) * rr ^ 6 + (9521664 / 136503125) * rr ^ 5 + (20074136 / 27300625) * rr ^ 4 - (5248 / 11875) * rr ^ 3 + (6310704 / 136503125) * rr ^ 2 - (772832 / 136503125) * rr + 47304 / 136503125) * rr4

lemma P5v_eq : p5 ww = (-(11472 / 43681) * rr ^ 3 - (5728 / 43681) * rr ^ 2 + (58624 / 43681) * rr + 47304 / 43681) := by
  unfold p5
  rw [div_eq_iff ((mul_pos q8w (pow_pos q30w 2)).ne')]
  unfold ww
  linear_combination ((11472 / 218405) * rr ^ 17 + (14912 / 43681) * rr ^ 16 + (56048 / 218405) * rr ^ 15 - (521767 / 218405) * rr ^ 14 - (833482 / 218405) * rr ^ 13 + (1569263 / 218405) * rr ^ 12 + (3126206 / 218405) * rr ^ 11 - (565506 / 43681) * rr ^ 10 - (1152724 / 43681) * rr ^ 9 + (324472 / 19855) * rr ^ 8 + (5718656 / 218405) * rr ^ 7 - (3106896 / 218405) * rr ^ 6 - (2915776 / 218405) * rr ^ 5 + (1538312 / 218405) * rr ^ 4 + (745664 / 218405) * rr ^ 3 - (334832 / 218405) * rr ^ 2 - (11872 / 19855) * rr + 47304 / 218405) * rr4

lemma e1_id : 2 * ss * A5d ww = 8 * (1 - ss) / (1 + 3 * ss) ^ 3 * p5d ww := by
  rw [cAD5_eq, cPDP_eq, cPD5_eq, ss_poly]
  linear_combination (-(707232314839680 / 83344647990241) * rr ^ 2 + (143934720 / 9129329) * rr + 4340160826149760 / 83344647990241) * rr4

lemma I1_id : ss + 16 * ss ^ 2 * (1 - ss ^ 2) * (-8 * (1 + ss) / (1 - 3 * ss) ^ 3) * (1 / (1 - 3 * ss)) = 0 := by
  rw [cADM_eq, RM_eq, ss_poly]
  linear_combination ((90699264 / 1908029761) * rr ^ 12 - (60466176 / 1908029761) * rr ^ 11 - (1048080384 / 1908029761) * rr ^ 10 + (347680512 / 1908029761) * rr ^ 9 + (4551759360 / 1908029761) * rr ^ 8 - (226188288 / 1908029761) * rr ^ 7 - (9348561864 / 1908029761) * rr ^ 6 - (1739152944 / 1908029761) * rr ^ 5 + (506546784 / 100422619) * rr ^ 4 + (218610666 / 100422619) * rr ^ 3 - (3793377696 / 1908029761) * rr ^ 2 - (1995578744 / 1908029761) * rr + 101 / 209) * rr4

lemma I2_id : (6 * (2 * rr ^ 2 - 4) * (-8 * (1 + ss) / (1 - 3 * ss) ^ 3) * (1 / (1 - 3 * ss)) +
      10 * (3 / (1 - 3 * ss) ^ 2)) * (1 + 3 * ss) * (8 * (1 - ss) / (1 + 3 * ss) ^ 3) * p5d ww * R5 ww =
    8 * ss ^ 2 * (1 - ss ^ 2) * (2 * rr ^ 2 - 4) ^ 2 * (-8 * (1 + ss) / (1 - 3 * ss) ^ 3) *
      (1 / (1 - 3 * ss)) ^ 2 * (3 * A5d ww * R5 ww + R5d ww * (1 + 3 * ss) *
        (8 * (1 - ss) / (1 + 3 * ss) ^ 3)) := by
  rw [cADM_eq, RM_eq, cRDM_eq, cPDP_eq, cPD5_eq, R5c_eq, cAD5_eq, cRD5_eq, ss_poly]
  linear_combination (-(6157453222860226560000 / 159024068785448665562401) * rr ^ 26 + (9712328287870113546240 / 159024068785448665562401) * rr ^ 25 + (117065003875563924357120 / 159024068785448665562401) * rr ^ 24 - (839892726421000610918400 / 159024068785448665562401) * rr ^ 23 - (1217499807041869803356160 / 159024068785448665562401) * rr ^ 22 + (17306963340669252059074560 / 159024068785448665562401) * rr ^ 21 + (12327532405316273741644800 / 159024068785448665562401) * rr ^ 20 - (170212586538493263751096320 / 159024068785448665562401) * rr ^ 19 - (110154774095553496372485120 / 159024068785448665562401) * rr ^ 18 + (968489497692690504850889280 / 159024068785448665562401) * rr ^ 17 + (680393648001581366678680320 / 159024068785448665562401) * rr ^ 16 - (3448206879207519553329631680 / 159024068785448665562401) * rr ^ 15 - (2745522102560422482438143040 / 159024068785448665562401) * rr ^ 14 + (7878836288154570202040538240 / 159024068785448665562401) * rr ^ 13 + (7242323767016447975712799680 / 159024068785448665562401) * rr ^ 12 - (11386422215795700832937113260 / 159024068785448665562401) * rr ^ 11 - (12374660624278405620843359280 / 159024068785448665562401) * rr ^ 10 + (9966253361695289699293990020 / 159024068785448665562401) * rr ^ 9 + (13658764004502861422815452450 / 159024068785448665562401) * rr ^ 8 - (4856481088521427690585635960 / 159024068785448665562401) * rr ^ 7 - (548733461030493342845475930 / 8369687830813087661179) * rr ^ 6 - (9315806789671003007634195 / 8369687830813087661179) * rr ^ 5 + (463517743636555386964225770 / 14456733525949878687491) * rr ^ 4 + (240857577114088285617908055 / 14456733525949878687491) * rr ^ 3 + (365369403135504731642903310 / 159024068785448665562401) * rr ^ 2 - (37391201216271024235498500 / 159024068785448665562401) * rr - 143941060931507943000 / 3640577568861717121) * rr4

lemma A5_id : A5 ww = 8 * ss * (1 + ss) / (1 + 3 * ss) ^ 2 := by
  rw [A5v_eq, GAM_eq]

lemma P5_id : p5 ww = 1 - ss ^ 2 := by
  rw [P5v_eq, ss_poly]
  linear_combination ((5184 / 43681) * rr ^ 2 - (6912 / 43681) * rr - 13824 / 43681) * rr4

lemma R10_id : (1 + 3 * ss) * R5 ww = 10 := by
  rw [R5c_eq, ss_poly]
  linear_combination (-(116640 / 43681) * rr ^ 2 + 414720 / 43681) * rr4


/-! ### Clausen's relation with first-order data -/

lemma clausen_F (x : ℝ) (h0 : (1 - √2) / 2 < x) (h1 : x < 1 / 2) : F x ^ 2 = P (4 * x * (1 - x)) :=
  clausen_relation x h0 h1

lemma clausen_jet {x : ℝ} (h0 : (1 - √2) / 2 < x) (h1 : x < 1 / 2) :
    F x ^ 2 = P (4 * x * (1 - x)) ∧ P1 (4 * x * (1 - x)) * (4 - 8 * x) = 2 * F x * F1 x := by
  refine ⟨clausen_F x h0 h1, ?_⟩
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hs3 : √2 < 3 := by nlinarith
  have hs1 : 1 < √2 := by nlinarith
  have hx : |x| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hz : |4 * x * (1 - x)| < 1 := by
    have hneg : (2 * x - 1 - √2) * (2 * x - 1 + √2) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by linarith)
    rw [abs_lt]; constructor <;> nlinarith
  have hd4 : HasDerivAt (fun y : ℝ => 4 * y * (1 - y)) (4 - 8 * x) x := by
    exact hd_of (((hasDerivAt_id' x).const_mul 4).fun_mul ((hasDerivAt_id' x).const_sub 1))
      (fun y => rfl) (by ring)
  have lhs := (P_hasDerivAt hz).comp x hd4
  have rhs := (F_hasDerivAt hx).fun_pow 2
  have hev : (P ∘ fun y : ℝ => 4 * y * (1 - y)) =ᶠ[𝓝 x] (fun y => F y ^ 2) := by
    filter_upwards [Ioo_mem_nhds h0 h1] with y hy
    exact (clausen_F y hy.1 hy.2).symm
  have := lhs.unique (rhs.congr_of_eventuallyEq hev)
  norm_num at this
  linear_combination this

/-! ### The terms -/

lemma factorial_four_succ (n : ℕ) :
    ((4 * (n + 1)).factorial : ℝ) =
      (4 * n + 4 : ℝ) * (4 * n + 3) * (4 * n + 2) * (4 * n + 1) * (4 * n).factorial := by
  rw [show 4 * (n + 1) = 4 * n + 4 by omega]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  push_cast
  ring

lemma quarter_pochhammer_product (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 / 4) * (ascPochhammer ℝ n).eval (1 / 2) *
      (ascPochhammer ℝ n).eval (3 / 4) = (4 * n).factorial / ((256 : ℝ) ^ n * n.factorial) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    simp only [ascPochhammer_succ_eval]
    rw [show ∀ a b c x y z : ℝ, a * x * (b * y) * (c * z) = a * b * c * (x * y * z) by
      intros; ring, ih, factorial_four_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      pow_succ]
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring

lemma term_eq (k : ℕ) :
    (20 * (k : ℝ) + 3) * (((4 * k).choose (2 * k) : ℝ) * ((2 * k).choose k : ℝ) ^ 2) /
      (-1024 : ℝ) ^ k = (3 + 20 * (k : ℝ)) * c k * (-1 / 4) ^ k := by
  have h1 : ((4 * k).choose (2 * k) : ℝ) = (4 * k).factorial / ((2 * k).factorial * (2 * k).factorial) := by
    rw [Nat.cast_choose ℝ (show 2 * k ≤ 4 * k by omega), show 4 * k - 2 * k = 2 * k by omega]
  have h2 : ((2 * k).choose k : ℝ) = (2 * k).factorial / (k.factorial * k.factorial) := by
    rw [Nat.cast_choose ℝ (show k ≤ 2 * k by omega), show 2 * k - k = k by omega]
  have hc : c k = (4 * k).factorial / ((256 : ℝ) ^ k * k.factorial) / (k.factorial : ℝ) ^ 3 := by
    rw [c, quarter_pochhammer_product]
  have e1 : (-1024 : ℝ) ^ k = 256 ^ k * (-4) ^ k := by rw [← mul_pow]; norm_num
  have e2 : (-1 / 4 : ℝ) ^ k = 1 / (-4) ^ k := by rw [← one_div_pow]; norm_num
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have h2k : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
  have h4 : ((-4 : ℝ)) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [h1, h2, hc, e1, e2]
  field_simp
  ring

/-! ### The value -/

lemma abs_x0 : |(-8 * ss * (1 - ss) / (1 - 3 * ss) ^ 2)| < 1 := by
  have h0 := ss_pos
  have h1 := ss_lt
  have hd : 0 < (1 - 3 * ss) ^ 2 := by nlinarith
  rw [abs_lt, lt_div_iff₀ hd, div_lt_iff₀ hd]
  constructor <;> nlinarith

lemma abs_gam : |8 * ss * (1 + ss) / (1 + 3 * ss) ^ 2| < 1 := by
  have h0 := ss_pos
  have h1 := ss_lt
  have hd : 0 < (1 + 3 * ss) ^ 2 := by positivity
  rw [abs_lt, lt_div_iff₀ hd, div_lt_iff₀ hd]
  constructor <;> nlinarith

lemma abs_ss2 : |ss ^ 2| < 1 := by
  have h0 := ss_pos
  have h1 := ss_lt
  rw [abs_lt]; constructor <;> nlinarith

set_option maxHeartbeats 2000000 in
lemma main_value : 3 * P (-1 / 4) + 20 * (-1 / 4) * P1 (-1 / 4) = 8 / π := by
  have h0 := ss_pos
  have h1 := ss_lt
  have hb := rr_bounds
  have hw0 := ww_pos
  have hw1 := ww_lt
  -- the three transformations at the special point
  obtain ⟨J1, J2⟩ := pullback_jet (b := 1 / 2) (p := fun t => 8 * t * (1 + t) / (1 + 3 * t) ^ 2)
    (pd := fun t => 8 * (1 - t) / (1 + 3 * t) ^ 3) (A := fun t => t ^ 2) (Ad := fun t => 2 * t)
    (R := fun t => 1 + 3 * t) (Rd := fun _ => 3) (u := ss) ⟨h0, by linarith⟩ deg2_pos abs_gam
    abs_ss2 one_add_3ss_pos (hd_p2 one_add_3ss_pos.ne') (hd_sq ss) (hd_lin 1 3 ss)
  obtain ⟨J3, J4⟩ := pullback_jet (b := 1 / 50) (p := fun t => t ^ 2) (pd := fun t => 2 * t)
    (A := fun t => -8 * t * (1 - t) / (1 - 3 * t) ^ 2)
    (Ad := fun t => -8 * (1 + t) / (1 - 3 * t) ^ 3) (R := fun t => 1 / (1 - 3 * t))
    (Rd := fun t => 3 / (1 - 3 * t) ^ 2) (u := ss) ⟨h0, h1⟩ deg2_neg abs_ss2 abs_x0
    (div_pos one_pos one_sub_3ss_pos) (hd_sq ss) (hd_A2m one_sub_3ss_pos.ne')
    (hd_R2m one_sub_3ss_pos.ne')
  have hp5 : |p5 ww| < 1 := by rw [P5_id]; rw [abs_lt]; constructor <;> nlinarith
  have hA5 : |A5 ww| < 1 := by rw [A5_id]; exact abs_gam
  have hR5 : 0 < R5 ww := by unfold R5; have := q6w; have := q30w; positivity
  obtain ⟨J5, J6⟩ := pullback_jet (b := 1) (p := p5) (pd := p5d) (A := A5) (Ad := A5d) (R := R5)
    (Rd := R5d) (u := ww) ⟨hw0, hw1⟩ deg5 hp5 hA5 hR5 (hd_p5 q8w.ne' q30w.ne')
    (hd_A5 q6w.ne' q8w.ne') (hd_R5 q6w.ne')
  beta_reduce at J1 J2 J3 J4
  rw [A5_id, P5_id] at J5 J6
  -- Legendre's relation at `ss²`
  have hL := legendre_relation (x := ss ^ 2) (by positivity) (by nlinarith)
  rw [(F_hasDerivAt abs_ss2).deriv,
    (F_hasDerivAt (show |1 - ss ^ 2| < 1 by rw [abs_lt]; constructor <;> nlinarith)).deriv] at hL
  -- Clausen's relation at `x₀`
  have hx0 := X0_eq
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  obtain ⟨C1, C2⟩ := clausen_jet (x := -8 * ss * (1 - ss) / (1 - 3 * ss) ^ 2)
    (by
      rw [hx0]
      have h15 : 7 / 5 < √2 := by nlinarith
      have hr2 : rr ^ 2 < 4.24 := by nlinarith [hb.1, hb.2]
      linarith) (by
      rw [hx0]
      have hr2 : 4.2 < rr ^ 2 := by nlinarith [hb.1, hb.2]
      linarith)
  have hZ : 4 * (-8 * ss * (1 - ss) / (1 - 3 * ss) ^ 2) * (1 - (-8 * ss * (1 - ss) / (1 - 3 * ss) ^ 2))
      = -1 / 4 := by
    rw [hx0]; linear_combination (-1 / 4) * rr4
  rw [hZ] at C1 C2
  -- the square roots
  have hσp := Real.sqrt_pos.2 one_add_3ss_pos
  have hσm := Real.sqrt_pos.2 (div_pos one_pos one_sub_3ss_pos)
  have hσ5 := Real.sqrt_pos.2 hR5
  have hQ : 0 < √2 := by positivity
  have hV : 0 < 2 * rr ^ 2 - 4 := by nlinarith
  have s4 : √2 * √(1 + 3 * ss) * √(R5 ww) = 2 * rr ^ 2 - 4 := by
    have e : (√2 * √(1 + 3 * ss) * √(R5 ww)) ^ 2 = (2 * rr ^ 2 - 4) ^ 2 := by
      rw [mul_pow, mul_pow, hs2, Real.sq_sqrt one_add_3ss_pos.le, Real.sq_sqrt hR5.le]
      linear_combination 2 * R10_id - 4 * rr4
    exact (pow_left_inj₀ (mul_pos (mul_pos hQ hσp) hσ5).le hV.le two_ne_zero).1 e
  have hPDP : 0 < 8 * (1 - ss) / (1 + 3 * ss) ^ 3 := by
    apply div_pos (by linarith) (by positivity)
  have hADM : -8 * (1 + ss) / (1 - 3 * ss) ^ 3 < 0 := by
    apply div_neg_of_neg_of_pos (by linarith) (pow_pos one_sub_3ss_pos 3)
  have hPD5 : 0 < p5d ww := by
    unfold p5d; have := q8w; have := q30w; positivity
  exact final_alg (S := ss) (V := 2 * rr ^ 2 - 4) hσp.ne' hσm.ne' hσ5.ne' hQ.ne' Real.pi_pos.ne'
    hPDP.ne' hADM.ne hPD5.ne' (div_pos one_pos one_sub_3ss_pos).ne' hR5.ne' one_add_3ss_pos.ne'
    hV.ne' J1 J2 J3 J4 J5 J6 hL C1 C2 (Real.sq_sqrt one_add_3ss_pos.le)
    (Real.sq_sqrt (div_pos one_pos one_sub_3ss_pos).le) (Real.sq_sqrt hR5.le) s4
    (by rw [hx0]; ring) (by linear_combination 4 * rr4) e1_id I1_id I2_id

/-- **Ramanujan's series** `Σ (20k+3) C(4k,2k) C(2k,k)² / (-1024)^k = 8/π`. -/
lemma ramanujan_20 : HasSum (fun k : ℕ => (20 * (k : ℝ) + 3) * (((4 * k).choose (2 * k) : ℝ) *
    ((2 * k).choose k : ℝ) ^ 2) / (-1024 : ℝ) ^ k) (8 / Real.pi) := by
  have hs := hasSum_weighted (x := -1 / 4) (by norm_num [abs_of_neg]) 3 20
  rw [main_value] at hs
  have hfe : (fun k : ℕ => (20 * (k : ℝ) + 3) * (((4 * k).choose (2 * k) : ℝ) *
      ((2 * k).choose k : ℝ) ^ 2) / (-1024 : ℝ) ^ k) =
      (fun n : ℕ => (3 + 20 * (n : ℝ)) * c n * (-1 / 4) ^ n) := funext term_eq
  rw [hfe]
  exact hs

end A329073.Ram
end
end

theorem OMA.solution : OMA.R_oeis_a329073_R1_H3_R1.H1 := A329073.Ram.ramanujan_20
