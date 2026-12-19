import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1_H2_R1

/-!
Adapted from Ibrahim Amin Nicola Shnoudi, AlmostPerfect/TwoPrime.lean and
AlmostPerfect/Bridge.lean, accompanying the October 2026 report
On the Almost Perfect Number Conjecture.
Source archive: https://doi.org/10.5281/zenodo.23674909
Copyright 2026 Ibrahim Amin Nicola Shnoudi. Licensed CC BY 4.0:
https://creativecommons.org/licenses/by/4.0/
Changes: combined the two source modules, ported tactics to the pinned
Mathlib version, and added the final bridge to the canonical target.
The original mathematical result and formal proof are credited to Shnoudi.
-/

/-!
# Two distinct prime factors: the integer core of Theorem 6.3 for `N = 2^k`

All statements are over `ℤ`. The hypotheses encode a counterexample `b = p^α r^β`:
`N = 2^k`, `q = N - 1`, `x = p^(2α)`, `y = r^(2β)`, `Sp = σ(p^(2α))`, `Sr = σ(r^(2β))` given
through `(p-1) Sp = p x - 1`, `(r-1) Sr = r y - 1`, and the central equation
`q Sp Sr = N x y - 1`. The only property of `r` used beyond oddness is that it is not a
product of two integers `> 1` (`hrirr`).
-/

namespace AlmostPerfect

/-- Hypotheses of the two-prime case, in pure integer form. -/
structure TwoPrimeHyp (k α β : ℕ) (p r Sp Sr : ℤ) : Prop where
  hk : 1 ≤ k
  hα : 1 ≤ α
  hβ : 1 ≤ β
  hp3 : 3 ≤ p
  hpodd : Odd p
  hrodd : Odd r
  hpr : p < r
  hrirr : ∀ a b : ℤ, 1 < a → 1 < b → a * b ≠ r
  hSp : (p - 1) * Sp = p * p ^ (2 * α) - 1
  hSr : (r - 1) * Sr = r * r ^ (2 * β) - 1
  hEq : ((2 : ℤ) ^ k - 1) * Sp * Sr = (2 : ℤ) ^ k * p ^ (2 * α) * r ^ (2 * β) - 1

/-! ### Exponents one: the quadratic identity -/

/-- The key identity: with `w = p + r - 1`, `A = C(N+1) + 3(N-1)`, `c₀ = C² - 3(N-1) - 1`,
the central equation for `b = p r` is equivalent to `w (A - w) = c₀`. -/
theorem thm18_key (N p r : ℤ)
    (hE : (N - 1) * (1 + p + p ^ 2) * (1 + r + r ^ 2) = N * p ^ 2 * r ^ 2 - 1) :
    let C := N * (p + r - 1) - p * r
    (p + r - 1) * ((C * (N + 1) + 3 * (N - 1)) - (p + r - 1)) = C ^ 2 - 3 * (N - 1) - 1 := by
  intro C
  simp only [C]
  linear_combination hE

/-- A square is never `2 mod 4`; stated as: `C² ≠ 4m - 2`. -/
theorem sq_ne_four_mul_sub_two (C m : ℤ) : C ^ 2 ≠ 4 * m - 2 := by
  intro h
  rcases Int.even_or_odd C with ⟨t, ht⟩ | ⟨t, ht⟩
  · subst ht
    have h' : 4 * (t * t) = 4 * m - 2 := by linear_combination h
    generalize t * t = s at h'
    omega
  · subst ht
    have h' : 4 * (t * t + t) + 1 = 4 * m - 2 := by linear_combination h
    generalize t * t + t = s at h'
    omega
theorem thm18_core (N p r C : ℤ) (hN : 4 ∣ N) (hN4 : 4 ≤ N)
    (hC1 : 1 ≤ C) (hCN : C ≤ N - 1)
    (hw : 0 < p + r - 1)
    (hdef : C = N * (p + r - 1) - p * r)
    (hE : (N - 1) * (1 + p + p ^ 2) * (1 + r + r ^ 2) = N * p ^ 2 * r ^ 2 - 1) :
    False := by
  have key := thm18_key N p r hE
  simp only at key
  rw [← hdef] at key
  -- abbreviations
  set w := p + r - 1 with hwdef
  set A := C * (N + 1) + 3 * (N - 1) with hAdef
  set c0 := C ^ 2 - 3 * (N - 1) - 1 with hc0def
  have hA : 3 * (N - 1) < A := by
    have : 0 < C * (N + 1) := by positivity
    linarith
  rcases lt_trichotomy c0 0 with hneg | hzero | hpos
  · -- c0 < 0 : then w > A, so -c0 = w (w - A) ≥ w > A > 3(N-1) ≥ -c0
    have hlt : A - w < 0 := by
      by_contra hc
      push_neg at hc
      have : 0 ≤ w * (A - w) := mul_nonneg hw.le hc
      linarith
    have h1 : w ≤ w * (w - A) := by
      have : 1 ≤ w - A := by linarith
      nlinarith
    have h2 : -c0 ≤ 3 * (N - 1) := by
      have : 1 ≤ C ^ 2 := by nlinarith
      linarith
    nlinarith
  · -- c0 = 0 : C² = 3N - 2 with 4 ∣ N, impossible mod 4
    obtain ⟨m, hm⟩ := hN
    apply sq_ne_four_mul_sub_two C (3 * m)
    rw [hc0def] at hzero
    subst hm
    linarith
  · -- c0 > 0 : 0 < w < A, so w (A - w) ≥ A - 1, giving C (C - N - 1) ≥ 6(N - 1) > 0
    have hgt : 0 < A - w := by
      by_contra hc
      push_neg at hc
      have : w * (A - w) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw.le hc
      linarith
    have hprod : A - 1 ≤ w * (A - w) := by nlinarith
    have hcC : C * (C - N - 1) < 0 := by nlinarith
    nlinarith
variable {k α β : ℕ} {p r Sp Sr : ℤ}

section basic
variable (h : TwoPrimeHyp k α β p r Sp Sr)
include h

lemma N_ge_two : (2 : ℤ) ≤ 2 ^ k := by
  calc (2 : ℤ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) h.hk

lemma N_even : Even ((2 : ℤ) ^ k) := by
  obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := h.hk; omega⟩
  exact ⟨2 ^ j, by rw [hj, pow_succ]; ring⟩

lemma x_ge : p ^ 2 ≤ p ^ (2 * α) :=
  pow_le_pow_right₀ (by linarith [h.hp3]) (by have := h.hα; omega)

lemma y_ge : r ^ 2 ≤ r ^ (2 * β) :=
  pow_le_pow_right₀ (by linarith [h.hp3, h.hpr]) (by have := h.hβ; omega)

/-- `p Sp > (p+1) x`. -/
lemma pSp_gt : (p + 1) * p ^ (2 * α) < p * Sp := by
  have hx := x_ge h
  have hp := h.hp3
  by_contra hc
  push_neg at hc
  have h1 : (p - 1) * (p * Sp) ≤ (p - 1) * ((p + 1) * p ^ (2 * α)) :=
      mul_le_mul_of_nonneg_left hc (by linarith)
  have h2 : (p - 1) * (p * Sp) = (p - 1) * ((p + 1) * p ^ (2 * α)) + (p ^ (2 * α) - p) := by
    linear_combination p * h.hSp
  nlinarith

lemma rSr_gt : (r + 1) * r ^ (2 * β) < r * Sr := by
  have hy := y_ge h
  have hr : 3 < r := by linarith [h.hp3, h.hpr]
  by_contra hc
  push_neg at hc
  have h1 : (r - 1) * (r * Sr) ≤ (r - 1) * ((r + 1) * r ^ (2 * β)) :=
      mul_le_mul_of_nonneg_left hc (by linarith)
  have h2 : (r - 1) * (r * Sr) = (r - 1) * ((r + 1) * r ^ (2 * β)) + (r ^ (2 * β) - r) := by
    linear_combination r * h.hSr
  nlinarith

lemma Sp_pos : 0 < Sp := by
  have := pSp_gt h; have := x_ge h; have := h.hp3
  nlinarith

lemma Sr_pos : 0 < Sr := by
  have := rSr_gt h; have := y_ge h; have := h.hp3; have := h.hpr
  nlinarith

/-- Lemma 3.5 (i) for two primes, integer form: `q (p + r + 1) < p r`. -/
lemma lemma9i : ((2 : ℤ) ^ k - 1) * (p + r + 1) < p * r := by
  set N : ℤ := 2 ^ k with hN
  set x := p ^ (2 * α)
  set y := r ^ (2 * β)
  have hN2 : 2 ≤ N := N_ge_two h
  have hp := h.hp3; have hpr := h.hpr
  have hx : p ^ 2 ≤ x := x_ge h
  have hy : r ^ 2 ≤ y := y_ge h
  have hxpos : 0 < x := by nlinarith
  have hypos : 0 < y := by nlinarith
  have h1 : (p + 1) * x * ((r + 1) * y) < p * Sp * (r * Sr) :=
      mul_lt_mul'' (pSp_gt h) (rSr_gt h) (mul_nonneg (by linarith) hxpos.le)
      (mul_nonneg (by linarith) hypos.le)
  have hq : 0 < N - 1 := by linarith
  have h2 : (N - 1) * ((p + 1) * x * ((r + 1) * y)) < (N - 1) * (p * Sp * (r * Sr)) :=
      mul_lt_mul_of_pos_left h1 hq
  have h3 : (N - 1) * (p * Sp * (r * Sr)) = p * r * (N * x * y - 1) := by
    linear_combination p * r * h.hEq
  have hpr0 : 0 < p * r := mul_pos (by linarith) (by linarith)
  have h4 : ((N - 1) * ((p + 1) * (r + 1))) * (x * y) < (p * r * N) * (x * y) := by
    nlinarith
  have h5 := lt_of_mul_lt_mul_right h4 (by positivity)
  nlinarith

lemma p_gt_q : (2 : ℤ) ^ k - 1 < p := by
  have h9 := lemma9i h
  have hp := h.hp3; have hpr := h.hpr
  by_contra hc
  push_neg at hc
  nlinarith

lemma p_ge_N_add_one : (2 : ℤ) ^ k + 1 ≤ p := by
  have h1 := p_gt_q h
  obtain ⟨j, hj⟩ := N_even h
  obtain ⟨t, ht⟩ := h.hpodd
  omega

/-- The base inequality behind Lemma 3.5 (ii): `(p-1)(r-1)(N x y - 1) < q p r x y`. -/
lemma base_ii : (p - 1) * (r - 1) * ((2 : ℤ) ^ k * p ^ (2 * α) * r ^ (2 * β) - 1)
    < ((2 : ℤ) ^ k - 1) * (p * r * (p ^ (2 * α) * r ^ (2 * β))) := by
  set N : ℤ := 2 ^ k
  set x := p ^ (2 * α)
  set y := r ^ (2 * β)
  have hN2 : 2 ≤ N := N_ge_two h
  have hp := h.hp3; have hpr := h.hpr
  have hSpl : (p - 1) * Sp < p * x := by linarith [h.hSp]
  have hSrl : (r - 1) * Sr < r * y := by linarith [h.hSr]
  have hSp0 := Sp_pos h; have hSr0 := Sr_pos h
  have h1 : (p - 1) * Sp * ((r - 1) * Sr) < p * x * (r * y) :=
      mul_lt_mul'' hSpl hSrl (by nlinarith) (by nlinarith)
  have hq : 0 < N - 1 := by linarith
  have h2 := mul_lt_mul_of_pos_left h1 hq
  have h3 : (N - 1) * ((p - 1) * Sp * ((r - 1) * Sr)) = (p - 1) * (r - 1) * (N * x * y - 1) := by
    linear_combination (p - 1) * (r - 1) * h.hEq
  nlinarith

/-- `x y > N²`. -/
lemma xy_gt_NN : ((2 : ℤ) ^ k) ^ 2 < p ^ (2 * α) * r ^ (2 * β) := by
  have hpN := p_ge_N_add_one h
  have hx := x_ge h; have hy := y_ge h
  have hp := h.hp3; have hpr := h.hpr
  have hN2 := N_ge_two h
  have hx' : (2 : ℤ) ^ k < p ^ (2 * α) := by nlinarith
  have hy' : (2 : ℤ) ^ k < r ^ (2 * β) := by nlinarith
  have := mul_lt_mul'' hx' hy' (by linarith) (by linarith)
  nlinarith

/-- Lemma 3.5 (ii) for two primes, integer form: `(N²+N+1)(p-1)(r-1) < N² p r`. -/
lemma lemma9ii : (((2 : ℤ) ^ k) ^ 2 + 2 ^ k + 1) * ((p - 1) * (r - 1))
    < ((2 : ℤ) ^ k) ^ 2 * (p * r) := by
  have hb := base_ii h
  have hZ := xy_gt_NN h
  set N : ℤ := 2 ^ k
  set Z := p ^ (2 * α) * r ^ (2 * β) with hZdef
  have hN2 : 2 ≤ N := N_ge_two h
  have hp := h.hp3; have hpr := h.hpr
  set P := (p - 1) * (r - 1) with hPdef
  have hP : 0 < P := mul_pos (by linarith) (by linarith)
  have hb' : P * (N * Z - 1) < (N - 1) * (p * r * Z) := by
    have : (p - 1) * (r - 1) * (N * (p ^ (2 * α)) * r ^ (2 * β) - 1) = P * (N * Z - 1) := by
      simp only [hPdef, hZdef]; ring
    rw [← this]; convert hb using 2
  by_contra hc
  push_neg at hc
  have hZpos : 0 ≤ (N - 1) * Z := by nlinarith
  have m1 := mul_le_mul_of_nonneg_left hc hZpos
  have m2 := mul_lt_mul_of_pos_left hb' (by positivity : (0 : ℤ) < N ^ 2)
  have m3 : 0 < P * (Z - N ^ 2) := mul_pos hP (by linarith)
  nlinarith

/-- `k ≥ 2`: for `k = 1` the sandwich inequalities are incompatible. -/
lemma k_ge_two : 2 ≤ k := by
  by_contra hc
  have hk1 : k = 1 := by have := h.hk; omega
  have hb := base_ii h
  have hZ := xy_gt_NN h
  rw [hk1] at hb hZ
  norm_num at hb hZ
  set Z := p ^ (2 * α) * r ^ (2 * β) with hZdef
  have hp := h.hp3; have hpr := h.hpr
  have hr5 : 5 ≤ r := by
    obtain ⟨t, ht⟩ := h.hrodd; obtain ⟨u, hu⟩ := h.hpodd; omega
  have hx := x_ge h; have hy := y_ge h
  have hZ2 : p * r ≤ Z := by
    have := mul_le_mul hx hy (by positivity) (by positivity)
    nlinarith
  have key : 0 ≤ (2 * ((p - 1) * (r - 1)) - p * r - 1) * Z := by
    apply mul_nonneg _ (by nlinarith); nlinarith
  have hb' : (p - 1) * (r - 1) * (2 * Z - 1) < p * r * Z := by
    have e : (p - 1) * (r - 1) * (2 * (p ^ (2 * α) * r ^ (2 * β)) - 1) =
        (p - 1) * (r - 1) * (2 * Z - 1) := by rw [hZdef]
    nlinarith
  nlinarith

/-- Consequence of the sandwich: `r ≤ N p`. -/
lemma r_le_Np : r ≤ (2 : ℤ) ^ k * p := by
  have h9 := lemma9ii h
  have hpN := p_ge_N_add_one h
  set N : ℤ := 2 ^ k
  have hN2 : 2 ≤ N := N_ge_two h
  have hp := h.hp3; have hpr := h.hpr
  set D' := (N + 1) * p - N ^ 2 - N - 1 with hD'
  have hD'N : N ≤ D' := by nlinarith
  by_contra hc
  push_neg at hc
  have h1 : 0 ≤ (r - 1 - N * p) * D' := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ N * p * (D' - N) := mul_nonneg (by positivity) (by linarith)
  nlinarith

/-! ### The multilinear form for two primes -/

/-- Multilinear form: `C x y - q p x - q r y + K = 0`. -/
lemma thm14_identity :
    ((2 : ℤ) ^ k * (p + r - 1) - p * r) * p ^ (2 * α) * r ^ (2 * β)
    - ((2 : ℤ) ^ k - 1) * p * p ^ (2 * α) - ((2 : ℤ) ^ k - 1) * r * r ^ (2 * β)
    + (((2 : ℤ) ^ k - 1) + (p - 1) * (r - 1)) = 0 := by
  linear_combination (p - 1) * (r - 1) * h.hEq
      - ((2 : ℤ) ^ k - 1) * (p * p ^ (2 * α) - 1) * h.hSr
      - ((2 : ℤ) ^ k - 1) * (r - 1) * Sr * h.hSp

/-- Positivity: `C ≥ 1`. -/
lemma C_pos : 1 ≤ (2 : ℤ) ^ k * (p + r - 1) - p * r := by
  have hid := thm14_identity h
  have hq := p_gt_q h
  set N : ℤ := 2 ^ k
  set x := p ^ (2 * α)
  set y := r ^ (2 * β)
  set C := N * (p + r - 1) - p * r
  have hN2 : 2 ≤ N := N_ge_two h
  have hp := h.hp3; have hpr := h.hpr
  have hx : p ^ 2 ≤ x := x_ge h
  have hy : r ^ 2 ≤ y := y_ge h
  have hxpos : 0 < x := by nlinarith
  have hypos : 0 < y := by nlinarith
  have h1 : r * r ^ 2 ≤ (N - 1) * r * y := by
    have : r ^ 2 ≤ (N - 1) * y := by nlinarith
    nlinarith
  have h2 : (N - 1) + (p - 1) * (r - 1) < r * r ^ 2 := by nlinarith
  have h3 : 0 < (N - 1) * p * x := by
    have : 0 < N - 1 := by linarith
    positivity
  have hC : 0 < C * (x * y) := by nlinarith
  have := pos_of_mul_pos_left hC (by positivity)
  omega

/-- Positivity, auxiliary step: `q p² ≥ r + p`. -/
lemma qpp_ge : r + p ≤ ((2 : ℤ) ^ k - 1) * p ^ 2 := by
  have hpN := p_ge_N_add_one h
  have hr := r_le_Np h
  set N : ℤ := 2 ^ k
  have hN2 : 2 ≤ N := N_ge_two h
  have hp := h.hp3
  nlinarith

/-- Consequences of the multilinear form: `M := q p x - K > 0`, `D := C x - q r > 0`, and `y D = M`. -/
lemma thm14_DM :
    0 < ((2 : ℤ) ^ k - 1) * p * p ^ (2 * α) - (((2 : ℤ) ^ k - 1) + (p - 1) * (r - 1)) ∧
    0 < ((2 : ℤ) ^ k * (p + r - 1) - p * r) * p ^ (2 * α) - ((2 : ℤ) ^ k - 1) * r ∧
    r ^ (2 * β) * (((2 : ℤ) ^ k * (p + r - 1) - p * r) * p ^ (2 * α) - ((2 : ℤ) ^ k - 1) * r)
    = ((2 : ℤ) ^ k - 1) * p * p ^ (2 * α) - (((2 : ℤ) ^ k - 1) + (p - 1) * (r - 1)) := by
  have hid := thm14_identity h
  have hq := p_gt_q h
  have h3 := qpp_ge h
  set N : ℤ := 2 ^ k
  set x := p ^ (2 * α)
  set y := r ^ (2 * β)
  set C := N * (p + r - 1) - p * r
  have hN2 : 2 ≤ N := N_ge_two h
  have hp := h.hp3; have hpr := h.hpr
  have hx : p ^ 2 ≤ x := x_ge h
  have hy : r ^ 2 ≤ y := y_ge h
  have hypos : 0 < y := by nlinarith
  have hyD : y * (C * x - (N - 1) * r) = (N - 1) * p * x - ((N - 1) + (p - 1) * (r - 1)) := by
    linear_combination hid
  have hM : 0 < (N - 1) * p * x - ((N - 1) + (p - 1) * (r - 1)) := by
    have e1 : (N - 1) * p * p ^ 2 ≤ (N - 1) * p * x := by
      apply mul_le_mul_of_nonneg_left hx; nlinarith
    have e2 : p * (r + p) ≤ p * ((N - 1) * p ^ 2) := mul_le_mul_of_nonneg_left h3 (by linarith)
    nlinarith
  refine ⟨hM, ?_, hyD⟩
  rw [← hyD] at hM
  exact pos_of_mul_pos_right hM hypos.le

/-- Auxiliary bound: `x (C r² - q p) < q r³`. -/
lemma thm16c :
    p ^ (2 * α) * (((2 : ℤ) ^ k * (p + r - 1) - p * r) * r ^ 2 - ((2 : ℤ) ^ k - 1) * p)
    < ((2 : ℤ) ^ k - 1) * r ^ 3 := by
  obtain ⟨hM, hD, hyD⟩ := thm14_DM h
  set N : ℤ := 2 ^ k
  set x := p ^ (2 * α)
  set y := r ^ (2 * β)
  set C := N * (p + r - 1) - p * r
  have hN2 : 2 ≤ N := N_ge_two h
  have hp := h.hp3; have hpr := h.hpr
  have hy : r ^ 2 ≤ y := y_ge h
  have h1 : r ^ 2 * (C * x - (N - 1) * r) ≤ y * (C * x - (N - 1) * r) :=
      mul_le_mul_of_nonneg_right hy hD.le
  have h2 : 0 < (N - 1) + (p - 1) * (r - 1) := by nlinarith
  nlinarith

/-- `r < p²` (from the multilinear form with `δ ≥ 1`). -/
lemma r_lt_pp : r < p ^ 2 := by
  have hC := C_pos h
  have hpN := p_ge_N_add_one h
  set N : ℤ := 2 ^ k
  have hN2 : 2 ≤ N := N_ge_two h
  have hp := h.hp3; have hpr := h.hpr
  have e : N * (p + r - 1) - p * r = N * (p - 1) - (p - N) * r := by ring
  rw [e] at hC
  have : r ≤ (p - N) * r := by nlinarith
  nlinarith

/-! ### The case `p = N + 1` is impossible -/

end basic

lemma dvd_succ_pow_sub_one (N : ℤ) (n : ℕ) : N ∣ (N + 1) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨(N + 1) * t + 1, by rw [pow_succ]; linear_combination (N + 1) * ht⟩
section basic2
variable (h : TwoPrimeHyp k α β p r Sp Sr)
include h

lemma thm15 (hpN : p = (2 : ℤ) ^ k + 1) : False := by
  have hk2 := k_ge_two h
  obtain ⟨hM, hD, hyD⟩ := thm14_DM h
  have hC1 := C_pos h
  have hxdvd : (2 : ℤ) ^ k ∣ p ^ (2 * α) - 1 := by
    have := dvd_succ_pow_sub_one ((2 : ℤ) ^ k) (2 * α)
    rw [← hpN] at this
    exact this
  set N : ℤ := 2 ^ k with hNdef
  have hN4 : 4 ≤ N := by
    calc (4 : ℤ) = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk2
  set x := p ^ (2 * α) with hxdef
  set y := r ^ (2 * β) with hydef
  have hp := h.hp3; have hpr := h.hpr
  have hx : p ^ 2 ≤ x := x_ge h
  have hy : r ^ 2 ≤ y := y_ge h
  subst hpN
  set C := N * (N + 1 + r - 1) - (N + 1) * r with hCdef
  have hC : C = N ^ 2 - r := by rw [hCdef]; ring
  -- N ∣ D
  have hND : N ∣ C * x - (N - 1) * r := by
    obtain ⟨t, ht⟩ := hxdvd
    refine ⟨N * x - r * t - r, ?_⟩
    rw [hC]; linear_combination (-r) * ht
  have hDN : N ≤ C * x - (N - 1) * r := Int.le_of_dvd hD hND
  set D := C * x - (N - 1) * r with hDdef
  set M := (N - 1) * (N + 1) * x - ((N - 1) + (N + 1 - 1) * (r - 1)) with hMdef
  have hMlt : M < (N ^ 2 - 1) * x := by
    have : 0 < (N - 1) + (N + 1 - 1) * (r - 1) := by nlinarith
    rw [hMdef]; nlinarith
  have hypos : 0 < y := by nlinarith
  -- (2) r² < N x
  have h2 : r ^ 2 < N * x := by
    have a1 : N * y ≤ D * y := mul_le_mul_of_nonneg_right hDN hypos.le
    have a2 : D * y = M := by rw [mul_comm]; exact hyD
    have a3 : N * y < N * (N * x) := by nlinarith
    have a4 : y < N * x := lt_of_mul_lt_mul_left a3 (by linarith)
    linarith
    -- (3) (C - 1) x < q r
  have hrN : N + 2 ≤ r := by linarith
  have h3 : (C - 1) * x < (N - 1) * r := by
    have a1 : r ^ 2 * D ≤ y * D := mul_le_mul_of_nonneg_right hy hD.le
    have a2 : N ^ 2 * D ≤ r ^ 2 * D := by
      apply mul_le_mul_of_nonneg_right _ hD.le; nlinarith
    have a3 : D < x := by nlinarith
    rw [hDdef] at a3; linarith
    -- (4) C ≠ 1
  have hC2 : 2 ≤ C := by
    by_contra hc
    have hc1 : C = 1 := by omega
    apply h.hrirr (N - 1) (N + 1) (by linarith) (by linarith)
    rw [hC] at hc1; linarith
    -- (5) (C - 1) r < N q
  have h5 : (C - 1) * r < N * (N - 1) := by
    have b1 : (C - 1) * r ^ 2 < (C - 1) * (N * x) := mul_lt_mul_of_pos_left h2 (by linarith)
    have b2 : N * ((C - 1) * x) < N * ((N - 1) * r) := mul_lt_mul_of_pos_left h3 (by linarith)
    have b3 : r * ((C - 1) * r) < r * (N * (N - 1)) := by nlinarith
    exact lt_of_mul_lt_mul_left b3 (by linarith)
    -- (6) contradiction
  have hCu : C ≤ N ^ 2 - N - 2 := by rw [hC]; linarith
  have u : 0 ≤ (C - 2) * (N ^ 2 - N - 2 - C) := mul_nonneg (by linarith) (by linarith)
  have hr : r = N ^ 2 - C := by rw [hC]; ring
  rw [hr] at h5
  nlinarith

/-! ### Reduction to `α = β = 1` (Theorem 6.1) -/

lemma thm17 (hpN : p ≠ (2 : ℤ) ^ k + 1) : α = 1 ∧ β = 1 := by
  have hp1 := p_ge_N_add_one h
  have hC1 := C_pos h
  have h16 := thm16c h
  obtain ⟨hM, hD, hyD⟩ := thm14_DM h
  have hrpp := r_lt_pp h
  have hq := p_gt_q h
  have hp3N : (2 : ℤ) ^ k + 3 ≤ p := by
    obtain ⟨j, hj⟩ := N_even h
    obtain ⟨t, ht⟩ := h.hpodd
    omega
  set N : ℤ := 2 ^ k with hNdef
  have hN2 : 2 ≤ N := N_ge_two h
  have hp := h.hp3; have hpr := h.hpr
  set x := p ^ (2 * α) with hxdef
  set y := r ^ (2 * β) with hydef
  set C := N * (p + r - 1) - p * r with hCdef
  have hx : p ^ 2 ≤ x := x_ge h
  have hy : r ^ 2 ≤ y := y_ge h
  have hrpos : 0 < r := by linarith
  -- 3 r < N p
  have h3r : 3 * r < N * p := by
    have e : C = N * (p - 1) - (p - N) * r := by rw [hCdef]; ring
    have : 3 * r ≤ (p - N) * r := by nlinarith
    linarith
  have hqp : (N - 1) * p < r ^ 2 := by nlinarith
  have hx0 : 0 ≤ x := by nlinarith
  have hNp : N < p := by linarith
  have hα1 : α = 1 := by
    by_contra hα
    have hα2 : 2 ≤ α := by have := h.hα; omega
    have hx4 : p ^ 4 ≤ x := pow_le_pow_right₀ (by linarith) (by omega)
    rcases eq_or_lt_of_le hC1 with hCeq | hCgt
    · -- C = 1
      have he : (p - N) * (r - N) = N ^ 2 - N - 1 := by
        have : C = N ^ 2 - N - (p - N) * (r - N) := by rw [hCdef]; ring
        linarith
      have hee : N ≤ r - N := by
        by_contra hc; push_neg at hc
        have c1 : (p - N) * (r - N) < (r - N) * (r - N) :=
            mul_lt_mul_of_pos_right (by linarith) (by linarith)
        have c2 : (r - N) * (r - N) ≤ (N - 1) * (N - 1) :=
            mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
        nlinarith [c1, c2, he, hN2]
      have hrq : r * (N + 1) ≤ 1 * r ^ 2 - (N - 1) * p := by
        have c1 : r * (N + 1) ≤ r * (r - N + 1) := mul_le_mul_of_nonneg_left (by linarith) hrpos.le
        have c2 : (N - 1) * p ≤ (N - 1) * r := mul_le_mul_of_nonneg_left hpr.le (by linarith)
        have e : r * (r - N + 1) = r ^ 2 - (N - 1) * r := by ring
        linarith
      have hlt : x * (r * (N + 1)) < (N - 1) * r ^ 3 := by
        rw [← hCeq] at h16
        have := mul_le_mul_of_nonneg_left hrq hx0
        linarith
      have hxr : x < r ^ 2 := by
        have c1 : r * ((N + 1) * x) < r * ((N + 1) * r ^ 2) := by
          have e1 : r * ((N + 1) * x) = x * (r * (N + 1)) := by ring
          have e2 : r * ((N + 1) * r ^ 2) = (N - 1) * r ^ 3 + 2 * r ^ 3 := by ring
          have : 0 < r ^ 3 := by positivity
          linarith
        have c2 := lt_of_mul_lt_mul_left c1 hrpos.le
        have c3 : (N + 1) * x < (N + 1) * r ^ 2 := c2
        exact lt_of_mul_lt_mul_left c3 (by linarith)
      have : r ^ 2 < p ^ 4 := by
        have := pow_lt_pow_left₀ hrpp hrpos.le (by norm_num : (2 : ℕ) ≠ 0)
        rw [← pow_mul] at this; exact this
      linarith
    · -- C ≥ 2
      have hC2 : 2 ≤ C := by omega
      have a : x * ((C - 1) * r ^ 2) < (N - 1) * r ^ 3 := by
        have c1 : (C - 1) * r ^ 2 ≤ C * r ^ 2 - (N - 1) * p := by linarith
        have := mul_le_mul_of_nonneg_left c1 hx0
        linarith
      have hxr : x * (C - 1) < (N - 1) * r := by
        have e1 : r ^ 2 * (x * (C - 1)) = x * ((C - 1) * r ^ 2) := by ring
        have e2 : r ^ 2 * ((N - 1) * r) = (N - 1) * r ^ 3 := by ring
        have : r ^ 2 * (x * (C - 1)) < r ^ 2 * ((N - 1) * r) := by rw [e1, e2]; exact a
        exact lt_of_mul_lt_mul_left this (by positivity)
      have hxNr : x < N * r := by
        have := le_mul_of_one_le_right hx0 (by linarith : (1 : ℤ) ≤ C - 1)
        linarith
      have c1 : N * (3 * r) < N * (N * p) := mul_lt_mul_of_pos_left h3r (by linarith)
      have c2 : N * N < p * p := mul_lt_mul'' hNp hNp (by linarith) (by linarith)
      have c3 : N * N * p < p * p * p := mul_lt_mul_of_pos_right c2 (by linarith)
      have c4 : p ^ 3 ≤ p ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have e : p ^ 3 = p * p * p := by ring
      linarith
  refine ⟨hα1, ?_⟩
  by_contra hβ
  have hβ2 : 2 ≤ β := by have := h.hβ; omega
  have hy4 : r ^ 4 ≤ y := pow_le_pow_right₀ (by linarith) (by omega)
  have hxp : x = p ^ 2 := by rw [hxdef, hα1]
  have hK : 0 < (N - 1) + (p - 1) * (r - 1) := by nlinarith
  have hy0 : 0 ≤ y := by nlinarith
  have hD1 : (1 : ℤ) ≤ C * x - (N - 1) * r := by
    have := Int.lt_iff_add_one_le.mp hD; linarith
  have hyM : y ≤ y * (C * x - (N - 1) * r) := le_mul_of_one_le_right hy0 hD1
  have hp4 : (N - 1) * p * x < p ^ 4 := by
    rw [hxp]
    have c : (N - 1) * (p * p ^ 2) < p * (p * p ^ 2) :=
        mul_lt_mul_of_pos_right (by linarith) (by positivity)
    have e1 : (N - 1) * p * p ^ 2 = (N - 1) * (p * p ^ 2) := by ring
    have e2 : p ^ 4 = p * (p * p ^ 2) := by ring
    linarith
  have hpr4 : p ^ 4 < r ^ 4 := pow_lt_pow_left₀ hpr (by linarith) (by norm_num)
  linarith

/-! ### Exponents one (Theorem 6.2 for `N = 2^k`) -/


lemma thm18 (hα1 : α = 1) (hβ1 : β = 1) : False := by
  have hk2 := k_ge_two h
  have hC1 := C_pos h
  have hrpp := r_lt_pp h
  have hq := p_gt_q h
  have hid := thm14_identity h
  have hE := h.hEq
  have hSp := h.hSp
  have hSr := h.hSr
  subst hα1 hβ1
  simp only [Nat.mul_one] at hid hE hSp hSr
  set N : ℤ := 2 ^ k with hNdef
  have hN4 : 4 ≤ N := by
    calc (4 : ℤ) = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk2
  have hN4d : 4 ∣ N := by
    refine ⟨2 ^ (k - 2), ?_⟩
    rw [hNdef, show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  have hp := h.hp3; have hpr := h.hpr
  have hSp' : Sp = 1 + p + p ^ 2 := by
    have : (p - 1) * Sp = (p - 1) * (1 + p + p ^ 2) := by linear_combination hSp
    exact mul_left_cancel₀ (by linarith) this
  have hSr' : Sr = 1 + r + r ^ 2 := by
    have : (r - 1) * Sr = (r - 1) * (1 + r + r ^ 2) := by linear_combination hSr
    exact mul_left_cancel₀ (by linarith) this
  rw [hSp', hSr'] at hE
  set C := N * (p + r - 1) - p * r with hCdef
  have hCN : C ≤ N - 1 := by
    have a1 : (N - 1) * p * p ^ 2 < p ^ 2 * r ^ 2 := by
      have : (N - 1) * p < r ^ 2 := by nlinarith
      nlinarith
    have a2 : (N - 1) * r * r ^ 2 < (N - 1) * p ^ 2 * r ^ 2 := by
      have : 0 < N - 1 := by linarith
      have : r * r ^ 2 < p ^ 2 * r ^ 2 := by nlinarith
      nlinarith
    have a3 : 0 < (N - 1) + (p - 1) * (r - 1) := by nlinarith
    by_contra hc; push_neg at hc
    have : N * (p ^ 2 * r ^ 2) ≤ C * (p ^ 2 * r ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith
  exact thm18_core N p r C hN4d hN4 hC1 hCN (by linarith) rfl (by linear_combination hE)

/-- **Two-prime theorem (integer core of Theorem 6.3).** The two-prime hypotheses are contradictory. -/
theorem two_prime_impossible : False := by
  by_cases hpN : p = (2 : ℤ) ^ k + 1
  · exact thm15 h hpN
  · obtain ⟨hα1, hβ1⟩ := thm17 h hpN
    exact thm18 h hα1 hβ1
end basic2

end AlmostPerfect

/-!
# From `σ(n) = 2n - 1` to the integer core

Main results:
* `pow_two_isAlmostPerfect`: every power of two is almost perfect.
* `odd_part_one_or_three_primes`: if `n = 2^a * m` with `m` odd is almost perfect, then
`m = 1` or `m` has at least three distinct prime factors (Lemma 3.2 and Theorem 6.3 of the report).
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

namespace AlmostPerfect

/-- `n` is almost perfect: `σ(n) = 2n - 1`, written additively. -/
def IsAlmostPerfect (n : ℕ) : Prop := 0 < n ∧ σ 1 n + 1 = 2 * n

lemma geom_int (p : ℤ) (n : ℕ) : (p - 1) * ∑ i ∈ range n, p ^ i = p ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring

lemma sigma_prime_pow_int {p e : ℕ} (hp : p.Prime) :
    ((p : ℤ) - 1) * (σ 1 (p ^ e) : ℤ) = (p : ℤ) * (p : ℤ) ^ e - 1 := by
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  rw [geom_int, pow_succ, mul_comm]

theorem pow_two_isAlmostPerfect (m : ℕ) : IsAlmostPerfect (2 ^ m) := by
  refine ⟨by positivity, ?_⟩
  have h := sigma_prime_pow_int (p := 2) (e := m) Nat.prime_two
  have h' : (σ 1 (2 ^ m) : ℤ) + 1 = 2 * 2 ^ m := by
    push_cast at h; linarith
  exact_mod_cast h'

/-- For odd `p`, `σ(p^e) ≡ e + 1 (mod 2)`. -/
lemma sum_pow_mod_two {p : ℕ} (hp : Odd p) (n : ℕ) :
    (∑ i ∈ range n, p ^ i) % 2 = n % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, Nat.odd_iff.mp hp, one_pow]
    omega
lemma exp_even_of_sigma_odd {p e : ℕ} (hp : p.Prime) (hpo : Odd p) (h : Odd (σ 1 (p ^ e))) :
    Even e := by
  rw [sigma_one_apply_prime_pow hp] at h
  have := sum_pow_mod_two hpo (e + 1)
  rw [Nat.odd_iff] at h
  rw [Nat.even_iff]; omega

/-- The central equation: if `2^a * m` (with `m` odd) is almost perfect, then
`(2^(a+1) - 1) σ(m) = 2^(a+1) m - 1` over `ℤ`, and `σ(m)` is odd. -/
lemma central {a m : ℕ} (hm : Odd m) (h : IsAlmostPerfect (2 ^ a * m)) :
    ((2 : ℤ) ^ (a + 1) - 1) * (σ 1 m : ℤ) = (2 : ℤ) ^ (a + 1) * m - 1 ∧ Odd (σ 1 m) := by
  have hcop : Nat.Coprime (2 ^ a) m := Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hm)
  have hmul : σ 1 (2 ^ a * m) = σ 1 (2 ^ a) * σ 1 m := isMultiplicative_sigma.map_mul_of_coprime hcop
  have h2 := sigma_prime_pow_int (p := 2) (e := a) Nat.prime_two
  have hh := h.2
  rw [hmul] at hh
  have hz : (σ 1 (2 ^ a) : ℤ) * (σ 1 m : ℤ) + 1 = 2 * (2 ^ a * m) := by exact_mod_cast hh
  have h2' : (σ 1 (2 ^ a) : ℤ) = 2 * 2 ^ a - 1 := by push_cast at h2; linarith
  refine ⟨by rw [h2'] at hz; rw [pow_succ]; linarith, ?_⟩
  by_contra hev
  rw [Nat.not_odd_iff_even] at hev
  obtain ⟨u, hu⟩ : Even (σ 1 (2 ^ a) * σ 1 m) := hev.mul_left _
  rw [hu] at hh
  omega

/-- Lemma 3.2: the odd part is not a prime power. -/
lemma not_prime_pow {a p e : ℕ} (hp : p.Prime) (hpo : Odd p) (he : 1 ≤ e)
    (h : IsAlmostPerfect (2 ^ a * p ^ e)) : False := by
  obtain ⟨hc, -⟩ := central (hpo.pow) h
  -- σ(p^e) = 1 + p T
  obtain ⟨T, hT⟩ : ∃ T : ℕ, σ 1 (p ^ e) = 1 + p * T := by
    refine ⟨∑ i ∈ range e, p ^ i, ?_⟩
    rw [sigma_one_apply_prime_pow hp, sum_range_succ', mul_sum]
    simp [pow_succ, mul_comm, add_comm]
  rw [hT] at hc
  push_cast at hc
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  have hdvd : (p : ℤ) ∣ (2 : ℤ) ^ (a + 1) :=
      ⟨(2 : ℤ) ^ (a + 1) * (p : ℤ) ^ e' - ((2 : ℤ) ^ (a + 1) - 1) * T, by
      rw [pow_succ (p : ℤ)] at hc; linear_combination hc⟩
  have hdvd' : p ∣ 2 ^ (a + 1) := by exact_mod_cast hdvd
  have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd')
  subst this
  exact absurd hpo (by decide)

lemma three_le_of_prime_odd {p : ℕ} (hp : p.Prime) (hpo : Odd p) : 3 ≤ p := by
  have := hp.two_le
  rcases Nat.lt_or_ge p 3 with h | h
  · interval_cases p; exact absurd hpo (by decide)
  · exact h

/-- Theorem 6.3, number-theoretic form: the odd part is not `p^e r^f` with `p ≠ r` primes. -/
lemma not_two_primes {a p r e f : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p < r)
    (hpo : Odd p) (hro : Odd r) (he : 1 ≤ e) (hf : 1 ≤ f)
    (h : IsAlmostPerfect (2 ^ a * (p ^ e * r ^ f))) : False := by
  have hm : Odd (p ^ e * r ^ f) := hpo.pow.mul hro.pow
  obtain ⟨hc, hodd⟩ := central hm h
  have hcop : Nat.Coprime (p ^ e) (r ^ f) := Nat.coprime_pow_primes _ _ hp hr hpr.ne
  have hmul : σ 1 (p ^ e * r ^ f) = σ 1 (p ^ e) * σ 1 (r ^ f) :=
      isMultiplicative_sigma.map_mul_of_coprime hcop
  rw [hmul] at hc hodd
  obtain ⟨α, hα⟩ := exp_even_of_sigma_odd hp hpo (Nat.odd_mul.mp hodd).1
  obtain ⟨β, hβ⟩ := exp_even_of_sigma_odd hr hro (Nat.odd_mul.mp hodd).2
  have hα' : e = 2 * α := by omega
  have hβ' : f = 2 * β := by omega
  subst hα' hβ'
  have hrirr : ∀ u v : ℤ, 1 < u → 1 < v → u * v ≠ r := by
    intro u v hu hv huv
    lift u to ℕ using (by linarith)
    lift v to ℕ using (by linarith)
    have huv' : u * v = r := by exact_mod_cast huv
    have hu' : 1 < u := by exact_mod_cast hu
    have hv' : 1 < v := by exact_mod_cast hv
    rcases hr.eq_one_or_self_of_dvd u ⟨v, huv'.symm⟩ with h1 | h1
    · omega
    · subst h1; nlinarith
  have H : TwoPrimeHyp (a + 1) α β (p : ℤ) (r : ℤ) (σ 1 (p ^ (2 * α)) : ℤ)
      (σ 1 (r ^ (2 * β)) : ℤ) :=
      { hk := by omega
        hα := by omega
        hβ := by omega
        hp3 := by exact_mod_cast three_le_of_prime_odd hp hpo
        hpodd := by exact_mod_cast hpo.natCast
        hrodd := by exact_mod_cast hro.natCast
        hpr := by exact_mod_cast hpr
        hrirr := hrirr
        hSp := by have := sigma_prime_pow_int (e := 2 * α) hp; linarith
        hSr := by have := sigma_prime_pow_int (e := 2 * β) hr; linarith
        hEq := by push_cast at hc ⊢; linear_combination hc }
  exact two_prime_impossible H

/-- **Main theorem.** If `2^a * m` (with `m` odd) is almost perfect, then `m = 1` or `m` has at
least three distinct prime factors. Equivalently: an almost perfect number that is not a power
of two has at least three distinct odd prime factors. -/
theorem odd_part_one_or_three_primes {a m : ℕ} (hm : Odd m) (h : IsAlmostPerfect (2 ^ a * m)) :
    m = 1 ∨ 3 ≤ m.primeFactors.card := by
  have hm0 : m ≠ 0 := by rintro rfl; exact absurd hm (by decide)
  have hodd_of_mem : ∀ q ∈ m.primeFactors, Odd q := fun q hq =>
      Odd.of_dvd_nat hm (Nat.dvd_of_mem_primeFactors hq)
  have hexp_pos : ∀ q ∈ m.primeFactors, 1 ≤ m.factorization q := fun q hq =>
      (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hq)
  have hprod := Nat.prod_primeFactors_pow_factorization hm0
  rcases Nat.lt_or_ge m.primeFactors.card 3 with hlt | hge
  · interval_cases hc : m.primeFactors.card
    · left
      rcases Nat.primeFactors_eq_empty.mp (Finset.card_eq_zero.mp hc) with h0 | h1
      · exact absurd h0 hm0
      · exact h1
    · exfalso
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
      have hpm : p ∈ m.primeFactors := by rw [hp]; exact mem_singleton_self p
      rw [hp, prod_singleton] at hprod
      exact not_prime_pow (Nat.prime_of_mem_primeFactors hpm) (hodd_of_mem p hpm)
          (hexp_pos p hpm) (hprod ▸ h)
    · exfalso
      obtain ⟨p, r, hne, hpr⟩ := card_eq_two.mp hc
      have hpm : p ∈ m.primeFactors := by rw [hpr]; simp
      have hrm : r ∈ m.primeFactors := by rw [hpr]; simp
      rw [hpr, prod_pair hne] at hprod
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · exact not_two_primes (Nat.prime_of_mem_primeFactors hpm) (Nat.prime_of_mem_primeFactors hrm)
          hlt' (hodd_of_mem p hpm) (hodd_of_mem r hrm) (hexp_pos p hpm) (hexp_pos r hrm)
          (hprod ▸ h)
      · rw [mul_comm] at hprod
        exact not_two_primes (Nat.prime_of_mem_primeFactors hrm) (Nat.prime_of_mem_primeFactors hpm)
            hgt' (hodd_of_mem r hrm) (hodd_of_mem p hpm) (hexp_pos r hrm) (hexp_pos p hpm)
            (hprod ▸ h)
  · exact Or.inr hge

/-- Corollary in terms of `n` alone: an almost perfect `n` is a power of two, or its odd part
has at least three distinct prime factors. -/
theorem almostPerfect_classification {n : ℕ} (h : IsAlmostPerfect n) :
    (∃ j, n = 2 ^ j) ∨ ∃ a m, Odd m ∧ n = 2 ^ a * m ∧ 3 ≤ m.primeFactors.card := by
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd h.1.ne'
  rcases odd_part_one_or_three_primes hm h with h1 | h3
  · exact Or.inl ⟨a, by rw [h1, mul_one]⟩
  · exact Or.inr ⟨a, m, hm, rfl, h3⟩

end AlmostPerfect

theorem OMA.solution :
    OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1_H2_R1.H1 := by
  intro a m ha hm hm1 hsq hc heq
  have hAP : AlmostPerfectNumbers.AlmostPerfect (2 ^ a * m) :=
    (OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1.almostPerfect_two_pow_mul_iff hm).2 heq
  have h : AlmostPerfect.IsAlmostPerfect (2 ^ a * m) := by
    refine ⟨by positivity, ?_⟩
    simpa [AlmostPerfectNumbers.AlmostPerfect, add_comm] using hAP
  rcases AlmostPerfect.odd_part_one_or_three_primes hm h with h1 | h3
  · omega
  · omega
