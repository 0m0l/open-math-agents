import OMAReductions.R_Erdos424_erdos_424_variants_exact_density_R3_H1_R1_H3_R1_H4_R1
import Mathlib

/-
Adapted from Dominik Opwis, Hofstadter's set has natural density 2/3.
Source: https://github.com/Dominik-O22/erdos424-density/tree/d60a2da731ba52bc0f9f6a06926595bd75979c32/E424
Licensed under the Apache License, Version 2.0. See LICENSE and
https://www.apache.org/licenses/LICENSE-2.0

Proof of R3.H1.R1.H3.R1.H4.R1.H2: Proposition D (shift & badCount bounds) and Lemma 27 at κ=0.45 from Lemma 11.
-/

section
/-
# Erdős 424: definitions used by the tools
-/

open Finset

namespace E424

/-- `n^{-it}` as `exp(-(t log n) i)`. -/
noncomputable def nit (n : ℕ) (t : ℝ) : ℂ := Complex.exp (-(t * Real.log n : ℝ) * Complex.I)

/-- `e(x) = exp(2πix)`. -/
noncomputable def ee (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

/-- Every prime factor of `n` exceeds `z`. (`0` is never rough for `z ≥ 2`, `1` always is.) -/
def Rough (z : ℝ) (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → z < p

/-- The primes of `(u, v]` (`0 ≤ u`). -/
noncomputable def primesIoc (u v : ℝ) : Finset ℕ := (Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime

/-- The triangle kernel `ψ_Q(u) = Q (1 - Q|u|)_+`. -/
noncomputable def tri (Q u : ℝ) : ℝ := Q * max 0 (1 - Q * |u|)

theorem norm_nit (n : ℕ) (t : ℝ) : ‖nit n t‖ = 1 := by
  unfold nit
  rw [show (-(t * Real.log n : ℝ) * Complex.I : ℂ) = (((-(t * Real.log n)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

end E424
end

section
/-
# Erdős 424, natural density 2/3: definitions and basic API

Outline: `docs/proof-outline.md`, including the corrections at its end.

Conventions.
* A window `W : Win` is a pair of real endpoints `lo < hi` and stands for the integers of `(lo, hi]`.
  All averages are log-weighted and normalised by `W.len = log (hi / lo)`, so the normaliser is
  invariant under dilation and additive under concatenation.
* `ind p` is the real 0/1 indicator of a proposition.
* Constants: `θ = 1/100`, `C0 = 200`.  `K2 = (log lo)^C2` with `C2 = 200000`.
-/

open Finset

namespace E424

/- ## The sets -/

/-- Hofstadter's set. -/
def A : Set ℕ := Erdos424.generatedSet

/-- `U = {n ≥ 1 : n ≢ 1 mod 3}`. -/
def U : Set ℕ := {n | 1 ≤ n ∧ n % 3 ≠ 1}

/-- `B = U \ A`. -/
def B : Set ℕ := U \ A

open Classical in
/-- Real indicator of a proposition. -/
noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0

/-- `f = 1_B`. -/
noncomputable def f (n : ℕ) : ℝ := ind (n ∈ B)

/-- `F z = f (3 z)`. -/
noncomputable def F (n : ℕ) : ℝ := f (3 * n)


theorem ind_true {p : Prop} (h : p) : ind p = 1 := if_pos h
theorem ind_false {p : Prop} (h : ¬ p) : ind p = 0 := if_neg h
theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
theorem ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num
theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_true hp, ind_true (h hp)]
  · rw [ind_false hp]; exact ind_nonneg q
theorem ind_or_le (p q : Prop) : ind (p ∨ q) ≤ ind p + ind q := by
  by_cases hp : p
  · rw [ind_true (Or.inl hp), ind_true hp]; linarith [ind_nonneg q]
  · rw [ind_false hp, zero_add]; exact ind_mono fun h => h.resolve_left hp
theorem ind_congr {p q : Prop} (h : p ↔ q) : ind p = ind q := by rw [propext h]
theorem f_nonneg (n : ℕ) : 0 ≤ f n := ind_nonneg _
theorem f_le_one (n : ℕ) : f n ≤ 1 := ind_le_one _
theorem F_nonneg (n : ℕ) : 0 ≤ F n := ind_nonneg _
theorem F_le_one (n : ℕ) : F n ≤ 1 := ind_le_one _
theorem f_eq_zero_or_one (n : ℕ) : f n = 0 ∨ f n = 1 := by
  by_cases h : n ∈ B
  · exact Or.inr (ind_true h)
  · exact Or.inl (ind_false h)

/- ## Windows -/

/-- A window: real endpoints, standing for the integers of `(lo, hi]`. -/
structure Win where
  lo : ℝ
  hi : ℝ

namespace Win

/-- Logarithmic length. -/
noncomputable def len (W : Win) : ℝ := Real.log (W.hi / W.lo)

/-- The integers of `(lo, hi]` (for `0 ≤ lo`). -/
noncomputable def pts (W : Win) : Finset ℕ := Ioc ⌊W.lo⌋₊ ⌊W.hi⌋₊

/-- `∑_{lo < n ≤ hi} g n / n`. -/
noncomputable def sum (W : Win) (g : ℕ → ℝ) : ℝ := ∑ n ∈ W.pts, g n / n

/-- The log-weighted average `E_W g`. -/
noncomputable def E (W : Win) (g : ℕ → ℝ) : ℝ := W.sum g / W.len

/-- `μ_W`. -/
noncomputable def mu (W : Win) (S : Set ℕ) : ℝ := W.E fun n => ind (n ∈ S)

/-- `W / c`. -/
noncomputable def div (W : Win) (c : ℝ) : Win := ⟨W.lo / c, W.hi / c⟩

/-- `D_W h = μ_W {n : F (n + h) ≠ F n}`. -/
noncomputable def D (W : Win) (h : ℕ) : ℝ := W.E fun n => ind (F (n + h) ≠ F n)

/-- The size of all boundary effects: `edge W = (log lo)^(-1/3)`. -/
noncomputable def edge (W : Win) : ℝ := Real.log W.lo ^ (-(1/3) : ℝ)

/-- The class `𝓦(N)` of windows of ratio `η` (with `lo ≥ 3` built in). -/
structure Adm (η N : ℝ) (W : Win) : Prop where
  three_le : 3 ≤ W.lo
  lo_lt : W.lo < W.hi
  le_lo : N ≤ W.lo
  le_len : η * Real.log W.lo ≤ W.len
  len_le : W.len ≤ 8 * η * Real.log W.lo

variable {W : Win} {g g' : ℕ → ℝ}

theorem mem_pts (h0 : 0 ≤ W.lo) (h : 0 ≤ W.hi) {n : ℕ} :
    n ∈ W.pts ↔ W.lo < n ∧ (n : ℝ) ≤ W.hi := by
  rw [pts, mem_Ioc, Nat.le_floor_iff h, Nat.floor_lt h0]

theorem lo_lt_of_mem_pts {n : ℕ} (h0 : 0 ≤ W.lo) (hn : n ∈ W.pts) : W.lo < n :=
  (Nat.floor_lt h0).mp (mem_Ioc.mp hn).1

theorem sum_add : W.sum (fun n => g n + g' n) = W.sum g + W.sum g' := by
  simp only [sum, add_div, sum_add_distrib]

theorem sum_sub : W.sum (fun n => g n - g' n) = W.sum g - W.sum g' := by
  simp only [sum, sub_div, sum_sub_distrib]

theorem sum_const_mul (c : ℝ) : W.sum (fun n => c * g n) = c * W.sum g := by
  simp only [sum, mul_div_assoc, mul_sum]

theorem sum_finset_sum {ι : Type*} (s : Finset ι) (G : ι → ℕ → ℝ) :
    W.sum (fun n => ∑ i ∈ s, G i n) = ∑ i ∈ s, W.sum (G i) := by
  simp only [sum, sum_div]; exact Finset.sum_comm

theorem sum_mono (h : ∀ n ∈ W.pts, g n ≤ g' n) : W.sum g ≤ W.sum g' :=
  sum_le_sum fun n hn => div_le_div_of_nonneg_right (h n hn) (Nat.cast_nonneg n)

theorem sum_nonneg (h : ∀ n ∈ W.pts, 0 ≤ g n) : 0 ≤ W.sum g :=
  Finset.sum_nonneg fun n hn => div_nonneg (h n hn) (Nat.cast_nonneg n)

theorem sum_congr (h : ∀ n ∈ W.pts, g n = g' n) : W.sum g = W.sum g' :=
  Finset.sum_congr rfl fun n hn => by rw [h n hn]

theorem abs_sum_le : |W.sum g| ≤ W.sum fun n => |g n| := by
  unfold sum
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_))
  rw [abs_div, Nat.abs_cast]

theorem sum_concat {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    (Win.mk a b).sum g + (Win.mk b c).sum g = (Win.mk a c).sum g := by
  simp only [sum, pts]
  rw [← sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
  rw [Ioc_union_Ioc_eq_Ioc (Nat.floor_mono hab) (Nat.floor_mono hbc)]

theorem len_concat {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    (Win.mk a b).len + (Win.mk b c).len = (Win.mk a c).len := by
  have hb := ha.trans_le hab
  have hc := hb.trans_le hbc
  simp only [len]
  rw [Real.log_div hb.ne' ha.ne', Real.log_div hc.ne' hb.ne', Real.log_div hc.ne' ha.ne']; ring

theorem len_div {c : ℝ} (hc : c ≠ 0) : (W.div c).len = W.len := by
  simp only [len, div]; rw [div_div_div_cancel_right₀ hc]

theorem E_add : W.E (fun n => g n + g' n) = W.E g + W.E g' := by
  simp only [E, sum_add, add_div]

theorem E_sub : W.E (fun n => g n - g' n) = W.E g - W.E g' := by
  simp only [E, sum_sub, sub_div]

theorem E_const_mul (c : ℝ) : W.E (fun n => c * g n) = c * W.E g := by
  simp only [E, sum_const_mul, mul_div_assoc]

theorem E_mono (hL : 0 ≤ W.len) (h : ∀ n ∈ W.pts, g n ≤ g' n) : W.E g ≤ W.E g' :=
  div_le_div_of_nonneg_right (sum_mono h) hL

theorem E_nonneg (hL : 0 ≤ W.len) (h : ∀ n ∈ W.pts, 0 ≤ g n) : 0 ≤ W.E g :=
  div_nonneg (sum_nonneg h) hL

theorem sum_eq_E_mul (hL : 0 < W.len) : W.sum g = W.E g * W.len := by
  unfold E; rw [div_mul_cancel₀ _ hL.ne']

namespace Adm

variable {η N : ℝ} (h : Adm η N W)

include h
theorem lo_pos : 0 < W.lo := by linarith [h.three_le]

theorem one_lt_log : 1 < Real.log W.lo := by
  rw [Real.lt_log_iff_exp_lt h.lo_pos]
  linarith [h.three_le, Real.exp_one_lt_d9]

theorem len_pos (hη : 0 < η) : 0 < W.len := by
  have := h.one_lt_log
  have := h.le_len
  nlinarith

theorem mono {N' : ℝ} (hN : N' ≤ N) : Adm η N' W :=
  ⟨h.three_le, h.lo_lt, hN.trans h.le_lo, h.le_len, h.len_le⟩

theorem hi_pos : 0 < W.hi := h.lo_pos.trans h.lo_lt

omit h in
/-- Dilating a window of ratio at most `tη` stays in the class as long as `log (lo / c)` keeps at least
the proportion `t / 8` of `log lo`. -/
theorem div {t c : ℝ} (hη : 0 ≤ η) (h : Adm η N W) (ht : W.len ≤ t * η * Real.log W.lo) {N' : ℝ}
    (hc : 1 ≤ c) (h3 : 3 ≤ W.lo / c) (hN : N' ≤ W.lo / c)
    (hlog : t / 8 * Real.log W.lo ≤ Real.log (W.lo / c)) : Adm η N' (W.div c) := by
  have hc0 : 0 < c := by linarith
  have hlo := h.lo_pos
  refine ⟨h3, div_lt_div_of_pos_right h.lo_lt hc0, hN, ?_, ?_⟩
  · rw [len_div hc0.ne']
    refine le_trans ?_ h.le_len
    refine mul_le_mul_of_nonneg_left ?_ hη
    exact Real.log_le_log (by change 0 < W.lo / c; positivity) (div_le_self hlo.le hc)
  · rw [len_div hc0.ne']
    refine ht.trans ?_
    change _ ≤ 8 * η * Real.log (W.lo / c)
    nlinarith

end Adm
end Win

/- ## Divisor families -/

/-- `m_S = ∑ 1/s`. -/
noncomputable def ms (S : Finset ℕ) : ℝ := ∑ s ∈ S, 1 / (s : ℝ)

/-- `r_S n = #{s ∈ S : s ∣ n}`, as a real number. -/
noncomputable def rc (S : Finset ℕ) (n : ℕ) : ℝ := ((S.filter (· ∣ n)).card : ℝ)

/-- A θ-family at `z` (`C0 = 200`). -/
def IsFam (z : ℝ) (S : Finset ℕ) : Prop := ∀ s ∈ S, z < s ∧ (s : ℝ) ≤ z ^ 200 ∧ Rough z s

/-- `T` is a union of `J` θ-families ("blocks") at `z_0, z_1 ≥ z_0^200, ...`.
A single family is the case `J = 1`. -/
def IsBlocks (J : ℕ) (T : Finset ℕ) : Prop :=
  ∃ (z : ℕ → ℝ) (S : ℕ → Finset ℕ), (∀ j < J, 3 ≤ z j ∧ IsFam (z j) (S j)) ∧
    (∀ j, j + 1 < J → z j ^ 200 ≤ z (j + 1)) ∧ T = (range J).biUnion S

/-- The macroscopic family of Lemma 10: `S ⊂ A ∩ [Y, Y^{1+τ}]`, `s ≡ ρ mod 54`, `Y^{1/100}`-rough,
of mass at least `c τ`. -/
structure MacroFam (c τ Y : ℝ) (ρ : ℕ) (S : Finset ℕ) : Prop where
  mem : ∀ s ∈ S, s ∈ A ∧ s % 54 = ρ ∧ Y ≤ s ∧ (s : ℝ) ≤ Y ^ (1 + τ) ∧ Rough (Y ^ (1 / 100 : ℝ)) s
  mass : c * τ ≤ ms S

/-- The block of Lemma 11 at `z`. -/
structure BlockFam (c z : ℝ) (ρ : ℕ) (S : Finset ℕ) : Prop where
  fam : IsFam z S
  mem : ∀ s ∈ S, s ∈ A ∧ s % 54 = ρ ∧ z ^ 100 ≤ s
  mass : c ≤ ms S

theorem ms_nonneg (S : Finset ℕ) : 0 ≤ ms S := Finset.sum_nonneg fun _ _ => by positivity
theorem rc_nonneg (S : Finset ℕ) (n : ℕ) : 0 ≤ rc S n := Nat.cast_nonneg _

theorem rc_eq_sum (S : Finset ℕ) (n : ℕ) : rc S n = ∑ s ∈ S, if s ∣ n then (1 : ℝ) else 0 := by
  rw [rc, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]

theorem rc_eq_sum' (S : Finset ℕ) (n : ℕ) : rc S n = ∑ s ∈ S with s ∣ n, (1 : ℝ) := by
  rw [rc, Finset.sum_const, nsmul_eq_mul, mul_one]

/- ## The exceptional sets of section 5 -/

/-- `E_s = {y ∈ U : f y ≠ f (s y - 1)}`. -/
def Es (s : ℕ) : Set ℕ := {y | y ∈ U ∧ f y ≠ f (s * y - 1)}
def G1 : Set ℕ := {w | w ∈ U ∧ F w ≠ f w}
def G2 : Set ℕ := {z | F (2 * z) ≠ F z}
def G3 : Set ℕ := {z | F (3 * z) ≠ F z}

/-- `#{s ∈ S : s ∣ n, F n ≠ F (n / s)}`. -/
noncomputable def badCount (S : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ s ∈ S with s ∣ n, ind (F n ≠ F (n / s))

/-- `∑_{s ∣ n} |F n - F (n / s)|`; equal to `badCount` since `F` is 0/1 valued. -/
theorem badCount_eq (S : Finset ℕ) (n : ℕ) :
    badCount S n = ∑ s ∈ S with s ∣ n, |F n - F (n / s)| := by
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases f_eq_zero_or_one (3 * n) with h | h <;>
  rcases f_eq_zero_or_one (3 * (n / s)) with h' | h' <;>
  simp [F, h, h', ind]

/- ## Dirichlet polynomials (sections 7, 8) -/

/-- Smooth dyadic partition of unity on the log scale: supported in `[1,4]`, values in `[0,1]`,
`∑_k gw (x / 2^k) = 1` for `x > 0`. -/
noncomputable def gw (x : ℝ) : ℝ :=
  if 0 < x then Real.smoothTransition (Real.logb 2 x) - Real.smoothTransition (Real.logb 2 x - 1)
  else 0

/-- `F_N(t) = ∑ gw(n/N) F(n) n^{-1-it}`, any real `N > 0`. -/
noncomputable def Fp (N t : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊4 * N⌋₊, ((gw (n / N) * F n / n : ℝ) : ℂ) * nit n t

/-- `Err_N^S(t) = F_N(t) - m_S^{-1} ∑_{s ∈ S} s^{-1-it} F_{N/s}(t)`. -/
noncomputable def Err (S : Finset ℕ) (N t : ℝ) : ℂ :=
  Fp N t - ((ms S)⁻¹ : ℝ) * ∑ s ∈ S, ((1 / s : ℝ) : ℂ) * nit s t * Fp (N / s) t

/-- `𝒩(W)`: the exponents `k` with `[N/4, 16 N] ⊂ [lo, hi]`, `N = 2^k`. -/
noncomputable def Win.dy (W : Win) : Finset ℕ :=
  (range (⌈W.hi⌉₊ + 1)).filter fun k => 4 * W.lo ≤ 2 ^ k ∧ 16 * 2 ^ k ≤ W.hi

/-- `C2 = 200000`. -/
def C2 : ℕ := 200000

/-- `K2 = (log lo)^C2`. -/
noncomputable def K2 (lo : ℝ) : ℝ := Real.log lo ^ C2

/-- `H1 = K2^C0`. -/
noncomputable def H1 (lo : ℝ) : ℝ := K2 lo ^ 200

/-- `ξ = K2^{ϖ/2} = (log lo)^100` (`ϖ = 1/1000`). -/
noncomputable def xi (lo : ℝ) : ℝ := Real.log lo ^ 100

/-- The cell polynomial `P_v(t)`, the sum over `s ∈ S` with `⌊ξ log s⌋ = v`. -/
noncomputable def Pv (lo : ℝ) (S : Finset ℕ) (v : ℕ) (t : ℝ) : ℂ :=
  ∑ s ∈ S with ⌊xi lo * Real.log (s : ℕ)⌋₊ = v, ((1 / s : ℝ) : ℂ) * nit s t

/-- `𝒰`: some cell polynomial exceeds `K2^{-ϖ} = (log lo)^{-200}`. -/
def Ubad (lo : ℝ) (S : Finset ℕ) : Set ℝ := {t | ∃ v, (Real.log lo ^ 200)⁻¹ < ‖Pv lo S v t‖}

/-- `Band_N = {N^0.58 ≤ |t| ≤ N / H1}`. -/
def Band (lo N : ℝ) : Set ℝ := {t | N ^ (0.58 : ℝ) ≤ |t| ∧ |t| ≤ N / H1 lo}

/-- `|t| ≤ N / H1`. -/
def Low (lo N : ℝ) : Set ℝ := Set.Icc (-(N / H1 lo)) (N / H1 lo)

/-- `F̄(x) = ∑_n F(n)/n ψ_Q(x - log n)`; for `Q ≥ 1` all nonzero terms have `n ≤ e^{x+1}`. -/
noncomputable def Fb (Q x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊Real.exp (x + 1)⌋₊, F n / n * tri Q (x - Real.log n)

/-- `Q = lo^0.59`. -/
noncomputable def Qs (lo : ℝ) : ℝ := lo ^ (0.59 : ℝ)

/-- `∫_{log lo + 3}^{log hi - 3} |F(⌊e^x⌋) - F̄(x)|² dx`, the quantity of Proposition G. -/
noncomputable def L2err (W : Win) : ℝ :=
  ∫ x in (Real.log W.lo + 3)..(Real.log W.hi - 3), (F ⌊Real.exp x⌋₊ - Fb (Qs W.lo) x) ^ 2

end E424
end

section
open scoped Classical

namespace E424

theorem F_eq_clean (n : ℕ) :
    F n = if 1 ≤ n ∧ 3 * n ∉ Erdos424.generatedSet then (1 : ℝ) else 0 := by
  unfold F f ind B U A
  have hiff : (3 * n ∈ {m : ℕ | 1 ≤ m ∧ m % 3 ≠ 1} \ Erdos424.generatedSet) ↔
      (1 ≤ n ∧ 3 * n ∉ Erdos424.generatedSet) := by
    simp only [Set.mem_diff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨by omega, by omega⟩, h2⟩
  by_cases h : 1 ≤ n ∧ 3 * n ∉ Erdos424.generatedSet
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (mt hiff.mp h), if_neg h]

theorem f_eq_clean (w : ℕ) :
    f w = if 1 ≤ w ∧ w % 3 ≠ 1 ∧ w ∉ Erdos424.generatedSet then (1 : ℝ) else 0 := by
  unfold f ind B U A
  have hiff : (w ∈ {m : ℕ | 1 ≤ m ∧ m % 3 ≠ 1} \ Erdos424.generatedSet) ↔
      (1 ≤ w ∧ w % 3 ≠ 1 ∧ w ∉ Erdos424.generatedSet) := by
    simp only [Set.mem_diff, Set.mem_ofPred_eq, and_assoc]
  by_cases h : 1 ≤ w ∧ w % 3 ≠ 1 ∧ w ∉ Erdos424.generatedSet
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (mt hiff.mp h), if_neg h]

end E424
end

section
/-!
# Section 2 (minimal): basic closure properties of `A = Erdos424.generatedSet`
-/

open Finset

namespace E424

theorem sequenceSet_mono : Monotone Erdos424.sequenceSet :=
  monotone_nat_of_le_succ fun n x hx => by
    rw [Erdos424.sequenceSet]; exact Or.inl hx

theorem two_mem : 2 ∈ A := Set.mem_iUnion.mpr ⟨0, by simp [Erdos424.sequenceSet]⟩
theorem three_mem : 3 ∈ A := Set.mem_iUnion.mpr ⟨0, by simp [Erdos424.sequenceSet]⟩

theorem mul_sub_one_mem_A {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) : a * b - 1 ∈ A := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hb
  refine Set.mem_iUnion.mpr ⟨max i j + 1, ?_⟩
  rw [Erdos424.sequenceSet]
  exact Or.inr ⟨a, b, sequenceSet_mono (le_max_left i j) hi,
    sequenceSet_mono (le_max_right i j) hj, hab, rfl⟩

theorem five_mem : 5 ∈ A := by
  simpa using mul_sub_one_mem_A two_mem three_mem (by norm_num)

theorem nine_mem : 9 ∈ A := by
  simpa using mul_sub_one_mem_A two_mem five_mem (by norm_num)

theorem seventeen_mem : 17 ∈ A := by
  simpa using mul_sub_one_mem_A two_mem nine_mem (by norm_num)

theorem mem_84 : 84 ∈ A := by
  simpa using mul_sub_one_mem_A five_mem seventeen_mem (by norm_num)

/-- The elements of `A` in `(u, v]`. -/
noncomputable def AIoc (u v : ℝ) : Finset ℕ :=
  open Classical in (Ioc ⌊u⌋₊ ⌊v⌋₊).filter (· ∈ A)

/-- **Lemma 4**, `A ⊂ U`. -/
theorem A_subset_U : A ⊆ U := by
  intro n hn
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hn
  clear hn
  induction k generalizing n with
  | zero =>
      simp only [Erdos424.sequenceSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hk
      rcases hk with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
  | succ k ih =>
      rw [Erdos424.sequenceSet] at hk
      rcases hk with hk | ⟨a, b, ha, hb, hab, rfl⟩
      · exact ih hk
      · obtain ⟨ha1, ha3⟩ := ih ha
        obtain ⟨hb1, hb3⟩ := ih hb
        have h2 : 2 ≤ a * b := by
          rcases Nat.lt_or_gt_of_ne hab with h | h <;> nlinarith
        refine ⟨by omega, fun h => ?_⟩
        have h3 : a * b % 3 = 2 := by omega
        rw [Nat.mul_mod] at h3
        have : a % 3 = 0 ∨ a % 3 = 2 := by omega
        have : b % 3 = 0 ∨ b % 3 = 2 := by omega
        rcases ‹a % 3 = 0 ∨ a % 3 = 2› with h | h <;> rcases ‹b % 3 = 0 ∨ b % 3 = 2› with h' | h' <;>
          simp [h, h'] at h3

/-- **Lemma 4**, `f (s y - 1) ≤ f y`. -/
theorem L4 {s y : ℕ} (hs : s ∈ A) (hy : y ∈ U) (hne : s ≠ y) : f (s * y - 1) ≤ f y := by
  refine ind_mono fun h => ⟨hy, fun hyA => h.2 (mul_sub_one_mem_A hs hyA hne)⟩

theorem f_eq_zero_of_not_U {n : ℕ} (h : n ∉ U) : f n = 0 := ind_false fun hB => h hB.1
theorem f_eq_zero_of_mem_A {n : ℕ} (h : n ∈ A) : f n = 0 := ind_false fun hB => hB.2 h

/-- For `s ≡ 2 mod 3` the map `y ↦ s y - 1` preserves membership in `U` both ways. -/
theorem mem_U_iff_of_mod {s y : ℕ} (hs : s % 3 = 2) (hy : 1 ≤ y) : s * y - 1 ∈ U ↔ y ∈ U := by
  have h : s * y % 3 = 2 * (y % 3) % 3 := by rw [Nat.mul_mod, hs]
  have h1 : 2 ≤ s := by omega
  have h2 : 2 ≤ s * y := by nlinarith
  simp only [U, Set.mem_ofPred_eq]
  omega

end E424
end

section
/-
# Auxiliary lemmas for L13

Exact count of an arithmetic progression in a real interval, as a floor difference.
-/

open MeasureTheory

namespace E424
namespace L13Aux

section Count
open Finset

/-- The integers `m` in `(lo, x]` with `m ≡ r mod D` are counted by a floor difference. -/
theorem count_eq_floor {lo x : ℝ} (hlo : 0 ≤ lo) (hx : lo ≤ x) {D : ℕ} (hD : 0 < D) (r : ℕ) :
    (∑ m ∈ Ioc ⌊lo⌋₊ ⌊x⌋₊, ind (m ≡ r [MOD D]) : ℝ) =
      ((⌊(x - r) / D⌋ - ⌊(lo - r) / D⌋ : ℤ) : ℝ) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hx0 : 0 ≤ x := hlo.trans hx
  -- integers `k` with `lo < r + D k ≤ x`, parametrised by `k ∈ (q, p]`
  have key : ∀ k : ℤ, (lo < (r : ℝ) + D * k ∧ (r : ℝ) + D * k ≤ x) ↔
      (⌊(lo - r) / D⌋ < k ∧ k ≤ ⌊(x - r) / D⌋) := by
    intro k
    rw [Int.floor_lt, Int.le_floor, div_lt_iff₀ hD', le_div_iff₀ hD']
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hmem : ∀ m : ℕ, m ∈ Ioc ⌊lo⌋₊ ⌊x⌋₊ ↔ lo < m ∧ (m : ℝ) ≤ x := by
    intro m
    rw [mem_Ioc, Nat.floor_lt hlo, Nat.le_floor_iff hx0]
  have hfilt : ∑ m ∈ Ioc ⌊lo⌋₊ ⌊x⌋₊, ind (m ≡ r [MOD D]) =
      ((Ioc ⌊lo⌋₊ ⌊x⌋₊).filter (fun m => m ≡ r [MOD D])).card := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [ind]
    split_ifs <;> simp
  have hle : ⌊(lo - r) / D⌋ ≤ ⌊(x - r) / D⌋ :=
    Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hD'.le)
  -- the cast of `(r + D k).toNat` when `r + D k ≥ 0`
  have hcast : ∀ k : ℤ, 0 ≤ (r : ℤ) + D * k → (((r : ℤ) + D * k).toNat : ℝ) = (r : ℝ) + D * k := by
    intro k hk
    have h2 : (((r : ℤ) + D * k).toNat : ℤ) = (r : ℤ) + D * k := Int.toNat_of_nonneg hk
    exact_mod_cast h2
  have hnn : ∀ k : ℤ, ⌊(lo - r) / D⌋ < k → 0 ≤ (r : ℤ) + D * k := by
    intro k hk
    have h1 : (lo - r) / D < (k : ℝ) := Int.floor_lt.mp hk
    rw [div_lt_iff₀ hD'] at h1
    have : (0 : ℝ) ≤ (r : ℝ) + D * k := by linarith
    exact_mod_cast this
  have hcard : (Ioc ⌊(lo - r) / D⌋ ⌊(x - r) / D⌋).card =
      ((Ioc ⌊lo⌋₊ ⌊x⌋₊).filter (fun m => m ≡ r [MOD D])).card := by
    refine Finset.card_nbij (fun k : ℤ => ((r : ℤ) + D * k).toNat) ?_ ?_ ?_
    · -- maps into the naturals of `(lo, x]` in the class
      intro k hk
      have hk' := Finset.mem_Ioc.mp (Finset.mem_coe.mp hk)
      have hkey := (key k).mpr hk'
      have h0 := hnn k hk'.1
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(hmem _).mpr ?_, ?_⟩)
      · rw [hcast k h0]; exact hkey
      · exact Nat.modEq_iff_dvd.mpr ⟨-k, by rw [Int.toNat_of_nonneg h0]; ring⟩
    · -- injective
      intro k hk k' hk' heq
      have hk1 := Finset.mem_Ioc.mp (Finset.mem_coe.mp hk)
      have hk2 := Finset.mem_Ioc.mp (Finset.mem_coe.mp hk')
      have heq' : ((r : ℤ) + D * k).toNat = ((r : ℤ) + D * k').toNat := heq
      have e1 := hcast k (hnn k hk1.1)
      have e2 := hcast k' (hnn k' hk2.1)
      rw [heq'] at e1
      have h3 : (D : ℝ) * k = D * k' := by linarith
      have h4 : (k : ℝ) = k' := mul_left_cancel₀ hD'.ne' h3
      exact_mod_cast h4
    · -- surjective
      intro m hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hm)
      obtain ⟨c, hc⟩ := Nat.modEq_iff_dvd.mp hm2
      have hmz : (r : ℤ) + D * (-c) = (m : ℤ) := by linarith
      have hmR : (r : ℝ) + D * ((-c : ℤ) : ℝ) = m := by
        have h := congrArg (Int.cast (R := ℝ)) hmz
        push_cast at h ⊢
        linarith
      obtain ⟨hl, hu⟩ := (hmem m).mp hm1
      refine ⟨-c, Finset.mem_coe.mpr (Finset.mem_Ioc.mpr ?_), ?_⟩
      · exact (key (-c)).mp ⟨by rw [hmR]; exact hl, by rw [hmR]; exact hu⟩
      · show ((r : ℤ) + D * (-c)).toNat = m
        rw [hmz]
        exact Int.toNat_natCast m
  rw [hfilt, ← hcard, Int.card_Ioc]
  have : ((⌊(x - r) / D⌋ - ⌊(lo - r) / D⌋).toNat : ℤ) = ⌊(x - r) / D⌋ - ⌊(lo - r) / D⌋ :=
    Int.toNat_of_nonneg (by linarith)
  exact_mod_cast this

end Count

/-- The count minus its expected value `(x - lo) / D` is at most one in absolute value. -/
theorem count_sub_le {lo x : ℝ} (hlo : 0 ≤ lo) (hx : lo ≤ x) {D : ℕ} (hD : 0 < D) (r : ℕ) :
    |(∑ m ∈ Finset.Ioc ⌊lo⌋₊ ⌊x⌋₊, ind (m ≡ r [MOD D]) : ℝ) - (x - lo) / D| ≤ 1 := by
  rw [count_eq_floor hlo hx hD r]
  have hsplit : (x - lo) / D = (x - r) / D - (lo - r) / D := by ring
  rw [hsplit, abs_le]
  push_cast
  have h1 := Int.floor_le ((x - r) / D)
  have h2 := Int.lt_floor_add_one ((x - r) / D)
  have h3 := Int.floor_le ((lo - r) / D)
  have h4 := Int.lt_floor_add_one ((lo - r) / D)
  constructor <;> linarith

/-- `x⁻¹ ^ 2` is continuous on `[lo, hi]` for `0 < lo`. -/
theorem cont_inv_sq {lo hi : ℝ} (hlo : 0 < lo) :
    ContinuousOn (fun x : ℝ => x⁻¹ ^ 2) (Set.Icc lo hi) :=
  ((continuousOn_id.inv₀ fun _ hx => (lt_of_lt_of_le hlo hx.1).ne').pow 2)

theorem integrable_inv_sq {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi) :
    IntervalIntegrable (fun x : ℝ => x⁻¹ ^ 2) volume lo hi :=
  (cont_inv_sq hlo).intervalIntegrable_of_Icc hhi

/-- `∫ x⁻¹ ^ 2 = a⁻¹ - b⁻¹` on `[a, b]`. -/
theorem integral_inv_sq_eval {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, x⁻¹ ^ 2 = a⁻¹ - b⁻¹ := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hc : (fun x : ℝ => x⁻¹ ^ 2) = fun x : ℝ => x ^ (-2 : ℤ) := by
    funext x; simp [zpow_neg, inv_pow]
  have h0 : (0 : ℝ) ∉ Set.uIcc a b := Set.notMem_uIcc_of_lt ha hb
  rw [hc, integral_zpow (Or.inr ⟨by norm_num, h0⟩)]
  norm_num [zpow_neg]
  ring

/-- One step of the step-function integral: `∫_lo^hi 1[m ≤ x] x⁻² dx = m⁻¹ - hi⁻¹`. -/
theorem term_integral {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi) {m : ℕ} (hm1 : lo < m)
    (hm2 : (m : ℝ) ≤ hi) :
    ∫ x in lo..hi, (if (m : ℝ) ≤ x then (1 : ℝ) else 0) * x⁻¹ ^ 2 = (m : ℝ)⁻¹ - hi⁻¹ := by
  have hm0 : (0 : ℝ) < m := lt_trans hlo hm1
  have hfun : (fun x : ℝ => (if (m : ℝ) ≤ x then (1 : ℝ) else 0) * x⁻¹ ^ 2) =
      (Set.Ici (m : ℝ)).indicator (fun x : ℝ => x⁻¹ ^ 2) := by
    funext x
    by_cases h : (m : ℝ) ≤ x <;> simp [h]
  rw [hfun, intervalIntegral.integral_of_le hhi,
    MeasureTheory.setIntegral_indicator measurableSet_Ici]
  have hset : Set.Ioc lo hi ∩ Set.Ici (m : ℝ) = Set.Icc (m : ℝ) hi := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨lt_of_lt_of_le hm1 h1, h2⟩, h1⟩
  rw [hset, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hm2]
  exact integral_inv_sq_eval hm0 hm2

/-- Sum over `P` of step-function integrals, with the weights `k m`. -/
theorem integral_sum_identity {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi) (P : Finset ℕ)
    (hP : ∀ m ∈ P, lo < m ∧ (m : ℝ) ≤ hi) (k : ℕ → ℝ) :
    ∫ x in lo..hi, (∑ m ∈ P, k m * (if (m : ℝ) ≤ x then (1 : ℝ) else 0)) * x⁻¹ ^ 2 =
      ∑ m ∈ P, k m * ((m : ℝ)⁻¹ - hi⁻¹) := by
  have hfun : (fun x : ℝ => (∑ m ∈ P, k m * (if (m : ℝ) ≤ x then (1 : ℝ) else 0)) * x⁻¹ ^ 2) =
      fun x => ∑ m ∈ P, k m * ((if (m : ℝ) ≤ x then (1 : ℝ) else 0) * x⁻¹ ^ 2) := by
    funext x
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have hterm_int : ∀ m ∈ P, IntervalIntegrable
      (fun x : ℝ => (if (m : ℝ) ≤ x then (1 : ℝ) else 0) * x⁻¹ ^ 2) volume lo hi := by
    intro m _
    have hfn : (fun x : ℝ => (if (m : ℝ) ≤ x then (1 : ℝ) else 0) * x⁻¹ ^ 2) =
        (Set.Ici (m : ℝ)).indicator (fun x : ℝ => x⁻¹ ^ 2) := by
      funext x
      by_cases h : (m : ℝ) ≤ x <;> simp [h]
    rw [hfn, intervalIntegrable_iff_integrableOn_Ioc_of_le hhi]
    exact ((cont_inv_sq hlo).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator
      measurableSet_Ici
  rw [hfun, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun m hm => ?_
    rw [intervalIntegral.integral_const_mul, term_integral hlo hhi (hP m hm).1 (hP m hm).2]
  · intro m hm
    exact (hterm_int m hm).const_mul _

/-- `x⁻¹` is continuous on `[lo, hi]` for `0 < lo`. -/
theorem cont_inv {lo hi : ℝ} (hlo : 0 < lo) : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc lo hi) :=
  continuousOn_id.inv₀ fun _ hx => (lt_of_lt_of_le hlo hx.1).ne'

/-- `P`-sums of the step function restricted to `[lo, x]` count `(lo, x]`. -/
theorem sum_ite_eq_count {lo x hi : ℝ} (hlo : 0 ≤ lo) (hx : lo ≤ x) (hxhi : x ≤ hi) (k : ℕ → ℝ) :
    ∑ m ∈ Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊, k m * (if (m : ℝ) ≤ x then (1 : ℝ) else 0) =
      ∑ m ∈ Finset.Ioc ⌊lo⌋₊ ⌊x⌋₊, k m := by
  have hx0 : 0 ≤ x := hlo.trans hx
  have h1 : ∀ m, k m * (if (m : ℝ) ≤ x then (1 : ℝ) else 0) = if (m : ℝ) ≤ x then k m else 0 := by
    intro m; split_ifs <;> simp
  simp only [h1]
  rw [← Finset.sum_filter]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩
    exact ⟨h1, (Nat.le_floor_iff hx0).mpr h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, h2.trans (Nat.floor_mono hxhi)⟩, (Nat.le_floor_iff hx0).mp h2⟩

theorem sum_integrable {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi) (P : Finset ℕ) (k : ℕ → ℝ) :
    IntervalIntegrable (fun x : ℝ => (∑ m ∈ P, k m * (if (m : ℝ) ≤ x then (1 : ℝ) else 0)) * x⁻¹ ^ 2)
      volume lo hi := by
  have hfun : (fun x : ℝ => (∑ m ∈ P, k m * (if (m : ℝ) ≤ x then (1 : ℝ) else 0)) * x⁻¹ ^ 2) =
      fun x => ∑ m ∈ P, k m * ((if (m : ℝ) ≤ x then (1 : ℝ) else 0) * x⁻¹ ^ 2) := by
    funext x
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have hterm : ∀ m : ℕ, IntervalIntegrable
      (fun x : ℝ => k m * ((if (m : ℝ) ≤ x then (1 : ℝ) else 0) * x⁻¹ ^ 2)) volume lo hi := by
    intro m
    have hfn : (fun x : ℝ => k m * ((if (m : ℝ) ≤ x then (1 : ℝ) else 0) * x⁻¹ ^ 2)) =
        fun x => k m * (Set.Ici (m : ℝ)).indicator (fun x : ℝ => x⁻¹ ^ 2) x := by
      funext x
      by_cases h : (m : ℝ) ≤ x <;> simp [h]
    rw [hfn, intervalIntegrable_iff_integrableOn_Ioc_of_le hhi]
    have hind : IntegrableOn ((Set.Ici (m : ℝ)).indicator (fun x : ℝ => x⁻¹ ^ 2)) (Set.Ioc lo hi) :=
      ((cont_inv_sq hlo).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator
        measurableSet_Ici
    exact hind.const_mul (k m)
  have hfun2 : (fun x : ℝ => ∑ m ∈ P, k m * ((if (m : ℝ) ≤ x then (1 : ℝ) else 0) * x⁻¹ ^ 2)) =
      ∑ m ∈ P, fun x : ℝ => k m * ((if (m : ℝ) ≤ x then (1 : ℝ) else 0) * x⁻¹ ^ 2) := by
    funext x
    simp [Finset.sum_apply]
  rw [hfun, hfun2]
  exact IntervalIntegrable.sum P (fun m _ => hterm m)

/-- `∫_lo^hi (x - lo) / D * x⁻² dx = (log (hi / lo) + lo / hi - 1) / D`. -/
theorem integral_T {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi) (D : ℝ) :
    ∫ x in lo..hi, (x - lo) / D * x⁻¹ ^ 2 = (Real.log (hi / lo) + lo / hi - 1) / D := by
  have hhi0 : 0 < hi := lt_of_lt_of_le hlo hhi
  have hpt : Set.EqOn (fun x : ℝ => (x - lo) / D * x⁻¹ ^ 2)
      (fun x : ℝ => (1 / D) * x⁻¹ - (lo / D) * x⁻¹ ^ 2) (Set.uIcc lo hi) := by
    intro x hx
    rw [Set.uIcc_of_le hhi] at hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le hlo hx.1).ne'
    field_simp
  have hinv : IntervalIntegrable (fun x : ℝ => x⁻¹) volume lo hi :=
    (cont_inv hlo).intervalIntegrable_of_Icc hhi
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_sub (hinv.const_mul _)
    ((integrable_inv_sq hlo hhi).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_inv_of_pos hlo hhi0, integral_inv_sq_eval hlo hhi]
  field_simp
  ring

theorem integrable_T {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi) (D : ℝ) :
    IntervalIntegrable (fun x : ℝ => (x - lo) / D * x⁻¹ ^ 2) volume lo hi :=
  have hc1 : ContinuousOn (fun x : ℝ => (x - lo) / D) (Set.Icc lo hi) :=
    ((continuous_id.sub continuous_const).div_const D).continuousOn
  (hc1.mul (cont_inv_sq hlo)).intervalIntegrable_of_Icc hhi

/-- The sharp bound: the window sum of the residue indicator against `log (hi/lo) / D`. -/
theorem main_bound {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi) {D : ℕ} (hD : 0 < D) (r : ℕ) :
    |(∑ n ∈ Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊, ind (n ≡ r [MOD D]) / n) - Real.log (hi / lo) / D| ≤ 1 / lo := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hhi0 : 0 < hi := lt_of_lt_of_le hlo hhi
  set P := Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊ with hPdef
  set k : ℕ → ℝ := fun n => ind (n ≡ r [MOD D]) with hkdef
  have hP : ∀ m ∈ P, lo < m ∧ (m : ℝ) ≤ hi := by
    intro m hm
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hm
    exact ⟨(Nat.floor_lt hlo.le).mp h1, (Nat.le_floor_iff hhi0.le).mp h2⟩
  set F : ℝ → ℝ := fun x => (∑ m ∈ P, k m * (if (m : ℝ) ≤ x then (1 : ℝ) else 0)) - (x - lo) / D
    with hFdef
  have hFbd : ∀ x ∈ Set.Icc lo hi, |F x| ≤ 1 := by
    intro x hx
    show |(∑ m ∈ P, k m * (if (m : ℝ) ≤ x then (1 : ℝ) else 0)) - (x - lo) / D| ≤ 1
    rw [sum_ite_eq_count hlo.le hx.1 hx.2 k]
    exact count_sub_le hlo.le hx.1 hD r
  have hN : ∑ m ∈ P, k m * (if (m : ℝ) ≤ hi then (1 : ℝ) else 0) = ∑ m ∈ P, k m := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [if_pos (hP m hm).2, mul_one]
  have hI := integral_sum_identity hlo hhi P hP k
  have hIint := sum_integrable hlo hhi P k
  have hTint := integrable_T hlo hhi D
  have hFint : ∫ x in lo..hi, F x * x⁻¹ ^ 2 =
      (∑ m ∈ P, k m * ((m : ℝ)⁻¹ - hi⁻¹)) - (Real.log (hi / lo) + lo / hi - 1) / D := by
    have hfun : (fun x : ℝ => F x * x⁻¹ ^ 2) =
        fun x => (∑ m ∈ P, k m * (if (m : ℝ) ≤ x then (1 : ℝ) else 0)) * x⁻¹ ^ 2 -
          (x - lo) / D * x⁻¹ ^ 2 := by
      funext x
      simp only [hFdef]
      ring
    rw [hfun, intervalIntegral.integral_sub hIint hTint, hI, integral_T hlo hhi D]
  have hFbound : |∫ x in lo..hi, F x * x⁻¹ ^ 2| ≤ lo⁻¹ - hi⁻¹ := by
    have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.Ioc lo hi →
        ‖F t * t⁻¹ ^ 2‖ ≤ (fun x : ℝ => x⁻¹ ^ 2) t := by
      refine Filter.Eventually.of_forall fun t ht => ?_
      have hb := hFbd t ⟨ht.1.le, ht.2⟩
      have hnn : (0 : ℝ) ≤ t⁻¹ ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
      exact mul_le_of_le_one_left hnn hb
    have h := intervalIntegral.norm_integral_le_of_norm_le hhi hae (integrable_inv_sq hlo hhi)
    rw [integral_inv_sq_eval hlo hhi, Real.norm_eq_abs] at h
    exact h
  have hsum_eq : ∑ m ∈ P, k m * ((m : ℝ)⁻¹ - hi⁻¹) =
      (∑ m ∈ P, k m / m) - (∑ m ∈ P, k m) * hi⁻¹ := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have hcountF : ∑ m ∈ P, k m = F hi + (hi - lo) / D := by
    have hFhi : F hi = (∑ m ∈ P, k m * (if (m : ℝ) ≤ hi then (1 : ℝ) else 0)) - (hi - lo) / D := rfl
    rw [hN] at hFhi
    linarith
  have hid : (hi - lo) / D * hi⁻¹ + (Real.log (hi / lo) + lo / hi - 1) / D =
      Real.log (hi / lo) / D := by
    field_simp
    ring
  have key : (∑ m ∈ P, k m / m) - Real.log (hi / lo) / D = (∫ x in lo..hi, F x * x⁻¹ ^ 2) + F hi * hi⁻¹ := by
    linear_combination -hFint - hsum_eq + hi⁻¹ * hcountF + hid
  show |(∑ m ∈ P, k m / m) - Real.log (hi / lo) / D| ≤ 1 / lo
  rw [key]
  have hFh : |F hi * hi⁻¹| ≤ hi⁻¹ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hhi0)]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hhi0.le) (hFbd hi ⟨hhi, le_rfl⟩)
  calc |(∫ x in lo..hi, F x * x⁻¹ ^ 2) + F hi * hi⁻¹|
      ≤ |∫ x in lo..hi, F x * x⁻¹ ^ 2| + |F hi * hi⁻¹| := abs_add_le _ _
    _ ≤ (lo⁻¹ - hi⁻¹) + hi⁻¹ := add_le_add hFbound hFh
    _ = 1 / lo := by ring

end L13Aux
end E424
end

section
/-
# Section 4 of the outline: L13. Un-normalised window sums, valid on arbitrarily short windows.
-/

open Finset

namespace E424

/-- **Lemma 13.** Log-count of a residue class. -/
theorem L13 (W : Win) (hlo : 0 < W.lo) (hhi : W.lo ≤ W.hi) (D r : ℕ) (hD : 0 < D) :
    |W.sum (fun n => ind (n ≡ r [MOD D])) - W.len / D| ≤ 1 / W.lo :=
  L13Aux.main_bound hlo hhi hD r

theorem sum_one_le (W : Win) (hlo : 0 < W.lo) (hhi : W.lo ≤ W.hi) :
    |W.sum (fun _ => 1) - W.len| ≤ 1 / W.lo := by
  have h := L13 W hlo hhi 1 0 one_pos
  have h1 : (fun n : ℕ => ind (n ≡ 0 [MOD 1])) = fun _ => 1 := by
    funext n; exact ind_true (Nat.modEq_one)
  rw [h1] at h
  simpa using h

/-- `W.sum g ≤ c (len + 1/lo)` when `g ≤ c`. -/
theorem sum_le_const (W : Win) (hlo : 0 < W.lo) (hhi : W.lo ≤ W.hi) {g : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ n ∈ W.pts, g n ≤ c) : W.sum g ≤ c * (W.len + 1 / W.lo) := by
  have h1 := (abs_le.mp (sum_one_le W hlo hhi)).2
  calc W.sum g ≤ W.sum fun _ => c * 1 := Win.sum_mono fun n hn => by rw [mul_one]; exact h n hn
    _ = c * W.sum fun _ => 1 := Win.sum_const_mul c
    _ ≤ _ := by gcongr; linarith

theorem E_le_const {η N : ℝ} (hη : 0 < η) {W : Win} (hW : W.Adm η N) {g : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ n ∈ W.pts, g n ≤ c) : W.E g ≤ c * (1 + 1 / (W.len * W.lo)) := by
  have hL := hW.len_pos hη
  have := sum_le_const W hW.lo_pos hW.lo_lt.le hc h
  unfold Win.E
  rw [div_le_iff₀ hL]
  refine this.trans (le_of_eq ?_)
  have := hW.lo_pos
  field_simp

end E424
end

section
/-
# Helpers for Section 4 (Moments)

Products of divisibility indicators, the expansion of `rc S n ^ 4` into tuples, and the bound on
rough divisors of `n ≤ z^k`.
-/

open Finset

namespace E424

theorem ind_mul4_dvd (a b c d n : ℕ) :
    ind (a ∣ n) * ind (b ∣ n) * ind (c ∣ n) * ind (d ∣ n) = ind (a.lcm (b.lcm (c.lcm d)) ∣ n) := by
  unfold ind
  by_cases ha : a ∣ n <;> by_cases hb : b ∣ n <;> by_cases hc : c ∣ n <;> by_cases hd : d ∣ n <;>
    simp [ha, hb, hc, hd, Nat.lcm_dvd_iff]

theorem rc_eq_ind (S : Finset ℕ) (n : ℕ) : rc S n = ∑ s ∈ S, ind (s ∣ n) := by
  rw [rc_eq_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold ind
  split_ifs <;> rfl

theorem rc_pow4 (S : Finset ℕ) (n : ℕ) :
    rc S n ^ 4 = ∑ s₁ ∈ S, ∑ s₂ ∈ S, ∑ s₃ ∈ S, ∑ s₄ ∈ S,
      ind (s₁.lcm (s₂.lcm (s₃.lcm s₄)) ∣ n) := by
  simp only [pow_succ, pow_zero, one_mul, rc_eq_ind, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ =>
    Finset.sum_congr rfl fun s₃ _ => Finset.sum_congr rfl fun s₄ _ => ?_
  rw [ind_mul4_dvd]
  congr 2
  ac_rfl

open scoped Classical in
/-- Rough divisors of `n` number at most `2^k` when `n ≤ z^k`. Each prime `p > z` dividing `n` at
most doubles the count, since `s ↦ s / p` injects the divisible rough divisors into those of `n / p`. -/
theorem rough_divisors_card (z : ℝ) (hz : 2 ≤ z) (k n : ℕ) (hn : 1 ≤ n) (hnk : (n : ℝ) ≤ z ^ k) :
    (n.divisors.filter (Rough z)).card ≤ 2 ^ k := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
  by_cases hp : ∃ p, p.Prime ∧ p ∣ n ∧ z < p
  · obtain ⟨p, hpr, hpn, hzp⟩ := hp
    have hp2 := hpr.two_le
    have hpos : 0 < p := hpr.pos
    set m := n / p with hm_def
    have hnm : n = p * m := (Nat.mul_div_cancel' hpn).symm
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [hnm, h, mul_zero] at hn; omega
      · exact h
    have hmn : m < n := by
      rw [hnm]; nlinarith
    -- the exponent drops by one
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
      cases k with
      | zero =>
        exfalso
        have : (p : ℝ) ≤ n := by exact_mod_cast Nat.le_of_dvd (by omega) hpn
        simp at hnk
        linarith
      | succ k' => exact ⟨k', rfl⟩
    have hmz : (m : ℝ) ≤ z ^ k' := by
      have hcast : (n : ℝ) = p * m := by exact_mod_cast hnm
      have hz0 : (0 : ℝ) < z := by linarith
      have h1 : (m : ℝ) * z ≤ (m : ℝ) * p := mul_le_mul_of_nonneg_left (by exact_mod_cast hzp.le) (by positivity)
      have h2 : (m : ℝ) * z ≤ z ^ k' * z := by
        rw [pow_succ] at hnk; nlinarith
      exact le_of_mul_le_mul_right h2 hz0
    have ihm := ih m hmn k' hm1 hmz
    have hsub : n.divisors.filter (Rough z) ⊆
        m.divisors.filter (Rough z) ∪ (m.divisors.filter (Rough z)).image (· * p) := by
      intro s hs
      rw [mem_filter, Nat.mem_divisors] at hs
      obtain ⟨⟨hsn, -⟩, hsr⟩ := hs
      by_cases hps : p ∣ s
      · obtain ⟨t, rfl⟩ := hps
        rw [mem_union, mem_image]
        right
        refine ⟨t, ?_, mul_comm _ _⟩
        rw [mem_filter, Nat.mem_divisors]
        refine ⟨⟨?_, by omega⟩, fun q hq hqt => hsr q hq (dvd_mul_of_dvd_right hqt p)⟩
        rw [hnm] at hsn
        exact Nat.dvd_of_mul_dvd_mul_left hpos hsn
      · rw [mem_union]
        left
        rw [mem_filter, Nat.mem_divisors]
        refine ⟨⟨?_, by omega⟩, hsr⟩
        have hcop : Nat.Coprime s p := (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hpr).mpr hps))
        rw [hnm] at hsn
        exact hcop.dvd_of_dvd_mul_left hsn
    calc (n.divisors.filter (Rough z)).card
        ≤ (m.divisors.filter (Rough z) ∪ (m.divisors.filter (Rough z)).image (· * p)).card :=
          card_le_card hsub
      _ ≤ (m.divisors.filter (Rough z)).card + ((m.divisors.filter (Rough z)).image (· * p)).card :=
          card_union_le _ _
      _ ≤ (m.divisors.filter (Rough z)).card + (m.divisors.filter (Rough z)).card :=
          Nat.add_le_add_left card_image_le _
      _ ≤ 2 ^ k' + 2 ^ k' := by omega
      _ = 2 ^ (k' + 1) := by ring
  · simp only [not_exists, not_and, not_lt] at hp
    have : n.divisors.filter (Rough z) ⊆ {1} := by
      intro s hs
      rw [mem_filter, Nat.mem_divisors] at hs
      obtain ⟨⟨hsn, -⟩, hsr⟩ := hs
      rw [mem_singleton]
      by_contra hne
      obtain ⟨q, hq, hqs⟩ := Nat.exists_prime_and_dvd hne
      exact absurd (hp q hq (hqs.trans hsn)) (not_le.mpr (hsr q hq hqs))
    exact (card_le_card this).trans (by simp [Nat.one_le_two_pow])




/-- Product of indicators is the indicator of the conjunction. -/
theorem ind_and_eq (p q : Prop) : ind p * ind q = ind (p ∧ q) := by
  unfold ind
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-- `(s - a % s) + a` is a multiple of `s`, so `n ≡ s - a % s` is the class where `s ∣ n + a`. -/
theorem neg_mod_add_dvd (s a : ℕ) (hs : 0 < s) : (s - a % s + a) % s = 0 := by
  have h1 := Nat.mod_add_div a s
  have h2 := Nat.mod_lt a hs
  have h3 : s - a % s + a = s * (1 + a / s) := by
    rw [mul_add, mul_one]
    generalize s * (a / s) = t at *
    omega
  rw [h3, Nat.mul_mod_right]

/-- Two divisibility indicators with shifts `a`, `b`: the window sum is at most `len · gcd/(s s')` plus
`1/lo` when `a ≡ b` mod `gcd s s'` (Chinese remainder), and `0` otherwise. -/
theorem pair_bound (W : Win) (hlo : 0 < W.lo) (hhi : W.lo ≤ W.hi) {s s' : ℕ} (hs : 0 < s) (hs' : 0 < s')
    (a b : ℕ) :
    W.sum (fun n => ind (s ∣ n + a) * ind (s' ∣ n + b)) ≤
      ind (a ≡ b [MOD Nat.gcd s s']) * (W.len * ((Nat.gcd s s' : ℝ) / ((s : ℝ) * s')) + 1 / W.lo) := by
  by_cases hc : a ≡ b [MOD Nat.gcd s s']
  · rw [ind_true hc, one_mul]
    have hs_pos : 0 < Nat.lcm s s' := Nat.lcm_pos hs hs'
    -- residues `c ≡ -a` mod s and `c' ≡ -b` mod s', compatible mod gcd
    have hc1 := neg_mod_add_dvd s a hs
    have hc2 := neg_mod_add_dvd s' b hs'
    have e1 : (s - a % s + a) ≡ 0 [MOD Nat.gcd s s'] :=
      Nat.ModEq.of_dvd (Nat.gcd_dvd_left s s') (Nat.modEq_zero_iff_dvd.2 (Nat.dvd_of_mod_eq_zero hc1))
    have e2 : (s' - b % s' + b) ≡ 0 [MOD Nat.gcd s s'] :=
      Nat.ModEq.of_dvd (Nat.gcd_dvd_right s s') (Nat.modEq_zero_iff_dvd.2 (Nat.dvd_of_mod_eq_zero hc2))
    have hc12 : (s - a % s) ≡ (s' - b % s') [MOD Nat.gcd s s'] :=
      Nat.ModEq.add_right_cancel' a ((e1.trans e2.symm).trans (Nat.ModEq.add_left (s' - b % s') hc.symm))
    obtain ⟨k, hk1, hk2⟩ : ∃ k, k ≡ s - a % s [MOD s] ∧ k ≡ s' - b % s' [MOD s'] :=
      ⟨_, (Nat.chineseRemainder' hc12).2⟩
    have hka : k + a ≡ 0 [MOD s] := (Nat.ModEq.add_right a hk1).trans (Nat.modEq_zero_iff_dvd.2 (Nat.dvd_of_mod_eq_zero hc1))
    have hkb : k + b ≡ 0 [MOD s'] := (Nat.ModEq.add_right b hk2).trans (Nat.modEq_zero_iff_dvd.2 (Nat.dvd_of_mod_eq_zero hc2))
    have key : ∀ n, (s ∣ n + a ∧ s' ∣ n + b) ↔ n ≡ k [MOD Nat.lcm s s'] := by
      intro n
      have ks : s ∣ n + a ↔ n ≡ k [MOD s] := by
        rw [← Nat.modEq_zero_iff_dvd]
        constructor
        · intro h; exact Nat.ModEq.add_right_cancel' a (h.trans hka.symm)
        · intro h; exact (Nat.ModEq.add_right a h).trans hka
      have ks' : s' ∣ n + b ↔ n ≡ k [MOD s'] := by
        rw [← Nat.modEq_zero_iff_dvd]
        constructor
        · intro h; exact Nat.ModEq.add_right_cancel' b (h.trans hkb.symm)
        · intro h; exact (Nat.ModEq.add_right b h).trans hkb
      rw [ks, ks']
      constructor
      · rintro ⟨h1, h2⟩; exact Nat.mod_lcm h1 h2
      · intro h; exact ⟨Nat.ModEq.of_dvd (Nat.dvd_lcm_left s s') h, Nat.ModEq.of_dvd (Nat.dvd_lcm_right s s') h⟩
    have hfun : (fun n => ind (s ∣ n + a) * ind (s' ∣ n + b)) = fun n => ind (n ≡ k [MOD Nat.lcm s s']) :=
      funext fun n => by rw [ind_and_eq]; exact ind_congr (key n)
    rw [hfun]
    have h13 := abs_le.mp (L13 W hlo hhi (Nat.lcm s s') k hs_pos)
    have hL : (Nat.lcm s s' : ℝ) * (Nat.gcd s s' : ℝ) = (s : ℝ) * s' := by
      exact_mod_cast (by rw [mul_comm]; exact Nat.gcd_mul_lcm s s')
    have hlen : W.len / (Nat.lcm s s' : ℝ) = W.len * ((Nat.gcd s s' : ℝ) / ((s : ℝ) * s')) := by
      have hL0 : (Nat.lcm s s' : ℝ) ≠ 0 := by exact_mod_cast hs_pos.ne'
      have hs0 : (s : ℝ) * s' ≠ 0 := by positivity
      rw [← hL]
      field_simp
    linarith [h13.2]
  · rw [ind_false hc, zero_mul]
    have hz : ∀ n, ind (s ∣ n + a) * ind (s' ∣ n + b) = 0 := by
      intro n
      unfold ind
      split_ifs with h1 h2 <;> try simp
      exfalso
      apply hc
      have g1 : Nat.gcd s s' ∣ n + a := (Nat.gcd_dvd_left s s').trans h1
      have g2 : Nat.gcd s s' ∣ n + b := (Nat.gcd_dvd_right s s').trans h2
      have e1 : n + a ≡ 0 [MOD Nat.gcd s s'] := Nat.modEq_zero_iff_dvd.2 g1
      have e2 : n + b ≡ 0 [MOD Nat.gcd s s'] := Nat.modEq_zero_iff_dvd.2 g2
      exact Nat.ModEq.add_left_cancel' n (e1.trans e2.symm)
    have : W.sum (fun n => ind (s ∣ n + a) * ind (s' ∣ n + b)) = 0 := by
      simp only [hz]
      simp [Win.sum]
    rw [this]



/-- Among `i' ∈ [1, H]`, those with `h1 * i ≡ h1 * i'` mod `g` (with `g` coprime to `h1`) are at most `H / g + 1`. -/
theorem count_row (H g h1 i : ℕ) (hcop : Nat.Coprime g h1) :
    ((Icc 1 H).filter (fun i' => h1 * i ≡ h1 * i' [MOD g])).card ≤ H / g + 1 := by
  have hcop' : Nat.gcd g h1 = 1 := hcop
  calc ((Icc 1 H).filter (fun i' => h1 * i ≡ h1 * i' [MOD g])).card
      ≤ (range (H / g + 1)).card := by
        refine card_le_card_of_injOn (fun x => x / g) ?_ ?_
        · intro x hx
          rw [mem_coe, mem_filter, mem_Icc] at hx
          rw [mem_coe, mem_range, Nat.lt_succ_iff]
          exact Nat.div_le_div_right hx.1.2
        · intro x hx y hy hxy
          rw [mem_coe, mem_filter] at hx hy
          have hmod : x ≡ y [MOD g] := by
            apply Nat.ModEq.cancel_left_of_coprime hcop'
            exact hx.2.symm.trans hy.2
          simp only at hxy
          have h1' := Nat.div_add_mod x g
          have h2' := Nat.div_add_mod y g
          unfold Nat.ModEq at hmod
          rw [hxy, hmod] at h1'
          omega
    _ = H / g + 1 := card_range _

/-- Per-pair bound used in Lemma 15: the compatible pairs over the shifts `h1 i` contribute at most
`1/(s s')`, plus `g/(H s s')` when `g > 1`. -/
theorem pair_count (H : ℕ) (hH : 1 ≤ H) (h1 g : ℕ) (hg : 0 < g) (hcop : Nat.Coprime g h1) (s s' : ℝ)
    (hs : 0 < s) (hs' : 0 < s') :
    (1 / (H : ℝ) ^ 2) * (∑ i ∈ Icc 1 H, ∑ i' ∈ Icc 1 H, ind (h1 * i ≡ h1 * i' [MOD g])) *
        ((g : ℝ) / (s * s')) ≤
      1 / (s * s') + (if 1 < g then (g : ℝ) / ((H : ℝ) * (s * s')) else 0) := by
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  have hrow : ∀ i ∈ Icc 1 H, ∑ i' ∈ Icc 1 H, ind (h1 * i ≡ h1 * i' [MOD g]) ≤ ((H / g + 1 : ℕ) : ℝ) := by
    intro i _
    have : ∑ i' ∈ Icc 1 H, ind (h1 * i ≡ h1 * i' [MOD g]) =
        (((Icc 1 H).filter (fun i' => h1 * i ≡ h1 * i' [MOD g])).card : ℝ) := by
      unfold ind
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun i' _ => ?_
      split_ifs <;> rfl
    rw [this]
    exact_mod_cast count_row H g h1 i hcop
  have hcard : ((Icc 1 H).card : ℝ) = H := by simp
  have hC : ∑ i ∈ Icc 1 H, ∑ i' ∈ Icc 1 H, ind (h1 * i ≡ h1 * i' [MOD g]) ≤
      (H : ℝ) * ((H / g + 1 : ℕ) : ℝ) := by
    calc _ ≤ ∑ i ∈ Icc 1 H, ((H / g + 1 : ℕ) : ℝ) := sum_le_sum hrow
      _ = (H : ℝ) * ((H / g + 1 : ℕ) : ℝ) := by rw [sum_const, nsmul_eq_mul, hcard]
  have hss : 0 < s * s' := mul_pos hs hs'
  have hdiv : (0 : ℝ) ≤ (g : ℝ) / (s * s') := by positivity
  by_cases hg1 : 1 < g
  · rw [if_pos hg1]
    have hq : ((H / g : ℕ) : ℝ) * g ≤ H := by exact_mod_cast Nat.div_mul_le_self H g
    have hstep : (1 / (H : ℝ) ^ 2) * (∑ i ∈ Icc 1 H, ∑ i' ∈ Icc 1 H, ind (h1 * i ≡ h1 * i' [MOD g])) *
        ((g : ℝ) / (s * s')) ≤ (1 / (H : ℝ) ^ 2) * ((H : ℝ) * ((H / g + 1 : ℕ) : ℝ)) * ((g : ℝ) / (s * s')) := by
      gcongr
    have heq : (1 / (H : ℝ) ^ 2) * ((H : ℝ) * ((H / g + 1 : ℕ) : ℝ)) * ((g : ℝ) / (s * s')) =
        (((H / g : ℕ) : ℝ) * g + g) / ((H : ℝ) * (s * s')) := by
      push_cast
      field_simp
    have hfin : (((H / g : ℕ) : ℝ) * g + g) / ((H : ℝ) * (s * s')) ≤
        1 / (s * s') + (g : ℝ) / ((H : ℝ) * (s * s')) := by
      have hsum : 1 / (s * s') + (g : ℝ) / ((H : ℝ) * (s * s')) = ((H : ℝ) + g) / ((H : ℝ) * (s * s')) := by
        have hH0 : (H : ℝ) ≠ 0 := by positivity
        field_simp
      rw [hsum]
      gcongr
    linarith
  · rw [if_neg hg1]
    have hg_one : g = 1 := by omega
    subst hg_one
    have hC1 : ∑ i ∈ Icc 1 H, ∑ i' ∈ Icc 1 H, ind (h1 * i ≡ h1 * i' [MOD 1]) ≤ (H : ℝ) * H := by
      calc _ ≤ ∑ i ∈ Icc 1 H, (H : ℝ) := sum_le_sum fun i _ =>
            (sum_le_sum fun i' _ => ind_le_one _).trans (by simp)
        _ = (H : ℝ) * H := by rw [sum_const, nsmul_eq_mul, hcard]
    have hH2 : (0 : ℝ) < (H : ℝ) ^ 2 := by positivity
    have : (1 / (H : ℝ) ^ 2) * (∑ i ∈ Icc 1 H, ∑ i' ∈ Icc 1 H, ind (h1 * i ≡ h1 * i' [MOD 1])) *
        (((1 : ℕ) : ℝ) / (s * s')) ≤ (1 / (H : ℝ) ^ 2) * ((H : ℝ) * H) * (((1 : ℕ) : ℝ) / (s * s')) := by
      gcongr
    have heq : (1 / (H : ℝ) ^ 2) * ((H : ℝ) * H) * (((1 : ℕ) : ℝ) / (s * s')) = 1 / (s * s') := by
      have hH0 : (H : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
    linarith



/-- Along a chain of blocks, `z j ^ 200 ≤ z j'` for `j < j'`. -/
theorem chain_lt (J : ℕ) (z : ℕ → ℝ) (hz : ∀ j, j < J → 1 ≤ z j)
    (hc : ∀ j, j + 1 < J → z j ^ 200 ≤ z (j + 1)) :
    ∀ j j', j < j' → j' < J → z j ^ 200 ≤ z j' := by
  intro j j' hjj' hj'J
  induction j' with
  | zero => omega
  | succ k ih =>
    by_cases hk : j < k
    · have h1 := ih hk (by omega)
      have h2 : z k ≤ z k ^ 200 := le_self_pow₀ (hz k (by omega)) (by norm_num)
      have h3 := hc k hj'J
      linarith
    · have : j = k := by omega
      subst this
      exact hc j hj'J

/-- Distinct blocks are coprime: a common prime would be `> z j'` and `≤ z j ^ 200`. -/
theorem cross_gcd (J : ℕ) (z : ℕ → ℝ) (S : ℕ → Finset ℕ) (hblk : ∀ j, j < J → 3 ≤ z j ∧ IsFam (z j) (S j))
    (hc : ∀ j, j + 1 < J → z j ^ 200 ≤ z (j + 1)) (j j' : ℕ) (hjj : j < j') (hj' : j' < J)
    {s s' : ℕ} (hs : s ∈ S j) (hs' : s' ∈ S j') : Nat.gcd s s' = 1 := by
  by_contra hne
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
  have hps : p ∣ s := hpg.trans (Nat.gcd_dvd_left _ _)
  have hps' : p ∣ s' := hpg.trans (Nat.gcd_dvd_right _ _)
  have hsz := (hblk j (by omega)).2
  have hsz' := (hblk j' hj').2
  have hj3 := (hblk j (by omega)).1
  have hspos : 0 < s := by
    have := (hsz s hs).1
    exact_mod_cast (by linarith : (0 : ℝ) < s)
  have h1 : (p : ℝ) ≤ z j ^ 200 :=
    (Nat.cast_le.mpr (Nat.le_of_dvd hspos hps)).trans (hsz s hs).2.1
  have h2 : z j' < p := (hsz' s' hs').2.2 p hp hps'
  have h3 := chain_lt J z (fun k hk => by linarith [(hblk k hk).1]) hc j j' hjj hj'
  linarith

/-- Summed over pairs in `T`, the gcd weights `gcd/(s s')` with `gcd > 1` total at most `J` times the
single-family bound: only pairs inside one block contribute. -/
theorem block_gcd_sum (J : ℕ) (T : Finset ℕ) (hT : IsBlocks J T) (CG : ℝ)
    (hCG : ∀ z : ℝ, 2 ≤ z → ∀ S : Finset ℕ, IsFam z S →
      ∑ s ∈ S, ∑ s' ∈ S, (Nat.gcd s s' : ℝ) / ((s : ℝ) * s') ≤ CG) :
    ∑ s ∈ T, ∑ s' ∈ T, (if 1 < Nat.gcd s s' then (Nat.gcd s s' : ℝ) / ((s : ℝ) * s') else 0) ≤ J * CG := by
  obtain ⟨z, S, hblk, hc, rfl⟩ := hT
  have hdisj : (↑(range J) : Set ℕ).PairwiseDisjoint S := by
    intro j hj j' hj' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro s hs hs'
    have hj1 : j < J := by simpa using hj
    have hj2 : j' < J := by simpa using hj'
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 := cross_gcd J z S hblk hc j j' h hj2 hs hs'
      rw [Nat.gcd_self] at h1
      subst h1
      have := ((hblk j hj1).2 1 hs).1
      norm_num at this
      linarith [(hblk j hj1).1]
    · have h1 := cross_gcd J z S hblk hc j' j h hj1 hs' hs
      rw [Nat.gcd_self] at h1
      subst h1
      have := ((hblk j' hj2).2 1 hs').1
      norm_num at this
      linarith [(hblk j' hj2).1]
  calc ∑ s ∈ (range J).biUnion S, ∑ s' ∈ (range J).biUnion S,
          (if 1 < Nat.gcd s s' then (Nat.gcd s s' : ℝ) / ((s : ℝ) * s') else 0)
      = ∑ j ∈ range J, ∑ s ∈ S j, ∑ s' ∈ (range J).biUnion S,
          (if 1 < Nat.gcd s s' then (Nat.gcd s s' : ℝ) / ((s : ℝ) * s') else 0) :=
        sum_biUnion hdisj
    _ = ∑ j ∈ range J, ∑ s ∈ S j, ∑ s' ∈ S j,
          (if 1 < Nat.gcd s s' then (Nat.gcd s s' : ℝ) / ((s : ℝ) * s') else 0) := by
        refine sum_congr rfl fun j hj => sum_congr rfl fun s hs => ?_
        rw [sum_biUnion hdisj, sum_eq_single j]
        · intro j' hj' hne
          apply sum_eq_zero
          intro s' hs'
          have hj1 : j < J := by simpa using hj
          have hj2 : j' < J := by simpa using hj'
          have hg : Nat.gcd s s' = 1 := by
            rcases lt_or_gt_of_ne hne with h | h
            · exact (Nat.gcd_comm _ _).trans (cross_gcd J z S hblk hc j' j h hj1 hs' hs)
            · exact cross_gcd J z S hblk hc j j' h hj2 hs hs'
          simp [hg]
        · intro hj_not
          exact absurd hj hj_not
    _ ≤ ∑ j ∈ range J, CG := by
        refine sum_le_sum fun j hj => ?_
        have hj1 : j < J := by simpa using hj
        calc _ ≤ ∑ s ∈ S j, ∑ s' ∈ S j, (Nat.gcd s s' : ℝ) / ((s : ℝ) * s') := by
              refine sum_le_sum fun s _ => sum_le_sum fun s' _ => ?_
              split_ifs
              · exact le_rfl
              · positivity
          _ ≤ CG := hCG (z j) (by linarith [(hblk j hj1).1]) (S j) (hblk j hj1).2
    _ = J * CG := by simp

/-- `s ∣ n + a` is the single residue class `n ≡ s - a % s` mod `s`. -/
theorem single_bound (W : Win) (hlo : 0 < W.lo) (hhi : W.lo ≤ W.hi) {s : ℕ} (hs : 0 < s) (a : ℕ) :
    W.len / s - 1 / W.lo ≤ W.sum (fun n => ind (s ∣ n + a)) := by
  have hk := neg_mod_add_dvd s a hs
  have hka : (s - a % s) + a ≡ 0 [MOD s] := Nat.modEq_zero_iff_dvd.2 (Nat.dvd_of_mod_eq_zero hk)
  have key : ∀ n, s ∣ n + a ↔ n ≡ s - a % s [MOD s] := by
    intro n
    rw [← Nat.modEq_zero_iff_dvd]
    constructor
    · intro h; exact Nat.ModEq.add_right_cancel' a (h.trans hka.symm)
    · intro h; exact (Nat.ModEq.add_right a h).trans hka
  have hfun : (fun n => ind (s ∣ n + a)) = fun n => ind (n ≡ s - a % s [MOD s]) :=
    funext fun n => ind_congr (key n)
  rw [hfun]
  have h13 := abs_le.mp (L13 W hlo hhi s (s - a % s) hs)
  linarith [h13.1]

/-- Rough integers at `z ≥ 3` are coprime to `54`. -/
theorem rough_coprime54 {z : ℝ} (hz : 3 ≤ z) {s : ℕ} (hs : Rough z s) : Nat.Coprime s 54 := by
  have h2 : ¬ 2 ∣ s := fun h => by have := hs 2 Nat.prime_two h; norm_num at this; linarith
  have h3 : ¬ 3 ∣ s := fun h => by have := hs 3 Nat.prime_three h; norm_num at this; linarith
  have c2 : Nat.Coprime s 2 := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2)
  have c3 : Nat.Coprime s 3 := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3)
  have : (54 : ℕ) = 2 * 3 ^ 3 := by norm_num
  rw [this]
  exact Nat.Coprime.mul_right c2 (Nat.Coprime.pow_right 3 c3)

/-- Members of a union of blocks are coprime to `54` and positive. -/
theorem blocks_coprime {J : ℕ} {T : Finset ℕ} (hT : IsBlocks J T) :
    ∀ s ∈ T, Nat.Coprime s 54 ∧ 0 < s := by
  obtain ⟨z, S, hblk, -, rfl⟩ := hT
  intro s hs
  rw [mem_biUnion] at hs
  obtain ⟨j, hj, hsj⟩ := hs
  have hj' : j < J := by simpa using hj
  obtain ⟨h3, hfam⟩ := hblk j hj'
  obtain ⟨hz, -, hr⟩ := hfam s hsj
  refine ⟨rough_coprime54 h3 hr, ?_⟩
  have h0 : (0 : ℝ) < s := by linarith
  exact_mod_cast h0

/-- Expansion of the squared block average into products of divisibility indicators. -/
theorem sq_expand (T I : Finset ℕ) (H : ℕ) (hH : 1 ≤ H) (M : ℝ) (n h1 : ℕ) :
    ((∑ i ∈ I, rc T (n + h1 * i)) / H - M) ^ 2 =
      (1 / (H : ℝ) ^ 2) * (∑ i ∈ I, ∑ j ∈ I, ∑ s ∈ T, ∑ s' ∈ T,
          ind (s ∣ n + h1 * i) * ind (s' ∣ n + h1 * j)) -
        (2 * M / H) * (∑ i ∈ I, ∑ s ∈ T, ind (s ∣ n + h1 * i)) + M ^ 2 := by
  have hH0 : (H : ℝ) ≠ 0 := by
    have : (0 : ℝ) < H := by exact_mod_cast hH
    exact this.ne'
  simp only [rc_eq_ind]
  have e1 : (∑ i ∈ I, ∑ s ∈ T, ind (s ∣ n + h1 * i)) ^ 2 =
      ∑ i ∈ I, ∑ j ∈ I, ∑ s ∈ T, ∑ s' ∈ T, ind (s ∣ n + h1 * i) * ind (s' ∣ n + h1 * j) := by
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [sum_mul_sum]
  have e2 : ((∑ i ∈ I, ∑ s ∈ T, ind (s ∣ n + h1 * i)) / H - M) ^ 2 =
      (∑ i ∈ I, ∑ s ∈ T, ind (s ∣ n + h1 * i)) ^ 2 / (H : ℝ) ^ 2 -
        (2 * M / H) * (∑ i ∈ I, ∑ s ∈ T, ind (s ∣ n + h1 * i)) + M ^ 2 := by
    field_simp
    ring
  rw [e2, e1]
  ring

/-- Swap the two index pairs of a four-fold sum, so the divisor pair `(s, s')` is outermost. -/
theorem sum_swap4 (I T : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ i ∈ I, ∑ j ∈ I, ∑ s ∈ T, ∑ s' ∈ T, f i j s s' =
      ∑ s ∈ T, ∑ s' ∈ T, ∑ i ∈ I, ∑ j ∈ I, f i j s s' := by
  calc ∑ i ∈ I, ∑ j ∈ I, ∑ s ∈ T, ∑ s' ∈ T, f i j s s'
      = ∑ i ∈ I, ∑ s ∈ T, ∑ j ∈ I, ∑ s' ∈ T, f i j s s' :=
        sum_congr rfl fun i _ => sum_comm
    _ = ∑ s ∈ T, ∑ i ∈ I, ∑ j ∈ I, ∑ s' ∈ T, f i j s s' := sum_comm
    _ = ∑ s ∈ T, ∑ s' ∈ T, ∑ i ∈ I, ∑ j ∈ I, f i j s s' :=
        sum_congr rfl fun s _ => by
          calc ∑ i ∈ I, ∑ j ∈ I, ∑ s' ∈ T, f i j s s'
              = ∑ i ∈ I, ∑ s' ∈ T, ∑ j ∈ I, f i j s s' :=
                sum_congr rfl fun i _ => sum_comm
            _ = ∑ s' ∈ T, ∑ i ∈ I, ∑ j ∈ I, f i j s s' := sum_comm

end E424
end

section
/-
# Erdős 424: helpers for tool T10 (Mertens). Mathlib only.

Chain. `Pn n = ∑_{p ≤ n} log p / p = log n + O(1)` from Legendre's formula and Chebyshev's
`θ x ≤ log 4 · x`. Abel summation with `f t = (log t)⁻¹` then gives
`∑_{u<p≤v} 1/p = log (log v / log u) + O(1 / log u)`. The product bounds follow from
`1 + x ≤ exp x` applied to each factor.
-/

open Finset MeasureTheory

namespace E424.T10Aux

/-- The weight `log k / k` at primes, `0` elsewhere. -/
noncomputable def cw (k : ℕ) : ℝ := if k.Prime then Real.log k / k else 0

/-- `Pn n = ∑_{k ≤ n} cw k = ∑_{p ≤ n} log p / p`. -/
noncomputable def Pn (n : ℕ) : ℝ := ∑ k ∈ Icc 0 n, cw k

/-- Sum of `8 k^{-7/4}`, which bounds `∑_p log p / (p (p-1))`. -/
noncomputable def K0 : ℝ := ∑' k : ℕ, 8 * ((k : ℝ) ^ ((7 : ℝ) / 4))⁻¹

lemma K0_nonneg : 0 ≤ K0 :=
  tsum_nonneg fun k => mul_nonneg (by norm_num) (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg k) _))

lemma Pn_eq_filter (n : ℕ) : Pn n = ∑ p ∈ (Icc 0 n).filter Nat.Prime, Real.log p / p := by
  unfold Pn cw
  rw [Finset.sum_filter]

/- ## Factorials -/

lemma log_factorial_ge (n : ℕ) : (n : ℝ) * Real.log n - n ≤ Real.log n.factorial := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  have hl := Real.log_le_log (div_pos (pow_pos hn' n) hf) h
  rw [Real.log_div (pow_pos hn' n).ne' hf.ne', Real.log_pow, Real.log_exp] at hl
  linarith

lemma log_factorial_le (n : ℕ) : Real.log n.factorial ≤ n * Real.log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  have := Real.log_le_log hf h
  rwa [Real.log_pow] at this

lemma log_factorial_eq (n : ℕ) : Real.log n.factorial =
    ∑ p ∈ n.factorial.primeFactors, (n.factorial.factorization p : ℝ) * Real.log p := by
  conv_lhs => rw [Real.log_nat_eq_sum_factorization]
  simp [Finsupp.sum, Nat.support_factorization]

/-- `p ≤ n` gives `⌊n/p⌋ ≤ v_p(n!)`. -/
lemma nat_div_le_factorization {p n : ℕ} (hp : p.Prime) :
    n / p ≤ n.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (n := n) (b := Nat.log p n + 2) (by omega)]
  have h1 : 1 ∈ Ico 1 (Nat.log p n + 2) := by simp
  have := Finset.single_le_sum (f := fun i => n / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

lemma primes_subset_primeFactors (n : ℕ) :
    (Icc 0 n).filter Nat.Prime ⊆ n.factorial.primeFactors := by
  intro p hp
  rw [Finset.mem_filter, Finset.mem_Icc] at hp
  rw [Nat.mem_primeFactors]
  exact ⟨hp.2, (hp.2.dvd_factorial).mpr hp.1.2, n.factorial_ne_zero⟩

lemma primeFactors_subset_primes (n : ℕ) :
    n.factorial.primeFactors ⊆ (Icc 0 n).filter Nat.Prime := by
  intro p hp
  rw [Nat.mem_primeFactors] at hp
  obtain ⟨hp, hdvd, -⟩ := hp
  rw [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨Nat.zero_le _, (hp.dvd_factorial).mp hdvd⟩, hp⟩

/- ## Discrete Mertens bounds for `Pn` -/

/-- Lower bound on `log n!` from `v_p(n!) ≥ ⌊n/p⌋`. -/
lemma weighted_le_log_factorial (n : ℕ) :
    ∑ p ∈ (Icc 0 n).filter Nat.Prime, ((n : ℝ) / p - 1) * Real.log p ≤ Real.log n.factorial := by
  rw [log_factorial_eq]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (primes_subset_primeFactors n) ?_)
  · apply Finset.sum_le_sum
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    have h1 : ((n / p : ℕ) : ℝ) ≤ (n.factorial.factorization p : ℝ) := by
      exact_mod_cast nat_div_le_factorization hp.2
    have h2 : (n : ℝ) / p - 1 ≤ ((n / p : ℕ) : ℝ) := by
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
      have hm := Nat.mod_lt n hp.2.pos
      have : (n : ℝ) < (p : ℝ) * (n / p : ℕ) + p := by
        have hd := Nat.div_add_mod n p
        have : n < p * (n / p) + p := by omega
        exact_mod_cast this
      rw [div_sub_one hp0.ne', div_le_iff₀ hp0]
      nlinarith
    have h3 : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    exact mul_le_mul_of_nonneg_right (h2.trans h1) h3
  · intro p _ _
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

/-- `Pn n ≤ log n + log 4`. -/
lemma Pn_le (n : ℕ) : Pn n ≤ Real.log n + Real.log 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Pn, cw]
    exact Real.log_nonneg (by norm_num)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := weighted_le_log_factorial n
  have h2 := log_factorial_le n
  have h3 := Chebyshev.theta_le_log4_mul_x (x := (n : ℝ)) hn'.le
  have htheta : ∑ p ∈ (Icc 0 n).filter Nat.Prime, Real.log p = Chebyshev.theta n := by
    rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast]
  have hsplit : ∑ p ∈ (Icc 0 n).filter Nat.Prime, ((n : ℝ) / p - 1) * Real.log p
      = n * Pn n - Chebyshev.theta n := by
    rw [← htheta, Pn_eq_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsplit] at h1
  have h4 : (n : ℝ) * Pn n ≤ (n : ℝ) * (Real.log n + Real.log 4) := by
    rw [mul_add]
    rw [mul_comm (Real.log 4)] at h3
    linarith
  exact le_of_mul_le_mul_left h4 hn'

lemma log_div_le_rpow (k : ℕ) (hk : 2 ≤ k) :
    Real.log k / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 8 * ((k : ℝ) ^ ((7 : ℝ) / 4))⁻¹ := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : (0 : ℝ) < k := by linarith
  have hden : (0 : ℝ) < k * ((k : ℝ) - 1) := mul_pos hpos (by linarith)
  have hr : 0 < (k : ℝ) ^ ((7 : ℝ) / 4) := Real.rpow_pos_of_pos hpos _
  have hlog : Real.log k ≤ 4 * (k : ℝ) ^ ((1 : ℝ) / 4) := by
    have h := Real.log_le_rpow_div hpos.le (by norm_num : (0 : ℝ) < 1 / 4)
    rwa [show (k : ℝ) ^ ((1 : ℝ) / 4) / ((1 : ℝ) / 4) = 4 * (k : ℝ) ^ ((1 : ℝ) / 4) by ring]
      at h
  have hmul : (k : ℝ) ^ ((7 : ℝ) / 4) * (k : ℝ) ^ ((1 : ℝ) / 4) = (k : ℝ) ^ 2 := by
    rw [← Real.rpow_add hpos, show (7 : ℝ) / 4 + 1 / 4 = 2 by norm_num, Real.rpow_two]
  have key : Real.log k * (k : ℝ) ^ ((7 : ℝ) / 4) ≤ 8 * (k * ((k : ℝ) - 1)) := by
    calc Real.log k * (k : ℝ) ^ ((7 : ℝ) / 4)
        ≤ 4 * (k : ℝ) ^ ((1 : ℝ) / 4) * (k : ℝ) ^ ((7 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right hlog hr.le
      _ = 4 * ((k : ℝ) ^ ((7 : ℝ) / 4) * (k : ℝ) ^ ((1 : ℝ) / 4)) := by ring
      _ = 4 * (k : ℝ) ^ 2 := by rw [hmul]
      _ ≤ 8 * (k * ((k : ℝ) - 1)) := by nlinarith
  rw [div_le_iff₀ hden]
  have e : 8 * ((k : ℝ) ^ ((7 : ℝ) / 4))⁻¹ * (k * ((k : ℝ) - 1))
      = (8 * (k * ((k : ℝ) - 1))) / (k : ℝ) ^ ((7 : ℝ) / 4) := by ring
  rw [e, le_div_iff₀ hr]
  exact key

/-- `∑_{p ≤ n} log p / (p (p-1)) ≤ K0`. -/
lemma sum_log_div_le (n : ℕ) :
    ∑ p ∈ (Icc 0 n).filter Nat.Prime, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ K0 := by
  have hsum : Summable (fun k : ℕ => 8 * ((k : ℝ) ^ ((7 : ℝ) / 4))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 8
  have hnn : ∀ k : ℕ, 0 ≤ 8 * ((k : ℝ) ^ ((7 : ℝ) / 4))⁻¹ := fun k => by positivity
  calc ∑ p ∈ (Icc 0 n).filter Nat.Prime, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ p ∈ (Icc 0 n).filter Nat.Prime, 8 * ((p : ℝ) ^ ((7 : ℝ) / 4))⁻¹ := by
        apply Finset.sum_le_sum
        intro p hp
        exact log_div_le_rpow p (Nat.Prime.two_le (Finset.mem_filter.mp hp).2)
    _ ≤ ∑ p ∈ Icc 0 n, 8 * ((p : ℝ) ^ ((7 : ℝ) / 4))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun k _ _ => hnn k)
    _ ≤ K0 := hsum.sum_le_tsum _ (fun k _ => hnn k)

/-- `log n! ≤ n P(n) + n K0` via Legendre's `v_p(n!) ≤ n/(p-1)`. -/
lemma log_factorial_le_Pn (n : ℕ) : Real.log n.factorial ≤ n * Pn n + n * K0 := by
  rw [log_factorial_eq]
  calc ∑ p ∈ n.factorial.primeFactors, (n.factorial.factorization p : ℝ) * Real.log p
      ≤ ∑ p ∈ (Icc 0 n).filter Nat.Prime, (n.factorial.factorization p : ℝ) * Real.log p :=
        Finset.sum_le_sum_of_subset_of_nonneg (primeFactors_subset_primes n)
          (fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p))
    _ ≤ ∑ p ∈ (Icc 0 n).filter Nat.Prime,
          (n : ℝ) * (Real.log p / p + Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpp := (Finset.mem_filter.mp hp).2
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
        have hp0 : (p : ℝ) ≠ 0 := by positivity
        have hp1 : (p : ℝ) - 1 ≠ 0 := by intro h; linarith
        have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub hpp.one_le, Nat.cast_one]
        have hle : (n.factorial.factorization p : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) := by
          have h := Nat.factorization_factorial_le_div_pred hpp n
          calc (n.factorial.factorization p : ℝ) ≤ ((n / (p - 1) : ℕ) : ℝ) := by exact_mod_cast h
            _ ≤ (n : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
            _ = (n : ℝ) / ((p : ℝ) - 1) := by rw [hcast]
        have hid : (n : ℝ) * (Real.log p / p + Real.log p / ((p : ℝ) * ((p : ℝ) - 1)))
            = (n : ℝ) / ((p : ℝ) - 1) * Real.log p := by
          field_simp
          ring
        rw [hid]
        exact mul_le_mul_of_nonneg_right hle (Real.log_natCast_nonneg p)
    _ = n * Pn n + n * ∑ p ∈ (Icc 0 n).filter Nat.Prime,
          Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by
        rw [Pn_eq_filter]
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ n * Pn n + n * K0 := by
        have := sum_log_div_le n
        gcongr

/-- Lower bound `log n - 1 - K0 ≤ Pn n` from `n log n - n ≤ log n!` and `log n! ≤ n Pn n + n K0`. -/
lemma log_sub_le_Pn (n : ℕ) : Real.log n - 1 - K0 ≤ Pn n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Pn, cw]
    linarith [K0_nonneg]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := log_factorial_ge n
  have h2 := log_factorial_le_Pn n
  have h3 : (n : ℝ) * (Real.log n - 1 - K0) = n * Real.log n - n - n * K0 := by ring
  have h4 : (n : ℝ) * (Real.log n - 1 - K0) ≤ n * Pn n := by linarith
  exact le_of_mul_le_mul_left h4 hn'

/-- `|Pn n - log n| ≤ log 4 + 1 + |K0|` for every `n`. -/
lemma Pn_abs_le (n : ℕ) : |Pn n - Real.log n| ≤ Real.log 4 + 1 + |K0| := by
  have h1 := Pn_le n
  have h2 := log_sub_le_Pn n
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]
  constructor <;> linarith [neg_abs_le K0, le_abs_self K0, abs_nonneg K0]

/- ## Pn bounded on the real line -/

/-- `|Pn ⌊t⌋ - log t| ≤ K` for all `t ≥ 1`. -/
lemma Pn_floor_bound : ∃ K, 0 < K ∧ ∀ t : ℝ, 1 ≤ t → |Pn ⌊t⌋₊ - Real.log t| ≤ K := by
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨Real.log 4 + 1 + |K0| + Real.log 2, by linarith [abs_nonneg K0], fun t ht => ?_⟩
  have hf : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht)
  have hfl : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
  have hlt : t < ⌊t⌋₊ + 1 := Nat.lt_floor_add_one t
  have hfpos : (1 : ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast hf
  have hlog1 : Real.log ⌊t⌋₊ ≤ Real.log t := Real.log_le_log (by linarith) hfl
  have hlog2 : Real.log t ≤ Real.log ⌊t⌋₊ + Real.log 2 := by
    have h2f : t ≤ 2 * (⌊t⌋₊ : ℝ) := by linarith
    have hpos : (0 : ℝ) < ⌊t⌋₊ := by linarith
    have := Real.log_le_log (by linarith) h2f
    rw [Real.log_mul (by norm_num) hpos.ne'] at this
    linarith
  have h1 := Pn_abs_le ⌊t⌋₊
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

/- ## Abel summation -/

lemma hasDerivAt_inv_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun s => (Real.log s)⁻¹) (-t⁻¹ / (Real.log t) ^ 2) t :=
  (Real.hasDerivAt_log (by linarith : (0 : ℝ) < t).ne').inv (Real.log_pos ht).ne'

lemma continuousOn_inv_log_Ici {u : ℝ} (hu : 2 ≤ u) : ContinuousOn Real.log (Set.Ici u) := by
  intro t ht
  have ht' : u ≤ t := ht
  have h0 : t ≠ 0 := by intro h; linarith
  exact (Real.continuousAt_log h0).continuousWithinAt

/-- The derivative `-t⁻¹ / (log t)^2` of `(log t)⁻¹`, continuous on `[u, ∞)`. -/
lemma continuousOn_g {u : ℝ} (hu : 2 ≤ u) :
    ContinuousOn (fun t : ℝ => -t⁻¹ / (Real.log t) ^ 2) (Set.Ici u) := by
  intro t ht
  have ht' : u ≤ t := ht
  have h0 : t ≠ 0 := by intro h; linarith
  have hl : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
  apply ContinuousAt.continuousWithinAt
  exact ((continuousAt_inv₀ h0).neg).div ((Real.continuousAt_log h0).pow 2) (pow_ne_zero 2 hl)

lemma integral_g (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v) :
    ∫ t in Set.Ioc u v, -t⁻¹ / (Real.log t) ^ 2 = (Real.log v)⁻¹ - (Real.log u)⁻¹ := by
  have hint : IntervalIntegrable (fun t : ℝ => -t⁻¹ / (Real.log t) ^ 2) MeasureTheory.volume u v :=
    ((continuousOn_g hu).mono (by rw [Set.uIcc_of_le huv]; exact Set.Icc_subset_Ici_self)).intervalIntegrable
  rw [← intervalIntegral.integral_of_le huv,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => (Real.log s)⁻¹)
      (f' := fun t => -t⁻¹ / (Real.log t) ^ 2)
      (fun x hx => hasDerivAt_inv_log (by rw [Set.uIcc_of_le huv] at hx; linarith [hx.1])) hint]

lemma integral_log_part (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v) :
    ∫ t in Set.Ioc u v, (-t⁻¹ / (Real.log t) ^ 2) * Real.log t =
      -(Real.log (Real.log v) - Real.log (Real.log u)) := by
  have hderiv : ∀ x ∈ Set.uIcc u v, HasDerivAt (fun s => -Real.log (Real.log s))
      ((-x⁻¹ / (Real.log x) ^ 2) * Real.log x) x := by
    intro x hx
    rw [Set.uIcc_of_le huv] at hx
    have hx1 : 1 < x := by linarith [hx.1]
    have hlx : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
    have hx0 : x ≠ 0 := (by linarith : (0 : ℝ) < x).ne'
    have h : HasDerivAt (fun y => -Real.log (Real.log y)) (-(x⁻¹ / Real.log x)) x :=
      ((Real.hasDerivAt_log hx0).log hlx).neg
    exact h.congr_deriv (by field_simp)
  have hint : IntervalIntegrable (fun t : ℝ => (-t⁻¹ / (Real.log t) ^ 2) * Real.log t)
      MeasureTheory.volume u v := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le huv]
    exact ((continuousOn_g hu).mono Set.Icc_subset_Ici_self).mul
      ((continuousOn_inv_log_Ici hu).mono Set.Icc_subset_Ici_self)
  rw [← intervalIntegral.integral_of_le huv,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => -Real.log (Real.log s))
      (f' := fun t => (-t⁻¹ / (Real.log t) ^ 2) * Real.log t) hderiv hint]
  ring

/-- The error term of Abel summation: `|∫ g (Pn - log)| ≤ K / log u`. -/
lemma integral_err_le {K : ℝ} (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v)
    (hK : ∀ t : ℝ, 1 ≤ t → |Pn ⌊t⌋₊ - Real.log t| ≤ K) :
    |∫ t in Set.Ioc u v, (-t⁻¹ / (Real.log t) ^ 2) * (Pn ⌊t⌋₊ - Real.log t)| ≤
      K * (Real.log u)⁻¹ := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 1 le_rfl)
  have hlu : 0 < Real.log u := Real.log_pos (by linarith)
  have hlv : Real.log u ≤ Real.log v := Real.log_le_log (by linarith) huv
  have hlv0 : 0 < Real.log v := lt_of_lt_of_le hlu hlv
  have hgI : IntegrableOn (fun t : ℝ => -t⁻¹ / (Real.log t) ^ 2) (Set.Ioc u v) :=
    ((continuousOn_g hu).mono Set.Icc_subset_Ici_self).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hbound_int : IntegrableOn (fun t : ℝ => K * -(-t⁻¹ / (Real.log t) ^ 2)) (Set.Ioc u v) :=
    (hgI.neg).const_mul K
  have hae : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc u v)),
      ‖(-t⁻¹ / (Real.log t) ^ 2) * (Pn ⌊t⌋₊ - Real.log t)‖ ≤ K * -(-t⁻¹ / (Real.log t) ^ 2) := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun t ht => ?_
    have ht0 : 0 < t := by linarith [ht.1]
    have ht1 : 1 < t := by linarith [ht.1]
    have hgnn : 0 ≤ -(-t⁻¹ / (Real.log t) ^ 2) := by
      rw [neg_div, neg_neg]
      exact div_nonneg (inv_nonneg.mpr ht0.le) (sq_nonneg _)
    have hgabs : |-t⁻¹ / (Real.log t) ^ 2| = -(-t⁻¹ / (Real.log t) ^ 2) :=
      abs_of_nonpos (by linarith)
    rw [Real.norm_eq_abs, abs_mul, hgabs, mul_comm K]
    exact mul_le_mul_of_nonneg_left (hK t ht1.le) hgnn
  calc |∫ t in Set.Ioc u v, (-t⁻¹ / (Real.log t) ^ 2) * (Pn ⌊t⌋₊ - Real.log t)|
      = ‖∫ t in Set.Ioc u v, (-t⁻¹ / (Real.log t) ^ 2) * (Pn ⌊t⌋₊ - Real.log t)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ t in Set.Ioc u v, K * -(-t⁻¹ / (Real.log t) ^ 2) :=
        MeasureTheory.norm_integral_le_of_norm_le hbound_int hae
    _ = K * ((Real.log u)⁻¹ - (Real.log v)⁻¹) := by
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_neg, integral_g u v hu huv]
        ring
    _ ≤ K * (Real.log u)⁻¹ :=
        mul_le_mul_of_nonneg_left (by linarith [inv_nonneg.mpr hlv0.le]) hK0

/-- The Abel weights `(log k)⁻¹ * cw k` over `(⌊u⌋, ⌊v⌋]` are the primes' `1/p`. -/
lemma sum_Ioc_inv_eq (u v : ℝ) :
    ∑ k ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, (Real.log k)⁻¹ * cw k = ∑ p ∈ primesIoc u v, 1 / (p : ℝ) := by
  unfold primesIoc
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  unfold cw
  split_ifs with hk
  · have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk.two_le
    have hl : Real.log k ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hk0 : (k : ℝ) ≠ 0 := by intro h; linarith
    rw [← mul_div_assoc, inv_mul_cancel₀ hl]
  · simp

/-- Abel summation: `∑_{u<p≤v} 1/p` as boundary terms minus an integral against `Pn`. -/
lemma abel_sum_eq (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v) :
    ∑ p ∈ primesIoc u v, 1 / (p : ℝ) =
      (Real.log v)⁻¹ * Pn ⌊v⌋₊ - (Real.log u)⁻¹ * Pn ⌊u⌋₊ -
        ∫ t in Set.Ioc u v, (-t⁻¹ / (Real.log t) ^ 2) * Pn ⌊t⌋₊ := by
  have hu0 : (0 : ℝ) ≤ u := by linarith
  have hgcont : ContinuousOn (fun t : ℝ => -t⁻¹ / (Real.log t) ^ 2) (Set.Icc u v) :=
    (continuousOn_g hu).mono Set.Icc_subset_Ici_self
  have hf_diff : ∀ t ∈ Set.Icc u v, DifferentiableAt ℝ (fun s => (Real.log s)⁻¹) t :=
    fun t ht => (hasDerivAt_inv_log (by linarith [ht.1])).differentiableAt
  have hint : IntegrableOn (deriv fun s => (Real.log s)⁻¹) (Set.Icc u v) := by
    refine IntegrableOn.congr_fun hgcont.integrableOn_Icc (fun t ht => ?_) measurableSet_Icc
    exact (hasDerivAt_inv_log (by linarith [ht.1])).deriv.symm
  have h := sum_mul_eq_sub_sub_integral_mul cw hu0 huv hf_diff hint
  beta_reduce at h
  have hR : ∫ t in Set.Ioc u v, deriv (fun s : ℝ => (Real.log s)⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, cw k
      = ∫ t in Set.Ioc u v, (-t⁻¹ / (Real.log t) ^ 2) * Pn ⌊t⌋₊ := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
    have ht1 : 1 < t := by linarith [ht.1]
    rw [(hasDerivAt_inv_log ht1).deriv]
    rfl
  rw [sum_Ioc_inv_eq u v, hR] at h
  exact h

/- ## Mertens for `∑_{u<p≤v} 1/p` -/

lemma mertens_bound : ∃ C > 0, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
    |∑ p ∈ primesIoc u v, 1 / (p : ℝ) - Real.log (Real.log v / Real.log u)| ≤ C / Real.log u := by
  obtain ⟨K, hK0, hK⟩ := Pn_floor_bound
  refine ⟨3 * K, by linarith, fun u v hu huv => ?_⟩
  have hlu : 0 < Real.log u := Real.log_pos (by linarith)
  have hlv : Real.log u ≤ Real.log v := Real.log_le_log (by linarith) huv
  have hlv0 : 0 < Real.log v := lt_of_lt_of_le hlu hlv
  have hgcont : ContinuousOn (fun t : ℝ => -t⁻¹ / (Real.log t) ^ 2) (Set.Icc u v) :=
    (continuousOn_g hu).mono Set.Icc_subset_Ici_self
  have hglogI : IntegrableOn (fun t : ℝ => (-t⁻¹ / (Real.log t) ^ 2) * Real.log t) (Set.Ioc u v) :=
    ((hgcont.mul ((continuousOn_inv_log_Ici hu).mono Set.Icc_subset_Ici_self)).integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hgPI : IntegrableOn (fun t : ℝ => (-t⁻¹ / (Real.log t) ^ 2) * Pn ⌊t⌋₊) (Set.Ioc u v) :=
    (integrableOn_mul_sum_Icc cw (m := 0) (by linarith) hgcont.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hgerrI : IntegrableOn (fun t : ℝ => (-t⁻¹ / (Real.log t) ^ 2) * (Pn ⌊t⌋₊ - Real.log t))
      (Set.Ioc u v) :=
    (hgPI.sub hglogI).congr_fun (fun t _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioc
  have hsplit : ∫ t in Set.Ioc u v, (-t⁻¹ / (Real.log t) ^ 2) * Pn ⌊t⌋₊ =
      (∫ t in Set.Ioc u v, (-t⁻¹ / (Real.log t) ^ 2) * Real.log t) +
        ∫ t in Set.Ioc u v, (-t⁻¹ / (Real.log t) ^ 2) * (Pn ⌊t⌋₊ - Real.log t) := by
    rw [← MeasureTheory.integral_add hglogI hgerrI]
    congr 1
    funext t
    ring
  have hE := integral_err_le (K := K) u v hu huv hK
  have hlogdiv : Real.log (Real.log v / Real.log u) = Real.log (Real.log v) - Real.log (Real.log u) :=
    Real.log_div hlv0.ne' hlu.ne'
  have hv1 : (Real.log v)⁻¹ * Real.log v = 1 := inv_mul_cancel₀ hlv0.ne'
  have hu1 : (Real.log u)⁻¹ * Real.log u = 1 := inv_mul_cancel₀ hlu.ne'
  have hbv : |(Real.log v)⁻¹ * (Pn ⌊v⌋₊ - Real.log v)| ≤ K * (Real.log u)⁻¹ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hlv0)]
    have h1 := hK v (by linarith)
    have h2 : (Real.log v)⁻¹ ≤ (Real.log u)⁻¹ := inv_anti₀ hlu hlv
    calc (Real.log v)⁻¹ * |Pn ⌊v⌋₊ - Real.log v| ≤ (Real.log u)⁻¹ * K :=
          mul_le_mul h2 h1 (abs_nonneg _) (inv_nonneg.mpr hlu.le)
      _ = K * (Real.log u)⁻¹ := mul_comm _ _
  have hbu : |(Real.log u)⁻¹ * (Pn ⌊u⌋₊ - Real.log u)| ≤ K * (Real.log u)⁻¹ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hlu)]
    have h1 := hK u (by linarith)
    calc (Real.log u)⁻¹ * |Pn ⌊u⌋₊ - Real.log u| ≤ (Real.log u)⁻¹ * K :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hlu.le)
      _ = K * (Real.log u)⁻¹ := mul_comm _ _
  rw [abel_sum_eq u v hu huv, hsplit, integral_log_part u v hu huv, hlogdiv]
  set E := ∫ t in Set.Ioc u v, (-t⁻¹ / (Real.log t) ^ 2) * (Pn ⌊t⌋₊ - Real.log t) with hEdef
  set bv := (Real.log v)⁻¹ * (Pn ⌊v⌋₊ - Real.log v) with hbvdef
  set bu := (Real.log u)⁻¹ * (Pn ⌊u⌋₊ - Real.log u) with hbudef
  have key : (Real.log v)⁻¹ * Pn ⌊v⌋₊ - (Real.log u)⁻¹ * Pn ⌊u⌋₊ -
      (-(Real.log (Real.log v) - Real.log (Real.log u)) + E) -
      (Real.log (Real.log v) - Real.log (Real.log u)) = bv - bu - E := by
    rw [hbvdef, hbudef]
    linear_combination hv1 - hu1
  rw [key, div_eq_mul_inv]
  have h3 : |bv - bu - E| ≤ |bv| + |bu| + |E| :=
    (abs_sub _ _).trans (by linarith [abs_sub bv bu])
  have hEabs : |E| ≤ K * (Real.log u)⁻¹ := hE
  linarith

/- ## Products -/

lemma two_le_of_mem_primesIoc {u v : ℝ} {p : ℕ} (hp : p ∈ primesIoc u v) : (2 : ℝ) ≤ p := by
  have := (Finset.mem_filter.mp hp).2.two_le
  exact_mod_cast this

lemma sum_inv_sq_primes_le (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v) :
    ∑ p ∈ primesIoc u v, ((p : ℝ) ^ 2)⁻¹ ≤ 1 / 2 := by
  have hk : 2 ≤ ⌊u⌋₊ := Nat.le_floor (by exact_mod_cast hu)
  have hkn : ⌊u⌋₊ ≤ ⌊v⌋₊ := Nat.floor_le_floor huv
  have hk' : (2 : ℝ) ≤ ⌊u⌋₊ := by exact_mod_cast hk
  have hsub : primesIoc u v ⊆ Ioc ⌊u⌋₊ ⌊v⌋₊ := Finset.filter_subset _ _
  calc ∑ p ∈ primesIoc u v, ((p : ℝ) ^ 2)⁻¹
      ≤ ∑ p ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, ((p : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
    _ ≤ (⌊u⌋₊ : ℝ)⁻¹ - (⌊v⌋₊ : ℝ)⁻¹ := sum_Ioc_inv_sq_le_sub (by omega) hkn
    _ ≤ 1 / 2 := by
        have h1 : (⌊u⌋₊ : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hk'
        have h2 : (0 : ℝ) ≤ (⌊v⌋₊ : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
        norm_num at h1 ⊢
        linarith

lemma one_div_sub_le {p : ℝ} (hp : 2 ≤ p) : 1 / (p - 1) ≤ 1 / p + 2 * (p ^ 2)⁻¹ := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have e : 2 * (p ^ 2)⁻¹ = 2 / p ^ 2 := by ring
  rw [e, div_add_div _ _ hp0.ne' (pow_pos hp0 2).ne',
    div_le_div_iff₀ hp1 (mul_pos hp0 (pow_pos hp0 2))]
  nlinarith [mul_nonneg hp0.le (sub_nonneg.mpr hp)]

lemma sum_inv_sub_le (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v) :
    ∑ p ∈ primesIoc u v, 1 / ((p : ℝ) - 1) ≤ ∑ p ∈ primesIoc u v, 1 / (p : ℝ) + 1 := by
  calc ∑ p ∈ primesIoc u v, 1 / ((p : ℝ) - 1)
      ≤ ∑ p ∈ primesIoc u v, (1 / (p : ℝ) + 2 * ((p : ℝ) ^ 2)⁻¹) :=
        Finset.sum_le_sum fun p hp => one_div_sub_le (two_le_of_mem_primesIoc hp)
    _ = ∑ p ∈ primesIoc u v, 1 / (p : ℝ) + ∑ p ∈ primesIoc u v, 2 * ((p : ℝ) ^ 2)⁻¹ :=
        Finset.sum_add_distrib
    _ ≤ ∑ p ∈ primesIoc u v, 1 / (p : ℝ) + 1 := by
        have := sum_inv_sq_primes_le u v hu huv
        rw [← Finset.mul_sum]
        linarith

lemma one_sub_inv_nonneg {p : ℝ} (hp : 2 ≤ p) : 0 ≤ 1 - 1 / p := by
  have : 1 / p ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  linarith

lemma prod_upper (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v) :
    ∏ p ∈ primesIoc u v, (1 - 1 / (p : ℝ))⁻¹ ≤
      Real.exp (∑ p ∈ primesIoc u v, 1 / (p : ℝ) + 1) := by
  calc ∏ p ∈ primesIoc u v, (1 - 1 / (p : ℝ))⁻¹
      ≤ ∏ p ∈ primesIoc u v, Real.exp (1 / ((p : ℝ) - 1)) := by
        apply Finset.prod_le_prod
        · intro p hp
          exact inv_nonneg.mpr (one_sub_inv_nonneg (two_le_of_mem_primesIoc hp))
        · intro p hp
          have hp2 := two_le_of_mem_primesIoc hp
          have hp0 : (p : ℝ) ≠ 0 := by intro h; linarith
          have hp1 : (p : ℝ) - 1 ≠ 0 := by intro h; linarith
          have e : (1 - 1 / (p : ℝ))⁻¹ = 1 + 1 / ((p : ℝ) - 1) := by
            field_simp
            ring
          rw [e]
          linarith [Real.add_one_le_exp (1 / ((p : ℝ) - 1))]
    _ = Real.exp (∑ p ∈ primesIoc u v, 1 / ((p : ℝ) - 1)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (∑ p ∈ primesIoc u v, 1 / (p : ℝ) + 1) :=
        Real.exp_le_exp.mpr (sum_inv_sub_le u v hu huv)

lemma prod_lower (u v : ℝ) :
    ∏ p ∈ primesIoc u v, (1 - 1 / (p : ℝ)) ≤ Real.exp (-∑ p ∈ primesIoc u v, 1 / (p : ℝ)) := by
  calc ∏ p ∈ primesIoc u v, (1 - 1 / (p : ℝ))
      ≤ ∏ p ∈ primesIoc u v, Real.exp (-(1 / (p : ℝ))) := by
        apply Finset.prod_le_prod
        · intro p hp
          exact one_sub_inv_nonneg (two_le_of_mem_primesIoc hp)
        · intro p hp
          linarith [Real.add_one_le_exp (-(1 / (p : ℝ)))]
    _ = Real.exp (∑ p ∈ primesIoc u v, -(1 / (p : ℝ))) := (Real.exp_sum _ _).symm
    _ = Real.exp (-∑ p ∈ primesIoc u v, 1 / (p : ℝ)) := by rw [Finset.sum_neg_distrib]

lemma mertens_prod_bound : ∃ C > 0, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
    ∏ p ∈ primesIoc u v, (1 - 1 / (p : ℝ))⁻¹ ≤ C * Real.log v / Real.log u ∧
    ∏ p ∈ primesIoc u v, (1 - 1 / (p : ℝ)) ≤ C * Real.log u / Real.log v := by
  obtain ⟨C0, hC0, hS⟩ := mertens_bound
  refine ⟨Real.exp (C0 / Real.log 2 + 1), Real.exp_pos _, fun u v hu huv => ?_⟩
  have hlu : 0 < Real.log u := Real.log_pos (by linarith)
  have hlv : Real.log u ≤ Real.log v := Real.log_le_log (by linarith) huv
  have hlv0 : 0 < Real.log v := lt_of_lt_of_le hlu hlv
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2u : Real.log 2 ≤ Real.log u := Real.log_le_log (by norm_num) hu
  have hS' := abs_le.mp (hS u v hu huv)
  have hCu : C0 / Real.log u ≤ C0 / Real.log 2 := div_le_div_of_nonneg_left hC0.le hl2 hl2u
  have hE1 : Real.exp (C0 / Real.log u) ≤ Real.exp (C0 / Real.log 2 + 1) :=
    Real.exp_le_exp.mpr (by linarith)
  have hL : Real.exp (Real.log (Real.log v / Real.log u)) = Real.log v / Real.log u :=
    Real.exp_log (div_pos hlv0 hlu)
  constructor
  · calc ∏ p ∈ primesIoc u v, (1 - 1 / (p : ℝ))⁻¹
        ≤ Real.exp (∑ p ∈ primesIoc u v, 1 / (p : ℝ) + 1) := prod_upper u v hu huv
      _ ≤ Real.exp (Real.log (Real.log v / Real.log u) + C0 / Real.log u + 1) :=
          Real.exp_le_exp.mpr (by linarith [hS'.2])
      _ = Real.exp (Real.log (Real.log v / Real.log u)) * (Real.exp (C0 / Real.log u) * Real.exp 1) := by
          rw [Real.exp_add, Real.exp_add, mul_assoc]
      _ ≤ Real.exp (Real.log (Real.log v / Real.log u)) * (Real.exp (C0 / Real.log 2) * Real.exp 1) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hCu) (Real.exp_pos 1).le
      _ = Real.exp (C0 / Real.log 2 + 1) * (Real.log v / Real.log u) := by
          rw [hL, Real.exp_add]
          ring
      _ = Real.exp (C0 / Real.log 2 + 1) * Real.log v / Real.log u := (mul_div_assoc _ _ _).symm
  · calc ∏ p ∈ primesIoc u v, (1 - 1 / (p : ℝ))
        ≤ Real.exp (-∑ p ∈ primesIoc u v, 1 / (p : ℝ)) := prod_lower u v
      _ ≤ Real.exp (-Real.log (Real.log v / Real.log u) + C0 / Real.log u) :=
          Real.exp_le_exp.mpr (by linarith [hS'.1])
      _ = Real.exp (-Real.log (Real.log v / Real.log u)) * Real.exp (C0 / Real.log u) :=
          Real.exp_add _ _
      _ ≤ Real.exp (-Real.log (Real.log v / Real.log u)) * Real.exp (C0 / Real.log 2 + 1) :=
          mul_le_mul_of_nonneg_left hE1 (Real.exp_pos _).le
      _ = Real.exp (C0 / Real.log 2 + 1) * Real.log u / Real.log v := by
          rw [Real.exp_neg, hL, inv_div]
          ring

end E424.T10Aux
end

section
/-
# Erdős 424: tool T10. Absolute existential constants; Mathlib only.

The proofs live in `E424/Tools/T10Aux.lean` (Mertens' estimates via Legendre and Chebyshev, then
Abel summation).
-/

open Finset

namespace E424

/-- **T10**, Mertens. -/
theorem T10_mertens : ∃ C > 0, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
    |∑ p ∈ primesIoc u v, 1 / (p : ℝ) - Real.log (Real.log v / Real.log u)| ≤ C / Real.log u :=
  T10Aux.mertens_bound

/-- **T10**, product form. Follows from `T10_mertens`. -/
theorem T10_mertens_prod : ∃ C > 0, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
    ∏ p ∈ primesIoc u v, (1 - 1 / (p : ℝ))⁻¹ ≤ C * Real.log v / Real.log u ∧
    ∏ p ∈ primesIoc u v, (1 - 1 / (p : ℝ)) ≤ C * Real.log u / Real.log v :=
  T10Aux.mertens_prod_bound

end E424
end

section
/-
# Erdős 424: helpers for T2. Layered Brun-Hooley weights on subsets of a finite set.
Weights are functions on finite sets of primes; `x p` plays the role of `1/p`.
-/

open Finset

namespace E424.BH

/-- Truncated Möbius function on sets. -/
noncomputable def tr (b : ℕ) (B : Finset ℕ) : ℝ := if #B ≤ b then (-1) ^ #B else 0

/-- `∑_{E ⊆ D ⊆ S} f(D) ∏_{p ∈ D} x_p`. -/
noncomputable def cs (x : ℕ → ℝ) (S : Finset ℕ) (f : Finset ℕ → ℝ) (E : Finset ℕ) : ℝ :=
  ∑ D ∈ S.powerset with E ⊆ D, f D * ∏ p ∈ D, x p

lemma cs_empty (x : ℕ → ℝ) (S : Finset ℕ) (f : Finset ℕ → ℝ) :
    cs x S f ∅ = ∑ D ∈ S.powerset, f D * ∏ p ∈ D, x p := by simp [cs]

/-- Bonferroni with weights. -/
lemma bonf (x : ℕ → ℝ) (T : Finset ℕ) (hx : ∀ p ∈ T, 0 ≤ x p ∧ x p ≤ 1) : ∀ b : ℕ,
    0 ≤ (-1 : ℝ) ^ b * (∑ B ∈ T.powerset, tr b B * ∏ p ∈ B, x p - ∏ p ∈ T, (1 - x p)) := by
  induction T using Finset.induction_on with
  | empty => intro b; simp [tr]
  | insert a s ha ih =>
    have hs : ∀ p ∈ s, 0 ≤ x p ∧ x p ≤ 1 := fun p hp => hx p (mem_insert_of_mem hp)
    have hxa := hx a (mem_insert_self a s)
    have hV : 0 ≤ ∏ p ∈ s, (1 - x p) := prod_nonneg fun p hp => by linarith [(hs p hp).2]
    intro b
    rw [sum_powerset_insert ha, prod_insert ha]
    rcases b with _ | b
    · have h0 : ∑ t ∈ s.powerset, tr 0 (insert a t) * ∏ p ∈ insert a t, x p = 0 := by
        refine sum_eq_zero fun t ht => ?_
        have : a ∉ t := fun h => ha (mem_powerset.1 ht h)
        simp [tr, card_insert_of_notMem this]
      have := ih hs 0
      rw [h0]
      simp only [pow_zero, one_mul] at this ⊢
      nlinarith
    · have h1 : ∑ t ∈ s.powerset, tr (b + 1) (insert a t) * ∏ p ∈ insert a t, x p =
          - x a * ∑ t ∈ s.powerset, tr b t * ∏ p ∈ t, x p := by
        rw [mul_sum]
        refine sum_congr rfl fun t ht => ?_
        have hat : a ∉ t := fun h => ha (mem_powerset.1 ht h)
        rw [prod_insert hat]
        simp only [tr, card_insert_of_notMem hat, add_le_add_iff_right]
        split_ifs <;> ring
      have i1 := ih hs (b + 1)
      have i2 := mul_nonneg hxa.1 (ih hs b)
      rw [h1]
      rw [pow_succ] at i1 ⊢
      nlinarith

/-- Elementary symmetric sums are at most `L^k/k!`. -/
lemma esymm_le (x : ℕ → ℝ) (T : Finset ℕ) (hx : ∀ p ∈ T, 0 ≤ x p) : ∀ k : ℕ,
    (∑ B ∈ T.powerset with #B = k, ∏ p ∈ B, x p) ≤ (∑ p ∈ T, x p) ^ k / (k.factorial : ℝ) := by
  induction T using Finset.induction_on with
  | empty =>
    intro k
    rcases k with _ | k
    · simp [filter_singleton]
    · simp [filter_singleton]
  | insert a s ha ih =>
    have hs : ∀ p ∈ s, 0 ≤ x p := fun p hp => hx p (mem_insert_of_mem hp)
    have hxa := hx a (mem_insert_self a s)
    have hL : 0 ≤ ∑ p ∈ s, x p := sum_nonneg hs
    intro k
    rw [sum_filter, sum_powerset_insert ha, sum_insert ha, ← sum_filter]
    rcases k with _ | k
    · have h0 : ∑ t ∈ s.powerset, (if #(insert a t) = 0 then ∏ p ∈ insert a t, x p else 0) = 0 := by
        refine sum_eq_zero fun t ht => ?_
        simp
      have := ih hs 0
      rw [h0]
      simpa using this
    · have h1 : ∑ t ∈ s.powerset, (if #(insert a t) = k + 1 then ∏ p ∈ insert a t, x p else 0) =
          x a * ∑ t ∈ s.powerset with #t = k, ∏ p ∈ t, x p := by
        rw [sum_filter, mul_sum]
        refine sum_congr rfl fun t ht => ?_
        have hat : a ∉ t := fun h => ha (mem_powerset.1 ht h)
        rw [prod_insert hat, card_insert_of_notMem hat]
        simp
      rw [h1]
      have i1 := ih hs (k + 1)
      have i2 := mul_le_mul_of_nonneg_left (ih hs k) hxa
      set L := ∑ p ∈ s, x p
      have hb : L ^ (k + 1) + (k + 1) * x a * L ^ k ≤ (x a + L) ^ (k + 1) := by
        clear i1 i2 h1
        induction k with
        | zero => simp; linarith
        | succ k ihk =>
          have hxL : 0 ≤ x a + L := by linarith
          have := mul_le_mul_of_nonneg_left ihk hxL
          have h3 : 0 ≤ (k + 1) * x a ^ 2 * L ^ k := by positivity
          push_cast
          calc _ ≤ (x a + L) * (L ^ (k + 1) + (k + 1) * x a * L ^ k) := by
                ring_nf at h3 ⊢; linarith
            _ ≤ _ := by rw [pow_succ' (x a + L) (k + 1)]; exact this
      have hf : (0 : ℝ) < ((k + 1).factorial : ℝ) := by positivity
      have hf' : (0 : ℝ) < (k.factorial : ℝ) := by positivity
      have e : x a * (L ^ k / (k.factorial : ℝ)) =
          ((k + 1) * x a * L ^ k) / ((k + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; field_simp
      calc _ ≤ L ^ (k + 1) / ((k + 1).factorial : ℝ) + x a * (L ^ k / (k.factorial : ℝ)) :=
            add_le_add i1 i2
        _ = (L ^ (k + 1) + (k + 1) * x a * L ^ k) / ((k + 1).factorial : ℝ) := by
            rw [e, add_div]
        _ ≤ _ := by gcongr

/-- Sums over subsets of a disjoint union factor. -/
lemma sum_split {S T R : Finset ℕ} (hd : Disjoint S T) (hR : R ⊆ S ∪ T) (f g : Finset ℕ → ℝ) :
    ∑ D ∈ R.powerset, f (D ∩ S) * g (D ∩ T) =
      (∑ A ∈ (R ∩ S).powerset, f A) * ∑ B ∈ (R ∩ T).powerset, g B := by
  rw [sum_mul_sum, ← sum_product']
  have hdd : ∀ a, a ∈ S → a ∉ T := fun a h => disjoint_left.1 hd h
  refine sum_nbij' (fun D => (D ∩ S, D ∩ T)) (fun q => q.1 ∪ q.2) ?_ ?_ ?_ ?_ ?_
  · intro D hD
    simp only [mem_product, mem_powerset] at hD ⊢
    exact ⟨inter_subset_inter_right hD, inter_subset_inter_right hD⟩
  · rintro ⟨A, B⟩ h
    simp only [mem_product, mem_powerset] at h ⊢
    exact union_subset (h.1.trans inter_subset_left) (h.2.trans inter_subset_left)
  · intro D hD
    simp only [mem_powerset] at hD ⊢
    rw [← inter_union_distrib_left, inter_eq_left]
    exact hD.trans hR
  · rintro ⟨A, B⟩ h
    simp only [mem_product, mem_powerset] at h
    have hA : ∀ a ∈ A, a ∈ S := fun a ha => (mem_inter.1 (h.1 ha)).2
    have hB : ∀ a ∈ B, a ∈ T := fun a ha => (mem_inter.1 (h.2 ha)).2
    ext a <;> grind
  · intro D _; rfl

lemma prod_split {S T D : Finset ℕ} (hd : Disjoint S T) (hD : D ⊆ S ∪ T) (x : ℕ → ℝ) :
    ∏ p ∈ D, x p = (∏ p ∈ D ∩ S, x p) * ∏ p ∈ D ∩ T, x p := by
  rw [← prod_union (hd.mono inter_subset_right inter_subset_right), ← inter_union_distrib_left,
    inter_eq_left.2 hD]

lemma cs_split {S T E : Finset ℕ} (hd : Disjoint S T) (hE : E ⊆ S ∪ T) (x : ℕ → ℝ)
    (f g : Finset ℕ → ℝ) :
    cs x (S ∪ T) (fun D => f (D ∩ S) * g (D ∩ T)) E = cs x S f (E ∩ S) * cs x T g (E ∩ T) := by
  unfold cs
  rw [sum_filter, sum_filter, sum_filter]
  have h := sum_split hd (Subset.refl (S ∪ T))
    (fun A => if E ∩ S ⊆ A then f A * ∏ p ∈ A, x p else 0)
    (fun B => if E ∩ T ⊆ B then g B * ∏ p ∈ B, x p else 0)
  rw [union_inter_cancel_left, union_inter_cancel_right] at h
  rw [← h]
  refine sum_congr rfl fun D hD => ?_
  have hD' := mem_powerset.1 hD
  rw [prod_split hd hD' x]
  by_cases hED : E ⊆ D
  · rw [if_pos hED, if_pos (inter_subset_inter_right hED), if_pos (inter_subset_inter_right hED)]
    ring
  · rw [if_neg hED]
    by_cases h1 : E ∩ S ⊆ D ∩ S
    · have h2 : ¬ E ∩ T ⊆ D ∩ T := by
        intro h2
        apply hED
        intro a ha
        rcases mem_union.1 (hE ha) with h | h
        · exact (mem_inter.1 (h1 (mem_inter.2 ⟨ha, h⟩))).1
        · exact (mem_inter.1 (h2 (mem_inter.2 ⟨ha, h⟩))).1
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

lemma cs_sub (x : ℕ → ℝ) (S : Finset ℕ) (f g : Finset ℕ → ℝ) (E : Finset ℕ) :
    cs x S (fun D => f D - g D) E = cs x S f E - cs x S g E := by
  unfold cs
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun D _ => by ring

/-- `∑_{F ⊆ B ⊆ T} |f(B)| x(B) ≤ x(F) ∏ (1 + x)` for `|f| ≤ 1`. -/
lemma abs_cs_le (x : ℕ → ℝ) {T F : Finset ℕ} (hx : ∀ p ∈ T, 0 ≤ x p) (hF : F ⊆ T)
    (f : Finset ℕ → ℝ) (hf : ∀ B, |f B| ≤ 1) :
    |cs x T f F| ≤ (∏ p ∈ F, x p) * ∏ p ∈ T, (1 + x p) := by
  have hw : ∀ B ⊆ T, 0 ≤ ∏ p ∈ B, x p := fun B hB => prod_nonneg fun p hp => hx p (hB hp)
  have he : ∑ B ∈ T.powerset with F ⊆ B, ∏ p ∈ B, x p =
      (∏ p ∈ F, x p) * ∏ p ∈ T \ F, (1 + x p) := by
    rw [prod_one_add, mul_sum]
    refine sum_nbij' (fun B => B \ F) (fun B => F ∪ B) ?_ ?_ ?_ ?_ ?_
    · intro B hB
      simp only [mem_filter, mem_powerset] at hB ⊢
      exact sdiff_subset_sdiff hB.1 (Subset.refl _)
    · intro B hB
      simp only [mem_filter, mem_powerset] at hB ⊢
      exact ⟨union_subset hF (hB.trans sdiff_subset), subset_union_left⟩
    · intro B hB
      simp only [mem_filter, mem_powerset] at hB
      exact union_sdiff_of_subset hB.2
    · intro B hB
      simp only [mem_powerset] at hB
      rw [union_sdiff_cancel_left]
      exact (disjoint_sdiff).mono_right hB
    · intro B hB
      simp only [mem_filter, mem_powerset] at hB
      rw [mul_comm, prod_sdiff hB.2]
  calc |cs x T f F| ≤ ∑ B ∈ T.powerset with F ⊆ B, |f B * ∏ p ∈ B, x p| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ B ∈ T.powerset with F ⊆ B, ∏ p ∈ B, x p := by
        refine sum_le_sum fun B hB => ?_
        have := hw B (mem_powerset.1 (mem_filter.1 hB).1)
        rw [abs_mul, abs_of_nonneg this]
        exact mul_le_of_le_one_left this (hf B)
    _ = (∏ p ∈ F, x p) * ∏ p ∈ T \ F, (1 + x p) := he
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (hw F hF)
        rw [← prod_sdiff hF]
        refine le_mul_of_one_le_right (prod_nonneg fun p hp => ?_) ?_
        · linarith [hx p (mem_sdiff.1 hp).1]
        · refine (prod_const_one (s := F)).symm.trans_le ?_
          exact prod_le_prod (fun _ _ => zero_le_one) fun p hp => by linarith [hx p (hF hp)]

/-- Sieve weights `lp, lm` on the subsets of `S` with loss `t` and levels `Qp, Qm`. -/
structure Sys (x : ℕ → ℝ) (S : Finset ℕ) (t Qp Qm : ℝ) (lp lm : Finset ℕ → ℝ) : Prop where
  lo : ∀ R ⊆ S, ∑ D ∈ R.powerset, lm D ≤ if R = ∅ then 1 else 0
  hi : ∀ R ⊆ S, (if R = ∅ then (1 : ℝ) else 0) ≤ ∑ D ∈ R.powerset, lp D
  abs_lp : ∀ D, |lp D| ≤ 1
  supp_p : ∀ D ⊆ S, lp D ≠ 0 → (∏ p ∈ D, (p : ℝ)) ≤ Qp
  supp_m : ∀ D ⊆ S, lm D ≠ 0 → (∏ p ∈ D, (p : ℝ)) ≤ Qm
  V_le : ∏ p ∈ S, (1 - x p) ≤ cs x S lp ∅
  le_V : cs x S lm ∅ ≤ ∏ p ∈ S, (1 - x p)
  ratio : (1 - t) * cs x S lp ∅ ≤ cs x S lm ∅
  coef_p : ∀ E ⊆ S, |cs x S lp E| ≤ cs x S lp ∅ * (12 ^ #E * ∏ p ∈ E, x p)
  coef_m : ∀ E ⊆ S, |cs x S lm E| ≤ (1 + t) * cs x S lp ∅ * (24 ^ #E * ∏ p ∈ E, x p)

/-- The empty system. -/
lemma sys_empty (x : ℕ → ℝ) {t Qp Qm : ℝ} (ht : 0 ≤ t) (hp : 1 ≤ Qp) (hm : 1 ≤ Qm) :
    Sys x ∅ t Qp Qm (fun _ => 1) (fun _ => 1) := by
  have h : cs x ∅ (fun _ => 1) ∅ = 1 := by simp [cs]
  refine ⟨?_, ?_, by simp, ?_, ?_, by simp [h], by simp [h], by simp [h, ht], ?_, ?_⟩
  · intro R hR; simp [subset_empty.1 hR]
  · intro R hR; simp [subset_empty.1 hR]
  · intro R hR; simpa [subset_empty.1 hR] using hp
  · intro R hR; simpa [subset_empty.1 hR] using hm
  · intro R hR; simp [subset_empty.1 hR, h]
  · intro R hR; simp [subset_empty.1 hR, h, ht]

/-- One layer `T` with truncation `b`, loss `ε`. -/
structure Layer (x : ℕ → ℝ) (T : Finset ℕ) (ε w : ℝ) (b : ℕ) (yp ym : Finset ℕ → ℝ) : Prop where
  lo : ∀ R ⊆ T, ∑ D ∈ R.powerset, ym D ≤ if R = ∅ then 1 else 0
  hi : ∀ R ⊆ T, (if R = ∅ then (1 : ℝ) else 0) ≤ ∑ D ∈ R.powerset, yp D
  abs_yp : ∀ D, |yp D| ≤ 1
  supp_p : ∀ D ⊆ T, yp D ≠ 0 → (∏ p ∈ D, (p : ℝ)) ≤ w ^ b
  supp_m : ∀ D ⊆ T, yp D - ym D ≠ 0 → (∏ p ∈ D, (p : ℝ)) ≤ w ^ (b + 1)
  pos : 0 < cs x T yp ∅
  V_le : ∏ p ∈ T, (1 - x p) ≤ cs x T yp ∅
  le_V : cs x T ym ∅ ≤ ∏ p ∈ T, (1 - x p)
  loss_nonneg : 0 ≤ cs x T yp ∅ - cs x T ym ∅
  loss : cs x T yp ∅ - cs x T ym ∅ ≤ ε * cs x T yp ∅
  coef_p : ∀ F ⊆ T, F ≠ ∅ → |cs x T yp F| ≤ cs x T yp ∅ * (12 ^ #F * ∏ p ∈ F, x p)
  coef_m : ∀ F ⊆ T, F ≠ ∅ → |cs x T yp F - cs x T ym F| ≤ cs x T yp ∅ * (12 ^ #F * ∏ p ∈ F, x p)

lemma sys_step {x : ℕ → ℝ} {S T : Finset ℕ} {t ε Qp Qm w : ℝ} {b : ℕ}
    {lp lm yp ym : Finset ℕ → ℝ} (hd : Disjoint S T) (hx : ∀ p ∈ S ∪ T, 0 ≤ x p ∧ x p ≤ 1)
    (ht : 0 ≤ t) (hε : 0 ≤ ε) (hQp : 0 ≤ Qp)
    (hs : Sys x S t Qp Qm lp lm) (hl : Layer x T ε w b yp ym) {Qm' : ℝ}
    (h1 : Qm * w ^ b ≤ Qm') (h2 : Qp * w ^ (b + 1) ≤ Qm') :
    Sys x (S ∪ T) (t + ε) (Qp * w ^ b) Qm' (fun D => lp (D ∩ S) * yp (D ∩ T))
      (fun D => lm (D ∩ S) * yp (D ∩ T) - lp (D ∩ S) * (yp (D ∩ T) - ym (D ∩ T))) := by
  have hempS : ∀ f g : Finset ℕ → ℝ, cs x (S ∪ T) (fun D => f (D ∩ S) * g (D ∩ T)) ∅ =
      cs x S f ∅ * cs x T g ∅ := fun f g => by
    simpa using cs_split hd (empty_subset _) x f g
  have hsplit : ∀ E ⊆ S ∪ T, cs x (S ∪ T)
      (fun D => lm (D ∩ S) * yp (D ∩ T) - lp (D ∩ S) * (yp (D ∩ T) - ym (D ∩ T))) E =
      cs x S lm (E ∩ S) * cs x T yp (E ∩ T) -
        cs x S lp (E ∩ S) * (cs x T yp (E ∩ T) - cs x T ym (E ∩ T)) := fun E hE => by
    rw [cs_sub, cs_split hd hE, cs_split hd hE x lp (fun D => yp D - ym D), cs_sub]
  have hm0 := hsplit ∅ (empty_subset _)
  simp only [empty_inter] at hm0
  have hVS : 0 ≤ ∏ p ∈ S, (1 - x p) :=
    prod_nonneg fun p hp => by linarith [(hx p (mem_union_left _ hp)).2]
  have hVT : 0 ≤ ∏ p ∈ T, (1 - x p) :=
    prod_nonneg fun p hp => by linarith [(hx p (mem_union_right _ hp)).2]
  have hMp : 0 ≤ cs x S lp ∅ := hVS.trans hs.V_le
  have hYp := hl.pos
  have hcard : ∀ E ⊆ S ∪ T, #E = #(E ∩ S) + #(E ∩ T) := fun E hE => by
    rw [← card_union_of_disjoint (hd.mono inter_subset_right inter_subset_right),
      ← inter_union_distrib_left, inter_eq_left.2 hE]
  have hxpos : ∀ E ⊆ S ∪ T, 0 ≤ ∏ p ∈ E, x p := fun E hE =>
    prod_nonneg fun p hp => (hx p (hE hp)).1
  have hcp : ∀ F ⊆ T, |cs x T yp F| ≤ cs x T yp ∅ * (12 ^ #F * ∏ p ∈ F, x p) := fun F hF => by
    by_cases h : F = ∅
    · simp [h, abs_of_pos hYp]
    · exact hl.coef_p F hF h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R hR
    rw [sum_sub_distrib, sum_split hd hR lm yp, sum_split hd hR lp (fun D => yp D - ym D),
      sum_sub_distrib]
    have a1 := hs.lo (R ∩ S) inter_subset_right
    have a2 := hs.hi (R ∩ S) inter_subset_right
    have b1 := hl.lo (R ∩ T) inter_subset_right
    have b2 := hl.hi (R ∩ T) inter_subset_right
    have hRe : R = ∅ ↔ R ∩ S = ∅ ∧ R ∩ T = ∅ := by
      rw [← union_eq_empty, ← inter_union_distrib_left, inter_eq_left.2 hR]
    simp only [hRe]
    generalize ∑ D ∈ (R ∩ S).powerset, lm D = am at *
    generalize ∑ D ∈ (R ∩ S).powerset, lp D = ap at *
    generalize ∑ D ∈ (R ∩ T).powerset, ym D = bm at *
    generalize ∑ D ∈ (R ∩ T).powerset, yp D = bp at *
    by_cases c1 : R ∩ S = ∅ <;> by_cases c2 : R ∩ T = ∅ <;> simp [c1, c2] at * <;> nlinarith
  · intro R hR
    rw [sum_split hd hR lp yp]
    have a2 := hs.hi (R ∩ S) inter_subset_right
    have b2 := hl.hi (R ∩ T) inter_subset_right
    have hRe : R = ∅ ↔ R ∩ S = ∅ ∧ R ∩ T = ∅ := by
      rw [← union_eq_empty, ← inter_union_distrib_left, inter_eq_left.2 hR]
    simp only [hRe]
    by_cases c1 : R ∩ S = ∅ <;> by_cases c2 : R ∩ T = ∅ <;> simp [c1, c2] at * <;> nlinarith
  · intro D
    rw [abs_mul]
    exact mul_le_one₀ (hs.abs_lp _) (abs_nonneg _) (hl.abs_yp _)
  · intro D hD h
    obtain ⟨n1, n2⟩ := mul_ne_zero_iff.1 h
    rw [prod_split hd hD (fun p => (p : ℝ))]
    exact mul_le_mul (hs.supp_p _ inter_subset_right n1) (hl.supp_p _ inter_subset_right n2)
      (prod_nonneg fun _ _ => Nat.cast_nonneg _) hQp
  · intro D hD h
    rw [prod_split hd hD (fun p => (p : ℝ))]
    have hn : ∀ B : Finset ℕ, 0 ≤ ∏ p ∈ B, (p : ℝ) :=
      fun B => prod_nonneg fun _ _ => Nat.cast_nonneg _
    by_cases c : lm (D ∩ S) * yp (D ∩ T) = 0
    · have c2 : lp (D ∩ S) * (yp (D ∩ T) - ym (D ∩ T)) ≠ 0 := by
        intro c2; exact h (by simp only [c, c2, sub_zero])
      obtain ⟨n1, n2⟩ := mul_ne_zero_iff.1 c2
      exact (mul_le_mul (hs.supp_p _ inter_subset_right n1) (hl.supp_m _ inter_subset_right n2)
        (hn _) hQp).trans h2
    · obtain ⟨n1, n2⟩ := mul_ne_zero_iff.1 c
      exact (mul_le_mul (hs.supp_m _ inter_subset_right n1) (hl.supp_p _ inter_subset_right n2)
        (hn _) ((hn _).trans (hs.supp_m _ inter_subset_right n1))).trans h1
  · rw [prod_union hd, hempS]
    exact mul_le_mul hs.V_le hl.V_le hVT hMp
  · rw [prod_union hd, hm0]
    have e1 := hs.V_le
    have e2 := hs.le_V
    have e3 := hl.V_le
    have e4 := hl.le_V
    nlinarith [mul_nonneg (sub_nonneg.2 (e2.trans e1)) (sub_nonneg.2 e3),
      mul_nonneg hMp (sub_nonneg.2 e4), mul_nonneg hVT (sub_nonneg.2 e2)]
  · rw [hm0, hempS]
    have e1 := mul_le_mul_of_nonneg_right hs.ratio hYp.le
    have e2 := mul_le_mul_of_nonneg_left hl.loss hMp
    nlinarith
  · intro E hE
    rw [cs_split hd hE, hempS, abs_mul, hcard E hE, prod_split hd hE, pow_add]
    calc _ ≤ _ := mul_le_mul (hs.coef_p _ inter_subset_right) (hcp _ inter_subset_right)
          (abs_nonneg _) ((abs_nonneg _).trans (hs.coef_p _ inter_subset_right))
      _ = _ := by ring
  · intro E hE
    rw [hsplit E hE, hempS, hcard E hE, prod_split hd hE, pow_add]
    have c1 := hs.coef_m (E ∩ S) inter_subset_right
    have c2 := hs.coef_p (E ∩ S) inter_subset_right
    have c3 := hcp (E ∩ T) inter_subset_right
    have wS := hxpos (E ∩ S) (inter_subset_left.trans hE)
    have wT := hxpos (E ∩ T) (inter_subset_left.trans hE)
    have hpow : (12 : ℝ) ^ #(E ∩ S) ≤ 24 ^ #(E ∩ S) := by gcongr; norm_num
    have hMY := mul_nonneg hMp hYp.le
    set mS := ∏ p ∈ E ∩ S, x p
    set mT := ∏ p ∈ E ∩ T, x p
    set a := cs x S lp ∅
    set y := cs x T yp ∅
    have c2' : |cs x S lp (E ∩ S)| ≤ a * (24 ^ #(E ∩ S) * mS) :=
      c2.trans (by gcongr)
    have k1 : |cs x S lm (E ∩ S) * cs x T yp (E ∩ T)| ≤
        (1 + t) * a * (24 ^ #(E ∩ S) * mS) * (y * (12 ^ #(E ∩ T) * mT)) := by
      rw [abs_mul]
      exact mul_le_mul c1 c3 (abs_nonneg _) ((abs_nonneg _).trans c1)
    have hZ : 0 ≤ a * y * (24 ^ #(E ∩ S) * mS) := by positivity
    by_cases h : E ∩ T = ∅
    · have hmT : mT = 1 := by simp [mT, h]
      have k2 : |cs x S lp (E ∩ S) * (cs x T yp (E ∩ T) - cs x T ym (E ∩ T))| ≤
          a * (24 ^ #(E ∩ S) * mS) * (ε * y) := by
        rw [abs_mul, h, abs_of_nonneg hl.loss_nonneg]
        exact mul_le_mul c2' hl.loss hl.loss_nonneg ((abs_nonneg _).trans c2')
      refine (abs_sub _ _).trans ((add_le_add k1 k2).trans ?_)
      rw [hmT, h]
      simp only [card_empty, pow_zero]
      nlinarith
    · have k2 : |cs x S lp (E ∩ S) * (cs x T yp (E ∩ T) - cs x T ym (E ∩ T))| ≤
          a * (24 ^ #(E ∩ S) * mS) * (y * (12 ^ #(E ∩ T) * mT)) := by
        rw [abs_mul]
        exact mul_le_mul c2' (hl.coef_m _ inter_subset_right h) (abs_nonneg _)
          ((abs_nonneg _).trans c2')
      refine (abs_sub _ _).trans ((add_le_add k1 k2).trans ?_)
      have hc : #(E ∩ T) ≠ 0 := card_ne_zero.2 (nonempty_iff_ne_empty.2 h)
      have h24 : (2 : ℝ) * 12 ^ #(E ∩ T) ≤ 24 ^ #(E ∩ T) := by
        rw [show (24 : ℝ) = 2 * 12 by norm_num, mul_pow]
        gcongr
        exact le_self_pow₀ (by norm_num) hc
      calc _ = a * y * (24 ^ #(E ∩ S) * mS) * mT * (2 + t) * 12 ^ #(E ∩ T) := by ring
        _ ≤ a * y * (24 ^ #(E ∩ S) * mS) * mT * ((1 + (t + ε)) * 2) * 12 ^ #(E ∩ T) := by
            gcongr; linarith
        _ = a * y * (24 ^ #(E ∩ S) * mS) * mT * (1 + (t + ε)) * (2 * 12 ^ #(E ∩ T)) := by ring
        _ ≤ a * y * (24 ^ #(E ∩ S) * mS) * mT * (1 + (t + ε)) * 24 ^ #(E ∩ T) := by
            have : 0 ≤ a * y * (24 ^ #(E ∩ S) * mS) * mT * (1 + (t + ε)) := by positivity
            exact mul_le_mul_of_nonneg_left h24 this
        _ = _ := by ring

lemma one_sub_sum_le (x : ℕ → ℝ) (T : Finset ℕ) (hx : ∀ p ∈ T, 0 ≤ x p ∧ x p ≤ 1) :
    1 - ∑ p ∈ T, x p ≤ ∏ p ∈ T, (1 - x p) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ p ∈ s, 0 ≤ x p ∧ x p ≤ 1 := fun p hp => hx p (mem_insert_of_mem hp)
    have hxa := hx a (mem_insert_self a s)
    have hV : ∏ p ∈ s, (1 - x p) ≤ 1 :=
      prod_le_one (fun p hp => by linarith [(hs p hp).2]) fun p hp => by linarith [(hs p hp).1]
    rw [sum_insert ha, prod_insert ha]
    nlinarith [ih hs]

/-- The truncated Möbius functions form a layer. -/
lemma layer_tr (x : ℕ → ℝ) (T : Finset ℕ) (hx : ∀ p ∈ T, 0 ≤ x p ∧ x p ≤ 1)
    (hL : ∑ p ∈ T, x p ≤ 3 / 4) {b : ℕ} (hb : Even b) {w ε : ℝ} (hw : 1 ≤ w)
    (hTw : ∀ p ∈ T, (p : ℝ) ≤ w) (hε : 4 * ((3 / 4) ^ (b + 1) / ((b + 1).factorial : ℝ)) ≤ ε) :
    Layer x T ε w b (tr b) (tr (b + 1)) := by
  have hL0 : 0 ≤ ∑ p ∈ T, x p := sum_nonneg fun p hp => (hx p hp).1
  have hV := one_sub_sum_le x T hx
  have hb1 := bonf x T hx b
  have hb2 := bonf x T hx (b + 1)
  rw [pow_succ, hb.neg_one_pow] at hb2
  rw [hb.neg_one_pow] at hb1
  rw [← cs_empty] at hb1 hb2
  have hR : ∀ (R : Finset ℕ) (c : ℕ), 0 ≤ (-1 : ℝ) ^ c * (∑ B ∈ R.powerset, tr c B -
      if R = ∅ then 1 else 0) := fun R c => by
    have := bonf (fun _ => 1) R (by simp) c
    simpa [prod_const, zero_pow_eq] using this
  have habs : ∀ c B, |tr c B| ≤ 1 := fun c B => by
    unfold tr; split_ifs <;> simp
  have hdiff : ∀ B, tr b B - tr (b + 1) B = if #B = b + 1 then 1 else 0 := fun B => by
    unfold tr
    rcases lt_trichotomy #B (b + 1) with h | h | h
    · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), sub_self]
    · rw [if_neg (by omega), if_pos (by omega), if_pos h, h, pow_succ, hb.neg_one_pow]; norm_num
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), sub_self]
  have hloss : cs x T (tr b) ∅ - cs x T (tr (b + 1)) ∅ =
      ∑ B ∈ T.powerset with #B = b + 1, ∏ p ∈ B, x p := by
    rw [← cs_sub, cs_empty, sum_filter]
    exact sum_congr rfl fun B _ => by rw [hdiff]; split_ifs <;> simp
  have hsupp : ∀ D ⊆ T, ∀ c, #D ≤ c → (∏ p ∈ D, (p : ℝ)) ≤ w ^ c := fun D hD c hc =>

    calc (∏ p ∈ D, (p : ℝ)) ≤ ∏ _p ∈ D, w :=
          prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun p hp => hTw p (hD hp)
      _ = w ^ #D := prod_const w
      _ ≤ w ^ c := pow_le_pow_right₀ hw hc
  have hexp : ∏ p ∈ T, (1 + x p) ≤ 3 := by
    calc ∏ p ∈ T, (1 + x p) ≤ ∏ p ∈ T, Real.exp (x p) :=
          prod_le_prod (fun p hp => by linarith [(hx p hp).1]) fun p _ => by
            linarith [Real.add_one_le_exp (x p)]
      _ = Real.exp (∑ p ∈ T, x p) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
      _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hcoef : ∀ f : Finset ℕ → ℝ, (∀ B, |f B| ≤ 1) → ∀ F ⊆ T, F ≠ ∅ →
      |cs x T f F| ≤ cs x T (tr b) ∅ * (12 ^ #F * ∏ p ∈ F, x p) := fun f hf F hF hne => by
    have h1 := abs_cs_le x (fun p hp => (hx p hp).1) hF f hf
    have hwF : 0 ≤ ∏ p ∈ F, x p := prod_nonneg fun p hp => (hx p (hF hp)).1
    have h12 : (12 : ℝ) ≤ 12 ^ #F :=
      le_self_pow₀ (by norm_num) (card_ne_zero.2 (nonempty_iff_ne_empty.2 hne))
    have hM : (1 : ℝ) / 4 ≤ cs x T (tr b) ∅ := by linarith
    calc _ ≤ (∏ p ∈ F, x p) * 3 := h1.trans (by gcongr)
      _ ≤ (∏ p ∈ F, x p) * (cs x T (tr b) ∅ * 12 ^ #F) := by
          gcongr; nlinarith
      _ = _ := by ring
  refine ⟨?_, ?_, habs b, ?_, ?_, by linarith, by linarith, by linarith, ?_, ?_,
    hcoef _ (habs b), ?_⟩
  · intro R _
    have := hR R (b + 1)
    rw [pow_succ, hb.neg_one_pow] at this
    linarith
  · intro R _
    have := hR R b
    rw [hb.neg_one_pow] at this
    linarith
  · intro D hD h
    refine hsupp D hD b ?_
    by_contra hc
    exact h (by simp [tr, hc])
  · intro D hD h
    refine hsupp D hD (b + 1) ?_
    by_contra hc
    exact h (by rw [hdiff, if_neg (by omega)])
  · rw [hloss]
    exact sum_nonneg fun B hB => prod_nonneg fun p hp =>
      (hx p (mem_powerset.1 (mem_filter.1 hB).1 hp)).1
  · rw [hloss]
    have h1 := esymm_le x T (fun p hp => (hx p hp).1) (b + 1)
    have h2 : (∑ p ∈ T, x p) ^ (b + 1) / ((b + 1).factorial : ℝ) ≤
        (3 / 4) ^ (b + 1) / ((b + 1).factorial : ℝ) := by gcongr
    have hM : (1 : ℝ) / 4 ≤ cs x T (tr b) ∅ := by linarith
    have h0 : (0 : ℝ) ≤ (3 / 4) ^ (b + 1) / ((b + 1).factorial : ℝ) := by positivity
    nlinarith
  · intro F hF hne
    rw [← cs_sub]
    exact hcoef _ (fun B => by rw [hdiff]; split_ifs <;> simp) F hF hne

end E424.BH
end

section
/-
# Erdős 424: tool T2. Absolute existential constants; Mathlib only.
-/

open Finset

namespace E424

namespace BH

lemma mem_primesIoc {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) {p : ℕ} :
    p ∈ primesIoc u v ↔ u < p ∧ (p : ℝ) ≤ v ∧ p.Prime := by
  simp [primesIoc, Nat.floor_lt hu, Nat.le_floor_iff hv, and_assoc]

lemma fact_bound (l : ℕ) :
    4 * ((3 / 4 : ℝ) ^ (2 * l + 2 + 1) / ((2 * l + 2 + 1).factorial : ℝ)) ≤ 9 / 32 / 2 ^ l := by
  have h1 : 6 * 2 ^ l ≤ (2 * l + 2 + 1).factorial := by
    induction l with
    | zero => decide
    | succ l ih =>
      rw [show 2 * (l + 1) + 2 + 1 = (2 * l + 2 + 1) + 1 + 1 by ring, Nat.factorial_succ,
        Nat.factorial_succ, pow_succ]
      generalize (2 * l + 2 + 1).factorial = F at *
      calc 6 * (2 ^ l * 2) = 2 * (1 * (6 * 2 ^ l)) := by ring
        _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) ih)
  have h1' : (6 : ℝ) * 2 ^ l ≤ ((2 * l + 2 + 1).factorial : ℝ) := by exact_mod_cast h1
  have h2 : (3 / 4 : ℝ) ^ (2 * l + 2 + 1) ≤ 27 / 64 := by
    rw [show 2 * l + 2 + 1 = 3 + 2 * l by ring, pow_add]
    have : (3 / 4 : ℝ) ^ (2 * l) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    norm_num at this ⊢
    linarith
  calc _ ≤ 4 * ((27 / 64 : ℝ) / (6 * 2 ^ l)) := by gcongr
    _ = _ := by field_simp; norm_num

lemma exists_sys {K0 : ℕ} (hK : 2 ≤ K0)
    (hM : ∀ u v : ℝ, (K0 : ℝ) ≤ u → u ≤ v → v ≤ u ^ 2 →
      ∑ p ∈ primesIoc u v, 1 / (p : ℝ) ≤ 3 / 4) :
    ∀ (n l : ℕ) (z : ℝ), 1 ≤ z → z ≤ (K0 : ℝ) ^ (2 ^ n) → ∃ lp lm : Finset ℕ → ℝ,
      Sys (fun p => 1 / (p : ℝ)) (primesIoc K0 z) (9 / 16 / 2 ^ l) (z ^ (4 * l + 8))
        (z ^ (4 * l + 9)) lp lm := by
  have hK' : (2 : ℝ) ≤ K0 := by exact_mod_cast hK
  intro n
  induction n with
  | zero =>
    intro l z hz hzK
    have he : primesIoc K0 z = ∅ := by
      refine eq_empty_of_forall_notMem fun p hp => ?_
      rw [mem_primesIoc (by linarith) (by linarith)] at hp
      simp only [pow_zero, pow_one] at hzK
      linarith [hp.1, hp.2.1]
    rw [he]
    exact ⟨_, _, sys_empty _ (by positivity) (one_le_pow₀ hz) (one_le_pow₀ hz)⟩
  | succ n ih =>
    intro l z hz hzK
    set r := √z with hr
    have hr1 : 1 ≤ r := Real.one_le_sqrt.2 hz
    have hrr : r ^ 2 = z := Real.sq_sqrt (by linarith)
    have hrz : r ≤ z := by nlinarith
    have hrK : r ≤ (K0 : ℝ) ^ (2 ^ n) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [← pow_mul, ← pow_succ]
      exact hzK
    obtain ⟨lp, lm, hs⟩ := ih (l + 1) r hr1 hrK
    set u := max (K0 : ℝ) r with hu
    have hu0 : 0 ≤ u := le_max_of_le_right (by linarith)
    have hT : ∀ p ∈ primesIoc u z, u < p ∧ (p : ℝ) ≤ z ∧ p.Prime := fun p hp =>
      (mem_primesIoc hu0 (by linarith)).1 hp
    have hS : ∀ p ∈ primesIoc K0 r, (K0 : ℝ) < p ∧ (p : ℝ) ≤ r ∧ p.Prime := fun p hp =>
      (mem_primesIoc (by linarith) (by linarith)).1 hp
    have hun : primesIoc K0 z = primesIoc K0 r ∪ primesIoc u z := by
      ext p
      rw [mem_union, mem_primesIoc (by linarith) (by linarith),
        mem_primesIoc (by linarith) (by linarith), mem_primesIoc hu0 (by linarith), hu, max_lt_iff]
      rcases le_or_gt (p : ℝ) r with h | h
      · constructor
        · rintro ⟨a, b, c⟩; exact Or.inl ⟨a, h, c⟩
        · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩)
          · exact ⟨a, h.trans hrz, c⟩
          · exact ⟨a.1, b, c⟩
      · constructor
        · rintro ⟨a, b, c⟩; exact Or.inr ⟨⟨a, h⟩, b, c⟩
        · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩)
          · exact ⟨a, b.trans hrz, c⟩
          · exact ⟨a.1, b, c⟩
    have hd : Disjoint (primesIoc K0 r) (primesIoc u z) := by
      refine disjoint_left.2 fun p h1 h2 => ?_
      have := (hT p h2).1
      have := (hS p h1).2.1
      have : r ≤ u := le_max_right _ _
      linarith
    have hx01 : ∀ p : ℕ, p.Prime → 0 ≤ 1 / (p : ℝ) ∧ 1 / (p : ℝ) ≤ 1 := fun p hp => by
      have : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
      exact ⟨by positivity, (div_le_one (by linarith)).2 this⟩
    have hL : ∑ p ∈ primesIoc u z, 1 / (p : ℝ) ≤ 3 / 4 := by
      rcases le_or_gt u z with h | h
      · refine hM u z (le_max_left _ _) h ?_
        rw [← hrr]
        exact pow_le_pow_left₀ (by linarith) (le_max_right _ _) 2
      · have : primesIoc u z = ∅ := eq_empty_of_forall_notMem fun p hp => by
          have := hT p hp
          linarith [this.1, this.2.1]
        rw [this]; norm_num
    have hl := layer_tr (fun p => 1 / (p : ℝ)) (primesIoc u z) (fun p hp => hx01 p (hT p hp).2.2)
      hL (b := 2 * l + 2) ⟨l + 1, by ring⟩ hz (fun p hp => (hT p hp).2.1) (fact_bound l)
    have e1 : r ^ (4 * (l + 1) + 8) = z ^ (2 * l + 6) := by
      rw [← hrr, ← pow_mul]; congr 1; ring
    have key := sys_step hd (fun p hp => ?_) (by positivity) (by positivity) (by positivity) hs hl
      (Qm' := z ^ (4 * l + 9)) ?_ ?_
    · rw [hun]
      have e2 : r ^ (4 * (l + 1) + 8) * z ^ (2 * l + 2) = z ^ (4 * l + 8) := by
        rw [e1, ← pow_add]; congr 1; ring
      have e3 : (9 / 16 / 2 ^ (l + 1) + 9 / 32 / 2 ^ l : ℝ) = 9 / 16 / 2 ^ l := by
        rw [pow_succ]; field_simp; norm_num
      rw [e2, e3] at key
      exact ⟨_, _, key⟩
    · rcases mem_union.1 hp with h | h
      · exact hx01 p (hS p h).2.2
      · exact hx01 p (hT p h).2.2
    · calc r ^ (4 * (l + 1) + 9) * z ^ (2 * l + 2) = z ^ (2 * l + 6) * r * z ^ (2 * l + 2) := by
            rw [← e1]; ring
        _ ≤ z ^ (2 * l + 6) * z * z ^ (2 * l + 2) := by gcongr
        _ = _ := by ring
    · rw [e1]; apply le_of_eq; ring

variable {S : Finset ℕ}

lemma primeFactors_P (hS : ∀ p ∈ S, p.Prime) : (∏ p ∈ S, p).primeFactors = S :=
  Nat.primeFactors_prod hS

lemma squarefree_P (hS : ∀ p ∈ S, p.Prime) : Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
    have hpa := hS a (mem_insert_self a s)
    rw [prod_insert ha, Nat.squarefree_mul_iff]
    refine ⟨Nat.Coprime.prod_right fun p hp => ?_, hpa.prime.squarefree, ih hs⟩
    exact (Nat.coprime_primes hpa (hs p hp)).2 fun h => ha (h ▸ hp)

lemma sum_div (hS : ∀ p ∈ S, p.Prime) (G : ℕ → ℝ) :
    ∑ d ∈ (∏ p ∈ S, p).divisors, G d = ∑ D ∈ S.powerset, G (∏ p ∈ D, p) := by
  have hP : (∏ p ∈ S, p) ≠ 0 := prod_ne_zero_iff.2 fun p hp => (hS p hp).ne_zero
  refine sum_nbij' (fun d => d.primeFactors) (fun D => ∏ p ∈ D, p) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    rw [mem_powerset]
    have := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hP
    rwa [primeFactors_P hS] at this
  · intro D hD
    exact Nat.mem_divisors.2 ⟨prod_dvd_prod_of_subset _ _ _ (mem_powerset.1 hD), hP⟩
  · intro d hd
    exact Nat.prod_primeFactors_of_squarefree
      ((squarefree_P hS).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))
  · intro D hD
    exact primeFactors_P fun p hp => hS p (mem_powerset.1 hD hp)
  · intro d hd
    rw [Nat.prod_primeFactors_of_squarefree
      ((squarefree_P hS).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))]

/-- The weight on integers belonging to a weight on sets of primes. -/
noncomputable def wt (S : Finset ℕ) (f : Finset ℕ → ℝ) (d : ℕ) : ℝ :=
  if d ∣ ∏ p ∈ S, p then f d.primeFactors else 0

lemma wt_prod (hS : ∀ p ∈ S, p.Prime) (f : Finset ℕ → ℝ) {D : Finset ℕ} (hD : D ⊆ S) :
    wt S f (∏ p ∈ D, p) = f D := by
  rw [wt, if_pos (prod_dvd_prod_of_subset _ _ _ hD), primeFactors_P fun p hp => hS p (hD hp)]

lemma sum_wt_dvd (hS : ∀ p ∈ S, p.Prime) (f : Finset ℕ → ℝ) (n : ℕ) :
    ∑ d ∈ (∏ p ∈ S, p).divisors with d ∣ n, wt S f d =
      ∑ D ∈ (S.filter (· ∣ n)).powerset, f D := by
  rw [sum_filter, sum_div hS]
  have : (S.filter (· ∣ n)).powerset = S.powerset.filter (fun D => ∏ p ∈ D, p ∣ n) := by
    ext D
    simp only [mem_powerset, mem_filter]
    constructor
    · intro h
      refine ⟨h.trans (filter_subset _ _), ?_⟩
      exact prod_primes_dvd n (fun p hp => (hS p (mem_filter.1 (h hp)).1).prime)
        fun p hp => (mem_filter.1 (h hp)).2
    · rintro ⟨h1, h2⟩ p hp
      exact mem_filter.2 ⟨h1 hp, (dvd_prod_of_mem _ hp).trans h2⟩
  rw [this, sum_filter]
  refine sum_congr rfl fun D hD => ?_
  rw [wt_prod hS f (mem_powerset.1 hD)]

lemma sum_wt_div (hS : ∀ p ∈ S, p.Prime) (f : Finset ℕ → ℝ) {e : ℕ} (he : e ∣ ∏ p ∈ S, p) :
    ∑ d ∈ (∏ p ∈ S, p).divisors with e ∣ d, wt S f d / d =
      cs (fun p => 1 / (p : ℝ)) S f e.primeFactors := by
  have hesq := (squarefree_P hS).squarefree_of_dvd he
  rw [sum_filter, sum_div hS, cs, sum_filter]
  refine sum_congr rfl fun D hD => ?_
  have hD' := mem_powerset.1 hD
  rw [wt_prod hS f hD']
  have h1 : e ∣ ∏ p ∈ D, p ↔ e.primeFactors ⊆ D := by
    constructor
    · intro h
      have := Nat.primeFactors_mono h (prod_ne_zero_iff.2 fun p hp => (hS p (hD' hp)).ne_zero)
      rwa [primeFactors_P fun p hp => hS p (hD' hp)] at this
    · intro h
      rw [← Nat.prod_primeFactors_of_squarefree hesq]
      exact prod_dvd_prod_of_subset _ _ _ h
  simp only [h1, one_div, prod_inv_distrib, Nat.cast_prod]
  simp only [div_eq_mul_inv]

lemma sum_wt_div_all (hS : ∀ p ∈ S, p.Prime) (f : Finset ℕ → ℝ) :
    ∑ d ∈ (∏ p ∈ S, p).divisors, wt S f d / d = cs (fun p => 1 / (p : ℝ)) S f ∅ := by
  have := sum_wt_div hS f (one_dvd _)
  simpa using this

lemma wt_supp {f : Finset ℕ → ℝ} (hS : ∀ p ∈ S, p.Prime) {Q : ℝ}
    (hf : ∀ D ⊆ S, f D ≠ 0 → (∏ p ∈ D, (p : ℝ)) ≤ Q) {d : ℕ} (hd : Q < d) : wt S f d = 0 := by
  unfold wt
  split_ifs with h
  · by_contra hne
    have hP : (∏ p ∈ S, p) ≠ 0 := prod_ne_zero_iff.2 fun p hp => (hS p hp).ne_zero
    have h1 := Nat.primeFactors_mono h hP
    rw [primeFactors_P hS] at h1
    have h2 := hf _ h1 hne
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree
      ((squarefree_P hS).squarefree_of_dvd h)] at h2
    linarith
  · rfl

end BH

open BH

/-- **T2**, Brun-Hooley in dimension 1 (Hooley's lower sieve with the coefficient bound).
`|λ⁺| ≤ 1` is not in v2 but T3 needs it. -/
theorem T2_brun_hooley : ∃ c C : ℝ, ∃ K : ℕ, 0 < c ∧ 1 ≤ C ∧ 2 ≤ K ∧
    ∀ (K0 : ℕ) (z : ℝ), K ≤ K0 → (K0 : ℝ) ≤ z → ∃ lm lp : ℕ → ℝ,
      (∀ d : ℕ, z ^ 12 < d → lm d = 0 ∧ lp d = 0) ∧ (∀ d, |lp d| ≤ 1) ∧
      (∀ n : ℕ,
        ∑ d ∈ (∏ p ∈ primesIoc K0 z, p).divisors with d ∣ n, lm d ≤
          (if n.Coprime (∏ p ∈ primesIoc K0 z, p) then 1 else 0) ∧
        (if n.Coprime (∏ p ∈ primesIoc K0 z, p) then (1 : ℝ) else 0) ≤
          ∑ d ∈ (∏ p ∈ primesIoc K0 z, p).divisors with d ∣ n, lp d) ∧
      c * ∏ p ∈ primesIoc K0 z, (1 - 1 / (p : ℝ)) ≤
        ∑ d ∈ (∏ p ∈ primesIoc K0 z, p).divisors, lm d / d ∧
      ∑ d ∈ (∏ p ∈ primesIoc K0 z, p).divisors, lp d / d ≤
        C * ∏ p ∈ primesIoc K0 z, (1 - 1 / (p : ℝ)) ∧
      ∀ e ∈ (∏ p ∈ primesIoc K0 z, p).divisors,
        |∑ d ∈ (∏ p ∈ primesIoc K0 z, p).divisors with e ∣ d, lm d / d| ≤
          C * (∏ p ∈ primesIoc K0 z, (1 - 1 / (p : ℝ))) * C ^ e.primeFactors.card / e := by
  obtain ⟨A, hA, hMert⟩ := T10_mertens
  refine ⟨7 / 16, 24, ⌈Real.exp (20 * A)⌉₊ + 2, by norm_num, by norm_num, by omega, ?_⟩
  intro K0 z hK0 hz
  have hK2 : 2 ≤ K0 := by omega
  have hK2' : (2 : ℝ) ≤ K0 := by exact_mod_cast hK2
  have hKe : Real.exp (20 * A) ≤ K0 := (Nat.le_ceil _).trans (by exact_mod_cast (by omega))
  have hM : ∀ u v : ℝ, (K0 : ℝ) ≤ u → u ≤ v → v ≤ u ^ 2 →
      ∑ p ∈ primesIoc u v, 1 / (p : ℝ) ≤ 3 / 4 := by
    intro u v hu huv hvu
    have h1 := (abs_le.1 (hMert u v (by linarith) huv)).2
    have hlu : 20 * A ≤ Real.log u := (Real.le_log_iff_exp_le (by linarith)).2 (hKe.trans hu)
    have hlu0 : 0 < Real.log u := by linarith
    have h2 : A / Real.log u ≤ 1 / 20 := by
      rw [div_le_div_iff₀ hlu0 (by norm_num)]; linarith
    have h3 : Real.log v / Real.log u ≤ 2 := by
      rw [div_le_iff₀ hlu0]
      calc Real.log v ≤ Real.log (u ^ 2) := Real.log_le_log (by linarith) hvu
        _ = _ := by rw [Real.log_pow]; norm_num
    have hlv : 0 < Real.log v := Real.log_pos (by linarith)
    have h4 := Real.log_le_log (by positivity) h3
    linarith [Real.log_two_lt_d9]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt z (show (1 : ℝ) < K0 by linarith)
  have hn' : z ≤ (K0 : ℝ) ^ (2 ^ n) :=
    hn.le.trans (pow_le_pow_right₀ (by linarith) Nat.lt_two_pow_self.le)
  have hz1 : 1 ≤ z := by linarith
  obtain ⟨lp, lm, hs⟩ := exists_sys hK2 hM n 0 z hz1 hn'
  set S := primesIoc K0 z with hSdef
  have hS : ∀ p ∈ S, p.Prime := fun p hp => (mem_filter.1 hp).2
  simp only [pow_zero, div_one, mul_zero, zero_add] at hs
  have hV := hs.V_le
  have hV2 := hs.le_V
  have hr := hs.ratio
  refine ⟨wt S lm, wt S lp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    have q1 : z ^ 9 ≤ z ^ 12 := pow_le_pow_right₀ hz1 (by norm_num)
    have q2 : z ^ 8 ≤ z ^ 12 := pow_le_pow_right₀ hz1 (by norm_num)
    exact ⟨wt_supp hS hs.supp_m (q1.trans_lt hd), wt_supp hS hs.supp_p (q2.trans_lt hd)⟩
  · intro d
    unfold wt
    split_ifs
    · exact hs.abs_lp _
    · simp
  · intro n
    rw [sum_wt_dvd hS, sum_wt_dvd hS]
    have hc : n.Coprime (∏ p ∈ S, p) ↔ S.filter (· ∣ n) = ∅ := by
      rw [Nat.coprime_prod_right_iff, filter_eq_empty_iff]
      refine forall₂_congr fun p hp => ?_
      rw [Nat.coprime_comm, (hS p hp).coprime_iff_not_dvd]
    simp only [hc]
    exact ⟨hs.lo _ (filter_subset _ _), hs.hi _ (filter_subset _ _)⟩
  · rw [sum_wt_div_all hS]
    linarith
  · rw [sum_wt_div_all hS]
    have hV0 : 0 ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) := prod_nonneg fun p hp => by
      have : (1 : ℝ) ≤ p := by exact_mod_cast (hS p hp).one_le
      rw [sub_nonneg, div_le_one (by linarith)]; exact this
    linarith
  · intro e he
    have hed := Nat.dvd_of_mem_divisors he
    have hP : (∏ p ∈ S, p) ≠ 0 := prod_ne_zero_iff.2 fun p hp => (hS p hp).ne_zero
    rw [sum_wt_div hS lm hed]
    have hsub := Nat.primeFactors_mono hed hP
    rw [primeFactors_P hS] at hsub
    have h1 := hs.coef_m _ hsub
    have h2 : ∏ p ∈ e.primeFactors, 1 / (p : ℝ) = 1 / e := by
      simp only [one_div, prod_inv_distrib]
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree
        ((squarefree_P hS).squarefree_of_dvd hed)]
    rw [h2] at h1
    refine h1.trans ?_
    have h3 : (1 + 9 / 16) * cs (fun p => 1 / (p : ℝ)) S lp ∅ ≤
        24 * ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
      have hV0 : 0 ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) := prod_nonneg fun p hp => by
        have : (1 : ℝ) ≤ p := by exact_mod_cast (hS p hp).one_le
        rw [sub_nonneg, div_le_one (by linarith)]; exact this
      linarith
    calc _ ≤ (24 * ∏ p ∈ S, (1 - 1 / (p : ℝ))) * (24 ^ #e.primeFactors * (1 / (e : ℝ))) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by ring

end E424
end

section
/-
# Erdős 424: tool T3. Absolute existential constants; Mathlib only.
-/

open Finset

namespace E424

/-- Multiples of `d` in `(⌊x⌋, ⌊x+y⌋]`. -/
lemma abs_card_multiples_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {d : ℕ} (hd : 0 < d) :
    |(#{n ∈ Ioc ⌊x⌋₊ ⌊x + y⌋₊ | d ∣ n} : ℝ) - y / d| ≤ 1 := by
  have hab : ⌊x⌋₊ ≤ ⌊x + y⌋₊ := Nat.floor_le_floor (by linarith)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : #{n ∈ Ioc 0 ⌊x + y⌋₊ | d ∣ n} =
      #{n ∈ Ioc 0 ⌊x⌋₊ | d ∣ n} + #{n ∈ Ioc ⌊x⌋₊ ⌊x + y⌋₊ | d ∣ n} := by
    rw [← card_union_of_disjoint, ← filter_union, Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hab]
    exact disjoint_filter_filter (Ioc_disjoint_Ioc_of_le le_rfl)
  rw [Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div, ← Nat.floor_div_natCast,
    ← Nat.floor_div_natCast] at h1
  have h2 : (⌊(x + y) / d⌋₊ : ℝ) =
      ⌊x / d⌋₊ + (#{n ∈ Ioc ⌊x⌋₊ ⌊x + y⌋₊ | d ∣ n} : ℝ) := by exact_mod_cast h1
  have a1 := Nat.floor_le (show 0 ≤ x / d by positivity)
  have a2 := Nat.lt_floor_add_one (x / d)
  have b1 := Nat.floor_le (show 0 ≤ (x + y) / d by positivity)
  have b2 := Nat.lt_floor_add_one ((x + y) / d)
  rw [add_div] at b1 b2
  rw [← add_div] at b1 b2
  have e : (x + y) / d = x / d + y / d := add_div _ _ _
  rw [abs_le]
  constructor <;> linarith

/-- **T3**, rough numbers in intervals. -/
theorem T3_rough_interval : ∃ C > 0, ∀ z y x : ℝ, 2 ≤ z → z ≤ y → 0 ≤ x →
    ∀ s : Finset ℕ, (∀ n ∈ s, x < n ∧ (n : ℝ) ≤ x + y ∧ Rough z n) →
    (s.card : ℝ) ≤ C * y / Real.log z := by
  obtain ⟨c, C, K, -, hC, hK, hT2⟩ := T2_brun_hooley
  obtain ⟨A, hA, hT10⟩ := T10_mertens_prod
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hlK : 0 < Real.log K := Real.log_pos (by linarith)
  refine ⟨48 * Real.log K + 24 * C * A * Real.log K + 2, by positivity, ?_⟩
  intro z y x hz hzy hx s hs
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hy : 0 ≤ y := by linarith
  set I := Ioc ⌊x⌋₊ ⌊x + y⌋₊ with hI
  have hsI : s ⊆ I := fun n hn => by
    obtain ⟨h1, h2, -⟩ := hs n hn
    exact mem_Ioc.2 ⟨(Nat.floor_lt hx).2 h1, Nat.le_floor h2⟩
  set w := z ^ ((1 : ℝ) / 24) with hw
  have hw24 : w ^ 24 = z := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hw1 : 1 ≤ w := Real.one_le_rpow (by linarith) (by norm_num)
  have hlw : Real.log z = 24 * Real.log w := by
    rw [← hw24, Real.log_pow]; norm_num
  rw [le_div_iff₀ hlz]
  rcases lt_or_ge w K with hwK | hwK
  · have h1 : Real.log w ≤ Real.log K := Real.log_le_log (by linarith) hwK.le
    have h2 : (#s : ℝ) ≤ 2 * y := by
      have := abs_card_multiples_le hx hy one_pos
      have h3 := (abs_le.1 this).2
      simp only [one_dvd, filter_true, Nat.cast_one, div_one] at h3
      have h4 : (#s : ℝ) ≤ #I := by exact_mod_cast card_le_card hsI
      linarith
    calc (#s : ℝ) * Real.log z ≤ 2 * y * (24 * Real.log K) := by
          rw [hlw]; exact mul_le_mul h2 (by linarith) (by linarith) (by linarith)
      _ = (48 * Real.log K) * y := by ring
      _ ≤ _ := by
          gcongr
          have : 0 ≤ 24 * C * A * Real.log K := by positivity
          linarith
  · obtain ⟨lm, lp, hsupp, habs, hpt, -, hM, -⟩ := hT2 K w le_rfl hwK
    set S := primesIoc K w with hSdef
    set P := ∏ p ∈ S, p with hP
    have hS : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ w := fun p hp => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hp
      exact ⟨h2, (Nat.le_floor_iff (by linarith)).1 (mem_Ioc.1 h1).2⟩
    have hlw0 : 0 < Real.log w := by linarith
    have hV := (hT10 K w hK' hwK).2
    set q := w ^ 12 with hq
    have hqq : q * q = z := by rw [hq, ← hw24]; ring
    have hwz : w ≤ z := by rw [← hw24]; exact le_self_pow₀ hw1 (by norm_num)
    have hcop : ∀ n ∈ s, n.Coprime P := fun n hn => by
      refine Nat.Coprime.prod_right fun p hp => ?_
      rw [Nat.coprime_comm, (hS p hp).1.coprime_iff_not_dvd]
      intro hpn
      have := (hs n hn).2.2 p (hS p hp).1 hpn
      linarith [(hS p hp).2]
    have h1 : (#s : ℝ) ≤ ∑ n ∈ I, ∑ d ∈ P.divisors with d ∣ n, lp d := by
      calc (#s : ℝ) = ∑ n ∈ s, if n.Coprime P then (1 : ℝ) else 0 := by
            rw [sum_congr rfl fun n hn => if_pos (hcop n hn)]; simp
        _ ≤ ∑ n ∈ I, if n.Coprime P then (1 : ℝ) else 0 :=
            sum_le_sum_of_subset_of_nonneg hsI fun n _ _ => by split_ifs <;> norm_num
        _ ≤ _ := sum_le_sum fun n _ => (hpt n).2
    have h2 : ∑ n ∈ I, ∑ d ∈ P.divisors with d ∣ n, lp d =
        ∑ d ∈ P.divisors, lp d * (#{n ∈ I | d ∣ n} : ℝ) := by
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    have h3 : ∑ d ∈ P.divisors, lp d * (#{n ∈ I | d ∣ n} : ℝ) ≤
        y * (∑ d ∈ P.divisors, lp d / d) + ∑ d ∈ P.divisors, if (d : ℝ) ≤ q then 1 else 0 := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun d hd => ?_
      split_ifs with hdq
      · have e := abs_card_multiples_le hx hy (Nat.pos_of_mem_divisors hd)
        have : lp d * ((#{n ∈ I | d ∣ n} : ℝ) - y / d) ≤ 1 := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_one₀ (habs d) (abs_nonneg _) e
        calc _ = y * (lp d / d) + lp d * ((#{n ∈ I | d ∣ n} : ℝ) - y / d) := by ring
          _ ≤ _ := by linarith
      · rw [(hsupp d (not_le.1 hdq)).2]; simp
    have hq0 : 0 < q := by positivity
    have h4 : (∑ d ∈ P.divisors, if (d : ℝ) ≤ q then (1 : ℝ) else 0) ≤ q := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have : #(P.divisors.filter fun d : ℕ => (d : ℝ) ≤ q) ≤ #(Ioc 0 ⌊q⌋₊) := card_le_card fun d hd => by
        obtain ⟨a, b⟩ := mem_filter.1 hd
        exact mem_Ioc.2 ⟨Nat.pos_of_mem_divisors a, Nat.le_floor b⟩
      rw [Nat.card_Ioc, Nat.sub_zero] at this
      exact (Nat.cast_le.2 this).trans (Nat.floor_le hq0.le)
    have h5 : q * Real.log z ≤ 2 * y := by
      have e1 : Real.log z = 2 * Real.log q := by
        rw [← hqq, Real.log_mul hq0.ne' hq0.ne']; ring
      have e2 := Real.log_le_sub_one_of_pos hq0
      nlinarith
    have h6 : (y * ∑ d ∈ P.divisors, lp d / d) * Real.log z ≤ 24 * C * A * Real.log K * y := by
      calc _ ≤ (y * (C * (A * Real.log K / Real.log w))) * Real.log z := by
            gcongr
            exact hM.trans (by gcongr)
        _ = _ := by rw [hlw]; field_simp
    calc (#s : ℝ) * Real.log z ≤ (y * (∑ d ∈ P.divisors, lp d / d) + q) * Real.log z := by
          gcongr; linarith
      _ ≤ 24 * C * A * Real.log K * y + 2 * y := by rw [add_mul]; linarith
      _ ≤ _ := by nlinarith [mul_nonneg hlK.le hy]

end E424
end

section
/-
# Section 3 helpers for L12

`rough_mass`: the reciprocal sum over z-rough integers `n ≤ z^K` is at most `A K` (Euler product, via T10).
`card_divisors_rough`: a rough integer `n ≤ z^K` has at most `2^K` divisors.
`sum_inv_le_of_fiber`: a sum of `1/g i` is at most the fiber size times the sum over the image of `g`.
`card_fiber_lcm2`, `card_fiber_lcm4`: tuples from a set with a fixed lcm are divisor tuples of that lcm.
-/

open Finset

namespace E424

/-- Mass bound: the reciprocal sum over z-rough integers `n ≤ z^K` is at most `A K`. -/
theorem rough_mass : ∃ A > 0, ∀ z : ℝ, 2 ≤ z → ∀ K : ℕ, 1 ≤ K → ∀ D : Finset ℕ,
    (∀ n ∈ D, 0 < n ∧ (n : ℝ) ≤ z ^ K ∧ Rough z n) → ∑ n ∈ D, 1 / (n : ℝ) ≤ A * K := by
  obtain ⟨A, hA, hT⟩ := T10_mertens_prod
  refine ⟨A, hA, fun z hz K hK D hD => ?_⟩
  have hz0 : 0 < z := by linarith
  have hzl : 0 < Real.log z := Real.log_pos (by linarith)
  set P := primesIoc z (z ^ K) with hP
  set M := ⌊z ^ K⌋₊ + 1 with hM
  have hprime : ∀ a ∈ P, a.Prime := fun a ha => by
    rw [hP, primesIoc, mem_filter] at ha
    exact ha.2
  have hPge : ∀ a ∈ P, (2 : ℝ) ≤ a := fun a ha => by exact_mod_cast (hprime a ha).two_le
  -- every prime factor of an element of D lies in P
  have hPmem : ∀ n ∈ D, ∀ p, p.Prime → p ∣ n → p ∈ P := by
    intro n hn p hp hpn
    obtain ⟨hn0, hle, hr⟩ := hD n hn
    have hzp : z < p := hr p hp hpn
    have hpk : (p : ℝ) ≤ z ^ K :=
      le_trans (by exact_mod_cast Nat.le_of_dvd hn0 hpn) hle
    rw [hP, primesIoc, mem_filter, mem_Ioc]
    exact ⟨⟨(Nat.floor_lt hz0.le).2 hzp, Nat.le_floor hpk⟩, hp⟩
  have hzero : ∀ n ∈ D, ∀ p, p ∉ P → n.factorization p = 0 := by
    intro n hn p hp
    by_cases hpp : p.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd fun h => hp (hPmem n hn p hpp h)
    · exact Nat.factorization_eq_zero_of_not_prime n hpp
  -- exponent vectors indexed by P, and the weight of such a vector
  let F : ℕ → (∀ a ∈ P, ℕ) := fun n a _ => n.factorization a
  let W : (∀ a ∈ P, ℕ) → ℝ := fun x => ∏ a ∈ P.attach, (1 / (a.1 : ℝ)) ^ x a.1 a.2
  have hW : ∀ n ∈ D, W (F n) = 1 / (n : ℝ) := by
    intro n hn
    obtain ⟨hn0, -, -⟩ := hD n hn
    have hsupp : n.factorization.support ⊆ P := by
      intro a ha
      rw [Nat.support_factorization] at ha
      exact hPmem n hn a (Nat.prime_of_mem_primeFactors ha) (Nat.dvd_of_mem_primeFactors ha)
    have hnP : n = ∏ a ∈ P, a ^ n.factorization a := by
      have h := Nat.prod_factorization_pow_eq_self hn0.ne'
      rw [Finsupp.prod_of_support_subset _ hsupp _ (fun i _ => pow_zero i)] at h
      exact h.symm
    have hreal : (n : ℝ) = ∏ a ∈ P, (a : ℝ) ^ n.factorization a := by
      exact_mod_cast hnP
    show (∏ a ∈ P.attach, (1 / (a.1 : ℝ)) ^ n.factorization a.1) = 1 / (n : ℝ)
    rw [Finset.prod_attach P (fun a => (1 / (a : ℝ)) ^ n.factorization a), hreal, one_div,
      ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun a _ => by rw [one_div, inv_pow]
  have hFmem : ∀ n ∈ D, F n ∈ P.pi (fun _ => range M) := by
    intro n hn
    obtain ⟨hn0, hle, -⟩ := hD n hn
    rw [Finset.mem_pi]
    intro a ha
    rw [mem_range]
    have hdvd : a ^ n.factorization a ∣ n := Nat.ordProj_dvd n a
    have hpow : n.factorization a < a ^ n.factorization a :=
      Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (hprime a ha).two_le _)
    have hnk : n ≤ ⌊z ^ K⌋₊ := Nat.le_floor hle
    have hle' : a ^ n.factorization a ≤ n := Nat.le_of_dvd hn0 hdvd
    rw [hM]
    exact Nat.lt_succ_of_le ((hpow.le.trans hle').trans hnk)
  have hinj : Set.InjOn F D := by
    intro n hn m hm hnm
    obtain ⟨hn0, -, -⟩ := hD n hn
    obtain ⟨hm0, -, -⟩ := hD m hm
    refine Nat.eq_of_factorization_eq hn0.ne' hm0.ne' fun p => ?_
    by_cases hp : p ∈ P
    · have := congrArg (fun f => f p hp) hnm
      simpa [F] using this
    · rw [hzero n hn p hp, hzero m hm p hp]
  have hWnn : ∀ x, 0 ≤ W x := fun x =>
    Finset.prod_nonneg fun a _ => pow_nonneg (by have := hPge a a.2; positivity) _
  -- a finite geometric series is at most its infinite sum
  have hgeom : ∀ a ∈ P, ∑ k ∈ range M, (1 / (a : ℝ)) ^ k ≤ (1 - 1 / (a : ℝ))⁻¹ := by
    intro a ha
    have hr0 : 0 ≤ 1 / (a : ℝ) := by have := hPge a ha; positivity
    have hr1 : 1 / (a : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (hPge a ha)
    have hpos : 0 < 1 - 1 / (a : ℝ) := by linarith
    have h := geom_sum_mul_neg (1 / (a : ℝ)) M
    rw [inv_eq_one_div, le_div_iff₀ hpos]
    linarith [pow_nonneg hr0 M]
  have hprod_geom : ∏ a ∈ P, ∑ k ∈ range M, (1 / (a : ℝ)) ^ k = ∑ x ∈ P.pi (fun _ => range M), W x :=
    Finset.prod_sum P (fun _ => range M) (fun a k => (1 / (a : ℝ)) ^ k)
  have hsum_img : ∑ n ∈ D, 1 / (n : ℝ) = ∑ x ∈ D.image F, W x := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun n hn => (hW n hn).symm
  have hsub : ∑ x ∈ D.image F, W x ≤ ∑ x ∈ P.pi (fun _ => range M), W x :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => by
        obtain ⟨n, hn, rfl⟩ := mem_image.1 hx
        exact hFmem n hn)
      (fun x _ _ => hWnn x)
  have hgeomprod : ∏ a ∈ P, ∑ k ∈ range M, (1 / (a : ℝ)) ^ k ≤ ∏ a ∈ P, (1 - 1 / (a : ℝ))⁻¹ :=
    Finset.prod_le_prod (fun a ha => Finset.sum_nonneg fun k _ => by
      have := hPge a ha
      have : (0 : ℝ) ≤ 1 / (a : ℝ) := by positivity
      exact pow_nonneg this _) hgeom
  have hzK : z ≤ z ^ K := le_self_pow₀ (by linarith) (by omega)
  have hTP := (hT z (z ^ K) hz hzK).1
  have hlog : A * Real.log (z ^ K) / Real.log z = A * K := by
    rw [Real.log_pow]
    field_simp
  calc ∑ n ∈ D, 1 / (n : ℝ) = ∑ x ∈ D.image F, W x := hsum_img
    _ ≤ ∑ x ∈ P.pi (fun _ => range M), W x := hsub
    _ = ∏ a ∈ P, ∑ k ∈ range M, (1 / (a : ℝ)) ^ k := hprod_geom.symm
    _ ≤ ∏ a ∈ P, (1 - 1 / (a : ℝ))⁻¹ := hgeomprod
    _ ≤ A * Real.log (z ^ K) / Real.log z := hTP
    _ = A * K := hlog

/-- A rough integer `n ≤ z^K` (with `z ≥ 2`) has at most `2^K` divisors. -/
theorem card_divisors_rough {z : ℝ} (hz : 2 ≤ z) {K : ℕ} {n : ℕ} (hn : n ≠ 0)
    (hr : Rough z n) (hle : (n : ℝ) ≤ z ^ K) : n.divisors.card ≤ 2 ^ K := by
  have hz0 : 0 < z := by linarith
  have hprod : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    have h := Nat.prod_factorization_pow_eq_self hn
    rw [Finsupp.prod, Nat.support_factorization] at h
    exact h.symm
  have hsum : ∑ p ∈ n.primeFactors, n.factorization p ≤ K := by
    have h1 : z ^ (∑ p ∈ n.primeFactors, n.factorization p) ≤ (n : ℝ) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      conv_rhs => rw [hprod]
      push_cast
      refine Finset.prod_le_prod (fun _ _ => pow_nonneg hz0.le _) fun p hp => pow_le_pow_left₀ hz0.le ?_ _
      exact (hr p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)).le
    exact (pow_le_pow_iff_right₀ (by linarith)).1 (h1.trans hle)
  calc n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := Nat.card_divisors hn
    _ ≤ ∏ p ∈ n.primeFactors, 2 ^ n.factorization p :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p _ => Nat.lt_two_pow_self
    _ = 2 ^ ∑ p ∈ n.primeFactors, n.factorization p := (Finset.prod_pow_eq_pow_sum _ _ _)
    _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hsum

/-- Fiber sums: `∑ 1/g i` is at most the largest fiber times the sum of `1/j` over the image. -/
theorem sum_inv_le_of_fiber {ι : Type*} (s : Finset ι) (g : ι → ℕ) {B : ℝ}
    (hB : ∀ j ∈ s.image g, ((s.filter fun i => g i = j).card : ℝ) ≤ B) :
    ∑ i ∈ s, 1 / (g i : ℝ) ≤ B * ∑ j ∈ s.image g, 1 / (j : ℝ) := by
  calc ∑ i ∈ s, 1 / (g i : ℝ)
      = ∑ j ∈ s.image g, ∑ i ∈ s.filter (fun i => g i = j), 1 / (g i : ℝ) :=
        (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem g hi) (fun i => 1 / (g i : ℝ))).symm
    _ ≤ ∑ j ∈ s.image g, B * (1 / (j : ℝ)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hc : ∑ i ∈ s.filter (fun i => g i = j), 1 / (g i : ℝ)
            = ∑ i ∈ s.filter (fun i => g i = j), 1 / (j : ℝ) :=
          Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
        rw [hc, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hB j hj) (by positivity)
    _ = B * ∑ j ∈ s.image g, 1 / (j : ℝ) := by rw [Finset.mul_sum]

theorem lcm_le_mul_nat {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : a.lcm b ≤ a * b :=
  Nat.le_of_dvd (Nat.mul_pos ha hb) (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))

theorem rough_lcm {z : ℝ} {a b : ℕ} (ha : Rough z a) (hb : Rough z b) : Rough z (a.lcm b) := by
  intro p hp hpd
  rcases (Nat.Prime.dvd_mul hp).1 (hpd.trans (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))) with h | h
  · exact ha p hp h
  · exact hb p hp h

/-- The pairs of `S` with a fixed lcm `j` are pairs of divisors of `j`. -/
theorem card_fiber_lcm2 (S : Finset ℕ) {j : ℕ} (hj : j ≠ 0) :
    ((S ×ˢ S).filter fun x : ℕ × ℕ => x.1.lcm x.2 = j).card ≤ j.divisors.card ^ 2 := by
  calc ((S ×ˢ S).filter fun x : ℕ × ℕ => x.1.lcm x.2 = j).card
      ≤ (j.divisors ×ˢ j.divisors).card := by
        apply Finset.card_le_card
        intro x hx
        rw [mem_filter] at hx
        have h1 : x.1 ∣ j := by rw [← hx.2]; exact Nat.dvd_lcm_left _ _
        have h2 : x.2 ∣ j := by rw [← hx.2]; exact Nat.dvd_lcm_right _ _
        simp only [mem_product, Nat.mem_divisors]
        exact ⟨⟨h1, hj⟩, ⟨h2, hj⟩⟩
    _ = j.divisors.card ^ 2 := by rw [card_product, sq]

/-- The 4-tuples of `S` with a fixed lcm `j` are 4-tuples of divisors of `j`. -/
theorem card_fiber_lcm4 (S : Finset ℕ) {j : ℕ} (hj : j ≠ 0) :
    ((S ×ˢ S ×ˢ S ×ˢ S).filter fun x : ℕ × ℕ × ℕ × ℕ =>
      x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2)) = j).card ≤ j.divisors.card ^ 4 := by
  calc ((S ×ˢ S ×ˢ S ×ˢ S).filter fun x : ℕ × ℕ × ℕ × ℕ =>
        x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2)) = j).card
      ≤ (j.divisors ×ˢ j.divisors ×ˢ j.divisors ×ˢ j.divisors).card := by
        apply Finset.card_le_card
        intro x hx
        rw [mem_filter] at hx
        obtain ⟨-, hx⟩ := hx
        have h1 : x.1 ∣ j := by rw [← hx]; exact Nat.dvd_lcm_left _ _
        have h2 : x.2.1 ∣ j := by
          rw [← hx]; exact (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _)
        have h3 : x.2.2.1 ∣ j := by
          rw [← hx]; exact ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _)).trans (Nat.dvd_lcm_right _ _)
        have h4 : x.2.2.2 ∣ j := by
          rw [← hx]; exact ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)).trans (Nat.dvd_lcm_right _ _)
        simp only [mem_product, Nat.mem_divisors]
        exact ⟨⟨h1, hj⟩, ⟨h2, hj⟩, ⟨h3, hj⟩, h4, hj⟩
    _ = j.divisors.card ^ 4 := by rw [card_product, card_product, card_product]; ring

end E424
end

section
/-
# Section 3 of the outline: L12
-/

open Finset

namespace E424

/-- Members of a θ-family are positive, at most `z^200`, and z-rough. -/
theorem isFam_mem {z : ℝ} {S : Finset ℕ} (hz : 2 ≤ z) (hS : IsFam z S) {s : ℕ} (hs : s ∈ S) :
    0 < s ∧ (s : ℝ) ≤ z ^ 200 ∧ Rough z s := by
  obtain ⟨h1, h2, h3⟩ := hS s hs
  refine ⟨?_, h2, h3⟩
  have : (0 : ℝ) < s := by linarith
  exact_mod_cast this

/-- **Lemma 12(b)**, four-fold lcm sum over a θ-family. -/
theorem L12_lcm4 : ∃ C > 0, ∀ z : ℝ, 2 ≤ z → ∀ S : Finset ℕ, IsFam z S →
    ∑ s₁ ∈ S, ∑ s₂ ∈ S, ∑ s₃ ∈ S, ∑ s₄ ∈ S, 1 / ((s₁.lcm (s₂.lcm (s₃.lcm s₄)) : ℕ) : ℝ) ≤ C := by
  obtain ⟨A, hA, hmass⟩ := rough_mass
  refine ⟨((2 : ℝ) ^ 800) ^ 4 * (A * ((800 : ℕ) : ℝ)),
    mul_pos (by positivity) (mul_pos hA (by norm_num)), fun z hz S hS => ?_⟩
  have hsum : ∑ s₁ ∈ S, ∑ s₂ ∈ S, ∑ s₃ ∈ S, ∑ s₄ ∈ S, 1 / ((s₁.lcm (s₂.lcm (s₃.lcm s₄)) : ℕ) : ℝ)
      = ∑ x ∈ S ×ˢ S ×ˢ S ×ˢ S, 1 / ((x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2)) : ℕ) : ℝ) := by
    simp only [Finset.sum_product]
  rw [hsum]
  have hmem : ∀ x ∈ S ×ˢ S ×ˢ S ×ˢ S, 0 < x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2)) ∧
      ((x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2)) : ℕ) : ℝ) ≤ z ^ 800 ∧
      Rough z (x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2))) := by
    intro x hx
    simp only [Finset.mem_product] at hx
    obtain ⟨a1, a2, a3, a4⟩ := hx
    obtain ⟨p1, pa, ra⟩ := isFam_mem hz hS a1
    obtain ⟨p2, pb, rb⟩ := isFam_mem hz hS a2
    obtain ⟨p3, pc, rc⟩ := isFam_mem hz hS a3
    obtain ⟨p4, pd, rd⟩ := isFam_mem hz hS a4
    have hcd := lcm_le_mul_nat p3 p4
    have hbcd := (lcm_le_mul_nat p2 (Nat.lcm_pos p3 p4)).trans (Nat.mul_le_mul_left x.2.1 hcd)
    have habcd := (lcm_le_mul_nat p1 (Nat.lcm_pos p2 (Nat.lcm_pos p3 p4))).trans
      (Nat.mul_le_mul_left x.1 hbcd)
    refine ⟨Nat.lcm_pos p1 (Nat.lcm_pos p2 (Nat.lcm_pos p3 p4)), ?_,
      rough_lcm ra (rough_lcm rb (rough_lcm rc rd))⟩
    have hreal : ((x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2)) : ℕ) : ℝ)
        ≤ (x.1 : ℝ) * ((x.2.1 : ℝ) * ((x.2.2.1 : ℝ) * (x.2.2.2 : ℝ))) := by
      exact_mod_cast habcd
    calc _ ≤ _ := hreal
      _ ≤ z ^ 200 * (z ^ 200 * (z ^ 200 * z ^ 200)) := by
        gcongr
      _ = z ^ 800 := by ring
  have hB : ∀ j ∈ (S ×ˢ S ×ˢ S ×ˢ S).image
      (fun x : ℕ × ℕ × ℕ × ℕ => x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2))),
      ((((S ×ˢ S ×ˢ S ×ˢ S).filter fun x : ℕ × ℕ × ℕ × ℕ =>
        x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2)) = j).card : ℕ) : ℝ) ≤ ((2 : ℝ) ^ 800) ^ 4 := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨hpos, hle, hr⟩ := hmem x hx
    have hd : (x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2))).divisors.card ≤ 2 ^ 800 :=
      card_divisors_rough hz hpos.ne' hr hle
    have hc := (card_fiber_lcm4 S hpos.ne').trans (Nat.pow_le_pow_left hd 4)
    exact_mod_cast hc
  have hfib := sum_inv_le_of_fiber (S ×ˢ S ×ˢ S ×ˢ S)
    (fun x : ℕ × ℕ × ℕ × ℕ => x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2))) hB
  have hmass' := hmass z hz 800 (by norm_num)
    ((S ×ˢ S ×ˢ S ×ˢ S).image (fun x : ℕ × ℕ × ℕ × ℕ => x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2))))
    (fun j hj => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
      exact hmem x hx)
  calc _ ≤ ((2 : ℝ) ^ 800) ^ 4 * ∑ j ∈ (S ×ˢ S ×ˢ S ×ˢ S).image
        (fun x : ℕ × ℕ × ℕ × ℕ => x.1.lcm (x.2.1.lcm (x.2.2.1.lcm x.2.2.2))), 1 / (j : ℝ) := hfib
    _ ≤ ((2 : ℝ) ^ 800) ^ 4 * (A * ((800 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hmass' (by positivity)

/-- **Lemma 12(b)**, mass. (Directly: `∑ 1/s ≤ ∏_{z<p≤z^200} (1-1/p)⁻¹`.) -/
theorem L12_mass : ∃ C > 0, ∀ z : ℝ, 2 ≤ z → ∀ S : Finset ℕ, IsFam z S → ms S ≤ C := by
  obtain ⟨A, hA, hmass⟩ := rough_mass
  refine ⟨A * ((200 : ℕ) : ℝ), mul_pos hA (by norm_num), fun z hz S hS => ?_⟩
  exact hmass z hz 200 (by norm_num) S fun s hs => isFam_mem hz hS hs

/-- **Lemma 12(b)**, gcd sum (`gcd/(s s') = 1/lcm`). -/
theorem L12_gcd : ∃ C > 0, ∀ z : ℝ, 2 ≤ z → ∀ S : Finset ℕ, IsFam z S →
    ∑ s ∈ S, ∑ s' ∈ S, (s.gcd s' : ℝ) / (s * s') ≤ C := by
  obtain ⟨A, hA, hmass⟩ := rough_mass
  refine ⟨((2 : ℝ) ^ 400) ^ 2 * (A * ((400 : ℕ) : ℝ)),
    mul_pos (by positivity) (mul_pos hA (by norm_num)), fun z hz S hS => ?_⟩
  have hgcd : ∀ s ∈ S, ∀ s' ∈ S, (s.gcd s' : ℝ) / (s * s') = 1 / ((s.lcm s' : ℕ) : ℝ) := by
    intro s hs s' hs'
    obtain ⟨hpos, -, -⟩ := isFam_mem hz hS hs
    obtain ⟨hpos', -, -⟩ := isFam_mem hz hS hs'
    have hm : ((s.gcd s' : ℕ) : ℝ) * ((s.lcm s' : ℕ) : ℝ) = (s : ℝ) * s' := by
      exact_mod_cast Nat.gcd_mul_lcm s s'
    have hl : (0 : ℝ) < ((s.lcm s' : ℕ) : ℝ) := by exact_mod_cast Nat.lcm_pos hpos hpos'
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hpos
    have hs0' : (0 : ℝ) < s' := by exact_mod_cast hpos'
    rw [div_eq_div_iff (mul_pos hs0 hs0').ne' hl.ne']
    linear_combination hm
  have hsum : ∑ s ∈ S, ∑ s' ∈ S, (s.gcd s' : ℝ) / (s * s')
      = ∑ x ∈ S ×ˢ S, 1 / ((x.1.lcm x.2 : ℕ) : ℝ) := by
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun s' hs' => hgcd s hs s' hs'
  rw [hsum]
  have hmem : ∀ x ∈ S ×ˢ S, 0 < x.1.lcm x.2 ∧ ((x.1.lcm x.2 : ℕ) : ℝ) ≤ z ^ 400 ∧
      Rough z (x.1.lcm x.2) := by
    intro x hx
    simp only [Finset.mem_product] at hx
    obtain ⟨p1, pa, ra⟩ := isFam_mem hz hS hx.1
    obtain ⟨q1, qb, rb⟩ := isFam_mem hz hS hx.2
    refine ⟨Nat.lcm_pos p1 q1, ?_, rough_lcm ra rb⟩
    have hnat : x.1.lcm x.2 ≤ x.1 * x.2 := lcm_le_mul_nat p1 q1
    have hreal : ((x.1.lcm x.2 : ℕ) : ℝ) ≤ (x.1 : ℝ) * (x.2 : ℝ) := by exact_mod_cast hnat
    calc _ ≤ (x.1 : ℝ) * (x.2 : ℝ) := hreal
      _ ≤ z ^ 200 * z ^ 200 := by gcongr
      _ = z ^ 400 := by ring
  have hB : ∀ j ∈ (S ×ˢ S).image (fun x : ℕ × ℕ => x.1.lcm x.2),
      ((((S ×ˢ S).filter fun x : ℕ × ℕ => x.1.lcm x.2 = j).card : ℕ) : ℝ) ≤ ((2 : ℝ) ^ 400) ^ 2 := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨hpos, hle, hr⟩ := hmem x hx
    have hd : (x.1.lcm x.2).divisors.card ≤ 2 ^ 400 := card_divisors_rough hz hpos.ne' hr hle
    have hc := (card_fiber_lcm2 S hpos.ne').trans (Nat.pow_le_pow_left hd 2)
    exact_mod_cast hc
  have hfib := sum_inv_le_of_fiber (S ×ˢ S) (fun x : ℕ × ℕ => x.1.lcm x.2) hB
  have hmass' := hmass z hz 400 (by norm_num) ((S ×ˢ S).image (fun x : ℕ × ℕ => x.1.lcm x.2))
    (fun j hj => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
      exact hmem x hx)
  calc _ ≤ ((2 : ℝ) ^ 400) ^ 2 * ∑ j ∈ (S ×ˢ S).image (fun x : ℕ × ℕ => x.1.lcm x.2), 1 / (j : ℝ) :=
        hfib
    _ ≤ ((2 : ℝ) ^ 400) ^ 2 * (A * ((400 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hmass' (by positivity)

/-- **Lemma 12(c)**, short intervals. -/
theorem L12_short : ∃ C > 0, ∀ z : ℝ, 2 ≤ z → ∀ S : Finset ℕ, IsFam z S → ∀ x l : ℝ, 0 < x →
    z ≤ x * l → ∑ s ∈ S with x < (s : ℕ) ∧ (s : ℝ) ≤ x * (1 + l), 1 / (s : ℝ) ≤ C * l / Real.log z := by
  obtain ⟨C, hC, hT3⟩ := T3_rough_interval
  refine ⟨C, hC, fun z hz S hS x l hx hzl => ?_⟩
  have hlog : Real.log z ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hF : ∀ s ∈ S.filter (fun s : ℕ => x < (s : ℕ) ∧ (s : ℝ) ≤ x * (1 + l)),
      x < (s : ℝ) ∧ (s : ℝ) ≤ x + x * l ∧ Rough z s := by
    intro s hs
    rw [Finset.mem_filter] at hs
    have e : x * (1 + l) = x + x * l := by ring
    exact ⟨hs.2.1, le_of_le_of_eq hs.2.2 e, (isFam_mem hz hS hs.1).2.2⟩
  have hcard := hT3 z (x * l) x hz hzl hx.le _ hF
  calc ∑ s ∈ S with x < (s : ℕ) ∧ (s : ℝ) ≤ x * (1 + l), 1 / (s : ℝ)
      ≤ ∑ s ∈ S with x < (s : ℕ) ∧ (s : ℝ) ≤ x * (1 + l), 1 / x :=
        Finset.sum_le_sum fun s hs => one_div_le_one_div_of_le hx (Finset.mem_filter.1 hs).2.1.le
    _ = ((S.filter fun s : ℕ => x < (s : ℕ) ∧ (s : ℝ) ≤ x * (1 + l)).card : ℝ) * (1 / x) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C * (x * l) / Real.log z) * (1 / x) :=
        mul_le_mul_of_nonneg_right hcard (one_div_pos.2 hx).le
    _ = C * l / Real.log z := by
        field_simp

end E424
end

section
/-
# Lemma 16 (fourth moment over blocks): algebraic part

The window sum of `∏ i, (1_{s i ∣ n} - 1/s i)` is `len * Gt s` up to `16/lo`, `Gt s` vanishes when some
`s i` is coprime to the others, and `|Gt s| ≤ 16 / lcm`.
-/

open Finset

namespace E424

/-- Product of divisibility indicators over a subset is the indicator of the lcm dividing `n`. -/
theorem prod_ind_dvd (I : Finset (Fin 4)) (s : Fin 4 → ℕ) (n : ℕ) :
    ∏ i ∈ I, ind (s i ∣ n) = ind (I.lcm s ∣ n) := by
  classical
  unfold ind
  have := Finset.prod_boole (M₀ := ℝ) (p := fun i => s i ∣ n) (s := I)
  convert this using 2
  · congr!
  · exact Finset.lcm_dvd_iff (α := ℕ)

/-- The coefficient of `ind (I.lcm s ∣ n)` in the expansion of `∏ i, (ind (s i ∣ n) - 1/s i)`. -/
noncomputable def coefG (s : Fin 4 → ℕ) (I : Finset (Fin 4)) : ℝ :=
  (1 / ((I.lcm s : ℕ) : ℝ)) * ∏ k ∈ univ \ I, (-(1 / (s k : ℝ)))

/-- The window average of `∏ i, (1_{s i ∣ n} - 1/s i)` per unit of log-length (up to `16/lo`). -/
noncomputable def Gt (s : Fin 4 → ℕ) : ℝ := ∑ I ∈ (univ : Finset (Fin 4)).powerset, coefG s I

theorem prod_expand (s : Fin 4 → ℕ) (n : ℕ) :
    ∏ i, (ind (s i ∣ n) - 1 / (s i : ℝ)) =
      ∑ I ∈ (univ : Finset (Fin 4)).powerset, (∏ k ∈ univ \ I, (-(1 / (s k : ℝ)))) *
        ind (I.lcm s ∣ n) := by
  have := Finset.prod_add (fun i => ind (s i ∣ n)) (fun i => -(1 / (s i : ℝ))) univ
  simp only [← sub_eq_add_neg, prod_ind_dvd] at this
  rw [this]
  exact Finset.sum_congr rfl fun I _ => mul_comm _ _

theorem coefG_abs_le (s : Fin 4 → ℕ) (hs : ∀ i, 0 < s i) (I : Finset (Fin 4)) :
    |∏ k ∈ univ \ I, (-(1 / (s k : ℝ)))| ≤ 1 := by
  rw [Finset.abs_prod]
  refine Finset.prod_le_one (fun _ _ => abs_nonneg _) fun k _ => ?_
  rw [abs_neg, abs_of_nonneg (by positivity)]
  have : (1 : ℝ) ≤ s k := by exact_mod_cast hs k
  rw [div_le_one (by linarith)]
  exact this

theorem lcm_pos' (s : Fin 4 → ℕ) (hs : ∀ i, 0 < s i) (I : Finset (Fin 4)) : 0 < I.lcm s := by
  rw [Nat.pos_iff_ne_zero, Ne, Finset.lcm_eq_zero_iff]
  rintro ⟨x, -, hx⟩
  exact (hs x).ne' hx

/-- Window sum of the centred product: `len * Gt s` up to `16/lo`. -/
theorem tuple_bound (W : Win) (hlo : 0 < W.lo) (hhi : W.lo ≤ W.hi) (s : Fin 4 → ℕ) (hs : ∀ i, 0 < s i) :
    |W.sum (fun n => ∏ i, (ind (s i ∣ n) - 1 / (s i : ℝ))) - W.len * Gt s| ≤ 16 / W.lo := by
  have h1 : W.sum (fun n => ∏ i, (ind (s i ∣ n) - 1 / (s i : ℝ))) =
      ∑ I ∈ (univ : Finset (Fin 4)).powerset, (∏ k ∈ univ \ I, (-(1 / (s k : ℝ)))) *
        W.sum (fun n => ind (I.lcm s ∣ n)) := by
    simp only [prod_expand]
    rw [Win.sum_finset_sum]
    exact Finset.sum_congr rfl fun I _ => Win.sum_const_mul _
  have h2 : W.len * Gt s = ∑ I ∈ (univ : Finset (Fin 4)).powerset,
      (∏ k ∈ univ \ I, (-(1 / (s k : ℝ)))) * (W.len / ((I.lcm s : ℕ) : ℝ)) := by
    unfold Gt coefG
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    ring
  rw [h1, h2, ← Finset.sum_sub_distrib]
  calc |∑ I ∈ (univ : Finset (Fin 4)).powerset, ((∏ k ∈ univ \ I, (-(1 / (s k : ℝ)))) *
          W.sum (fun n => ind (I.lcm s ∣ n)) -
        (∏ k ∈ univ \ I, (-(1 / (s k : ℝ)))) * (W.len / ((I.lcm s : ℕ) : ℝ)))|
      ≤ ∑ I ∈ (univ : Finset (Fin 4)).powerset, 1 / W.lo := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I _ => ?_)
        rw [← mul_sub, abs_mul]
        have hL := L13 W hlo hhi (I.lcm s) 0 (lcm_pos' s hs I)
        have key : W.sum (fun n => ind (I.lcm s ∣ n)) = W.sum (fun n => ind (n ≡ 0 [MOD I.lcm s])) := by
          simp only [Nat.modEq_zero_iff_dvd]
        rw [key]
        calc _ ≤ 1 * (1 / W.lo) :=
              mul_le_mul (coefG_abs_le s hs I) hL (abs_nonneg _) zero_le_one
          _ = 1 / W.lo := one_mul _
    _ = 16 / W.lo := by
        rw [Finset.sum_const, Finset.card_powerset, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- `Gt s = 0` when `s i` is coprime to all other entries (pair `I` with `I ∪ {i}`). -/
theorem Gt_eq_zero (s : Fin 4 → ℕ) (hs : ∀ i, 0 < s i) (i : Fin 4)
    (hcop : ∀ k, k ≠ i → Nat.Coprime (s i) (s k)) : Gt s = 0 := by
  have hi : i ∉ (univ : Finset (Fin 4)).erase i := Finset.notMem_erase i _
  have huniv : (univ : Finset (Fin 4)) = insert i (univ.erase i) := (Finset.insert_erase (mem_univ i)).symm
  unfold Gt
  rw [huniv, Finset.sum_powerset_insert hi]
  have hneg : ∀ t ∈ (univ.erase i).powerset, coefG s (insert i t) = -coefG s t := by
    intro t ht
    rw [mem_powerset] at ht
    have hit : i ∉ t := fun h => hi (ht h)
    have hcl : Nat.Coprime (s i) (t.lcm s) := by
      refine Nat.Coprime.coprime_dvd_right (Finset.lcm_dvd_prod t s) (Nat.Coprime.prod_right fun k hk => ?_)
      exact hcop k (fun h => hit (h ▸ hk))
    have hlcm : (insert i t).lcm s = s i * t.lcm s := by
      rw [Finset.lcm_insert, lcm_eq_nat_lcm]
      exact hcl.lcm_eq_mul
    have hmem : i ∈ univ \ t := by simp [hit]
    have hprod : ∏ k ∈ univ \ t, (-(1 / (s k : ℝ))) =
        (-(1 / (s i : ℝ))) * ∏ k ∈ univ \ insert i t, (-(1 / (s k : ℝ))) := by
      rw [Finset.sdiff_insert]
      exact (Finset.mul_prod_erase (univ \ t) (fun k => (-(1 / (s k : ℝ)))) hmem).symm
    have h0 : (s i : ℝ) ≠ 0 := by exact_mod_cast (hs i).ne'
    have h1 : ((t.lcm s : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (lcm_pos' s hs t).ne'
    unfold coefG
    rw [hlcm, hprod]
    push_cast
    field_simp
  rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib]
  ring

/-- The lcm of all four entries divides `lcm_I * ∏_{k ∉ I} s k`. -/
theorem lcm_univ_dvd (s : Fin 4 → ℕ) (I : Finset (Fin 4)) :
    (univ : Finset (Fin 4)).lcm s ∣ I.lcm s * ∏ k ∈ univ \ I, s k := by
  refine Finset.lcm_dvd fun k _ => ?_
  by_cases hk : k ∈ I
  · exact (Finset.dvd_lcm hk).trans (dvd_mul_right _ _)
  · exact (Finset.dvd_prod_of_mem s (by simp [hk] : k ∈ univ \ I)).trans (dvd_mul_left _ _)

/-- `|Gt s| ≤ 16 / lcm(s)`. -/
theorem Gt_abs_le (s : Fin 4 → ℕ) (hs : ∀ i, 0 < s i) :
    |Gt s| ≤ 16 / (((univ : Finset (Fin 4)).lcm s : ℕ) : ℝ) := by
  have hL : 0 < (univ : Finset (Fin 4)).lcm s := lcm_pos' s hs _
  have hL' : (0 : ℝ) < (((univ : Finset (Fin 4)).lcm s : ℕ) : ℝ) := by exact_mod_cast hL
  calc |Gt s| ≤ ∑ I ∈ (univ : Finset (Fin 4)).powerset,
        1 / (((univ : Finset (Fin 4)).lcm s : ℕ) : ℝ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I _ => ?_)
        unfold coefG
        have hI : 0 < I.lcm s := lcm_pos' s hs I
        have hP : (0 : ℝ) < ∏ k ∈ univ \ I, (s k : ℝ) :=
          Finset.prod_pos fun k _ => by exact_mod_cast hs k
        have hI' : (0 : ℝ) < ((I.lcm s : ℕ) : ℝ) := by exact_mod_cast hI
        have hdvd := lcm_univ_dvd s I
        have hle : (((univ : Finset (Fin 4)).lcm s : ℕ) : ℝ) ≤
            ((I.lcm s : ℕ) : ℝ) * ∏ k ∈ univ \ I, (s k : ℝ) := by
          have := Nat.le_of_dvd (Nat.mul_pos hI (Finset.prod_pos fun k _ => hs k)) hdvd
          exact_mod_cast this
        have habs : |∏ k ∈ univ \ I, (-(1 / (s k : ℝ)))| = 1 / ∏ k ∈ univ \ I, (s k : ℝ) := by
          rw [Finset.abs_prod]
          simp only [abs_neg, abs_div, abs_one, Nat.abs_cast]
          rw [Finset.prod_div_distrib, Finset.prod_const_one]
        rw [abs_mul, habs, abs_of_nonneg (by positivity)]
        calc 1 / ((I.lcm s : ℕ) : ℝ) * (1 / ∏ k ∈ univ \ I, (s k : ℝ))
            = 1 / (((I.lcm s : ℕ) : ℝ) * ∏ k ∈ univ \ I, (s k : ℝ)) := by
              rw [one_div_mul_one_div]
          _ ≤ _ := one_div_le_one_div_of_le hL' hle
    _ = 16 / (((univ : Finset (Fin 4)).lcm s : ℕ) : ℝ) := by
        rw [Finset.sum_const, Finset.card_powerset, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

theorem lcm_univ_eq (a b c d : ℕ) :
    (univ : Finset (Fin 4)).lcm ![a, b, c, d] = a.lcm (b.lcm (c.lcm d)) := by
  have hb : b ∣ a.lcm (b.lcm (c.lcm d)) := (Nat.dvd_lcm_left b _).trans (Nat.dvd_lcm_right a _)
  have hc : c ∣ a.lcm (b.lcm (c.lcm d)) :=
    ((Nat.dvd_lcm_left c d).trans (Nat.dvd_lcm_right b _)).trans (Nat.dvd_lcm_right a _)
  have hd : d ∣ a.lcm (b.lcm (c.lcm d)) :=
    ((Nat.dvd_lcm_right c d).trans (Nat.dvd_lcm_right b _)).trans (Nat.dvd_lcm_right a _)
  refine Nat.dvd_antisymm (Finset.lcm_dvd fun i _ => ?_) ?_
  · fin_cases i
    · exact Nat.dvd_lcm_left _ _
    · exact hb
    · exact hc
    · exact hd
  · refine Nat.lcm_dvd (Finset.dvd_lcm (f := ![a, b, c, d]) (mem_univ 0))
      (Nat.lcm_dvd (Finset.dvd_lcm (f := ![a, b, c, d]) (mem_univ 1))
        (Nat.lcm_dvd (Finset.dvd_lcm (f := ![a, b, c, d]) (mem_univ 2))
          (Finset.dvd_lcm (f := ![a, b, c, d]) (mem_univ 3))))

/- ### Block combinatorics -/

/-- Pairs of integers in the same block. -/
def Pset (J : ℕ) (S : ℕ → Finset ℕ) : Finset (ℕ × ℕ) := (range J).biUnion fun j => S j ×ˢ S j

theorem mem_Pset {J : ℕ} {S : ℕ → Finset ℕ} {a b : ℕ} :
    (a, b) ∈ Pset J S ↔ ∃ j < J, a ∈ S j ∧ b ∈ S j := by
  simp [Pset, Finset.mem_biUnion, Finset.mem_product]

/-- Elements of distinct blocks are coprime. -/
theorem cross_cop {J : ℕ} {z : ℕ → ℝ} {S : ℕ → Finset ℕ}
    (hblk : ∀ j, j < J → 3 ≤ z j ∧ IsFam (z j) (S j)) (hc : ∀ j, j + 1 < J → z j ^ 200 ≤ z (j + 1))
    {j k : ℕ} (hj : j < J) (hk : k < J) (hjk : j ≠ k) {s s' : ℕ} (hs : s ∈ S j) (hs' : s' ∈ S k) :
    Nat.Coprime s s' := by
  rcases lt_or_gt_of_ne hjk with h | h
  · exact cross_gcd J z S hblk hc j k h hk hs hs'
  · exact (Nat.coprime_comm).1 (cross_gcd J z S hblk hc k j h hj hs' hs)

/-- A function `Fin 4 → ℕ` without an isolated index pairs up its indices. -/
theorem pairing_of_noiso (j : Fin 4 → ℕ) (h : ∀ i, ∃ k, k ≠ i ∧ j i = j k) :
    (j 0 = j 1 ∧ j 2 = j 3) ∨ (j 0 = j 2 ∧ j 1 = j 3) ∨ (j 0 = j 3 ∧ j 1 = j 2) := by
  obtain ⟨k0, hk0, e0⟩ := h 0
  obtain ⟨k1, hk1, e1⟩ := h 1
  obtain ⟨k2, hk2, e2⟩ := h 2
  obtain ⟨k3, hk3, e3⟩ := h 3
  fin_cases k0 <;> fin_cases k1 <;> fin_cases k2 <;> fin_cases k3 <;> simp at hk0 hk1 hk2 hk3 e0 e1 e2 e3 <;> omega

/-- A nonzero `Gt` forces the four entries (in `T`) to pair up inside blocks. -/
theorem Gt_pair {J : ℕ} {z : ℕ → ℝ} {S : ℕ → Finset ℕ}
    (hblk : ∀ j, j < J → 3 ≤ z j ∧ IsFam (z j) (S j)) (hc : ∀ j, j + 1 < J → z j ^ 200 ≤ z (j + 1))
    {a b c d : ℕ} (ha : a ∈ (range J).biUnion S) (hb : b ∈ (range J).biUnion S)
    (hc' : c ∈ (range J).biUnion S) (hd : d ∈ (range J).biUnion S)
    (hpos : ∀ i, 0 < (![a, b, c, d] : Fin 4 → ℕ) i) (hG : Gt ![a, b, c, d] ≠ 0) :
    ((a, b) ∈ Pset J S ∧ (c, d) ∈ Pset J S) ∨ ((a, c) ∈ Pset J S ∧ (b, d) ∈ Pset J S) ∨
      ((a, d) ∈ Pset J S ∧ (b, c) ∈ Pset J S) := by
  simp only [Finset.mem_biUnion, Finset.mem_range] at ha hb hc' hd
  obtain ⟨ja, hja, ha⟩ := ha
  obtain ⟨jb, hjb, hb⟩ := hb
  obtain ⟨jc, hjc, hc'⟩ := hc'
  obtain ⟨jd, hjd, hd⟩ := hd
  have hmem : ∀ i : Fin 4, (![a, b, c, d] : Fin 4 → ℕ) i ∈ S ((![ja, jb, jc, jd] : Fin 4 → ℕ) i) ∧
      (![ja, jb, jc, jd] : Fin 4 → ℕ) i < J := by
    intro i; fin_cases i <;> simp [ha, hb, hc', hd, hja, hjb, hjc, hjd]
  have hnoiso : ∀ i : Fin 4, ∃ k, k ≠ i ∧ (![ja, jb, jc, jd] : Fin 4 → ℕ) i = (![ja, jb, jc, jd] : Fin 4 → ℕ) k := by
    intro i
    by_contra h
    push Not at h
    apply hG
    refine Gt_eq_zero _ hpos i fun k hk => ?_
    by_contra hnc
    exact h k hk (by
      by_contra hne
      exact hnc (cross_cop hblk hc (hmem i).2 (hmem k).2 hne (hmem i).1 (hmem k).1))
  rcases pairing_of_noiso _ hnoiso with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at e1 e2
  · left; refine ⟨mem_Pset.2 ⟨ja, hja, ha, e1 ▸ hb⟩, mem_Pset.2 ⟨jc, hjc, hc', e2 ▸ hd⟩⟩
  · right; left; refine ⟨mem_Pset.2 ⟨ja, hja, ha, e1 ▸ hc'⟩, mem_Pset.2 ⟨jb, hjb, hb, e2 ▸ hd⟩⟩
  · right; right; refine ⟨mem_Pset.2 ⟨ja, hja, ha, e1 ▸ hd⟩, mem_Pset.2 ⟨jb, hjb, hb, e2 ▸ hc'⟩⟩

theorem Pset_disj {J : ℕ} {z : ℕ → ℝ} {S : ℕ → Finset ℕ}
    (hblk : ∀ j, j < J → 3 ≤ z j ∧ IsFam (z j) (S j)) (hc : ∀ j, j + 1 < J → z j ^ 200 ≤ z (j + 1)) :
    (↑(range J) : Set ℕ).PairwiseDisjoint fun j => S j ×ˢ S j := by
  intro j hj k hk hne
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  rintro ⟨s, s'⟩ h1 h2
  simp only [Finset.mem_product] at h1 h2
  have hj' : j < J := by simpa using hj
  have hk' : k < J := by simpa using hk
  have hcp := cross_cop hblk hc hj' hk' hne h1.1 h2.1
  have h1s : s = 1 := (Nat.coprime_self s).1 hcp
  have := ((hblk j hj').2 s h1.1).1
  rw [h1s] at this
  have h3 := (hblk j hj').1
  norm_num at this
  linarith

/-- `1/lcm = gcd/(a b)`. -/
theorem inv_lcm_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    1 / ((Nat.lcm a b : ℕ) : ℝ) = (Nat.gcd a b : ℝ) / ((a : ℝ) * b) := by
  have hL : (Nat.lcm a b : ℝ) * (Nat.gcd a b : ℝ) = (a : ℝ) * b := by
    exact_mod_cast (by rw [mul_comm]; exact Nat.gcd_mul_lcm a b)
  have hL0 : (Nat.lcm a b : ℝ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos ha hb).ne'
  have hs0 : (a : ℝ) * b ≠ 0 := by positivity
  rw [← hL]
  field_simp

theorem block_pair_le {J : ℕ} {z : ℕ → ℝ} {S : ℕ → Finset ℕ}
    (hblk : ∀ j, j < J → 3 ≤ z j ∧ IsFam (z j) (S j)) (hc : ∀ j, j + 1 < J → z j ^ 200 ≤ z (j + 1))
    (C4 CG : ℝ) (hC4 : ∀ z : ℝ, 2 ≤ z → ∀ S : Finset ℕ, IsFam z S →
      ∑ s₁ ∈ S, ∑ s₂ ∈ S, ∑ s₃ ∈ S, ∑ s₄ ∈ S, 1 / ((s₁.lcm (s₂.lcm (s₃.lcm s₄)) : ℕ) : ℝ) ≤ C4)
    (hCG : ∀ z : ℝ, 2 ≤ z → ∀ S : Finset ℕ, IsFam z S →
      ∑ s ∈ S, ∑ s' ∈ S, (Nat.gcd s s' : ℝ) / ((s : ℝ) * s') ≤ CG)
    (hC40 : 0 ≤ C4) (hCG0 : 0 ≤ CG) {j k : ℕ} (hj : j < J) (hk : k < J) :
    ∑ p ∈ S j ×ˢ S j, ∑ q ∈ S k ×ˢ S k, 1 / ((p.1.lcm (p.2.lcm (q.1.lcm q.2)) : ℕ) : ℝ) ≤
      C4 + CG ^ 2 := by
  simp only [Finset.sum_product]
  have hpos : ∀ j, j < J → ∀ s ∈ S j, 0 < s := fun j hj s hs => by
    have := ((hblk j hj).2 s hs).1
    have h3 := (hblk j hj).1
    have : (0 : ℝ) < s := by linarith
    exact_mod_cast this
  by_cases hjk : j = k
  · subst hjk
    have := hC4 (z j) (by linarith [(hblk j hj).1]) (S j) (hblk j hj).2
    nlinarith [sq_nonneg CG]
  · have hterm : ∀ a ∈ S j, ∀ b ∈ S j, ∀ c ∈ S k, ∀ d ∈ S k,
        1 / ((a.lcm (b.lcm (c.lcm d)) : ℕ) : ℝ) ≤
          ((Nat.gcd a b : ℝ) / ((a : ℝ) * b)) * ((Nat.gcd c d : ℝ) / ((c : ℝ) * d)) := by
      intro a ha b hb c hc' d hd
      have pa := hpos j hj a ha
      have pb := hpos j hj b hb
      have pc := hpos k hk c hc'
      have pd := hpos k hk d hd
      rw [← inv_lcm_eq pa pb, ← inv_lcm_eq pc pd, one_div_mul_one_div]
      have hcop : Nat.Coprime (a * b) (c * d) :=
        Nat.Coprime.mul_right (Nat.Coprime.mul_left (cross_cop hblk hc hj hk hjk ha hc')
          (cross_cop hblk hc hj hk hjk hb hc'))
          (Nat.Coprime.mul_left (cross_cop hblk hc hj hk hjk ha hd) (cross_cop hblk hc hj hk hjk hb hd))
      have hcop' : Nat.Coprime (a.lcm b) (c.lcm d) :=
        Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul c d) (Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd_mul a b) hcop)
      have hdvd : a.lcm b * c.lcm d ∣ a.lcm (b.lcm (c.lcm d)) := by
        refine hcop'.mul_dvd_of_dvd_of_dvd ?_ ?_
        · exact Nat.lcm_dvd (Nat.dvd_lcm_left _ _)
            ((Nat.dvd_lcm_left b _).trans (Nat.dvd_lcm_right a _))
        · exact Nat.lcm_dvd (((Nat.dvd_lcm_left c d).trans (Nat.dvd_lcm_right b _)).trans (Nat.dvd_lcm_right a _))
            (((Nat.dvd_lcm_right c d).trans (Nat.dvd_lcm_right b _)).trans (Nat.dvd_lcm_right a _))
      have hle := Nat.le_of_dvd (Nat.lcm_pos pa (Nat.lcm_pos pb (Nat.lcm_pos pc pd))) hdvd
      have hle' : ((a.lcm b : ℕ) : ℝ) * ((c.lcm d : ℕ) : ℝ) ≤ ((a.lcm (b.lcm (c.lcm d)) : ℕ) : ℝ) := by
        exact_mod_cast hle
      have hp : (0 : ℝ) < ((a.lcm b : ℕ) : ℝ) * ((c.lcm d : ℕ) : ℝ) := by
        have := Nat.lcm_pos pa pb
        have := Nat.lcm_pos pc pd
        positivity
      exact one_div_le_one_div_of_le hp hle'
    calc ∑ a ∈ S j, ∑ b ∈ S j, ∑ c ∈ S k, ∑ d ∈ S k, 1 / ((a.lcm (b.lcm (c.lcm d)) : ℕ) : ℝ)
        ≤ ∑ a ∈ S j, ∑ b ∈ S j, ∑ c ∈ S k, ∑ d ∈ S k,
          ((Nat.gcd a b : ℝ) / ((a : ℝ) * b)) * ((Nat.gcd c d : ℝ) / ((c : ℝ) * d)) :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun c hc' =>
            Finset.sum_le_sum fun d hd => hterm a ha b hb c hc' d hd
      _ = (∑ a ∈ S j, ∑ b ∈ S j, (Nat.gcd a b : ℝ) / ((a : ℝ) * b)) *
          (∑ c ∈ S k, ∑ d ∈ S k, (Nat.gcd c d : ℝ) / ((c : ℝ) * d)) := by
          symm
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]
      _ ≤ CG * CG := by
          have h1 := hCG (z j) (by linarith [(hblk j hj).1]) (S j) (hblk j hj).2
          have h2 := hCG (z k) (by linarith [(hblk k hk).1]) (S k) (hblk k hk).2
          have n1 : 0 ≤ ∑ a ∈ S j, ∑ b ∈ S j, (Nat.gcd a b : ℝ) / ((a : ℝ) * b) :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
          exact mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hCG0
      _ ≤ C4 + CG ^ 2 := by nlinarith

/-- Pairs of same-block pairs: the pairing sum of Lemma 16. -/
theorem Pset_sum_le {J : ℕ} {z : ℕ → ℝ} {S : ℕ → Finset ℕ}
    (hblk : ∀ j, j < J → 3 ≤ z j ∧ IsFam (z j) (S j)) (hc : ∀ j, j + 1 < J → z j ^ 200 ≤ z (j + 1))
    (C4 CG : ℝ) (hC4 : ∀ z : ℝ, 2 ≤ z → ∀ S : Finset ℕ, IsFam z S →
      ∑ s₁ ∈ S, ∑ s₂ ∈ S, ∑ s₃ ∈ S, ∑ s₄ ∈ S, 1 / ((s₁.lcm (s₂.lcm (s₃.lcm s₄)) : ℕ) : ℝ) ≤ C4)
    (hCG : ∀ z : ℝ, 2 ≤ z → ∀ S : Finset ℕ, IsFam z S →
      ∑ s ∈ S, ∑ s' ∈ S, (Nat.gcd s s' : ℝ) / ((s : ℝ) * s') ≤ CG)
    (hC40 : 0 ≤ C4) (hCG0 : 0 ≤ CG) :
    ∑ p ∈ Pset J S, ∑ q ∈ Pset J S, 1 / ((p.1.lcm (p.2.lcm (q.1.lcm q.2)) : ℕ) : ℝ) ≤
      (J : ℝ) ^ 2 * (C4 + CG ^ 2) := by
  have hd := Pset_disj hblk hc
  unfold Pset
  rw [Finset.sum_biUnion hd]
  simp only [Finset.sum_biUnion hd]
  calc ∑ j ∈ range J, ∑ p ∈ S j ×ˢ S j, ∑ k ∈ range J, ∑ q ∈ S k ×ˢ S k,
        1 / ((p.1.lcm (p.2.lcm (q.1.lcm q.2)) : ℕ) : ℝ)
      = ∑ j ∈ range J, ∑ k ∈ range J, ∑ p ∈ S j ×ˢ S j, ∑ q ∈ S k ×ˢ S k,
        1 / ((p.1.lcm (p.2.lcm (q.1.lcm q.2)) : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ ≤ ∑ j ∈ range J, ∑ k ∈ range J, (C4 + CG ^ 2) :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk =>
          block_pair_le hblk hc C4 CG hC4 hCG hC40 hCG0 (by simpa using hj) (by simpa using hk)
    _ = (J : ℝ) ^ 2 * (C4 + CG ^ 2) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- Sum over `T^4` of the same-block pairing indicator is the sum over pairs of same-block pairs. -/
theorem S4_eq_Pset (T : Finset ℕ) (P : Finset (ℕ × ℕ)) (hP : P ⊆ T ×ˢ T) (g : ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, (if (a, b) ∈ P ∧ (c, d) ∈ P then g a b c d else 0) =
      ∑ p ∈ P, ∑ q ∈ P, g p.1 p.2 q.1 q.2 := by
  have e : ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, (if (a, b) ∈ P ∧ (c, d) ∈ P then g a b c d else 0) =
      ∑ p ∈ T ×ˢ T, ∑ q ∈ T ×ˢ T, (if p ∈ P ∧ q ∈ P then g p.1 p.2 q.1 q.2 else 0) := by
    simp only [Finset.sum_product]
  have inner : ∀ p : ℕ × ℕ, ∑ q ∈ T ×ˢ T, (if p ∈ P ∧ q ∈ P then g p.1 p.2 q.1 q.2 else 0) =
      if p ∈ P then ∑ q ∈ P, g p.1 p.2 q.1 q.2 else 0 := by
    intro p
    by_cases hp : p ∈ P
    · simp only [hp, true_and, if_true]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hP]
    · simp [hp]
  rw [e, Finset.sum_congr rfl fun p _ => inner p, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hP]

theorem S4_swap23 (T : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, f a c b d = ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, f a b c d :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem S4_rot (T : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, f a d b c = ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, f a b c d := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm]
  exact Finset.sum_comm

/-- **Lemma 16**, fourth moment over blocks. -/
theorem L16_dev : ∃ C > 0, ∀ (J : ℕ) (T : Finset ℕ), IsBlocks J T → ∀ W : Win, 1 ≤ W.lo → W.lo ≤ W.hi →
    W.sum (fun n => (rc T n - ms T) ^ 4) ≤
      C * (J : ℝ) ^ 2 * W.len + 16 * (T.card : ℝ) ^ 4 / W.lo := by
  obtain ⟨C4, hC4pos, hC4⟩ := L12_lcm4
  obtain ⟨CG, hCG0, hCG⟩ := L12_gcd
  refine ⟨48 * (C4 + CG ^ 2), by positivity, fun J T hT W hlo hhi => ?_⟩
  obtain ⟨z, S, hblk, hc, rfl⟩ := hT
  set T : Finset ℕ := (range J).biUnion S with hTdef
  set P : Finset (ℕ × ℕ) := Pset J S with hPdef
  have hlo0 : (0 : ℝ) < W.lo := by linarith
  have hlen : 0 ≤ W.len := Real.log_nonneg ((one_le_div hlo0).mpr hhi)
  have hposT := blocks_coprime (T := T) ⟨z, S, hblk, hc, rfl⟩
  -- the fourth power as a sum over 4-tuples
  have hrc : ∀ n, rc T n - ms T = ∑ s ∈ T, (ind (s ∣ n) - 1 / (s : ℝ)) := by
    intro n
    rw [rc_eq_ind, Finset.sum_sub_distrib]
    rfl
  have h4 : ∀ n : ℕ, (rc T n - ms T) ^ 4 = ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T,
      ∏ i : Fin 4, (ind ((![a, b, c, d] : Fin 4 → ℕ) i ∣ n) -
        1 / (((![a, b, c, d] : Fin 4 → ℕ) i : ℕ) : ℝ)) := by
    intro n
    rw [hrc n, show ∀ x : ℝ, x ^ 4 = x * x * x * x from fun x => by ring]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun d _ => ?_
    simp [Fin.prod_univ_four]
    ring
  have hsum : W.sum (fun n => (rc T n - ms T) ^ 4) = ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T,
      W.sum (fun n => ∏ i : Fin 4, (ind ((![a, b, c, d] : Fin 4 → ℕ) i ∣ n) -
        1 / (((![a, b, c, d] : Fin 4 → ℕ) i : ℕ) : ℝ))) := by
    simp only [h4, Win.sum_finset_sum]
  -- the pairing weights
  let w : ℕ → ℕ → ℕ → ℕ → ℝ := fun a b c d => 1 / ((a.lcm (b.lcm (c.lcm d)) : ℕ) : ℝ)
  let f : ℕ → ℕ → ℕ → ℕ → ℝ := fun a b c d => if (a, b) ∈ P ∧ (c, d) ∈ P then w a b c d else 0
  have hw0 : ∀ a b c d, 0 ≤ w a b c d := fun a b c d => by positivity
  have hf0 : ∀ a b c d, 0 ≤ f a b c d := fun a b c d => by
    simp only [f]; split_ifs
    · exact hw0 _ _ _ _
    · exact le_rfl
  have hw2 : ∀ a b c d, w a c b d = w a b c d := fun a b c d => by
    simp only [w]
    rw [show c.lcm (b.lcm d) = b.lcm (c.lcm d) by
      rw [← Nat.lcm_assoc, Nat.lcm_comm c b, Nat.lcm_assoc]]
  have hw3 : ∀ a b c d, w a d b c = w a b c d := fun a b c d => by
    simp only [w, Nat.lcm_comm d, Nat.lcm_assoc]
  have hmemT : ∀ {a j}, j < J → a ∈ S j → a ∈ T := fun hj ha => by
    simp only [hTdef, Finset.mem_biUnion, Finset.mem_range]; exact ⟨_, hj, ha⟩
  have hPsub : P ⊆ T ×ˢ T := by
    rintro ⟨a, b⟩ hab
    obtain ⟨j, hj, ha, hb⟩ := mem_Pset.1 hab
    exact Finset.mem_product.2 ⟨hmemT hj ha, hmemT hj hb⟩
  -- pointwise bound on `|Gt|`
  have hG : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T,
      |Gt ![a, b, c, d]| ≤ 16 * (f a b c d + f a c b d + f a d b c) := by
    intro a ha b hb c hc' d hd
    have hpos : ∀ i, 0 < (![a, b, c, d] : Fin 4 → ℕ) i := by
      intro i
      fin_cases i
      · exact (hposT a ha).2
      · exact (hposT b hb).2
      · exact (hposT c hc').2
      · exact (hposT d hd).2
    have hnn := hf0 a b c d
    have hnn2 := hf0 a c b d
    have hnn3 := hf0 a d b c
    by_cases hG0 : Gt ![a, b, c, d] = 0
    · rw [hG0, abs_zero]; linarith
    · have hbd := Gt_abs_le _ hpos
      rw [lcm_univ_eq] at hbd
      have hb' : |Gt ![a, b, c, d]| ≤ 16 * w a b c d := by
        refine hbd.trans (le_of_eq ?_)
        simp only [w]; ring
      rcases Gt_pair hblk hc ha hb hc' hd hpos hG0 with h | h | h
      · have : f a b c d = w a b c d := by simp only [f]; rw [if_pos h]
        linarith
      · have : f a c b d = w a b c d := by simp only [f]; rw [if_pos h, hw2]
        linarith
      · have : f a d b c = w a b c d := by simp only [f]; rw [if_pos h, hw3]
        linarith
  have hGsum : ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, |Gt ![a, b, c, d]| ≤
      48 * (C4 + CG ^ 2) * (J : ℝ) ^ 2 := by
    have hB := Pset_sum_le hblk hc C4 CG hC4 hCG hC4pos.le hCG0.le
    have e1 : ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, f a b c d =
        ∑ p ∈ P, ∑ q ∈ P, 1 / ((p.1.lcm (p.2.lcm (q.1.lcm q.2)) : ℕ) : ℝ) :=
      S4_eq_Pset T P hPsub w
    have e2 : ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, f a c b d =
        ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, f a b c d := S4_swap23 T f
    have e3 : ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, f a d b c =
        ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, f a b c d := S4_rot T f
    calc ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, |Gt ![a, b, c, d]|
        ≤ ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, 16 * (f a b c d + f a c b d + f a d b c) :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun c hc' =>
            Finset.sum_le_sum fun d hd => hG a ha b hb c hc' d hd
      _ = 16 * ((∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, f a b c d) +
            (∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, f a c b d) +
            (∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, f a d b c)) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 48 * (C4 + CG ^ 2) * (J : ℝ) ^ 2 := by
          rw [e2, e3, e1]
          nlinarith [hB]
  -- combine
  rw [hsum]
  calc ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, W.sum (fun n => ∏ i : Fin 4,
        (ind ((![a, b, c, d] : Fin 4 → ℕ) i ∣ n) - 1 / (((![a, b, c, d] : Fin 4 → ℕ) i : ℕ) : ℝ)))
      ≤ ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, (W.len * |Gt ![a, b, c, d]| + 16 / W.lo) := by
        refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun c hc' =>
          Finset.sum_le_sum fun d hd => ?_
        have hpos : ∀ i, 0 < (![a, b, c, d] : Fin 4 → ℕ) i := by
          intro i
          fin_cases i
          · exact (hposT a ha).2
          · exact (hposT b hb).2
          · exact (hposT c hc').2
          · exact (hposT d hd).2
        have h := (abs_le.mp (tuple_bound W hlo0 hhi _ hpos)).2
        have := mul_le_mul_of_nonneg_left (le_abs_self (Gt ![a, b, c, d])) hlen
        linarith
    _ = W.len * (∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, |Gt ![a, b, c, d]|) +
          (T.card : ℝ) ^ 4 * (16 / W.lo) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ 48 * (C4 + CG ^ 2) * (J : ℝ) ^ 2 * W.len + 16 * (T.card : ℝ) ^ 4 / W.lo := by
        have := mul_le_mul_of_nonneg_left hGsum hlen
        have e : (T.card : ℝ) ^ 4 * (16 / W.lo) = 16 * (T.card : ℝ) ^ 4 / W.lo := by ring
        linarith

end E424
end

section
/-
# Section 4 of the outline: Moments. Un-normalised window sums, valid on arbitrarily short windows.
-/

open Finset

namespace E424

/-- **Lemma 14.** Fourth moment of `r_S` for one θ-family. -/
theorem L14 : ∃ C > 0, ∀ z : ℝ, 2 ≤ z → ∀ S : Finset ℕ, IsFam z S → ∀ W : Win, 1 ≤ W.lo → W.lo ≤ W.hi →
    W.sum (fun n => rc S n ^ 4) ≤ C * W.len + (S.card : ℝ) ^ 4 / W.lo := by
  obtain ⟨C, hC, hlcm⟩ := L12_lcm4
  refine ⟨C, hC, fun z hz S hS W hlo hhi => ?_⟩
  have hlo0 : (0 : ℝ) < W.lo := by linarith
  have hlen : 0 ≤ W.len := Real.log_nonneg ((one_le_div hlo0).mpr hhi)
  have hpos : ∀ s ∈ S, 0 < s := fun s hs => by
    have h0 : (0 : ℝ) < s := by linarith [(hS s hs).1]
    exact_mod_cast h0
  -- one divisibility indicator, by Lemma 13 with D = L
  have hterm : ∀ L : ℕ, 0 < L → W.sum (fun n => ind (L ∣ n)) ≤ W.len * (1 / (L : ℝ)) + 1 / W.lo := by
    intro L hL
    have h := abs_le.mp (L13 W hlo0 hhi L 0 hL)
    have key : W.sum (fun n => ind (L ∣ n)) = W.sum (fun n => ind (n ≡ 0 [MOD L])) := by
      simp only [Nat.modEq_zero_iff_dvd]
    rw [key, mul_one_div]
    linarith [h.2]
  have hsum : W.sum (fun n => rc S n ^ 4) =
      ∑ s₁ ∈ S, ∑ s₂ ∈ S, ∑ s₃ ∈ S, ∑ s₄ ∈ S, W.sum (fun n => ind (s₁.lcm (s₂.lcm (s₃.lcm s₄)) ∣ n)) := by
    simp only [rc_pow4, Win.sum_finset_sum]
  rw [hsum]
  calc ∑ s₁ ∈ S, ∑ s₂ ∈ S, ∑ s₃ ∈ S, ∑ s₄ ∈ S, W.sum (fun n => ind (s₁.lcm (s₂.lcm (s₃.lcm s₄)) ∣ n))
      ≤ ∑ s₁ ∈ S, ∑ s₂ ∈ S, ∑ s₃ ∈ S, ∑ s₄ ∈ S, (W.len * (1 / ((s₁.lcm (s₂.lcm (s₃.lcm s₄)) : ℕ) : ℝ))
          + 1 / W.lo) := by
        refine Finset.sum_le_sum fun s₁ h₁ => Finset.sum_le_sum fun s₂ h₂ =>
          Finset.sum_le_sum fun s₃ h₃ => Finset.sum_le_sum fun s₄ h₄ => hterm _ ?_
        exact Nat.lcm_pos (hpos _ h₁) (Nat.lcm_pos (hpos _ h₂) (Nat.lcm_pos (hpos _ h₃) (hpos _ h₄)))
    _ = W.len * ∑ s₁ ∈ S, ∑ s₂ ∈ S, ∑ s₃ ∈ S, ∑ s₄ ∈ S, 1 / ((s₁.lcm (s₂.lcm (s₃.lcm s₄)) : ℕ) : ℝ)
          + (S.card : ℝ) ^ 4 / W.lo := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ C * W.len + (S.card : ℝ) ^ 4 / W.lo := by
        have := mul_le_mul_of_nonneg_left (hlcm z hz S hS) hlen
        linarith

open scoped Classical in
/-- **Lemma 14**, pointwise bound for macroscopic families. -/
theorem L14_pointwise (z : ℝ) (hz : 2 ≤ z) (S : Finset ℕ) (hS : ∀ s ∈ S, Rough z s) (k n : ℕ)
    (hn : 1 ≤ n) (hnk : (n : ℝ) ≤ z ^ k) : rc S n ≤ 2 ^ k := by
  have hcard : (S.filter (· ∣ n)).card ≤ (n.divisors.filter (Rough z)).card := by
    refine card_le_card fun s hs => ?_
    rw [mem_filter] at hs
    rw [mem_filter, Nat.mem_divisors]
    exact ⟨⟨hs.2, by omega⟩, hS s hs.1⟩
  have := rough_divisors_card z hz k n hn hnk
  unfold rc
  exact_mod_cast hcard.trans this

/-- **Lemma 15**, smoothed Turán-Kubilius for blocks (`J = 1` is a single family).
`h1 ∈ {1, 54}`; `h1 = 0`-free form, so `H = 1` gives the plain variance up to the factor `h1`. -/
theorem L15 : ∃ C > 0, ∀ (J : ℕ) (T : Finset ℕ), IsBlocks J T → ∀ W : Win, 1 ≤ W.lo → W.lo ≤ W.hi →
    ∀ H ≥ 1, ∀ h1 : ℕ, h1 = 1 ∨ h1 = 54 →
    W.sum (fun n => ((∑ i ∈ Icc 1 H, rc T (n + h1 * i)) / H - ms T) ^ 2) ≤
      C * J / H * W.len + 4 * (T.card : ℝ) ^ 2 / W.lo := by
  obtain ⟨CG, hCG0, hCG⟩ := L12_gcd
  refine ⟨CG, hCG0, fun J T hT W hlo hhi H hH h1 hh1 => ?_⟩
  have hlo0 : (0 : ℝ) < W.lo := by linarith
  have hlen : 0 ≤ W.len := Real.log_nonneg ((one_le_div hlo0).mpr hhi)
  have hH0 : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hM0 : 0 ≤ ms T := ms_nonneg T
  have hMT : ms T ≤ T.card := by
    unfold ms
    calc ∑ s ∈ T, 1 / (s : ℝ) ≤ ∑ s ∈ T, (1 : ℝ) := by
          refine sum_le_sum fun s hs => ?_
          have h1s : (1 : ℝ) ≤ s := by exact_mod_cast (blocks_coprime hT s hs).2
          exact (div_le_one (by linarith)).2 h1s
      _ = T.card := by simp
  -- Step 1: expand the square and push `W.sum` through the finite sums
  have hsum_eq : W.sum (fun n => ((∑ i ∈ Icc 1 H, rc T (n + h1 * i)) / H - ms T) ^ 2) =
      (1 / (H : ℝ) ^ 2) * (∑ i ∈ Icc 1 H, ∑ j ∈ Icc 1 H, ∑ s ∈ T, ∑ s' ∈ T,
          W.sum (fun n => ind (s ∣ n + h1 * i) * ind (s' ∣ n + h1 * j))) -
        (2 * ms T / H) * (∑ i ∈ Icc 1 H, ∑ s ∈ T, W.sum (fun n => ind (s ∣ n + h1 * i))) +
        ms T ^ 2 * W.sum (fun _ => 1) := by
    have hc : W.sum (fun _ => ms T ^ 2) = ms T ^ 2 * W.sum (fun _ => 1) := by
      simpa using Win.sum_const_mul (g := fun _ => 1) (ms T ^ 2)
    simp only [sq_expand T (Icc 1 H) H hH (ms T) _ h1]
    rw [Win.sum_add, Win.sum_sub, Win.sum_const_mul, Win.sum_const_mul, hc]
    simp only [Win.sum_finset_sum]
  -- Step 2: bounds on the three pieces
  have hA : ∑ i ∈ Icc 1 H, ∑ j ∈ Icc 1 H, ∑ s ∈ T, ∑ s' ∈ T,
      W.sum (fun n => ind (s ∣ n + h1 * i) * ind (s' ∣ n + h1 * j)) ≤
      ∑ i ∈ Icc 1 H, ∑ j ∈ Icc 1 H, ∑ s ∈ T, ∑ s' ∈ T,
        ind (h1 * i ≡ h1 * j [MOD Nat.gcd s s']) *
          (W.len * ((Nat.gcd s s' : ℝ) / ((s : ℝ) * s')) + 1 / W.lo) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun s hs => sum_le_sum fun s' hs' => ?_
    exact pair_bound W hlo0 hhi (blocks_coprime hT s hs).2 (blocks_coprime hT s' hs').2 _ _
  have hB : ∑ i ∈ Icc 1 H, ∑ s ∈ T, (W.len / (s : ℝ) - 1 / W.lo) ≤
      ∑ i ∈ Icc 1 H, ∑ s ∈ T, W.sum (fun n => ind (s ∣ n + h1 * i)) :=
    sum_le_sum fun i _ => sum_le_sum fun s hs => single_bound W hlo0 hhi (blocks_coprime hT s hs).2 _
  have hBL : ∑ i ∈ Icc 1 H, ∑ s ∈ T, (W.len / (s : ℝ) - 1 / W.lo) =
      (H : ℝ) * (W.len * ms T - T.card / W.lo) := by
    have hinner : ∀ i : ℕ, ∑ s ∈ T, (W.len / (s : ℝ) - 1 / W.lo) = W.len * ms T - T.card / W.lo := by
      intro i
      have hms : W.len * ms T = ∑ s ∈ T, W.len / (s : ℝ) := by
        unfold ms; rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hms]
      ring
    rw [sum_congr rfl fun i _ => hinner i, sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp only [Nat.add_sub_cancel]
  have hW1 : W.sum (fun _ => 1) ≤ W.len + 1 / W.lo := by
    have := (abs_le.mp (sum_one_le W hlo0 hhi)).2
    linarith
  -- Step 3: the pair-sum inequality (the core variance estimate)
  have hN : ∑ i ∈ Icc 1 H, ∑ j ∈ Icc 1 H, ∑ s ∈ T, ∑ s' ∈ T,
      ind (h1 * i ≡ h1 * j [MOD Nat.gcd s s']) ≤ (H : ℝ) ^ 2 * (T.card : ℝ) ^ 2 := by
    have h := sum_le_sum fun i (_ : i ∈ Icc 1 H) => sum_le_sum fun j (_ : j ∈ Icc 1 H) =>
      sum_le_sum fun s (_ : s ∈ T) => sum_le_sum fun s' (_ : s' ∈ T) =>
        ind_le_one (h1 * i ≡ h1 * j [MOD Nat.gcd s s'])
    refine h.trans (le_of_eq ?_)
    simp only [sum_const, Nat.card_Icc, nsmul_eq_mul]
    push_cast
    ring_nf
  have hX : (1 / (H : ℝ) ^ 2) * (∑ i ∈ Icc 1 H, ∑ j ∈ Icc 1 H, ∑ s ∈ T, ∑ s' ∈ T,
      ind (h1 * i ≡ h1 * j [MOD Nat.gcd s s']) * ((Nat.gcd s s' : ℝ) / ((s : ℝ) * s'))) ≤
      ms T ^ 2 + CG * J / H := by
    have hcopg : ∀ s ∈ T, ∀ s' ∈ T, Nat.Coprime (Nat.gcd s s') h1 := by
      intro s hs s' _
      have h54 : Nat.Coprime (Nat.gcd s s') 54 :=
        Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left s s') (blocks_coprime hT s hs).1
      rcases hh1 with rfl | rfl
      · exact Nat.coprime_one_right _
      · exact h54
    have hstep : ∀ s ∈ T, ∀ s' ∈ T,
        (1 / (H : ℝ) ^ 2) * (∑ i ∈ Icc 1 H, ∑ j ∈ Icc 1 H,
          ind (h1 * i ≡ h1 * j [MOD Nat.gcd s s']) * ((Nat.gcd s s' : ℝ) / ((s : ℝ) * s'))) ≤
        1 / ((s : ℝ) * s') + (if 1 < Nat.gcd s s' then
          (Nat.gcd s s' : ℝ) / ((H : ℝ) * ((s : ℝ) * s')) else 0) := by
      intro s hs s' hs'
      have := pair_count H hH h1 (Nat.gcd s s') (Nat.gcd_pos_of_pos_left _ (blocks_coprime hT s hs).2)
        (hcopg s hs s' hs') (s : ℝ) (s' : ℝ) (by exact_mod_cast (blocks_coprime hT s hs).2)
        (by exact_mod_cast (blocks_coprime hT s' hs').2)
      simpa only [mul_sum, sum_mul, mul_assoc, mul_comm, mul_left_comm] using this
    have hreo : ∑ i ∈ Icc 1 H, ∑ j ∈ Icc 1 H, ∑ s ∈ T, ∑ s' ∈ T,
        ind (h1 * i ≡ h1 * j [MOD Nat.gcd s s']) * ((Nat.gcd s s' : ℝ) / ((s : ℝ) * s')) =
        ∑ s ∈ T, ∑ s' ∈ T, ∑ i ∈ Icc 1 H, ∑ j ∈ Icc 1 H,
        ind (h1 * i ≡ h1 * j [MOD Nat.gcd s s']) * ((Nat.gcd s s' : ℝ) / ((s : ℝ) * s')) :=
      sum_swap4 _ _ _
    have e1 : ∑ s ∈ T, ∑ s' ∈ T, 1 / ((s : ℝ) * s') = ms T ^ 2 := by
      simp only [ms, sq, sum_mul_sum, one_div_mul_one_div]
    have e2 : ∑ s ∈ T, ∑ s' ∈ T, (if 1 < Nat.gcd s s' then
        (Nat.gcd s s' : ℝ) / ((H : ℝ) * ((s : ℝ) * s')) else 0) =
        (1 / (H : ℝ)) * ∑ s ∈ T, ∑ s' ∈ T,
          (if 1 < Nat.gcd s s' then (Nat.gcd s s' : ℝ) / ((s : ℝ) * s') else 0) := by
      simp only [mul_sum]
      refine sum_congr rfl fun s _ => sum_congr rfl fun s' _ => ?_
      split_ifs
      · field_simp
      · simp
    have hblk := block_gcd_sum J T hT CG hCG
    have hH1 : (0 : ℝ) < 1 / H := by positivity
    rw [hreo]
    calc (1 / (H : ℝ) ^ 2) * ∑ s ∈ T, ∑ s' ∈ T, ∑ i ∈ Icc 1 H, ∑ j ∈ Icc 1 H,
          ind (h1 * i ≡ h1 * j [MOD Nat.gcd s s']) * ((Nat.gcd s s' : ℝ) / ((s : ℝ) * s'))
        = ∑ s ∈ T, ∑ s' ∈ T, (1 / (H : ℝ) ^ 2) * (∑ i ∈ Icc 1 H, ∑ j ∈ Icc 1 H,
          ind (h1 * i ≡ h1 * j [MOD Nat.gcd s s']) * ((Nat.gcd s s' : ℝ) / ((s : ℝ) * s'))) := by
          simp only [mul_sum]
      _ ≤ ∑ s ∈ T, ∑ s' ∈ T, (1 / ((s : ℝ) * s') + (if 1 < Nat.gcd s s' then
            (Nat.gcd s s' : ℝ) / ((H : ℝ) * ((s : ℝ) * s')) else 0)) :=
          sum_le_sum fun s hs => sum_le_sum fun s' hs' => hstep s hs s' hs'
      _ = ms T ^ 2 + (1 / (H : ℝ)) * ∑ s ∈ T, ∑ s' ∈ T,
            (if 1 < Nat.gcd s s' then (Nat.gcd s s' : ℝ) / ((s : ℝ) * s') else 0) := by
          simp only [sum_add_distrib]
          rw [e1, e2]
      _ ≤ ms T ^ 2 + (1 / (H : ℝ)) * (J * CG) := by
          have := mul_le_mul_of_nonneg_left hblk hH1.le
          linarith
      _ = ms T ^ 2 + CG * J / H := by ring
  -- Step 4: combine the three pieces
  have hsplit : ∑ i ∈ Icc 1 H, ∑ j ∈ Icc 1 H, ∑ s ∈ T, ∑ s' ∈ T,
      ind (h1 * i ≡ h1 * j [MOD Nat.gcd s s']) * (W.len * ((Nat.gcd s s' : ℝ) / ((s : ℝ) * s')) + 1 / W.lo) =
      W.len * (∑ i ∈ Icc 1 H, ∑ j ∈ Icc 1 H, ∑ s ∈ T, ∑ s' ∈ T,
        ind (h1 * i ≡ h1 * j [MOD Nat.gcd s s']) * ((Nat.gcd s s' : ℝ) / ((s : ℝ) * s'))) +
      (∑ i ∈ Icc 1 H, ∑ j ∈ Icc 1 H, ∑ s ∈ T, ∑ s' ∈ T,
        ind (h1 * i ≡ h1 * j [MOD Nat.gcd s s'])) * (1 / W.lo) := by
    simp only [mul_sum, sum_mul, mul_add, sum_add_distrib]
    congr 1 <;> refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun s _ =>
      sum_congr rfl fun s' _ => by ring
  rw [hBL] at hB
  have hB2 : (H : ℝ) * (W.len * ms T - T.card / W.lo) ≤
      ∑ i ∈ Icc 1 H, ∑ s ∈ T, W.sum (fun n => ind (s ∣ n + h1 * i)) := hB
  have hN' : (1 / (H : ℝ) ^ 2) * (∑ i ∈ Icc 1 H, ∑ j ∈ Icc 1 H, ∑ s ∈ T, ∑ s' ∈ T,
      ind (h1 * i ≡ h1 * j [MOD Nat.gcd s s'])) ≤ (T.card : ℝ) ^ 2 := by
    calc _ ≤ (1 / (H : ℝ) ^ 2) * ((H : ℝ) ^ 2 * (T.card : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hN (by positivity)
      _ = (T.card : ℝ) ^ 2 := by field_simp
  have hMT2 : ms T * T.card ≤ (T.card : ℝ) ^ 2 := by
    calc ms T * T.card ≤ T.card * T.card := mul_le_mul_of_nonneg_right hMT (by positivity)
      _ = (T.card : ℝ) ^ 2 := by ring
  have hMM : ms T ^ 2 ≤ (T.card : ℝ) ^ 2 := pow_le_pow_left₀ hM0 hMT 2
  have hlo_inv : (0 : ℝ) ≤ 1 / W.lo := by positivity
  have h1' : (1 / (H : ℝ) ^ 2) * (∑ i ∈ Icc 1 H, ∑ j ∈ Icc 1 H, ∑ s ∈ T, ∑ s' ∈ T,
      W.sum (fun n => ind (s ∣ n + h1 * i) * ind (s' ∣ n + h1 * j))) ≤
      (1 / (H : ℝ) ^ 2) * (W.len * (∑ i ∈ Icc 1 H, ∑ j ∈ Icc 1 H, ∑ s ∈ T, ∑ s' ∈ T,
        ind (h1 * i ≡ h1 * j [MOD Nat.gcd s s']) * ((Nat.gcd s s' : ℝ) / ((s : ℝ) * s'))) +
        (∑ i ∈ Icc 1 H, ∑ j ∈ Icc 1 H, ∑ s ∈ T, ∑ s' ∈ T,
          ind (h1 * i ≡ h1 * j [MOD Nat.gcd s s'])) * (1 / W.lo)) := by
    rw [← hsplit]
    exact mul_le_mul_of_nonneg_left (hA) (by positivity)
  have h2' : (2 * ms T / H) * (H * (W.len * ms T - T.card / W.lo)) ≤
      (2 * ms T / H) * ∑ i ∈ Icc 1 H, ∑ s ∈ T, W.sum (fun n => ind (s ∣ n + h1 * i)) :=
    mul_le_mul_of_nonneg_left hB2 (by positivity)
  have h3' : ms T ^ 2 * W.sum (fun _ => 1) ≤ ms T ^ 2 * (W.len + 1 / W.lo) :=
    mul_le_mul_of_nonneg_left hW1 (sq_nonneg _)
  have h4' := mul_le_mul_of_nonneg_left hX hlen
  have h5' := mul_le_mul_of_nonneg_right hN' hlo_inv
  have h6' : (2 * ms T / H) * (H * (W.len * ms T - T.card / W.lo)) =
      2 * W.len * ms T ^ 2 - 2 * ms T * T.card * (1 / W.lo) := by
    field_simp
  have h7' : ms T ^ 2 * (1 / W.lo) ≤ (T.card : ℝ) ^ 2 * (1 / W.lo) :=
    mul_le_mul_of_nonneg_right hMM hlo_inv
  have h8' : ms T * T.card * (1 / W.lo) ≤ (T.card : ℝ) ^ 2 * (1 / W.lo) :=
    mul_le_mul_of_nonneg_right hMT2 hlo_inv
  have hcard_eq : (CG * J / H * W.len : ℝ) = W.len * (CG * J / H) := by ring
  have hgoal : 4 * (T.card : ℝ) ^ 2 / W.lo = 4 * (T.card : ℝ) ^ 2 * (1 / W.lo) := by ring
  rw [hsum_eq, hgoal]
  linarith only [h1', h2', h3', h4', h5', h6', h7', h8', hcard_eq]

/-- **Lemma 16**, fourth moment over blocks. -/
theorem L16 : ∃ C > 0, ∀ (J : ℕ) (T : Finset ℕ), IsBlocks J T → ∀ W : Win, 1 ≤ W.lo → W.lo ≤ W.hi →
    W.sum (fun n => (rc T n - ms T) ^ 4) ≤
      C * (J : ℝ) ^ 2 * W.len + 16 * (T.card : ℝ) ^ 4 / W.lo :=
  L16_dev

end E424
end

section
/-
# Auxiliary lemmas for L17

Harmonic-sum bound and the three estimates used by the window-stability lemmas.
-/


namespace E424
namespace L17Aux

open Finset

/-- Harmonic sums over `(a, b]` against the logarithm. -/
theorem harm_Ioc (a b : ℕ) (hab : a + 1 ≤ b) :
    ∑ n ∈ Ioc a b, (1 : ℝ) / n ≤ 1 / ((a : ℝ) + 1) + Real.log (b / ((a : ℝ) + 1)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    have h : Ioc a (a + 1) = {a + 1} := Nat.Ioc_succ_singleton a
    rw [h, sum_singleton, Nat.cast_add, Nat.cast_one, div_self (by positivity), Real.log_one]
    simp
  | succ b hb ih =>
    rw [Finset.sum_Ioc_succ_top (by omega)]
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have hstep : (1 : ℝ) / ((b + 1 : ℕ) : ℝ) ≤ Real.log (((b + 1 : ℕ) : ℝ) / b) := by
      have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < ((b + 1 : ℕ) : ℝ) / b by positivity)
      have e : 1 - (((b + 1 : ℕ) : ℝ) / b)⁻¹ = (1 : ℝ) / ((b + 1 : ℕ) : ℝ) := by
        push_cast
        field_simp
        ring
      linarith
    have hlog : Real.log (((b + 1 : ℕ) : ℝ) / ((a : ℝ) + 1)) =
        Real.log ((b : ℝ) / ((a : ℝ) + 1)) + Real.log (((b + 1 : ℕ) : ℝ) / b) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      push_cast
      field_simp
    calc ∑ n ∈ Ioc a b, (1 : ℝ) / n + (1 : ℝ) / ((b + 1 : ℕ) : ℝ)
        ≤ 1 / ((a : ℝ) + 1) + Real.log ((b : ℝ) / ((a : ℝ) + 1)) + (1 : ℝ) / ((b + 1 : ℕ) : ℝ) := by
          linarith [ih]
      _ ≤ 1 / ((a : ℝ) + 1) + Real.log ((b : ℝ) / ((a : ℝ) + 1)) +
          Real.log (((b + 1 : ℕ) : ℝ) / b) := by linarith [hstep]
      _ = 1 / ((a : ℝ) + 1) + Real.log (((b + 1 : ℕ) : ℝ) / ((a : ℝ) + 1)) := by
          rw [hlog]; ring

/-- A harmonic sum over `(A, b]` is at most `log c + c / lo`, when `lo` and `b` are below `c (A + 1)`. -/
theorem piece_bound {lo c : ℝ} (hlo : 0 < lo) (hc : 1 ≤ c) (A b : ℕ)
    (hlow : lo ≤ c * ((A : ℝ) + 1)) (hb : (b : ℝ) ≤ c * ((A : ℝ) + 1)) :
    ∑ n ∈ Ioc A b, (1 : ℝ) / n ≤ Real.log c + c / lo := by
  have hc0 : 0 < c := by linarith
  have hlog : 0 ≤ Real.log c := Real.log_nonneg hc
  have hK : 0 ≤ c / lo := by positivity
  by_cases hAb : A + 1 ≤ b
  · have h := harm_Ioc A b hAb
    have hA1 : (0 : ℝ) < (A : ℝ) + 1 := by positivity
    have hb1 : (A : ℝ) + 1 ≤ b := by exact_mod_cast hAb
    have h1 : 1 / ((A : ℝ) + 1) ≤ c / lo := by
      rw [div_le_div_iff₀ hA1 hlo]
      linarith
    have h2 : Real.log (b / ((A : ℝ) + 1)) ≤ Real.log c := by
      apply Real.log_le_log (div_pos (by exact_mod_cast (show 0 < b by omega)) hA1)
      rw [div_le_iff₀ hA1]
      exact hb
    linarith
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    linarith

/-- Window `(lo/c, hi/c]` against `(lo, hi]`: the two sums differ by at most `log c + c / lo`. -/
theorem div_bound {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi) {c : ℝ} (hc : 1 ≤ c) (G : ℕ → ℝ)
    (h0 : ∀ n, 0 ≤ G n) (h1 : ∀ n, G n ≤ 1) :
    |∑ n ∈ Ioc ⌊lo / c⌋₊ ⌊hi / c⌋₊, G n / n - ∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, G n / n| ≤
      Real.log c + c / lo := by
  have hc0 : 0 < c := by linarith
  set A := ⌊lo / c⌋₊ with hA
  set B := ⌊hi / c⌋₊ with hB
  set a := ⌊lo⌋₊ with ha
  set b := ⌊hi⌋₊ with hb
  have hAa : A ≤ a := Nat.floor_mono (div_le_self hlo.le hc)
  have hBb : B ≤ b := Nat.floor_mono (div_le_self (hlo.trans_le hhi).le hc)
  have hcA : lo ≤ c * ((A : ℝ) + 1) := by
    have := Nat.lt_floor_add_one (lo / c)
    rw [← hA] at this
    rw [div_lt_iff₀ hc0] at this
    nlinarith
  have hcB : hi ≤ c * ((B : ℝ) + 1) := by
    have := Nat.lt_floor_add_one (hi / c)
    rw [← hB] at this
    rw [div_lt_iff₀ hc0] at this
    nlinarith
  have hcA' : (a : ℝ) ≤ c * ((A : ℝ) + 1) := by
    have := Nat.floor_le hlo.le
    rw [← ha] at this
    linarith
  have hcb : (b : ℝ) ≤ c * ((B : ℝ) + 1) := by
    have := Nat.floor_le (hlo.trans_le hhi).le
    rw [← hb] at this
    linarith
  set U := Ioc A B with hU
  set V := Ioc a b with hV
  have key : ∑ n ∈ U, G n / n - ∑ n ∈ V, G n / n =
      ∑ n ∈ U \ V, G n / n - ∑ n ∈ V \ U, G n / n := by
    have e1 := Finset.sum_inter_add_sum_sdiff U V (fun n => G n / (n : ℝ))
    have e2 := Finset.sum_inter_add_sum_sdiff V U (fun n => G n / (n : ℝ))
    rw [Finset.inter_comm] at e2
    linarith
  have hK : 0 ≤ Real.log c + c / lo := by
    have := Real.log_nonneg hc
    positivity
  -- each one-sided sum lies in `[0, K]`
  have hpiece : ∀ S : Finset ℕ, S ⊆ Ioc A a ∨ S ⊆ Ioc B b →
      0 ≤ ∑ n ∈ S, G n / n ∧ ∑ n ∈ S, G n / n ≤ Real.log c + c / lo := by
    intro S hS
    have hnn : 0 ≤ ∑ n ∈ S, G n / n := Finset.sum_nonneg fun n _ => div_nonneg (h0 n) (Nat.cast_nonneg n)
    refine ⟨hnn, ?_⟩
    rcases hS with hS | hS
    · calc ∑ n ∈ S, G n / (n : ℝ) ≤ ∑ n ∈ S, (1 : ℝ) / n :=
            Finset.sum_le_sum fun n _ => div_le_div_of_nonneg_right (h1 n) (Nat.cast_nonneg n)
        _ ≤ ∑ n ∈ Ioc A a, (1 : ℝ) / n :=
            Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => by positivity
        _ ≤ _ := piece_bound hlo hc A a hcA hcA'
    · calc ∑ n ∈ S, G n / (n : ℝ) ≤ ∑ n ∈ S, (1 : ℝ) / n :=
            Finset.sum_le_sum fun n _ => div_le_div_of_nonneg_right (h1 n) (Nat.cast_nonneg n)
        _ ≤ ∑ n ∈ Ioc B b, (1 : ℝ) / n :=
            Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => by positivity
        _ ≤ _ := piece_bound hlo hc B b (hhi.trans hcB) hcb
  have hUV : U \ V ⊆ Ioc A a := by
    intro n hn
    obtain ⟨hnU, hnV⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hA1, hB1⟩ := Finset.mem_Ioc.mp hnU
    rw [Finset.mem_Ioc]
    refine ⟨hA1, ?_⟩
    by_contra hcon
    exact hnV (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
  have hVU : V \ U ⊆ Ioc B b := by
    intro n hn
    obtain ⟨hnV, hnU⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨ha1, hb1⟩ := Finset.mem_Ioc.mp hnV
    rw [Finset.mem_Ioc]
    refine ⟨?_, hb1⟩
    by_contra hcon
    exact hnU (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
  obtain ⟨p1, p2⟩ := hpiece _ (Or.inl hUV)
  obtain ⟨q1, q2⟩ := hpiece _ (Or.inr hVU)
  rw [abs_le]
  constructor <;> linarith

/-- Single unit shift: the difference of the two sums is at most `2 M / (a + 1)`. -/
theorem shift_step (a b : ℕ) (G : ℕ → ℝ) {M : ℝ} (hG : ∀ n, |G n| ≤ M) :
    |∑ n ∈ Ioc a b, G (n + 1) / n - ∑ n ∈ Ioc a b, G n / n| ≤ 2 * M / ((a : ℝ) + 1) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hG 0)
  have hA1 : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  by_cases hab : a + 1 ≤ b
  · -- invariant `R b`: `D b - G (b+1) / b + G (a+1) / (a+1)` stays within `M (1/(a+1) - 1/b)`
    have hR : ∀ c : ℕ, a + 1 ≤ c →
        |(∑ n ∈ Ioc a c, G (n + 1) / n - ∑ n ∈ Ioc a c, G n / n) - G (c + 1) / c +
          G (a + 1) / ((a : ℝ) + 1)| ≤ M * (1 / ((a : ℝ) + 1) - 1 / c) := by
      intro c hc
      induction c, hc using Nat.le_induction with
      | base =>
        have h : Ioc a (a + 1) = {a + 1} := Nat.Ioc_succ_singleton a
        rw [h, sum_singleton, sum_singleton]
        push_cast
        simp
      | succ c hc ih =>
        have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
        rw [Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega)]
        have hstep : (∑ n ∈ Ioc a c, G (n + 1) / n + G (c + 1 + 1) / ((c + 1 : ℕ) : ℝ)
            - (∑ n ∈ Ioc a c, G n / n + G (c + 1) / ((c + 1 : ℕ) : ℝ))) -
            G (c + 1 + 1) / ((c + 1 : ℕ) : ℝ) + G (a + 1) / ((a : ℝ) + 1) =
            ((∑ n ∈ Ioc a c, G (n + 1) / n - ∑ n ∈ Ioc a c, G n / n) - G (c + 1) / c +
              G (a + 1) / ((a : ℝ) + 1)) +
              G (c + 1) * (1 / (c : ℝ) - 1 / ((c + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp
          ring
        rw [hstep]
        have hgc : |G (c + 1)| ≤ M := hG _
        have hdiff : 0 ≤ 1 / (c : ℝ) - 1 / ((c + 1 : ℕ) : ℝ) := by
          push_cast
          rw [sub_nonneg]
          apply one_div_le_one_div_of_le hc0
          linarith
        have hmul : |G (c + 1) * (1 / (c : ℝ) - 1 / ((c + 1 : ℕ) : ℝ))| ≤
            M * (1 / (c : ℝ) - 1 / ((c + 1 : ℕ) : ℝ)) := by
          rw [abs_mul, abs_of_nonneg hdiff]
          exact mul_le_mul_of_nonneg_right hgc hdiff
        have hR_eq : M * (1 / ((a : ℝ) + 1) - 1 / ((c + 1 : ℕ) : ℝ)) =
            M * (1 / ((a : ℝ) + 1) - 1 / (c : ℝ)) + M * (1 / (c : ℝ) - 1 / ((c + 1 : ℕ) : ℝ)) := by
          push_cast
          ring
        rw [hR_eq]
        calc _ ≤ |(∑ n ∈ Ioc a c, G (n + 1) / n - ∑ n ∈ Ioc a c, G n / n) - G (c + 1) / c +
              G (a + 1) / ((a : ℝ) + 1)| + |G (c + 1) * (1 / (c : ℝ) - 1 / ((c + 1 : ℕ) : ℝ))| :=
              abs_add_le _ _
          _ ≤ M * (1 / ((a : ℝ) + 1) - 1 / c) + M * (1 / (c : ℝ) - 1 / ((c + 1 : ℕ) : ℝ)) :=
              add_le_add ih hmul
          _ = _ := by push_cast; ring
    set D := ∑ n ∈ Ioc a b, G (n + 1) / n - ∑ n ∈ Ioc a b, G n / n with hDdef
    set Ga := G (a + 1) / ((a : ℝ) + 1) with hGa
    set Gb := G (b + 1) / (b : ℝ) with hGb
    have hb := hR b hab
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have hgb : |Gb| ≤ M / b := by
      rw [hGb, abs_div, Nat.abs_cast]
      exact div_le_div_of_nonneg_right (hG _) (Nat.cast_nonneg b)
    have hga : |Ga| ≤ M / ((a : ℝ) + 1) := by
      rw [hGa, abs_div, abs_of_pos hA1]
      exact div_le_div_of_nonneg_right (hG _) hA1.le
    have h4 : |D| ≤ |D - Gb + Ga| + |Gb| + |Ga| := by
      have key2 : |D| = |(D - Gb + Ga) + Gb + -Ga| := congrArg abs (by ring)
      rw [key2]
      have h5 := abs_add_le ((D - Gb + Ga) + Gb) (-Ga)
      have h6 := abs_add_le (D - Gb + Ga) Gb
      rw [abs_neg] at h5
      linarith
    calc |D| ≤ _ := h4
      _ ≤ M * (1 / ((a : ℝ) + 1) - 1 / b) + M / b + M / ((a : ℝ) + 1) := by linarith
      _ = 2 * M / ((a : ℝ) + 1) := by field_simp; ring
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, Finset.sum_empty]
    simp only [sub_self, abs_zero]
    positivity

/-- `h` unit shifts: the window difference is at most `4 h M / lo`. -/
theorem shift_bound {lo hi : ℝ} (hlo : 1 ≤ lo) (h : ℕ) (G : ℕ → ℝ) {M : ℝ}
    (hG : ∀ n, |G n| ≤ M) :
    |∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, G (n + h) / n - ∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, G n / n| ≤
      4 * h * M / lo := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hG 0)
  have hlo0 : 0 < lo := by linarith
  induction h generalizing G with
  | zero => simp
  | succ h ih =>
    have hG' : ∀ n, |G (n + 1)| ≤ M := fun n => hG _
    have e : ∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, G (n + (h + 1)) / n =
        ∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, (fun m => G (m + 1)) (n + h) / n := by
      refine Finset.sum_congr rfl fun n _ => ?_
      congr 2
    rw [e]
    have hih := ih (fun m => G (m + 1)) hG'
    have hstep := shift_step ⌊lo⌋₊ ⌊hi⌋₊ G hG
    have hfl : (⌊lo⌋₊ : ℝ) + 1 > lo := Nat.lt_floor_add_one lo
    have h2 : 2 * M / ((⌊lo⌋₊ : ℝ) + 1) ≤ 4 * M / lo := by
      rw [div_le_div_iff₀ (by positivity) hlo0]
      nlinarith
    have hsplit : ∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, (fun m => G (m + 1)) (n + h) / n -
        ∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, G n / n =
        (∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, (fun m => G (m + 1)) (n + h) / n -
          ∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, (fun m => G (m + 1)) n / n) +
        (∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, G (n + 1) / n - ∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, G n / n) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have hfin : 4 * ((h + 1 : ℕ) : ℝ) * M / lo = 4 * (h : ℝ) * M / lo + 4 * M / lo := by
      push_cast; ring
    rw [hfin]
    have hM4 : 4 * M / lo ≥ 0 := by positivity
    have hstep' : |∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, G (n + 1) / n - ∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, G n / n| ≤ 4 * M / lo :=
      hstep.trans h2
    linarith


/-- Dilation `n ↦ c n` on `(lo, hi]`: the sum of `G (c n) / n` is at most `c (∑ G n / n + log c + 1 / lo)`. -/
theorem mul_bound {lo hi : ℝ} (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (c : ℕ) (hc : 1 ≤ c) (G : ℕ → ℝ)
    (h0 : ∀ n, 0 ≤ G n) (h1 : ∀ n, G n ≤ 1) :
    ∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, G (c * n) / n ≤
      c * (∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, G n / n + (Real.log c + 1 / lo)) := by
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) < c := by linarith
  have hcn : 0 < c := hc
  have hlo0 : 0 < lo := by linarith
  have hlogc : 0 ≤ Real.log c := Real.log_nonneg hc1
  set a := ⌊lo⌋₊ with ha
  set b := ⌊hi⌋₊ with hb
  rw [← Finset.sum_filter_add_sum_filter_not (Ioc a b) (fun n => c * n ≤ b)]
  have hU : ∑ n ∈ (Ioc a b).filter (fun n => c * n ≤ b), G (c * n) / (n : ℝ) ≤
      (c : ℝ) * ∑ n ∈ Ioc a b, G n / (n : ℝ) := by
    have e1 : ∀ n ∈ (Ioc a b).filter (fun n => c * n ≤ b),
        G (c * n) / (n : ℝ) = (c : ℝ) * (G (c * n) / ((c * n : ℕ) : ℝ)) := by
      intro n hn
      have hn1 : 0 < n := by
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
        omega
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn1.ne'
      push_cast
      field_simp
    rw [Finset.sum_congr rfl e1, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hc0.le
    have hinj : Set.InjOn (fun n : ℕ => c * n) ((Ioc a b).filter (fun n => c * n ≤ b) : Set ℕ) :=
      fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hcn hxy
    rw [← Finset.sum_image (f := fun m : ℕ => G m / (m : ℝ)) hinj]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
      obtain ⟨hna, _⟩ := Finset.mem_Ioc.mp hn1
      rw [Finset.mem_Ioc]
      exact ⟨by nlinarith, hn2⟩
    · intro m _ _
      exact div_nonneg (h0 m) (Nat.cast_nonneg m)
  have hT : ∑ n ∈ (Ioc a b).filter (fun n => ¬ c * n ≤ b), G (c * n) / (n : ℝ) ≤
      Real.log c + c / lo := by
    set A := max a ⌊hi / c⌋₊ with hA
    have hsub : (Ioc a b).filter (fun n => ¬ c * n ≤ b) ⊆ Ioc A b := by
      intro n hn
      obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
      obtain ⟨hna, hnb⟩ := Finset.mem_Ioc.mp hn1
      rw [Finset.mem_Ioc]
      refine ⟨?_, hnb⟩
      have hfl : ⌊hi / c⌋₊ < n := by
        rw [Nat.floor_lt (div_nonneg (hlo0.le.trans hhi) hc0.le), div_lt_iff₀ hc0]
        have h3 : b + 1 ≤ c * n := by omega
        have h4 : hi < (b : ℝ) + 1 := Nat.lt_floor_add_one hi
        have h5 : ((b + 1 : ℕ) : ℝ) ≤ ((c * n : ℕ) : ℝ) := by exact_mod_cast h3
        push_cast at h5
        nlinarith
      exact max_lt hna hfl
    have hbound : ∑ n ∈ Ioc A b, (1 : ℝ) / n ≤ Real.log c + c / lo := by
      apply piece_bound hlo0 hc1 A b
      · have h1 : lo < (a : ℝ) + 1 := Nat.lt_floor_add_one lo
        have h2 : (a : ℝ) ≤ A := by exact_mod_cast le_max_left _ _
        have h3 : (A : ℝ) + 1 ≤ c * ((A : ℝ) + 1) := by nlinarith
        linarith
      · have h1 : hi < (c : ℝ) * ((A : ℝ) + 1) := by
          have h2 := Nat.lt_floor_add_one (hi / c)
          have h3 : (⌊hi / c⌋₊ : ℝ) ≤ A := by exact_mod_cast le_max_right _ _
          have h4 : hi / c < (A : ℝ) + 1 := by linarith
          rwa [div_lt_iff₀ hc0, mul_comm] at h4
        have h2 : (b : ℝ) ≤ hi := Nat.floor_le (hlo0.le.trans hhi)
        linarith
    calc ∑ n ∈ (Ioc a b).filter (fun n => ¬ c * n ≤ b), G (c * n) / (n : ℝ)
        ≤ ∑ n ∈ (Ioc a b).filter (fun n => ¬ c * n ≤ b), (1 : ℝ) / n :=
          Finset.sum_le_sum fun n _ => div_le_div_of_nonneg_right (h1 _) (Nat.cast_nonneg n)
      _ ≤ ∑ n ∈ Ioc A b, (1 : ℝ) / n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ _ := hbound
  have hlogle : Real.log c ≤ c * Real.log c := by nlinarith
  have e : (c : ℝ) * (∑ n ∈ Ioc a b, G n / (n : ℝ) + (Real.log c + 1 / lo)) =
      (c : ℝ) * ∑ n ∈ Ioc a b, G n / (n : ℝ) + ((c : ℝ) * Real.log c + (c : ℝ) * (1 / lo)) := by
    ring
  rw [e]
  have e2 : (c : ℝ) / lo = (c : ℝ) * (1 / lo) := by ring
  linarith [hU, hT, hlogle, e2]

end L17Aux
end E424
end

section
/-
# Section 4 of the outline: L17. Un-normalised window sums, valid on arbitrarily short windows.
-/

open Finset

namespace E424

/-- **Lemma 17**, exact dilation by `s`. -/
theorem L17_dilate (W : Win) (hlo : 0 ≤ W.lo) (hhi : W.lo ≤ W.hi) {s : ℕ} (hs : 1 ≤ s) (G : ℕ → ℝ) :
    W.sum (fun n => if s ∣ n then G (n / s) else 0) = (W.div s).sum G / s := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hhi0 : 0 ≤ W.hi := hlo.trans hhi
  unfold Win.sum
  simp only [ite_div, zero_div]
  rw [← sum_filter, sum_div]
  symm
  refine sum_bij' (fun y _ => s * y) (fun n _ => n / s) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    rw [Win.mem_pts (by simp only [Win.div]; positivity) (by simp only [Win.div]; positivity)] at hy
    simp only [Win.div] at hy
    rw [div_lt_iff₀ hs0, le_div_iff₀ hs0] at hy
    rw [mem_filter, Win.mem_pts hlo hhi0]
    push_cast
    exact ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, dvd_mul_right s y⟩
  · intro n hn
    rw [mem_filter, Win.mem_pts hlo hhi0] at hn
    obtain ⟨⟨h1, h2⟩, y, rfl⟩ := hn
    rw [Nat.mul_div_cancel_left y hs]
    rw [Win.mem_pts (by simp only [Win.div]; positivity) (by simp only [Win.div]; positivity)]
    simp only [Win.div]
    rw [div_lt_iff₀ hs0, le_div_iff₀ hs0]
    push_cast at h1 h2
    exact ⟨by linarith, by linarith⟩
  · intro y _; exact Nat.mul_div_cancel_left y hs
  · intro n hn; exact Nat.mul_div_cancel' (mem_filter.mp hn).2
  · intro y _
    rw [Nat.mul_div_cancel_left y hs]; push_cast; rw [div_div, mul_comm (s : ℝ)]

/-- **Lemma 17**, exact: divisor sums over a family. -/
theorem L17_family (W : Win) (hlo : 0 ≤ W.lo) (hhi : W.lo ≤ W.hi) (S : Finset ℕ) (hS : ∀ s ∈ S, 1 ≤ s)
    (G : ℕ → ℕ → ℝ) :
    W.sum (fun n => ∑ s ∈ S with s ∣ n, G s (n / s)) = ∑ s ∈ S, (W.div s).sum (G s) / s := by
  have : (fun n => ∑ s ∈ S with s ∣ n, G s (n / s)) =
      fun n => ∑ s ∈ S, if s ∣ n then G s (n / s) else 0 := by
    funext n; rw [sum_filter]
  rw [this, Win.sum_finset_sum]
  exact sum_congr rfl fun s hs => L17_dilate W hlo hhi (hS s hs) (G s)

/-- **Lemma 17**, change of window under dilation. -/
theorem L17_div (W : Win) (hlo : 0 < W.lo) (hhi : W.lo ≤ W.hi) (c : ℝ) (hc : 1 ≤ c) (G : ℕ → ℝ)
    (h0 : ∀ n, 0 ≤ G n) (h1 : ∀ n, G n ≤ 1) :
    |(W.div c).sum G - W.sum G| ≤ Real.log c + c / W.lo := by
  exact L17Aux.div_bound hlo hhi hc G h0 h1

/-- **Lemma 17**, shifts. -/
theorem L17_shift (W : Win) (hlo : 1 ≤ W.lo) (hhi : W.lo ≤ W.hi) (h : ℕ) (G : ℕ → ℝ) (M : ℝ)
    (hG : ∀ n, |G n| ≤ M) : |W.sum (fun n => G (n + h)) - W.sum G| ≤ 4 * h * M / W.lo := by
  exact L17Aux.shift_bound (hi := W.hi) hlo h G hG

/-- **Lemma 17**, preimage under multiplication. -/
theorem L17_mul (W : Win) (hlo : 1 ≤ W.lo) (hhi : W.lo ≤ W.hi) (c : ℕ) (hc : 1 ≤ c) (G : ℕ → ℝ)
    (h0 : ∀ n, 0 ≤ G n) (h1 : ∀ n, G n ≤ 1) :
    W.sum (fun n => G (c * n)) ≤ c * (W.sum G + Real.log c + 1 / W.lo) := by
  have h := L17Aux.mul_bound (hi := W.hi) hlo hhi c hc G h0 h1
  calc W.sum (fun n => G (c * n)) ≤ (c : ℝ) * (W.sum G + (Real.log c + 1 / W.lo)) := h
    _ = (c : ℝ) * (W.sum G + Real.log c + 1 / W.lo) := by ring

end E424
end

section
/-
# Section 3: rough elements of `A` (Lemmas 5-12), umbrella
-/
end

section
/-
# Section 4: divisor statistics on windows (Lemmas 13-17), umbrella
-/
end

section
/-
# Window calculus: Lemma 17 in normalised form, with all boundary terms absorbed into `edge`

Proved from the statements of `S4`. `c` ranges over `[1, exp √(log lo)]`.
-/

open Finset Filter

namespace E424

theorem edge_pos {η N0 : ℝ} {W : Win} (h : W.Adm η N0) : 0 < W.edge :=
  Real.rpow_pos_of_pos (by linarith [h.one_lt_log]) _

theorem mu_nonneg {η N0 : ℝ} (hη : 0 < η) {W : Win} (h : W.Adm η N0) (S : Set ℕ) : 0 ≤ W.mu S :=
  Win.E_nonneg (h.len_pos hη).le fun _ _ => ind_nonneg _

theorem D_nonneg {η N0 : ℝ} (hη : 0 < η) {W : Win} (h : W.Adm η N0) (k : ℕ) : 0 ≤ W.D k :=
  Win.E_nonneg (h.len_pos hη).le fun _ _ => ind_nonneg _

/-- A dilation by `c ≤ exp √(log lo)` costs at most `edge`. -/
theorem dilate_le_edge (η : ℝ) (hη : 0 < η) : ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → ∀ c : ℝ, 1 ≤ c →
    c ≤ Real.exp (Real.sqrt (Real.log W.lo)) → (Real.log c + c / W.lo) / W.len ≤ W.edge := by
  have ev : ∀ᶠ lo : ℝ in atTop, 2 / η ≤ Real.log lo ^ (1 / 6 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop).eventually_ge_atTop _
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp ev
  refine ⟨N0, fun W hW c hc hce => ?_⟩
  have h6 := hN0 W.lo hW.le_lo
  have hl := hW.one_lt_log
  set l := Real.log W.lo with hldef
  have hl0 : 0 < l := by linarith
  have hlo := hW.lo_pos
  have hL := hW.len_pos hη
  have h1 : Real.log c ≤ Real.sqrt l := by
    rw [← Real.log_exp (Real.sqrt l)]; exact Real.log_le_log (by linarith) hce
  have hsq1 : 1 ≤ Real.sqrt l := Real.one_le_sqrt.mpr hl.le
  have hsql : Real.sqrt l ≤ l := by
    have := Real.sq_sqrt hl0.le; nlinarith
  have h2 : c / W.lo ≤ 1 := by
    rw [div_le_one hlo]
    refine hce.trans ?_
    calc Real.exp (Real.sqrt l) ≤ Real.exp l := Real.exp_le_exp.mpr hsql
      _ = W.lo := Real.exp_log hlo
  have h3 : Real.log c + c / W.lo ≤ 2 * Real.sqrt l := by linarith
  rw [div_le_iff₀ hL]
  refine h3.trans ?_
  have h4 : W.edge * (η * l) ≤ W.edge * W.len :=
    mul_le_mul_of_nonneg_left hW.le_len (edge_pos hW).le
  refine le_trans ?_ h4
  have h5 : W.edge * l = l ^ (1 / 2 : ℝ) * l ^ (1 / 6 : ℝ) := by
    unfold Win.edge
    rw [← Real.rpow_add hl0, ← hldef]
    nth_rewrite 2 [← Real.rpow_one l]
    rw [← Real.rpow_add hl0]; norm_num
  have h7 : W.edge * (η * l) = η * (Real.sqrt l * l ^ (1 / 6 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← h5]; ring
  rw [h7]
  rw [div_le_iff₀ hη] at h6
  nlinarith

/-- `|E_{W/c} G - E_W G| ≤ edge` for `0 ≤ G ≤ 1`. -/
theorem E_div_le (η : ℝ) (hη : 0 < η) : ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → ∀ c : ℝ, 1 ≤ c →
    c ≤ Real.exp (Real.sqrt (Real.log W.lo)) → ∀ G : ℕ → ℝ, (∀ n, 0 ≤ G n) → (∀ n, G n ≤ 1) →
    |(W.div c).E G - W.E G| ≤ W.edge := by
  obtain ⟨N0, h⟩ := dilate_le_edge η hη
  refine ⟨N0, fun W hW c hc hce G h0 h1 => le_trans ?_ (h W hW c hc hce)⟩
  have hL := hW.len_pos hη
  unfold Win.E
  rw [Win.len_div (by linarith), ← sub_div, abs_div, abs_of_pos hL]
  exact div_le_div_of_nonneg_right (L17_div W hW.lo_pos hW.lo_lt.le c hc G h0 h1) hL.le

/-- `E_W[G(c n)] ≤ c (E_W G + edge)`. -/
theorem E_mul_le (η : ℝ) (hη : 0 < η) : ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → ∀ c : ℕ, 1 ≤ c →
    (c : ℝ) ≤ Real.exp (Real.sqrt (Real.log W.lo)) → ∀ G : ℕ → ℝ, (∀ n, 0 ≤ G n) → (∀ n, G n ≤ 1) →
    W.E (fun n => G (c * n)) ≤ c * (W.E G + W.edge) := by
  obtain ⟨N0, h⟩ := dilate_le_edge η hη
  refine ⟨N0, fun W hW c hc hce G h0 h1 => ?_⟩
  have hL := hW.len_pos hη
  have hlo := hW.lo_pos
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have h2 := h W hW c hc1 hce
  have h3 := L17_mul W (by linarith [hW.three_le]) hW.lo_lt.le c hc G h0 h1
  unfold Win.E
  rw [div_le_iff₀ hL]
  refine h3.trans ?_
  rw [div_le_iff₀ hL] at h2
  have h4 : 1 / W.lo ≤ c / W.lo := by gcongr
  have h5 : (W.sum G / W.len + W.edge) * W.len = W.sum G + W.edge * W.len := by field_simp
  rw [mul_assoc, h5]
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

theorem mu_mul_le (η : ℝ) (hη : 0 < η) : ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → ∀ c : ℕ, 1 ≤ c →
    (c : ℝ) ≤ Real.exp (Real.sqrt (Real.log W.lo)) → ∀ S : Set ℕ,
    W.E (fun n => ind (c * n ∈ S)) ≤ c * (W.mu S + W.edge) := by
  obtain ⟨N0, h⟩ := E_mul_le η hη
  exact ⟨N0, fun W hW c hc hce S => h W hW c hc hce (fun n => ind (n ∈ S))
    (fun _ => ind_nonneg _) fun _ => ind_le_one _⟩

/-- `E_W[∑_{s ∣ n} G(n/s)] ≤ m_S (E_W G + edge)`, and the reverse. -/
theorem E_family_le (η : ℝ) (hη : 0 < η) : ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → ∀ S : Finset ℕ,
    (∀ s ∈ S, 1 ≤ s ∧ (s : ℝ) ≤ Real.exp (Real.sqrt (Real.log W.lo))) → ∀ G : ℕ → ℝ,
    (∀ n, 0 ≤ G n) → (∀ n, G n ≤ 1) →
    |W.E (fun n => ∑ s ∈ S with s ∣ n, G (n / s)) - ms S * W.E G| ≤ ms S * W.edge := by
  obtain ⟨N0, h⟩ := E_div_le η hη
  refine ⟨N0, fun W hW S hS G h0 h1 => ?_⟩
  have hL := hW.len_pos hη
  have e1 : W.E (fun n => ∑ s ∈ S with s ∣ n, G (n / s)) = ∑ s ∈ S, 1 / (s : ℝ) * (W.div s).E G := by
    unfold Win.E
    rw [L17_family W hW.lo_pos.le hW.lo_lt.le S (fun s hs => (hS s hs).1) fun _ => G, sum_div]
    refine sum_congr rfl fun s hs => ?_
    have : (s : ℝ) ≠ 0 := by have := (hS s hs).1; positivity
    rw [Win.len_div this]; ring
  rw [e1, ms, sum_mul, sum_mul, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact h W hW s (by exact_mod_cast (hS s hs).1) (hS s hs).2 G h0 h1

/-- `c ≤ exp √(log lo)` for a fixed `c` and large `lo`. -/
theorem const_le_exp (c : ℝ) : ∃ N0 : ℝ, ∀ lo ≥ N0, c ≤ Real.exp (Real.sqrt (Real.log lo)) := by
  have : Tendsto (fun lo : ℝ => Real.exp (Real.sqrt (Real.log lo))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  exact eventually_atTop.mp (this.eventually_ge_atTop c)

theorem small_le_edge {η N0 : ℝ} (hη : 0 < η) {W : Win} (h : W.Adm η N0) (hN : 4 / η ≤ N0) :
    4 / (W.lo * W.len) ≤ W.edge := by
  have hl := h.one_lt_log
  have hlo := h.lo_pos
  have h1 : 4 / η ≤ W.lo := hN.trans h.le_lo
  rw [div_le_iff₀ hη] at h1
  have h2 := h.le_len
  have h3 : 4 * Real.log W.lo ≤ W.lo * W.len := by nlinarith
  calc 4 / (W.lo * W.len) ≤ 4 / (4 * Real.log W.lo) := by gcongr
    _ = Real.log W.lo ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; field_simp
    _ ≤ W.edge := Real.rpow_le_rpow_of_exponent_le hl.le (by norm_num)

theorem E_shift_le {η N0 : ℝ} (hη : 0 < η) {W : Win} (h : W.Adm η N0) (k : ℕ) (G : ℕ → ℝ) (M : ℝ)
    (hG : ∀ n, |G n| ≤ M) : |W.E (fun n => G (n + k)) - W.E G| ≤ k * M * (4 / (W.lo * W.len)) := by
  have hL := h.len_pos hη
  have := L17_shift W (by linarith [h.three_le]) h.lo_lt.le k G M hG
  unfold Win.E
  rw [← sub_div, abs_div, abs_of_pos hL, div_le_iff₀ hL]
  refine this.trans (le_of_eq ?_)
  have := h.lo_pos
  field_simp

theorem one_le_of_mem_pts {η N0 : ℝ} {W : Win} (h : W.Adm η N0) {n : ℕ} (hn : n ∈ W.pts) : 1 ≤ n := by
  have := Win.lo_lt_of_mem_pts h.lo_pos.le hn
  have : (0 : ℝ) < n := by linarith [h.lo_pos]
  exact_mod_cast this

end E424
end

section
/-
# Section 5: hypothesis bundles.
`x` is any upper bound for the unknowns `|Δ_a^ρ|`, `dp = x + J⁻² + edge` is v2's `δ'`.
-/

open Finset

namespace E424

/-- What section 5 needs of the block family `T = ⋃_j S_j^ρ`. `K` is absolute. -/
structure RigHyp (K : ℝ) (W : Win) (J ρ : ℕ) (T : Finset ℕ) : Prop where
  mem : ∀ s ∈ T, s ∈ A ∧ s % 54 = ρ ∧ (s : ℝ) ≤ Real.exp (Real.sqrt (Real.log W.lo))
  le_ms : (J : ℝ) ≤ K * ms T
  ms_le : ms T ≤ K * J
  m4 : W.E (fun n => (rc T n - ms T) ^ 4) ≤ K * (J : ℝ) ^ 2
  m2 : ∀ H : ℕ, 1 ≤ H → W.E (fun n => ((∑ i ∈ Icc 1 H, rc T (n + 54 * i)) / H - ms T) ^ 2) ≤
    K * J / H + W.lo ^ (-(0.01 : ℝ))

/-- `|Δ_a| = M⁻¹ |E_W[1_{n ≡ a} f(n-1) (M - R n)]|`. -/
noncomputable def Dl (W : Win) (T : Finset ℕ) (a : ℕ) : ℝ :=
  |W.E fun n => ind (n % 54 = a) * f (n - 1) * (ms T - rc T n)| / ms T

/-- `b(r) = E_W[f 1_{n ≡ r mod 54}]`. -/
noncomputable def bcl (W : Win) (r : ℕ) : ℝ := W.E fun n => ind (n % 54 = r) * f n

/-- The setting of section 5. -/
structure Setup (K η N0 : ℝ) (W : Win) (J : ℕ) (T : ℕ → Finset ℕ) (x : ℝ) : Prop where
  adm : W.Adm η N0
  three_le : 3 ≤ J
  J_le : (J : ℝ) ≤ K * Real.log (Real.log W.lo)
  rig : ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 → RigHyp K W J ρ (T ρ)
  x_nonneg : 0 ≤ x
  bound : ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 → ∀ a < 54, Dl W (T ρ) a ≤ x

/-- v2's `δ' = Δ + J⁻² + edge`. -/
noncomputable def dp (W : Win) (J : ℕ) (x : ℝ) : ℝ := x + 1 / (J : ℝ) ^ 2 + W.edge

theorem Setup.mono {K η N0 N0' : ℝ} {W : Win} {J : ℕ} {T : ℕ → Finset ℕ} {x : ℝ} (hN : N0' ≤ N0)
    (h : Setup K η N0 W J T x) : Setup K η N0' W J T x :=
  ⟨h.adm.mono hN, h.three_le, h.J_le, h.rig, h.x_nonneg, h.bound⟩

theorem Setup.dp_pos {K η N0 : ℝ} {W : Win} {J : ℕ} {T : ℕ → Finset ℕ} {x : ℝ}
    (h : Setup K η N0 W J T x) : 0 < dp W J x := by
  have := edge_pos h.adm
  have := h.x_nonneg
  unfold dp; positivity

theorem Setup.edge_le_dp {K η N0 : ℝ} {W : Win} {J : ℕ} {T : ℕ → Finset ℕ} {x : ℝ}
    (h : Setup K η N0 W J T x) : W.edge ≤ dp W J x := by
  have := h.x_nonneg
  have : (0 : ℝ) ≤ 1 / (J : ℝ) ^ 2 := by positivity
  unfold dp; linarith

end E424
end

section
/-
# Section 5: Lemmas 18-24 (all proved, from section 4)
-/

open Finset

namespace E424

/-- Summand of the defect of `(s, n)`: nonnegative on windows with `lo ≥ s²`. -/
theorem defect_nonneg {s n : ℕ} (hs : s ∈ A) (hs3 : s % 3 = 2) (hn : 1 ≤ n) (hsn : s ∣ n)
    (hne : s * s ≠ n) : 0 ≤ f (n / s) - f (n - 1) := by
  obtain ⟨y, rfl⟩ := hsn
  have hs1 : 0 < s := by omega
  have hy1 : 1 ≤ y := Nat.pos_of_mul_pos_left hn
  rw [Nat.mul_div_cancel_left y hs1]
  by_cases hyU : y ∈ U
  · linarith [L4 hs hyU (fun h => hne (by rw [← h]))]
  · rw [f_eq_zero_of_not_U hyU, f_eq_zero_of_not_U fun h => hyU ((mem_U_iff_of_mod hs3 hy1).mp h)]
    simp

/-- For large `lo`, `s² < lo` for all `s ≤ exp √(log lo)`. -/
theorem exp_sq_lt : ∃ N0 : ℝ, ∀ lo ≥ N0, Real.exp (Real.sqrt (Real.log lo)) ^ 2 < lo := by
  refine ⟨Real.exp 9, fun lo hlo => ?_⟩
  have h0 : 0 < lo := (Real.exp_pos 9).trans_le hlo
  have hl : 9 ≤ Real.log lo := by rwa [Real.le_log_iff_exp_le h0]
  rw [← Real.exp_nat_mul]
  conv_rhs => rw [← Real.exp_log h0]
  rw [Real.exp_lt_exp]
  have h1 := Real.sq_sqrt (show 0 ≤ Real.log lo by linarith)
  have h2 : 3 ≤ Real.sqrt (Real.log lo) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  push_cast
  nlinarith

/-- **Lemma 18**, class by class: `|δ_a - (b(r) - b(ρr-1))| ≤ x + 2 edge`, `a = ρ r`. -/
theorem L18_aux (K η : ℝ) (hη : 0 < η) : ∃ N0 : ℝ, ∀ W J T x, Setup K η N0 W J T x →
    ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 → ∀ r < 54,
      |W.E (fun n => ∑ s ∈ T ρ with s ∣ n, ind (n % 54 = ρ * r % 54) * (f (n / s) - f (n - 1))) -
        ms (T ρ) * (bcl W r - bcl W ((ρ * r + 53) % 54))| ≤ ms (T ρ) * (x + 2 * W.edge) := by
  obtain ⟨N1, hfam⟩ := E_family_le η hη
  refine ⟨max N1 (4 / η), fun W J T x hS ρ hρ r hr => ?_⟩
  have hL := hS.adm.len_pos hη
  have hR := hS.rig ρ hρ
  have hsm := small_le_edge hη (hS.adm.mono (le_max_right _ _)) le_rfl
  set M := ms (T ρ) with hM
  have hJ0 : (0 : ℝ) < J := by have := hS.three_le; positivity
  have hM0 : 0 < M := by
    rcases (ms_nonneg (T ρ)).lt_or_eq with h | h
    · exact h
    · exfalso; have := hR.le_ms; rw [← h] at this; linarith
  set a := ρ * r % 54 with ha
  -- first part
  have h1 := hfam W (hS.adm.mono (le_max_left _ _)) (T ρ)
    (fun s hs => ⟨by have := (hR.mem s hs).2.1; omega, (hR.mem s hs).2.2⟩)
    (fun y => ind (y % 54 = r) * f y) (fun y => mul_nonneg (ind_nonneg _) (f_nonneg _))
    (fun y => mul_le_one₀ (ind_le_one _) (f_nonneg _) (f_le_one _))
  -- second part
  have h2 : |W.E (fun n => ind (n % 54 = a) * f (n - 1) * (M - rc (T ρ) n))| ≤ x * M := by
    have := hS.bound ρ hρ a (Nat.mod_lt _ (by norm_num))
    unfold Dl at this
    rwa [div_le_iff₀ hM0] at this
  have h3 := E_shift_le hη hS.adm 1 (fun n => ind (n % 54 = a) * f (n - 1)) 1 (fun n => by
    rw [abs_of_nonneg (mul_nonneg (ind_nonneg _) (f_nonneg _))]
    exact mul_le_one₀ (ind_le_one _) (f_nonneg _) (f_le_one _))
  have h4 : W.E (fun n => ind ((n + 1) % 54 = a) * f (n + 1 - 1)) = bcl W ((ρ * r + 53) % 54) := by
    unfold bcl
    congr 1
    funext n
    have : (n + 1) % 54 = a ↔ n % 54 = (ρ * r + 53) % 54 := by omega
    rw [Nat.add_sub_cancel, ind_congr this]
  beta_reduce at h3
  rw [h4] at h3
  have h5 : W.E (fun n => ind (n % 54 = a) * f (n - 1) * (M - rc (T ρ) n)) =
      M * W.E (fun n => ind (n % 54 = a) * f (n - 1)) -
        W.E (fun n => ind (n % 54 = a) * f (n - 1) * rc (T ρ) n) := by
    rw [← Win.E_const_mul, ← Win.E_sub]
    congr 1; funext n; ring
  have h6 : W.E (fun n => ∑ s ∈ T ρ with s ∣ n, ind (n % 54 = a) * (f (n / s) - f (n - 1))) =
      W.E (fun n => ∑ s ∈ T ρ with s ∣ n, ind (n / s % 54 = r) * f (n / s)) -
        W.E (fun n => ind (n % 54 = a) * f (n - 1) * rc (T ρ) n) := by
    rw [← Win.E_sub]
    congr 1; funext n
    rw [rc_eq_sum', mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun s hs => ?_
    rw [mem_filter] at hs
    obtain ⟨hsT, y, rfl⟩ := hs
    have hsρ := (hR.mem s hsT).2.1
    have hs0 : 0 < s := by rcases hρ with rfl | rfl <;> omega
    rw [Nat.mul_div_cancel_left y hs0]
    have hiff : s * y % 54 = a ↔ y % 54 = r := by
      rw [Nat.mul_mod, hsρ, ha]
      have hy := Nat.mod_lt y (show 0 < 54 by norm_num)
      generalize y % 54 = y' at hy
      rcases hρ with rfl | rfl <;> omega
    rw [ind_congr hiff]
    ring
  rw [h6]
  have hb : W.E (fun y => ind (y % 54 = r) * f y) = bcl W r := rfl
  beta_reduce at h1
  rw [hb] at h1
  rw [h5] at h2
  rw [abs_le] at *
  have h7 : 1 * (4 / (W.lo * W.len)) ≤ W.edge := by linarith
  push_cast at h3
  have h8 : -W.edge ≤ bcl W ((ρ * r + 53) % 54) - W.E (fun n => ind (n % 54 = a) * f (n - 1)) := by linarith [h3.1]
  have h9 : bcl W ((ρ * r + 53) % 54) - W.E (fun n => ind (n % 54 = a) * f (n - 1)) ≤ W.edge := by linarith [h3.2]
  have h10 := mul_le_mul_of_nonneg_left h8 hM0.le
  have h11 := mul_le_mul_of_nonneg_left h9 hM0.le
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- **Lemma 18.** The total defect and the class identity. -/
theorem L18 (K η : ℝ) (hη : 0 < η) : ∃ N0 : ℝ, ∀ W J T x, Setup K η N0 W J T x →
    ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 →
      W.E (fun n => ∑ s ∈ T ρ with s ∣ n, (f (n / s) - f (n - 1))) / ms (T ρ) ≤
        54 * (x + 2 * W.edge) ∧
      ∀ r < 54, |bcl W r - bcl W ((ρ * r + 53) % 54)| ≤ 55 * (x + 2 * W.edge) := by
  obtain ⟨N1, haux⟩ := L18_aux K η hη
  obtain ⟨N2, hexp⟩ := exp_sq_lt
  refine ⟨max N1 N2, fun W J T x hS ρ hρ => ?_⟩
  have hL := hS.adm.len_pos hη
  have hR := hS.rig ρ hρ
  have hsq := hexp W.lo ((le_max_right _ _).trans hS.adm.le_lo)
  set M := ms (T ρ) with hM
  have hJ0 : (0 : ℝ) < J := by have := hS.three_le; positivity
  have hM0 : 0 < M := by
    rcases (ms_nonneg (T ρ)).lt_or_eq with h | h
    · exact h
    · exfalso; have := hR.le_ms; rw [← h] at this; linarith
  set d : ℕ → ℝ := fun r =>
    W.E (fun n => ∑ s ∈ T ρ with s ∣ n, ind (n % 54 = ρ * r % 54) * (f (n / s) - f (n - 1))) with hd
  have hb : ∀ r < 54, |d r - M * (bcl W r - bcl W ((ρ * r + 53) % 54))| ≤ M * (x + 2 * W.edge) :=
    fun r hr => haux W J T x (hS.mono (le_max_left _ _)) ρ hρ r hr
  have hd0 : ∀ r, 0 ≤ d r := fun r => by
    refine Win.E_nonneg hL.le fun n hn => sum_nonneg fun s hs => mul_nonneg (ind_nonneg _) ?_
    rw [mem_filter] at hs
    have hmem := hR.mem s hs.1
    have hn1 := one_le_of_mem_pts hS.adm hn
    refine defect_nonneg hmem.1 (by omega) hn1 hs.2 fun h => ?_
    have h1 := Win.lo_lt_of_mem_pts hS.adm.lo_pos.le hn
    have h2 : (n : ℝ) ≤ Real.exp (Real.sqrt (Real.log W.lo)) ^ 2 := by
      rw [← h]; push_cast; rw [sq]
      exact mul_le_mul hmem.2.2 hmem.2.2 (Nat.cast_nonneg _) (Real.exp_pos _).le
    linarith
  have htot : W.E (fun n => ∑ s ∈ T ρ with s ∣ n, (f (n / s) - f (n - 1))) = ∑ r ∈ range 54, d r := by
    have : (fun n => ∑ s ∈ T ρ with s ∣ n, (f (n / s) - f (n - 1))) = fun n =>
        ∑ r ∈ range 54, ∑ s ∈ T ρ with s ∣ n, ind (n % 54 = ρ * r % 54) * (f (n / s) - f (n - 1)) := by
      funext n
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [← sum_mul]
      have : ∑ r ∈ range 54, ind (n % 54 = ρ * r % 54) = 1 := by
        have hn := Nat.mod_lt n (show 0 < 54 by norm_num)
        generalize n % 54 = m at hn
        have hex : ∃ r ∈ range 54, m = ρ * r % 54 ∧ ∀ r' ∈ range 54, m = ρ * r' % 54 → r' = r := by
          rcases hρ with rfl | rfl
          · exact ⟨53 * m % 54, mem_range.mpr (Nat.mod_lt _ (by norm_num)), by omega, fun r' h' h => by
              rw [mem_range] at h'; omega⟩
          · exact ⟨47 * m % 54, mem_range.mpr (Nat.mod_lt _ (by norm_num)), by omega, fun r' h' h => by
              rw [mem_range] at h'; omega⟩
        obtain ⟨r, hr, hm, huniq⟩ := hex
        rw [sum_eq_single_of_mem r hr fun r' h' hne => ind_false fun h => hne (huniq r' h' h)]
        exact ind_true hm
      rw [this, one_mul]
    rw [this]
    unfold Win.E
    rw [Win.sum_finset_sum, sum_div]
    rfl
  have hperm : ∑ r ∈ range 54, bcl W ((ρ * r + 53) % 54) = ∑ r ∈ range 54, bcl W r := by
    generalize bcl W = β
    rcases hρ with rfl | rfl <;> · simp [sum_range_succ]; ring
  have hsumd : ∑ r ∈ range 54, d r ≤ 54 * (M * (x + 2 * W.edge)) := by
    have h1 : ∑ r ∈ range 54, d r ≤
        ∑ r ∈ range 54, (M * (bcl W r - bcl W ((ρ * r + 53) % 54)) + M * (x + 2 * W.edge)) :=
      sum_le_sum fun r hr => by linarith [(abs_le.mp (hb r (mem_range.mp hr))).2]
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, hperm, sub_self, mul_zero, zero_add, sum_const,
      card_range, nsmul_eq_mul] at h1
    exact_mod_cast h1
  refine ⟨?_, fun r hr => ?_⟩
  · rw [htot, div_le_iff₀ hM0]; linarith
  · have h1 := abs_le.mp (hb r hr)
    have h2 : d r ≤ 54 * (M * (x + 2 * W.edge)) :=
      (single_le_sum (fun i _ => hd0 i) (mem_range.mpr hr)).trans hsumd
    have h3 := hd0 r
    have hM' : M * |bcl W r - bcl W ((ρ * r + 53) % 54)| ≤ M * (55 * (x + 2 * W.edge)) := by
      rw [← abs_of_pos hM0, ← abs_mul, abs_of_pos hM0, abs_le]
      constructor <;> linarith
    exact le_of_mul_le_mul_left hM' hM0

/-- **Lemma 19** in the form used: if `β` is nearly invariant under `r ↦ 53 r - 1` and `r ↦ 23 r - 1` mod 54,
it is nearly constant on the two orbits `{0,5} mod 6` and `{2,3} mod 6` of `U` mod 54. -/
theorem L19 (β : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 → ∀ r < 54, |β r - β ((ρ * r + 53) % 54)| ≤ c) :
    ∀ r < 54, r % 3 ≠ 1 → |β r - β (if r % 6 = 0 ∨ r % 6 = 5 then 0 else 2)| ≤ 36 * c := by
  have e53 := h 53 (Or.inl rfl)
  have e23 := h 23 (Or.inr rfl)
  have h0 : |β 0 - β 0| ≤ 0 * c := by simp
  have h2 : |β 2 - β 2| ≤ 0 * c := by simp
  have h53 : |β 53 - β 0| ≤ 1 * c := by
    have := e53 0 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h0.1, h0.2, this.1, this.2]
  have h47 : |β 47 - β 0| ≤ 1 * c := by
    have := e23 47 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h0.1, h0.2, this.1, this.2]
  have h30 : |β 30 - β 0| ≤ 2 * c := by
    have := e23 53 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h53.1, h53.2, this.1, this.2]
  have h6 : |β 6 - β 0| ≤ 2 * c := by
    have := e53 6 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h47.1, h47.2, this.1, this.2]
  have h42 : |β 42 - β 0| ≤ 2 * c := by
    have := e23 42 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h47.1, h47.2, this.1, this.2]
  have h23 : |β 23 - β 0| ≤ 3 * c := by
    have := e53 23 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h30.1, h30.2, this.1, this.2]
  have h41 : |β 41 - β 0| ≤ 3 * c := by
    have := e23 30 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h30.1, h30.2, this.1, this.2]
  have h5 : |β 5 - β 0| ≤ 3 * c := by
    have := e23 5 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h6.1, h6.2, this.1, this.2]
  have h29 : |β 29 - β 0| ≤ 3 * c := by
    have := e23 6 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h6.1, h6.2, this.1, this.2]
  have h11 : |β 11 - β 0| ≤ 3 * c := by
    have := e53 11 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h42.1, h42.2, this.1, this.2]
  have h48 : |β 48 - β 0| ≤ 4 * c := by
    have := e23 48 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h23.1, h23.2, this.1, this.2]
  have h12 : |β 12 - β 0| ≤ 4 * c := by
    have := e53 12 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h41.1, h41.2, this.1, this.2]
  have h24 : |β 24 - β 0| ≤ 4 * c := by
    have := e23 41 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h41.1, h41.2, this.1, this.2]
  have h18 : |β 18 - β 0| ≤ 4 * c := by
    have := e23 29 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h29.1, h29.2, this.1, this.2]
  have h36 : |β 36 - β 0| ≤ 4 * c := by
    have := e23 11 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h11.1, h11.2, this.1, this.2]
  have h35 : |β 35 - β 0| ≤ 5 * c := by
    have := e23 35 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h48.1, h48.2, this.1, this.2]
  have h17 : |β 17 - β 0| ≤ 5 * c := by
    have := e23 17 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h12.1, h12.2, this.1, this.2]
  have h51 : |β 51 - β 2| ≤ 1 * c := by
    have := e53 2 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h2.1, h2.2, this.1, this.2]
  have h45 : |β 45 - β 2| ≤ 1 * c := by
    have := e23 2 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h2.1, h2.2, this.1, this.2]
  have h33 : |β 33 - β 2| ≤ 1 * c := by
    have := e23 33 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h2.1, h2.2, this.1, this.2]
  have h14 : |β 14 - β 2| ≤ 2 * c := by
    have := e23 14 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h51.1, h51.2, this.1, this.2]
  have h38 : |β 38 - β 2| ≤ 2 * c := by
    have := e23 51 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h51.1, h51.2, this.1, this.2]
  have h8 : |β 8 - β 2| ≤ 2 * c := by
    have := e53 8 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h45.1, h45.2, this.1, this.2]
  have h20 : |β 20 - β 2| ≤ 2 * c := by
    have := e53 20 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h33.1, h33.2, this.1, this.2]
  have h32 : |β 32 - β 2| ≤ 2 * c := by
    have := e23 32 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h33.1, h33.2, this.1, this.2]
  have h3 : |β 3 - β 2| ≤ 3 * c := by
    have := e23 3 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h14.1, h14.2, this.1, this.2]
  have h39 : |β 39 - β 2| ≤ 3 * c := by
    have := e53 14 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h14.1, h14.2, this.1, this.2]
  have h15 : |β 15 - β 2| ≤ 3 * c := by
    have := e53 15 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h38.1, h38.2, this.1, this.2]
  have h9 : |β 9 - β 2| ≤ 3 * c := by
    have := e23 38 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h38.1, h38.2, this.1, this.2]
  have h21 : |β 21 - β 2| ≤ 3 * c := by
    have := e23 8 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h8.1, h8.2, this.1, this.2]
  have h27 : |β 27 - β 2| ≤ 3 * c := by
    have := e23 20 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h20.1, h20.2, this.1, this.2]
  have h50 : |β 50 - β 2| ≤ 4 * c := by
    have := e53 3 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h3.1, h3.2, this.1, this.2]
  have h26 : |β 26 - β 2| ≤ 4 * c := by
    have := e23 26 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h3.1, h3.2, this.1, this.2]
  have h44 : |β 44 - β 2| ≤ 4 * c := by
    have := e23 44 (by norm_num); norm_num at this; rw [abs_le] at *; constructor <;> linarith [h39.1, h39.2, this.1, this.2]
  intro r hr hr3
  interval_cases r <;> first | (exact absurd rfl hr3) | (norm_num; linarith)

/-- The classes mod 54 of `T_s(U) = {s u - 1 : u ∈ U}`. -/
def Tcl (s : ℕ) : Finset ℕ := (range 54).filter fun c => s ∣ c + 1 ∧ (c + 1) / s % 3 ≠ 1

theorem sum_cl (W : Win) (P : ℕ → Prop) [DecidablePred P] (hP : ∀ n, P n ↔ P (n % 54)) :
    W.E (fun n => ind (P n) * f n) = ∑ c ∈ range 54 with P c, bcl W c := by
  have : (fun n => ind (P n) * f n) = fun n => ∑ c ∈ range 54 with P c, ind (n % 54 = c) * f n := by
    funext n
    rw [← sum_mul]
    congr 1
    have hn : n % 54 ∈ range 54 := mem_range.mpr (Nat.mod_lt _ (by norm_num))
    by_cases h : P n
    · rw [ind_true h, sum_eq_single_of_mem (n % 54) (mem_filter.mpr ⟨hn, (hP n).mp h⟩)
        fun c _ hne => ind_false fun h => hne h.symm]
      exact (ind_true rfl).symm
    · rw [ind_false h]
      refine (sum_eq_zero fun c hc => ind_false fun hcn => h ?_).symm
      rw [hP, hcn]; exact (mem_filter.mp hc).2
  rw [this]
  unfold Win.E bcl Win.E
  rw [Win.sum_finset_sum, sum_div]

/-- Exact dilation read backwards: `∑_{y ∈ W} G(y)/y` as a sum over multiples of `s` in `sW`. -/
theorem E_dilate_lower (η : ℝ) (hη : 0 < η) : ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → ∀ s : ℕ, 1 ≤ s →
    (s : ℝ) ≤ 9 → ∀ G : ℕ → ℝ, (∀ n, 0 ≤ G n) → (∀ n, G n ≤ 1) →
    s * (W.E (fun n => if s ∣ n then G (n / s) else 0) - W.edge) ≤ W.E G := by
  obtain ⟨N0, hd⟩ := dilate_le_edge η hη
  obtain ⟨N1, hexp⟩ := const_le_exp 9
  refine ⟨max N0 N1, fun W hW s hs hs9 G h0 h1 => ?_⟩
  have hL := hW.len_pos hη
  have hlo := hW.lo_pos
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  set W' : Win := ⟨s * W.lo, s * W.hi⟩ with hW'
  have hdiv : W'.div s = W := by
    simp only [hW', Win.div]
    rw [mul_div_cancel_left₀ _ hs0.ne', mul_div_cancel_left₀ _ hs0.ne']
  have hlo' : 0 < W'.lo := by change 0 < s * W.lo; positivity
  have hhi' : W'.lo ≤ W'.hi := mul_le_mul_of_nonneg_left hW.lo_lt.le hs0.le
  have e1 := L17_dilate W' hlo'.le hhi' hs G
  rw [hdiv] at e1
  have e2 := L17_div W' hlo' hhi' s hs1 (fun n => if s ∣ n then G (n / s) else 0)
    (fun n => by split_ifs <;> simp [h0]) (fun n => by split_ifs <;> simp [h1])
  rw [hdiv, e1] at e2
  have e3 := hd W (hW.mono (le_max_left _ _)) s hs1
    (hs9.trans (hexp W.lo ((le_max_right _ _).trans hW.le_lo)))
  rw [div_le_iff₀ hL] at e3
  have e4 : (s : ℝ) / W'.lo ≤ s / W.lo := by
    change (s : ℝ) / (s * W.lo) ≤ _
    gcongr
    nlinarith
  have e5 := (abs_le.mp e2).2
  have e6 : W.sum (fun n => if s ∣ n then G (n / s) else 0) - W.edge * W.len ≤ W.sum G / s := by linarith
  rw [le_div_iff₀ hs0] at e6
  unfold Win.E
  rw [le_div_iff₀ hL]
  calc s * (W.sum (fun n => if s ∣ n then G (n / s) else 0) / W.len - W.edge) * W.len
      = (W.sum (fun n => if s ∣ n then G (n / s) else 0) - W.edge * W.len) * s := by
        field_simp
    _ ≤ _ := e6

/-- **Lemma 20.** -/
theorem L20 (K η : ℝ) (hη : 0 < η) : ∃ C > 0, ∃ N0 : ℝ, ∀ W J T x, Setup K η N0 W J T x →
    ∀ s : ℕ, s = 2 ∨ s = 3 ∨ s = 9 → W.mu (Es s) ≤ C * dp W J x := by
  classical
  obtain ⟨N1, h18⟩ := L18 K η hη
  obtain ⟨N2, hdil⟩ := E_dilate_lower η hη
  refine ⟨72 * 36 * 55 * 3 + 18, by norm_num, max (max N1 N2) (max 9 (4 / η)), fun W J T x hS s hs => ?_⟩
  have hA := hS.adm
  have hL := hA.len_pos hη
  have hlo9 : 9 ≤ W.lo := le_trans (by simp) hA.le_lo
  have hsm := small_le_edge hη (hA.mono (N' := 4 / η) (by simp)) le_rfl
  have hedge := edge_pos hA
  set c := 55 * (x + 2 * W.edge) with hc
  have hc0 : 0 ≤ c := by have := hS.x_nonneg; positivity
  have hs1 : 1 ≤ s := by omega
  have hs9 : (s : ℝ) ≤ 9 := by exact_mod_cast (by omega : s ≤ 9)
  have hsA : s ∈ A := by rcases hs with rfl | rfl | rfl; exacts [two_mem, three_mem, nine_mem]
  -- near constancy on the two orbits
  have hnear := L19 (bcl W) c hc0 fun ρ hρ r hr => (h18 W J T x (hS.mono (by simp)) ρ hρ).2 r hr
  -- upper bound by the difference of averages
  set G : ℕ → ℝ := fun y => ind (y ∈ U) * f (s * y - 1) with hG
  have hG0 : ∀ y, 0 ≤ G y := fun y => mul_nonneg (ind_nonneg _) (f_nonneg _)
  have hG1 : ∀ y, G y ≤ 1 := fun y => mul_le_one₀ (ind_le_one _) (f_nonneg _) (f_le_one _)
  have hmu : W.mu (Es s) ≤ W.E f - W.E G := by
    rw [← Win.E_sub]
    refine Win.E_mono hL.le fun y hy => ?_
    have hy9 : (9 : ℝ) < y := hlo9.trans_lt (Win.lo_lt_of_mem_pts hA.lo_pos.le hy)
    have hne : s ≠ y := fun h => by rw [h] at hs9; linarith
    by_cases hU : y ∈ U
    · have h4 := L4 hsA hU hne
      simp only [hG]
      rw [ind_true hU, one_mul]
      by_cases he : f y = f (s * y - 1)
      · rw [ind_false fun h => h.2 he]; linarith
      · rw [ind_true (show y ∈ Es s from ⟨hU, he⟩)]
        rcases f_eq_zero_or_one y with h | h <;> rcases f_eq_zero_or_one (s * y - 1) with h' | h' <;>
          rw [h, h'] at h4 he ⊢ <;> first | linarith | exact absurd rfl he
    · simp only [hG]
      rw [ind_false hU, ind_false fun h => hU h.1, f_eq_zero_of_not_U hU]; simp
  -- the dilated average in classes
  set H : ℕ → ℝ := fun n => if s ∣ n then G (n / s) else 0 with hH
  have hH0 : ∀ n, 0 ≤ H n := fun n => by simp only [hH]; split_ifs <;> simp [hG0]
  have hH1 : ∀ n, H n ≤ 1 := fun n => by simp only [hH]; split_ifs <;> simp [hG1]
  have hlow := hdil W (hA.mono (by simp)) s hs1 hs9 G hG0 hG1
  have hsh := E_shift_le hη hA 1 H 1 fun n => by rw [abs_of_nonneg (hH0 n)]; exact hH1 n
  have hcl : W.E (fun n => H (n + 1)) = ∑ a ∈ Tcl s, bcl W a := by
    unfold Tcl
    rw [← sum_cl W (fun n => s ∣ n + 1 ∧ (n + 1) / s % 3 ≠ 1) (fun n => by
      rcases hs with rfl | rfl | rfl <;> omega)]
    congr 1
    funext n
    simp only [hH, hG]
    by_cases hd : s ∣ n + 1
    · rw [if_pos hd]
      obtain ⟨y, hy⟩ := hd
      have hy1 : 1 ≤ y := Nat.pos_of_ne_zero fun h => by rw [h] at hy; omega
      rw [hy, Nat.mul_div_cancel_left y hs1, show s * y - 1 = n by omega]
      congr 1
      refine ind_congr ⟨fun h => ⟨dvd_mul_right s y, h.2⟩, fun h => ⟨hy1, h.2⟩⟩
    · rw [if_neg hd, ind_false fun h => hd h.1, zero_mul]
  rw [hcl] at hsh
  have hsh' := (abs_le.mp hsh).2
  -- total average in classes
  have hf : W.E f = ∑ a ∈ range 54 with a % 3 ≠ 1, bcl W a := by
    rw [← sum_cl W (fun n => n % 3 ≠ 1) (fun n => by omega)]
    congr 1; funext n
    by_cases h : n % 3 ≠ 1
    · rw [ind_true h, one_mul]
    · rw [ind_false h, zero_mul, f_eq_zero_of_not_U fun hU => h hU.2]
  set b : ℕ → ℝ := fun a => bcl W (if a % 6 = 0 ∨ a % 6 = 5 then 0 else 2) with hb
  have hup : W.E f ≤ 18 * bcl W 0 + 18 * bcl W 2 + 36 * (36 * c) := by
    have h1 : ∑ a ∈ range 54 with a % 3 ≠ 1, bcl W a ≤
        ∑ a ∈ range 54 with a % 3 ≠ 1, (b a + 36 * c) := sum_le_sum fun a ha => by
      rw [mem_filter, mem_range] at ha
      linarith [(abs_le.mp (hnear a ha.1 ha.2)).2]
    rw [hf]
    refine h1.trans (le_of_eq ?_)
    simp only [sum_filter, sum_range_succ, range_zero, sum_empty, hb]
    norm_num
    ring
  have hdown : 18 * bcl W 0 + 18 * bcl W 2 - 36 * (36 * c) ≤ s * ∑ a ∈ Tcl s, bcl W a := by
    have h1 : ∑ a ∈ Tcl s, (b a - 36 * c) ≤ ∑ a ∈ Tcl s, bcl W a := sum_le_sum fun a ha => by
      rw [Tcl, mem_filter, mem_range] at ha
      have h3 : a % 3 ≠ 1 := by rcases hs with rfl | rfl | rfl <;> omega
      linarith [(abs_le.mp (hnear a ha.1 h3)).1]
    have h2 : (s : ℝ) * ∑ a ∈ Tcl s, (b a - 36 * c) = 18 * bcl W 0 + 18 * bcl W 2 - 36 * (36 * c) := by
      rcases hs with rfl | rfl | rfl
      all_goals
        simp only [Tcl, sum_filter, sum_range_succ, range_zero, sum_empty, hb]
        norm_num
        ring
    rw [← h2]
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  -- conclusion
  have hdpx : c ≤ 55 * 3 * dp W J x := by
    have h1 : (0 : ℝ) ≤ 1 / (J : ℝ) ^ 2 := by positivity
    have h2 := hS.x_nonneg
    rw [hc]; unfold dp; linarith
  have hed := hS.edge_le_dp
  have h1e : s * (∑ a ∈ Tcl s, bcl W a - 2 * W.edge) ≤ W.E G := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hlow
    push_cast at hsh'
    linarith
  have hs18 : (s : ℝ) * (2 * W.edge) ≤ 18 * W.edge := by nlinarith
  have h1e' : s * ∑ a ∈ Tcl s, bcl W a - 18 * W.edge ≤ W.E G := by
    have : s * (∑ a ∈ Tcl s, bcl W a - 2 * W.edge) = s * ∑ a ∈ Tcl s, bcl W a - s * (2 * W.edge) := by ring
    linarith
  linarith

/-- `G1 ⊂ {3n ∈ E_3} ∪ E_9`, `G3 = {3n ∈ G1}`, `G2 ⊂ {9n ∈ E_2} ∪ {6n ∈ E_3} ∪ G3`. -/
theorem G_subsets {n : ℕ} (hn : 1 ≤ n) :
    (n ∈ G1 → 3 * n ∈ Es 3 ∨ n ∈ Es 9) ∧ (n ∈ G3 → 3 * n ∈ G1) ∧
    (n ∈ G2 → (9 * n ∈ Es 2 ∨ 6 * n ∈ Es 3) ∨ n ∈ G3) := by
  have hU : ∀ m : ℕ, 1 ≤ m → m % 3 = 0 → m ∈ U := fun m h1 h3 => ⟨h1, by omega⟩
  refine ⟨fun ⟨hnU, hne⟩ => ?_, fun h => ⟨hU _ (by omega) (by omega), h⟩, fun h => ?_⟩
  · by_contra hcon
    rw [not_or] at hcon
    have h1 : f (3 * n) = f (3 * (3 * n) - 1) := by
      by_contra h; exact hcon.1 ⟨hU _ (by omega) (by omega), h⟩
    have h2 : f n = f (9 * n - 1) := by
      by_contra h; exact hcon.2 ⟨hnU, h⟩
    refine hne ?_
    unfold F
    rw [h1, h2, show 3 * (3 * n) - 1 = 9 * n - 1 by omega]
  · by_contra hcon
    rw [not_or, not_or] at hcon
    have h1 : f (9 * n) = f (2 * (9 * n) - 1) := by
      by_contra h; exact hcon.1.1 ⟨hU _ (by omega) (by omega), h⟩
    have h2 : f (6 * n) = f (3 * (6 * n) - 1) := by
      by_contra h; exact hcon.1.2 ⟨hU _ (by omega) (by omega), h⟩
    have h3 : F (3 * n) = F n := by
      by_contra h; exact hcon.2 h
    refine h ?_
    rw [← h3]
    unfold F
    rw [show 3 * (2 * n) = 6 * n by omega, show 3 * (3 * n) = 9 * n by omega, h1, h2,
      show 3 * (6 * n) - 1 = 2 * (9 * n) - 1 by omega]

/-- **Lemma 21.** -/
theorem L21 (K η : ℝ) (hη : 0 < η) : ∃ C > 0, ∃ N0 : ℝ, ∀ W J T x, Setup K η N0 W J T x →
    W.mu G1 ≤ C * dp W J x ∧ W.mu G2 ≤ C * dp W J x ∧ W.mu G3 ≤ C * dp W J x := by
  obtain ⟨C, hC, N1, h20⟩ := L20 K η hη
  obtain ⟨N2, hmul⟩ := mu_mul_le η hη
  obtain ⟨N3, hexp⟩ := const_le_exp 9
  refine ⟨40 * (C + 1), by positivity, max N1 (max N2 N3), fun W J T x hS => ?_⟩
  have hd := hS.dp_pos
  have hed := hS.edge_le_dp
  have hL := hS.adm.len_pos hη
  have hlo := hS.adm.lo_pos
  have h9 := hexp W.lo ((le_max_right _ _).trans ((le_max_right _ _).trans hS.adm.le_lo))
  have hA2 : W.Adm η N2 := hS.adm.mono (by simp)
  have hE := h20 W J T x (hS.mono (by simp))
  have e2 := hE 2 (by simp)
  have e3 := hE 3 (by simp)
  have e9 := hE 9 (by simp)
  have m3 := fun S => hmul W hA2 3 (by norm_num) (le_trans (by norm_num) h9) S
  have m6 := fun S => hmul W hA2 6 (by norm_num) (le_trans (by norm_num) h9) S
  have m9 := fun S => hmul W hA2 9 (by norm_num) (le_trans (by norm_num) h9) S
  push_cast at m3 m6 m9
  have hn1 : ∀ n ∈ W.pts, 1 ≤ n := fun n hn => by
    have := Win.lo_lt_of_mem_pts hlo.le hn
    have : (0 : ℝ) < n := by linarith
    exact_mod_cast this
  have hG1 : W.mu G1 ≤ W.E (fun n => ind (3 * n ∈ Es 3)) + W.mu (Es 9) := by
    unfold Win.mu; rw [← Win.E_add]
    exact Win.E_mono hL.le fun n hn => (ind_mono (G_subsets (hn1 n hn)).1).trans (ind_or_le _ _)
  have hG3 : W.mu G3 ≤ W.E (fun n => ind (3 * n ∈ G1)) :=
    Win.E_mono hL.le fun n hn => ind_mono (G_subsets (hn1 n hn)).2.1
  have hG2 : W.mu G2 ≤ W.E (fun n => ind (9 * n ∈ Es 2)) + W.E (fun n => ind (6 * n ∈ Es 3)) + W.mu G3 := by
    unfold Win.mu; rw [← Win.E_add, ← Win.E_add]
    refine Win.E_mono hL.le fun n hn => (ind_mono (G_subsets (hn1 n hn)).2.2).trans ?_
    refine (ind_or_le _ _).trans ?_
    linarith [ind_or_le (9 * n ∈ Es 2) (6 * n ∈ Es 3)]
  have k1 := m3 (Es 3)
  have k2 := m3 G1
  have k3 := m9 (Es 2)
  have k4 := m6 (Es 3)
  have hCd : 0 ≤ C * dp W J x := by positivity
  have r : 40 * (C + 1) * dp W J x = 40 * (C * dp W J x) + 40 * dp W J x := by ring
  rw [r]
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The defect sum `g(m) = ∑_{s ∣ m} (f(m/s) - f(m-1))` sampled at `m = 9n`. -/
theorem defect_nine (η : ℝ) (hη : 0 < η) : ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → ∀ T : Finset ℕ,
    (∀ s ∈ T, s ∈ A ∧ s % 3 = 2 ∧ (s : ℝ) ≤ Real.exp (Real.sqrt (Real.log W.lo))) →
    W.E (fun n => ∑ s ∈ T with s ∣ n, (f (9 * (n / s)) - f (9 * n - 1))) ≤
      9 * W.E (fun n => ∑ s ∈ T with s ∣ n, (f (n / s) - f (n - 1))) + 9 * (ms T * W.edge) := by
  obtain ⟨N1, hd⟩ := dilate_le_edge η hη
  obtain ⟨N2, hexp⟩ := const_le_exp (Real.exp 4)
  obtain ⟨N3, hsq⟩ := exp_sq_lt
  refine ⟨max N1 (max N2 N3), fun W hW T hT => ?_⟩
  have hL := hW.len_pos hη
  have hlo := hW.lo_pos
  have hhi := hW.hi_pos
  have hlt := hW.lo_lt
  set E := Real.exp (Real.sqrt (Real.log W.lo)) with hE
  have hE2 : E ^ 2 < W.lo := hsq W.lo (le_trans (by simp) hW.le_lo)
  have hE1 : 1 ≤ E := Real.one_le_exp (Real.sqrt_nonneg _)
  have hElo : E ≤ W.lo := by nlinarith
  have h4 := hd W (hW.mono (by simp)) (Real.exp 4) (Real.one_le_exp (by norm_num))
    (hexp W.lo (le_trans (by simp) hW.le_lo))
  rw [Real.log_exp, div_le_iff₀ hL] at h4
  have h4' : 4 ≤ W.edge * W.len := by
    have : 0 ≤ Real.exp 4 / W.lo := by positivity
    linarith
  set g : ℕ → ℝ := fun m => ∑ s ∈ T with s ∣ m, (f (m / s) - f (m - 1)) with hg
  have hs1 : ∀ s ∈ T, 1 ≤ s := fun s hs => by have := (hT s hs).2.1; omega
  -- nonnegativity of the summands above `lo`
  have hnn : ∀ m : ℕ, W.lo < m → ∀ s ∈ T, s ∣ m → 0 ≤ f (m / s) - f (m - 1) := by
    intro m hm s hs hsm
    have hmem := hT s hs
    have hm1 : 1 ≤ m := by
      have : (0 : ℝ) < m := hlo.trans hm
      exact_mod_cast this
    refine defect_nonneg hmem.1 hmem.2.1 hm1 hsm fun h => ?_
    have h2 : (m : ℝ) ≤ E ^ 2 := by
      rw [← h]; push_cast; rw [sq]
      exact mul_le_mul hmem.2.2 hmem.2.2 (Nat.cast_nonneg _) (Real.exp_pos _).le
    linarith
  have hgnn : ∀ m : ℕ, W.lo < m → 0 ≤ g m := fun m hm => sum_nonneg fun s hs => by
    rw [mem_filter] at hs; exact hnn m hm s hs.1 hs.2
  have hgrc : ∀ m, g m ≤ rc T m := fun m => by
    simp only [hg]
    rw [rc_eq_sum']
    exact sum_le_sum fun s _ => by linarith [f_le_one (m / s), f_nonneg (m - 1)]
  -- pointwise
  have hpt : W.sum (fun n => ∑ s ∈ T with s ∣ n, (f (9 * (n / s)) - f (9 * n - 1))) ≤
      W.sum (fun n => g (9 * n)) := by
    refine Win.sum_mono fun n hn => ?_
    have hn0 := Win.lo_lt_of_mem_pts hlo.le hn
    have hn9 : W.lo < ((9 * n : ℕ) : ℝ) := by push_cast; linarith
    simp only [hg]
    have hsub : T.filter (· ∣ n) ⊆ T.filter (· ∣ 9 * n) := fun s hs => by
      rw [mem_filter] at *; exact ⟨hs.1, hs.2.mul_left 9⟩
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hsub fun s hs _ => ?_)
    · refine sum_congr rfl fun s hs => ?_
      rw [mem_filter] at hs
      rw [Nat.mul_div_assoc 9 hs.2]
    · rw [mem_filter] at hs; exact hnn _ hn9 s hs.1 hs.2
  -- dilation by 9
  set W9 : Win := ⟨9 * W.lo, 9 * W.hi⟩ with hW9
  have hdiv : W9.div (9 : ℕ) = W := by
    simp only [hW9, Win.div]; push_cast
    rw [mul_div_cancel_left₀ _ (by norm_num), mul_div_cancel_left₀ _ (by norm_num)]
  have e1 := L17_dilate W9 (by change 0 ≤ 9 * W.lo; positivity)
    (by change 9 * W.lo ≤ 9 * W.hi; linarith) (s := 9) (by norm_num) fun n => g (9 * n)
  rw [hdiv] at e1
  have e2 : W.sum (fun n => g (9 * n)) ≤ 9 * W9.sum g := by
    have : W9.sum (fun n => if 9 ∣ n then g (9 * (n / 9)) else 0) ≤ W9.sum g := by
      refine Win.sum_mono fun n hn => ?_
      have h9n : W9.lo < n := Win.lo_lt_of_mem_pts (by change 0 ≤ 9 * W.lo; positivity) hn
      change 9 * W.lo < n at h9n
      split_ifs with h
      · rw [Nat.mul_div_cancel' h]
      · exact hgnn n (by linarith)
    rw [e1] at this
    push_cast at this
    linarith
  -- concatenation
  have e3 : W9.sum g ≤ W.sum g + (Win.mk W.hi (9 * W.hi)).sum (rc T) := by
    have h1 := Win.sum_concat (g := g) (show W.lo ≤ W.hi from hlt.le) (show W.hi ≤ 9 * W.hi by linarith)
    have h2 : W9.sum g ≤ (Win.mk W.lo (9 * W.hi)).sum g := by
      unfold Win.sum Win.pts
      refine sum_le_sum_of_subset_of_nonneg
        (Ioc_subset_Ioc_left (Nat.floor_mono (by change W.lo ≤ 9 * W.lo; linarith))) fun n hn _ => ?_
      rw [mem_Ioc, Nat.floor_lt hlo.le] at hn
      exact div_nonneg (hgnn n hn.1) (Nat.cast_nonneg _)
    have h3 : (Win.mk W.hi (9 * W.hi)).sum g ≤ (Win.mk W.hi (9 * W.hi)).sum (rc T) :=
      Win.sum_mono fun n _ => hgrc n
    have h4 : (Win.mk W.lo W.hi).sum g = W.sum g := rfl
    linarith
  have e4 : (Win.mk W.hi (9 * W.hi)).sum (rc T) ≤ ms T * 4 := by
    have h1 : (Win.mk W.hi (9 * W.hi)).sum (rc T) =
        ∑ s ∈ T, ((Win.mk W.hi (9 * W.hi)).div s).sum (fun _ => 1) / s := by
      rw [← L17_family (Win.mk W.hi (9 * W.hi)) hhi.le (by change W.hi ≤ 9 * W.hi; linarith) T hs1
        fun _ _ => 1]
      exact Win.sum_congr fun n _ => rc_eq_sum' T n
    rw [h1, ms, sum_mul]
    refine sum_le_sum fun s hs => ?_
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1 s hs
    have hsle : (s : ℝ) ≤ W.hi := ((hT s hs).2.2.trans hElo).trans hlt.le
    have h2 := (abs_le.mp (sum_one_le ((Win.mk W.hi (9 * W.hi)).div s)
      (by simp only [Win.div]; positivity)
      (by simp only [Win.div]; gcongr; linarith))).2
    rw [Win.len_div hs0.ne'] at h2
    have h3 : (Win.mk W.hi (9 * W.hi)).len = Real.log 9 := by
      simp only [Win.len]; rw [mul_div_cancel_right₀ _ hhi.ne']
    have h5 : Real.log 9 ≤ 3 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (9 : ℝ) ≤ 2.7 ^ 3 := by norm_num
        _ ≤ Real.exp 1 ^ 3 := by gcongr
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h6 : 1 / ((Win.mk W.hi (9 * W.hi)).div s).lo ≤ 1 := by
      simp only [Win.div]
      rw [one_div_div, div_le_one hhi]; exact hsle
    rw [div_eq_mul_inv, mul_comm, one_div]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  have hfin : W.sum (fun n => ∑ s ∈ T with s ∣ n, (f (9 * (n / s)) - f (9 * n - 1))) ≤
      9 * W.sum g + 9 * (ms T * W.edge) * W.len := by
    have := mul_le_mul_of_nonneg_left h4' (ms_nonneg T)
    nlinarith
  unfold Win.E
  rw [div_le_iff₀ hL]
  refine hfin.trans (le_of_eq ?_)
  field_simp

/-- Chain of Lemma 22: for `n = s z`, `s ≡ 2 mod 3`, `F(n) ≠ F(z)` only if `3n ∈ E_3`, or `(s, 9n)` is a
defect pair, or `z ∈ G3`. -/
theorem bad_le {s n : ℕ} (hn : 1 ≤ n) (hdef : 0 ≤ f (9 * (n / s)) - f (9 * n - 1)) :
    ind (F n ≠ F (n / s)) ≤
      ind (3 * n ∈ Es 3) + (f (9 * (n / s)) - f (9 * n - 1)) + ind (n / s ∈ G3) := by
  by_cases h1 : 3 * n ∈ Es 3
  · rw [ind_true h1]
    linarith [ind_le_one (F n ≠ F (n / s)), ind_nonneg (n / s ∈ G3)]
  by_cases h3 : n / s ∈ G3
  · rw [ind_true h3]
    linarith [ind_le_one (F n ≠ F (n / s)), ind_nonneg (3 * n ∈ Es 3)]
  rw [ind_false h1, ind_false h3]
  have e1 : F n = f (9 * n - 1) := by
    by_contra h
    refine h1 ⟨⟨by omega, by omega⟩, ?_⟩
    rw [show 3 * (3 * n) - 1 = 9 * n - 1 by omega]
    exact h
  have e2 : F (n / s) = f (9 * (n / s)) := by
    have : F (3 * (n / s)) = F (n / s) := by by_contra h; exact h3 h
    rw [← this]; unfold F
    rw [show 3 * (3 * (n / s)) = 9 * (n / s) by ring]
  rw [e1, e2]
  rcases f_eq_zero_or_one (9 * (n / s)) with h | h <;> rcases f_eq_zero_or_one (9 * n - 1) with h' | h' <;>
    first | (rw [h, h'] at hdef; linarith) | simp [ind, h, h']

/-- Consequences of `RigHyp` used repeatedly. -/
theorem RigHyp.ms_pos {K : ℝ} {W : Win} {J ρ : ℕ} {T : Finset ℕ} (h : RigHyp K W J ρ T) (hJ : 3 ≤ J) :
    0 < ms T := by
  have hJ0 : (0 : ℝ) < J := by positivity
  rcases (ms_nonneg T).lt_or_eq with h1 | h1
  · exact h1
  · exfalso; have := h.le_ms; rw [← h1] at this; linarith

theorem RigHyp.K_pos {K : ℝ} {W : Win} {J ρ : ℕ} {T : Finset ℕ} (h : RigHyp K W J ρ T) (hJ : 3 ≤ J) :
    0 < K := by
  have hJ0 : (0 : ℝ) < J := by positivity
  have := h.le_ms
  have := h.ms_pos hJ
  by_contra hK
  nlinarith

/-- `J² / M^4 ≤ K^4 / J²`. -/
theorem RigHyp.ratio {K : ℝ} {W : Win} {J ρ : ℕ} {T : Finset ℕ} (h : RigHyp K W J ρ T) (hJ : 3 ≤ J) :
    (J : ℝ) ^ 2 / ms T ^ 4 ≤ K ^ 4 * (1 / (J : ℝ) ^ 2) := by
  have hJ0 : (0 : ℝ) < J := by positivity
  have hM := h.ms_pos hJ
  have h4 : (J : ℝ) ^ 4 ≤ (K * ms T) ^ 4 := pow_le_pow_left₀ hJ0.le h.le_ms 4
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (J : ℝ) ^ 2 * (J : ℝ) ^ 2 = (J : ℝ) ^ 4 := by ring
    _ ≤ (K * ms T) ^ 4 := h4
    _ = _ := by ring

/-- **Lemma 22.** -/
theorem L22 (K η : ℝ) (hη : 0 < η) : ∃ C > 0, ∃ N0 : ℝ, ∀ W J T x, Setup K η N0 W J T x →
    ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 → W.E (badCount (T ρ)) / ms (T ρ) ≤ C * dp W J x := by
  obtain ⟨N1, h18⟩ := L18 K η hη
  obtain ⟨C20, hC20, N2, h20⟩ := L20 K η hη
  obtain ⟨C21, hC21, N3, h21⟩ := L21 K η hη
  obtain ⟨N4, h9⟩ := defect_nine η hη
  obtain ⟨N5, hfam⟩ := E_family_le η hη
  obtain ⟨N6, hmul⟩ := mu_mul_le η hη
  obtain ⟨N7, hexp⟩ := const_le_exp 3
  obtain ⟨N8, hsq⟩ := exp_sq_lt
  refine ⟨6 * (C20 + 1) + 2 * |K| ^ 5 + 2 + 9 * 54 * 3 + 9 + C21 + 1, by positivity,
    max (max (max N1 N2) (max N3 N4)) (max (max N5 N6) (max N7 N8)), fun W J T x hS ρ hρ => ?_⟩
  have hA := hS.adm
  have hL := hA.len_pos hη
  have hR := hS.rig ρ hρ
  have hM := hR.ms_pos hS.three_le
  have hK := hR.K_pos hS.three_le
  have hratio := hR.ratio hS.three_le
  set M := ms (T ρ) with hMdef
  have hsqlt := hsq W.lo (le_trans (by simp) hA.le_lo)
  have hρ3 : ∀ s ∈ T ρ, s ∈ A ∧ s % 3 = 2 ∧ (s : ℝ) ≤ Real.exp (Real.sqrt (Real.log W.lo)) :=
    fun s hs => ⟨(hR.mem s hs).1, by have := (hR.mem s hs).2.1; omega, (hR.mem s hs).2.2⟩
  -- the pointwise bound
  have hpt : W.E (badCount (T ρ)) ≤
      W.E (fun n => (2 * M * ind (3 * n ∈ Es 3) + 2 / M ^ 3 * (rc (T ρ) n - M) ^ 4) +
        ∑ s ∈ T ρ with s ∣ n, (f (9 * (n / s)) - f (9 * n - 1)) +
        ∑ s ∈ T ρ with s ∣ n, ind (n / s ∈ G3)) := by
    refine Win.E_mono hL.le fun n hn => ?_
    have hn1 := one_le_of_mem_pts hA hn
    have hnlo := Win.lo_lt_of_mem_pts hA.lo_pos.le hn
    have h1 : badCount (T ρ) n ≤ ∑ s ∈ T ρ with s ∣ n,
        (ind (3 * n ∈ Es 3) + (f (9 * (n / s)) - f (9 * n - 1)) + ind (n / s ∈ G3)) := by
      refine sum_le_sum fun s hs => ?_
      rw [mem_filter] at hs
      have hmem := hρ3 s hs.1
      refine bad_le hn1 ?_
      have h9 : 9 * (n / s) = 9 * n / s := (Nat.mul_div_assoc 9 hs.2).symm
      rw [h9]
      refine defect_nonneg hmem.1 hmem.2.1 (by omega) (hs.2.mul_left 9) fun h => ?_
      have h2 : ((9 * n : ℕ) : ℝ) ≤ Real.exp (Real.sqrt (Real.log W.lo)) ^ 2 := by
        rw [← h]; push_cast; rw [sq]
        exact mul_le_mul hmem.2.2 hmem.2.2 (Nat.cast_nonneg _) (Real.exp_pos _).le
      push_cast at h2
      linarith [hA.lo_pos]
    refine h1.trans ?_
    rw [sum_add_distrib, sum_add_distrib]
    have h2 : ∑ s ∈ T ρ with s ∣ n, ind (3 * n ∈ Es 3) = rc (T ρ) n * ind (3 * n ∈ Es 3) := by
      rw [sum_const, nsmul_eq_mul]; rfl
    rw [h2]
    have h3 : rc (T ρ) n * ind (3 * n ∈ Es 3) ≤
        2 * M * ind (3 * n ∈ Es 3) + 2 / M ^ 3 * (rc (T ρ) n - M) ^ 4 := by
      have hr0 := rc_nonneg (T ρ) n
      have hi0 := ind_nonneg (3 * n ∈ Es 3)
      have hi1 := ind_le_one (3 * n ∈ Es 3)
      rcases le_or_gt (rc (T ρ) n) (2 * M) with h | h
      · have : 0 ≤ 2 / M ^ 3 * (rc (T ρ) n - M) ^ 4 := by positivity
        nlinarith
      · set u := rc (T ρ) n - M with hu
        have hu1 : M ≤ u := by linarith
        have h4 : u ≤ 1 / M ^ 3 * u ^ 4 := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
          have : M ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hM.le hu1 3
          nlinarith
        have h5 : 2 / M ^ 3 * u ^ 4 = 2 * (1 / M ^ 3 * u ^ 4) := by ring
        have h6 : rc (T ρ) n * ind (3 * n ∈ Es 3) ≤ rc (T ρ) n := mul_le_of_le_one_right hr0 hi1
        have : 0 ≤ 2 * M * ind (3 * n ∈ Es 3) := by positivity
        linarith
    linarith
  rw [Win.E_add, Win.E_add, Win.E_add, Win.E_const_mul, Win.E_const_mul] at hpt
  have b1 := hmul W (hA.mono (by simp)) 3 (by norm_num)
    (by exact_mod_cast hexp W.lo (le_trans (by simp) hA.le_lo)) (Es 3)
  have b2 := h20 W J T x (hS.mono (by simp)) 3 (by simp)
  have b3 := hR.m4
  have b4 := h9 W (hA.mono (by simp)) (T ρ) hρ3
  have b5 := (h18 W J T x (hS.mono (by simp)) ρ hρ).1
  rw [div_le_iff₀ hM] at b5
  have b6 := (abs_le.mp (hfam W (hA.mono (by simp)) (T ρ)
    (fun s hs => ⟨by have := (hρ3 s hs).2.1; omega, (hρ3 s hs).2.2⟩) (fun z => ind (z ∈ G3))
    (fun _ => ind_nonneg _) fun _ => ind_le_one _)).2
  have b7 := (h21 W J T x (hS.mono (by simp))).2.2
  have hd := hS.dp_pos
  have hed := hS.edge_le_dp
  have hx0 := hS.x_nonneg
  have hedge := edge_pos hA
  have hJ2 : 1 / (J : ℝ) ^ 2 ≤ dp W J x := by unfold dp; linarith
  have hxd : x + 2 * W.edge ≤ 3 * dp W J x := by
    have : (0 : ℝ) ≤ 1 / (J : ℝ) ^ 2 := by positivity
    unfold dp; linarith
  set d := dp W J x with hddef
  -- assemble, dividing by `M`
  rw [div_le_iff₀ hM]
  have t1 : 2 * M * W.E (fun n => ind (3 * n ∈ Es 3)) ≤ 6 * (C20 + 1) * d * M := by
    push_cast at b1
    have : W.E (fun n => ind (3 * n ∈ Es 3)) ≤ 3 * (C20 + 1) * d := by nlinarith
    nlinarith
  have t2 : 2 / M ^ 3 * W.E (fun n => (rc (T ρ) n - M) ^ 4) ≤ 2 * |K| ^ 5 * d * M := by
    rw [abs_of_pos hK]
    calc 2 / M ^ 3 * W.E (fun n => (rc (T ρ) n - M) ^ 4) ≤ 2 / M ^ 3 * (K * (J : ℝ) ^ 2) := by
          gcongr
      _ = 2 * K * M * ((J : ℝ) ^ 2 / M ^ 4) := by field_simp
      _ ≤ 2 * K * M * (K ^ 4 * d) := by
          gcongr
          exact hratio.trans (by gcongr)
      _ = _ := by ring
  have t3 : W.E (fun n => ∑ s ∈ T ρ with s ∣ n, (f (9 * (n / s)) - f (9 * n - 1))) ≤
      (9 * 54 * 3 + 9) * d * M := by
    have h1 : 54 * (x + 2 * W.edge) * M ≤ 54 * 3 * d * M := by nlinarith
    have h2 : M * W.edge ≤ M * d := by gcongr
    linarith
  have t4 : W.E (fun n => ∑ s ∈ T ρ with s ∣ n, ind (n / s ∈ G3)) ≤ (C21 + 1) * d * M := by
    have h1 : M * W.E (fun z => ind (z ∈ G3)) ≤ M * (C21 * d) := by
      have : W.E (fun z => ind (z ∈ G3)) ≤ C21 * d := b7
      gcongr
    have h2 : M * W.edge ≤ M * d := by gcongr
    linarith
  have hdM : 0 ≤ d * M := by positivity
  linarith

/-- **Lemma 23**, the classes `n ≢ 2 mod 3`: `F(n) = F(n-1)` off a small set. -/
theorem L23_aux (K η : ℝ) (hη : 0 < η) : ∃ C > 0, ∃ N0 : ℝ, ∀ W J T x, Setup K η N0 W J T x →
    W.E (fun n => ind (n % 3 ≠ 2 ∧ F n ≠ F (n - 1))) ≤ C * dp W J x := by
  obtain ⟨N1, h18⟩ := L18 K η hη
  obtain ⟨C21, hC21, N3, h21⟩ := L21 K η hη
  obtain ⟨C22, hC22, N4, h22⟩ := L22 K η hη
  obtain ⟨N5, hfam⟩ := E_family_le η hη
  obtain ⟨N8, hsq⟩ := exp_sq_lt
  refine ⟨C21 + 1 + 16 * |K| ^ 5 + 2 * (54 * 3) + 2 * (C21 + 1) + 2 * C22, by positivity,
    max (max N1 N3) (max (max N4 N5) (max N8 (4 / η))), fun W J T x hS => ?_⟩
  have hA := hS.adm
  have hL := hA.len_pos hη
  have hR := hS.rig 53 (Or.inl rfl)
  have hM := hR.ms_pos hS.three_le
  have hK := hR.K_pos hS.three_le
  have hratio := hR.ratio hS.three_le
  have hsm := small_le_edge hη (hA.mono (N' := 4 / η) (by simp)) le_rfl
  set M := ms (T 53) with hMdef
  have hsqlt := hsq W.lo (le_trans (by simp) hA.le_lo)
  have hρ3 : ∀ s ∈ T 53, s ∈ A ∧ s % 3 = 2 ∧ (s : ℝ) ≤ Real.exp (Real.sqrt (Real.log W.lo)) :=
    fun s hs => ⟨(hR.mem s hs).1, by have := (hR.mem s hs).2.1; omega, (hR.mem s hs).2.2⟩
  have hpt : W.E (fun n => ind (n % 3 ≠ 2 ∧ F n ≠ F (n - 1))) ≤
      W.E (fun n => (ind (n - 1 ∈ G1) + 16 / M ^ 4 * (rc (T 53) n - M) ^ 4) +
        2 / M * ((∑ s ∈ T 53 with s ∣ n, (f (n / s) - f (n - 1)) +
          ∑ s ∈ T 53 with s ∣ n, ind (n / s ∈ G1)) + badCount (T 53) n)) := by
    refine Win.E_mono hL.le fun n hn => ?_
    have hn1 := one_le_of_mem_pts hA hn
    have hnlo := Win.lo_lt_of_mem_pts hA.lo_pos.le hn
    have hdef : ∀ s ∈ T 53, s ∣ n → 0 ≤ f (n / s) - f (n - 1) := fun s hs hsn => by
      have hmem := hρ3 s hs
      refine defect_nonneg hmem.1 hmem.2.1 hn1 hsn fun h => ?_
      have h2 : (n : ℝ) ≤ Real.exp (Real.sqrt (Real.log W.lo)) ^ 2 := by
        rw [← h]; push_cast; rw [sq]
        exact mul_le_mul hmem.2.2 hmem.2.2 (Nat.cast_nonneg _) (Real.exp_pos _).le
      linarith
    have hs1 : 0 ≤ ∑ s ∈ T 53 with s ∣ n, (f (n / s) - f (n - 1)) := sum_nonneg fun s hs => by
      rw [mem_filter] at hs; exact hdef s hs.1 hs.2
    have hs2 : 0 ≤ ∑ s ∈ T 53 with s ∣ n, ind (n / s ∈ G1) := sum_nonneg fun s _ => ind_nonneg _
    have hs3 : 0 ≤ badCount (T 53) n := sum_nonneg fun s _ => ind_nonneg _
    have hq : 0 ≤ 16 / M ^ 4 * (rc (T 53) n - M) ^ 4 := by positivity
    have hrest : 0 ≤ 2 / M * ((∑ s ∈ T 53 with s ∣ n, (f (n / s) - f (n - 1)) +
          ∑ s ∈ T 53 with s ∣ n, ind (n / s ∈ G1)) + badCount (T 53) n) := by positivity
    by_cases hP : n % 3 ≠ 2 ∧ F n ≠ F (n - 1)
    swap
    · rw [ind_false hP]; linarith [ind_nonneg (n - 1 ∈ G1)]
    rw [ind_true hP]
    by_cases hg : n - 1 ∈ G1
    · rw [ind_true hg]; linarith
    rcases lt_or_ge (rc (T 53) n) (M / 2) with hr | hr
    · have h1 : (M / 2) ^ 4 ≤ (rc (T 53) n - M) ^ 4 := by
        have : (rc (T 53) n - M) ^ 4 = (M - rc (T 53) n) ^ 4 := by ring
        rw [this]
        exact pow_le_pow_left₀ (by positivity) (by linarith) 4
      have h2 : 1 ≤ 16 / M ^ 4 * (rc (T 53) n - M) ^ 4 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith
      linarith [ind_nonneg (n - 1 ∈ G1)]
    · -- every divisor is bad
      have hn2 : 2 ≤ n := by
        have := hA.three_le
        have : (3 : ℝ) < n := by linarith
        exact_mod_cast (by linarith : (2 : ℝ) ≤ n)
      have hnU : n - 1 ∈ U := ⟨by omega, by omega⟩
      have hFn : F (n - 1) = f (n - 1) := by
        by_contra h; exact hg ⟨hnU, h⟩
      have h1 : rc (T 53) n ≤ (∑ s ∈ T 53 with s ∣ n, (f (n / s) - f (n - 1)) +
          ∑ s ∈ T 53 with s ∣ n, ind (n / s ∈ G1)) + badCount (T 53) n := by
        rw [rc_eq_sum']
        unfold badCount
        rw [← sum_add_distrib, ← sum_add_distrib]
        refine sum_le_sum fun s hs => ?_
        rw [mem_filter] at hs
        obtain ⟨hsT, hsn⟩ := hs
        have hd := hdef s hsT hsn
        by_cases c1 : n / s ∈ G1
        · rw [ind_true c1]; linarith [ind_nonneg (F n ≠ F (n / s))]
        by_cases c2 : F n ≠ F (n / s)
        · rw [ind_true c2]; linarith [ind_nonneg (n / s ∈ G1)]
        rw [ind_false c1, ind_false c2]
        rw [not_not] at c2
        obtain ⟨y, rfl⟩ := hsn
        have hsm3 := (hρ3 s hsT).2.1
        have hs0 : 0 < s := by omega
        have hy1 : 1 ≤ y := Nat.pos_of_mul_pos_left (show 0 < s * y by omega)
        rw [Nat.mul_div_cancel_left y hs0] at *
        have hyU : y ∈ U := (mem_U_iff_of_mod hsm3 hy1).mp hnU
        have hFy : F y = f y := by by_contra h; exact c1 ⟨hyU, h⟩
        have hne : f y ≠ f (s * y - 1) := fun h => hP.2 (by rw [c2, hFy, h, ← hFn])
        rcases f_eq_zero_or_one y with h | h <;> rcases f_eq_zero_or_one (s * y - 1) with h' | h' <;>
          rw [h, h'] at hne hd ⊢ <;> first | exact absurd rfl hne | linarith
      have h2 : 1 ≤ 2 / M * rc (T 53) n := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hM]; linarith
      have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 / M by positivity)
      linarith [ind_nonneg (n - 1 ∈ G1)]
  rw [Win.E_add, Win.E_add, Win.E_const_mul, Win.E_const_mul, Win.E_add, Win.E_add] at hpt
  have b1 := (abs_le.mp (E_shift_le hη hA 1 (fun n => ind (n - 1 ∈ G1)) 1 fun n => by
    rw [abs_of_nonneg (ind_nonneg _)]; exact ind_le_one _)).1
  simp only [Nat.add_sub_cancel] at b1
  have b1' : W.E (fun n => ind (n ∈ G1)) = W.mu G1 := rfl
  rw [b1'] at b1
  have b2 := h21 W J T x (hS.mono (by simp))
  have b3 := hR.m4
  have b5 := (h18 W J T x (hS.mono (by simp)) 53 (Or.inl rfl)).1
  rw [div_le_iff₀ hM] at b5
  have b6 := (abs_le.mp (hfam W (hA.mono (by simp)) (T 53)
    (fun s hs => ⟨by have := (hρ3 s hs).2.1; omega, (hρ3 s hs).2.2⟩) (fun z => ind (z ∈ G1))
    (fun _ => ind_nonneg _) fun _ => ind_le_one _)).2
  have b6' : W.E (fun z => ind (z ∈ G1)) = W.mu G1 := rfl
  rw [b6'] at b6
  have b7 := h22 W J T x (hS.mono (by simp)) 53 (Or.inl rfl)
  rw [div_le_iff₀ hM] at b7
  have hd := hS.dp_pos
  have hed := hS.edge_le_dp
  have hx0 := hS.x_nonneg
  have hedge := edge_pos hA
  have hJ2 : 1 / (J : ℝ) ^ 2 ≤ dp W J x := by unfold dp; linarith
  have hxd : x + 2 * W.edge ≤ 3 * dp W J x := by
    have : (0 : ℝ) ≤ 1 / (J : ℝ) ^ 2 := by positivity
    unfold dp; linarith
  set d := dp W J x with hddef
  have t1 : W.E (fun n => ind (n - 1 ∈ G1)) ≤ (C21 + 1) * d := by
    push_cast at b1
    linarith [b2.1]
  have t2 : 16 / M ^ 4 * W.E (fun n => (rc (T 53) n - M) ^ 4) ≤ 16 * |K| ^ 5 * d := by
    rw [abs_of_pos hK]
    calc 16 / M ^ 4 * W.E (fun n => (rc (T 53) n - M) ^ 4) ≤ 16 / M ^ 4 * (K * (J : ℝ) ^ 2) := by
          gcongr
      _ = 16 * K * ((J : ℝ) ^ 2 / M ^ 4) := by field_simp
      _ ≤ 16 * K * (K ^ 4 * d) := by
          gcongr
          exact hratio.trans (by gcongr)
      _ = _ := by ring
  have t3 : (W.E (fun n => ∑ s ∈ T 53 with s ∣ n, (f (n / s) - f (n - 1))) +
      W.E (fun n => ∑ s ∈ T 53 with s ∣ n, ind (n / s ∈ G1))) + W.E (badCount (T 53)) ≤
      (54 * 3 + (C21 + 1) + C22) * d * M := by
    have h1 : 54 * (x + 2 * W.edge) * M ≤ 54 * 3 * d * M := by nlinarith
    have h2 : M * W.edge ≤ M * d := by gcongr
    have h3 : M * W.mu G1 ≤ M * (C21 * d) := by gcongr; exact b2.1
    linarith
  have t4 : 2 / M * ((W.E (fun n => ∑ s ∈ T 53 with s ∣ n, (f (n / s) - f (n - 1))) +
      W.E (fun n => ∑ s ∈ T 53 with s ∣ n, ind (n / s ∈ G1))) + W.E (badCount (T 53))) ≤
      2 * (54 * 3 + (C21 + 1) + C22) * d := by
    calc _ ≤ 2 / M * ((54 * 3 + (C21 + 1) + C22) * d * M) := by gcongr
      _ = _ := by field_simp
  linarith

/-- **Lemma 23.** -/
theorem L23 (K η : ℝ) (hη : 0 < η) : ∃ C > 0, ∃ N0 : ℝ, ∀ W J T x, Setup K η N0 W J T x →
    W.D 1 ≤ C * dp W J x := by
  obtain ⟨Ca, hCa, N1, haux⟩ := L23_aux K η hη
  obtain ⟨C20, hC20, N2, h20⟩ := L20 K η hη
  obtain ⟨C21, hC21, N3, h21⟩ := L21 K η hη
  obtain ⟨N4, hmul⟩ := E_mul_le η hη
  obtain ⟨N5, hexp⟩ := const_le_exp 2
  refine ⟨Ca + 2 * (Ca + C21 + 3) + C21 * 3 + C20 + 5, by positivity,
    max (max N1 N2) (max (max N3 N4) (max N5 (4 / η))), fun W J T x hS => ?_⟩
  have hA := hS.adm
  have hL := hA.len_pos hη
  have hsm := small_le_edge hη (hA.mono (N' := 4 / η) (by simp)) le_rfl
  have ha := haux W J T x (hS.mono (by simp))
  have hG := h21 W J T x (hS.mono (by simp))
  have hE2 := h20 W J T x (hS.mono (by simp)) 2 (by simp)
  have hd := hS.dp_pos
  have hed := hS.edge_le_dp
  -- `D(1)` versus the set `F n ≠ F (n - 1)`
  set P : ℕ → Prop := fun n => F n ≠ F (n - 1) with hP
  set Q : ℕ → Prop := fun n => n % 3 ≠ 2 ∧ F n ≠ F (n - 1) with hQ
  have e1 : W.D 1 ≤ W.E (fun n => ind (P n)) + W.edge := by
    have := (abs_le.mp (E_shift_le hη hA 1 (fun n => ind (P n)) 1 fun n => by
      rw [abs_of_nonneg (ind_nonneg _)]; exact ind_le_one _)).2
    have h2 : W.E (fun n => ind (P (n + 1))) = W.D 1 := rfl
    beta_reduce at this
    rw [h2] at this
    push_cast at this
    linarith
  have e2 : W.E (fun n => ind (P n)) ≤ W.E (fun n => ((((ind (Q n) + ind (n - 1 ∈ G2)) +
      ind (Q (2 * n - 1))) + ind (2 * n - 1 ∈ G1)) + ind (n ∈ Es 2)) + ind (n ∈ G1)) := by
    refine Win.E_mono hL.le fun n hn => ?_
    have hn1 := one_le_of_mem_pts hA hn
    by_contra hcon
    rw [not_le] at hcon
    have i1 := ind_nonneg (Q n)
    have i2 := ind_nonneg (n - 1 ∈ G2)
    have i3 := ind_nonneg (Q (2 * n - 1))
    have i4 := ind_nonneg (2 * n - 1 ∈ G1)
    have i5 := ind_nonneg (n ∈ Es 2)
    have i6 := ind_nonneg (n ∈ G1)
    have hp1 := ind_le_one (P n)
    have hPn : P n := by
      rcases em (P n) with h | h
      · exact h
      · rw [ind_false h] at hcon; linarith
    have nt : ∀ p : Prop, ind p < 1 → ¬ p := fun p h hp => by rw [ind_true hp] at h; linarith
    have k1 := nt _ (show ind (Q n) < 1 by linarith)
    have k2 := nt _ (show ind (n - 1 ∈ G2) < 1 by linarith)
    have k3 := nt _ (show ind (Q (2 * n - 1)) < 1 by linarith)
    have k4 := nt _ (show ind (2 * n - 1 ∈ G1) < 1 by linarith)
    have k5 := nt _ (show ind (n ∈ Es 2) < 1 by linarith)
    have k6 := nt _ (show ind (n ∈ G1) < 1 by linarith)
    have hn3 : n % 3 = 2 := by
      by_contra h; exact k1 ⟨h, hPn⟩
    have hnU : n ∈ U := ⟨hn1, by omega⟩
    have hmU : 2 * n - 1 ∈ U := ⟨by omega, by omega⟩
    have f1 : F (2 * (n - 1)) = F (n - 1) := by by_contra h; exact k2 h
    have f2 : F (2 * n - 1) = F (2 * n - 1 - 1) := by by_contra h; exact k3 ⟨by omega, h⟩
    have f3 : F (2 * n - 1) = f (2 * n - 1) := by by_contra h; exact k4 ⟨hmU, h⟩
    have f4 : f n = f (2 * n - 1) := by by_contra h; exact k5 ⟨hnU, h⟩
    have f5 : F n = f n := by by_contra h; exact k6 ⟨hnU, h⟩
    refine hPn ?_
    rw [f5, f4, ← f3, f2, ← f1, show 2 * n - 1 - 1 = 2 * (n - 1) by omega]
  rw [Win.E_add, Win.E_add, Win.E_add, Win.E_add, Win.E_add] at e2
  -- the two dilated terms
  have dil : ∀ R : ℕ → Prop, W.E (fun n => ind (R (2 * n - 1))) ≤ 2 * (W.E (fun n => ind (R n)) + 2 * W.edge) := by
    intro R
    have h1 := hmul W (hA.mono (by simp)) 2 (by norm_num)
      (by exact_mod_cast hexp W.lo (le_trans (by simp) hA.le_lo)) (fun n => ind (R (n - 1)))
      (fun _ => ind_nonneg _) fun _ => ind_le_one _
    have h2 := (abs_le.mp (E_shift_le hη hA 1 (fun n => ind (R (n - 1))) 1 fun n => by
      rw [abs_of_nonneg (ind_nonneg _)]; exact ind_le_one _)).1
    simp only [Nat.add_sub_cancel] at h2
    push_cast at h1 h2
    linarith
  have d1 := dil Q
  have d2 := dil fun n => n ∈ G1
  have s1 : W.E (fun n => ind (n - 1 ∈ G2)) ≤ W.mu G2 + W.edge := by
    have h2 := (abs_le.mp (E_shift_le hη hA 1 (fun n => ind (n - 1 ∈ G2)) 1 fun n => by
      rw [abs_of_nonneg (ind_nonneg _)]; exact ind_le_one _)).1
    simp only [Nat.add_sub_cancel] at h2
    have h3 : W.E (fun n => ind (n ∈ G2)) = W.mu G2 := rfl
    rw [h3] at h2
    push_cast at h2
    linarith
  have m1 : W.E (fun n => ind (n ∈ G1)) = W.mu G1 := rfl
  have m2 : W.E (fun n => ind (n ∈ Es 2)) = W.mu (Es 2) := rfl
  have m3 : W.E (fun n => ind (Q n)) ≤ Ca * dp W J x := ha
  rw [m1] at d2 e2
  rw [m2] at e2
  have hCd : 0 ≤ C21 * dp W J x := by positivity
  linarith [hG.1, hG.2.1]

/-- Shifts by `2h`, `h ≤ lo^0.01`, cost at most `edge`. -/
theorem shift_le_edge (η : ℝ) (hη : 0 < η) : ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → ∀ h : ℕ,
    (h : ℝ) ≤ W.lo ^ (0.01 : ℝ) → 2 * h * (4 / (W.lo * W.len)) ≤ W.edge := by
  have ev := (tendsto_rpow_atTop (show (0 : ℝ) < 0.98 by norm_num)).eventually_ge_atTop (800 / η)
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp ev
  refine ⟨N0, fun W hW h hle => ?_⟩
  have h1 := hN0 W.lo hW.le_lo
  have hlo := hW.lo_pos
  have hl := hW.one_lt_log
  have hL := hW.len_pos hη
  have hlen := hW.le_len
  have hlog : Real.log W.lo ≤ 100 * W.lo ^ (0.01 : ℝ) := by
    have := Real.log_le_rpow_div hlo.le (show (0 : ℝ) < 0.01 by norm_num)
    have e : W.lo ^ (0.01 : ℝ) / 0.01 = 100 * W.lo ^ (0.01 : ℝ) := by norm_num; ring
    linarith
  have hedge : 1 / Real.log W.lo ≤ W.edge := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hl.le (by norm_num)
  refine le_trans ?_ hedge
  have e98 : W.lo = W.lo ^ (0.98 : ℝ) * (W.lo ^ (0.01 : ℝ) * W.lo ^ (0.01 : ℝ)) := by
    rw [← Real.rpow_add hlo, ← Real.rpow_add hlo]; norm_num
  set u := W.lo ^ (0.01 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hlo _
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by linarith), one_mul]
  have h2 : 800 ≤ W.lo ^ (0.98 : ℝ) * η := by rwa [div_le_iff₀ hη] at h1
  have h3 : 800 * (u * u) ≤ W.lo * η := by
    calc 800 * (u * u) ≤ W.lo ^ (0.98 : ℝ) * η * (u * u) := by gcongr
      _ = W.lo ^ (0.98 : ℝ) * (u * u) * η := by ring
      _ = W.lo * η := by rw [← e98]
  have h4 : W.lo * η ≤ W.lo * W.len := by
    gcongr
    nlinarith
  calc 2 * (h : ℝ) * 4 * Real.log W.lo ≤ 2 * u * 4 * (100 * u) := by gcongr
    _ = 800 * (u * u) := by ring
    _ ≤ _ := h3.trans h4

/-- **Lemma 24**, doubling step. -/
theorem L24_double (K η : ℝ) (hη : 0 < η) : ∃ C > 0, ∃ N0 : ℝ, ∀ W J T x, Setup K η N0 W J T x →
    ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ W.lo ^ (0.01 : ℝ) → W.D (2 * h) ≤ W.D h + C * dp W J x := by
  obtain ⟨C23, hC23, N1, h23⟩ := L23 K η hη
  obtain ⟨C21, hC21, N2, h21⟩ := L21 K η hη
  obtain ⟨N3, hdiv⟩ := E_div_le η hη
  obtain ⟨N4, hexp⟩ := const_le_exp 2
  obtain ⟨N5, hshift⟩ := shift_le_edge η hη
  refine ⟨2 * C21 + 2 * C23 + 20, by positivity,
    max (max (max N1 N2) (max N3 N4)) (max N5 (4 / η)), fun W J T x hS h hh hle => ?_⟩
  have hA := hS.adm
  have hL := hA.len_pos hη
  have hedge := edge_pos hA
  have hsm := small_le_edge hη (hA.mono (N' := 4 / η) (by simp)) le_rfl
  have hshh := hshift W (hA.mono (by simp)) h hle
  have hD1 := h23 W J T x (hS.mono (by simp))
  have hG2 := (h21 W J T x (hS.mono (by simp))).2.1
  have hed := hS.edge_le_dp
  have hd := hS.dp_pos
  set K1 : ℕ → ℝ := fun m => ind (m ∈ G2) with hK1
  set K2' : ℕ → ℝ := fun m => ind (m + h ∈ G2) with hK2
  set K3 : ℕ → ℝ := fun m => ind (F (m + h) ≠ F m) with hK3
  set ev : (ℕ → ℝ) → ℕ → ℝ := fun G n => if 2 ∣ n then G (n / 2) else 0 with hev
  -- dilation by 2 for each piece
  have dil : ∀ G : ℕ → ℝ, (∀ n, 0 ≤ G n) → (∀ n, G n ≤ 1) → W.E (ev G) ≤ (W.E G + W.edge) / 2 := by
    intro G h0 h1
    have e1 := L17_dilate W hA.lo_pos.le hA.lo_lt.le (s := 2) (by norm_num) G
    have e2 := (abs_le.mp (hdiv W (hA.mono (by simp)) 2 (by norm_num)
      (hexp W.lo (le_trans (by simp) hA.le_lo)) G h0 h1)).2
    have e3 : W.E (ev G) = (W.div 2).E G / 2 := by
      unfold Win.E
      rw [Win.len_div (by norm_num)]
      simp only [hev]
      rw [e1]
      push_cast
      ring
    rw [e3]; linarith
  -- pointwise
  set Kall : ℕ → ℝ := fun n => (ev K1 n + ev K2' n) + ev K3 n with hKall
  have hKall0 : ∀ n, 0 ≤ Kall n := fun n => by
    simp only [hKall, hev, hK1, hK2, hK3]
    split_ifs
    · have := ind_nonneg (n / 2 ∈ G2)
      have := ind_nonneg (n / 2 + h ∈ G2)
      have := ind_nonneg (F (n / 2 + h) ≠ F (n / 2))
      linarith
    · norm_num
  have hKall3 : ∀ n, Kall n ≤ 3 := fun n => by
    simp only [hKall, hev, hK1, hK2, hK3]
    split_ifs
    · have := ind_le_one (n / 2 ∈ G2)
      have := ind_le_one (n / 2 + h ∈ G2)
      have := ind_le_one (F (n / 2 + h) ≠ F (n / 2))
      linarith
    · norm_num
  have heven : ∀ n, 2 ∣ n → ind (F (n + 2 * h) ≠ F n) ≤ Kall n := by
    rintro n ⟨m, rfl⟩
    simp only [hKall, hev, hK1, hK2, hK3, dvd_mul_right, if_true,
      Nat.mul_div_cancel_left m (show 0 < 2 by norm_num)]
    by_cases c1 : m ∈ G2
    · rw [ind_true c1]
      linarith [ind_le_one (F (2 * m + 2 * h) ≠ F (2 * m)), ind_nonneg (m + h ∈ G2),
        ind_nonneg (F (m + h) ≠ F m)]
    by_cases c2 : m + h ∈ G2
    · rw [ind_true c2]
      linarith [ind_le_one (F (2 * m + 2 * h) ≠ F (2 * m)), ind_nonneg (m ∈ G2),
        ind_nonneg (F (m + h) ≠ F m)]
    have e1 : F (2 * m) = F m := by by_contra h; exact c1 h
    have e2 : F (2 * (m + h)) = F (m + h) := by by_contra h; exact c2 h
    rw [show 2 * m + 2 * h = 2 * (m + h) by ring, e1, e2]
    linarith [ind_nonneg (m ∈ G2), ind_nonneg (m + h ∈ G2)]
  set P : ℕ → ℝ := fun n => ind (F (n + 1) ≠ F n) with hP
  have hpt : W.D (2 * h) ≤ W.E (fun n => ((Kall n + Kall (n - 1)) + ind (F n ≠ F (n - 1))) +
      P (n + (2 * h - 1))) := by
    refine Win.E_mono hL.le fun n hn => ?_
    have hn1 := one_le_of_mem_pts hA hn
    have p0 := hKall0 n
    have p1 := hKall0 (n - 1)
    have p2 := ind_nonneg (F n ≠ F (n - 1))
    have p3 : 0 ≤ P (n + (2 * h - 1)) := ind_nonneg _
    by_cases h2 : 2 ∣ n
    · linarith [heven n h2]
    · have h2' : 2 ∣ n - 1 := by omega
      by_cases c1 : F n ≠ F (n - 1)
      · rw [ind_true c1]; linarith [ind_le_one (F (n + 2 * h) ≠ F n)]
      by_cases c2 : F (n + (2 * h - 1) + 1) ≠ F (n + (2 * h - 1))
      · have : P (n + (2 * h - 1)) = 1 := ind_true c2
        rw [this]; linarith [ind_le_one (F (n + 2 * h) ≠ F n)]
      rw [not_not] at c1 c2
      have e1 : n + (2 * h - 1) + 1 = n + 2 * h := by omega
      have e2 : n + (2 * h - 1) = n - 1 + 2 * h := by omega
      rw [e1, e2] at c2
      have e3 : ind (F (n + 2 * h) ≠ F n) = ind (F (n - 1 + 2 * h) ≠ F (n - 1)) := by rw [c2, c1]
      rw [e3]
      linarith [heven (n - 1) h2']
  rw [Win.E_add, Win.E_add, Win.E_add] at hpt
  -- shifts
  have s1 : W.E (fun n => Kall (n - 1)) ≤ W.E Kall + 3 * W.edge := by
    have := (abs_le.mp (E_shift_le hη hA 1 (fun n => Kall (n - 1)) 3 fun n => by
      rw [abs_of_nonneg (hKall0 _)]; exact hKall3 _)).1
    simp only [Nat.add_sub_cancel] at this
    push_cast at this
    linarith
  have s2 : W.E (fun n => ind (F n ≠ F (n - 1))) ≤ W.D 1 + W.edge := by
    have := (abs_le.mp (E_shift_le hη hA 1 (fun n => ind (F n ≠ F (n - 1))) 1 fun n => by
      rw [abs_of_nonneg (ind_nonneg _)]; exact ind_le_one _)).1
    simp only [Nat.add_sub_cancel] at this
    have h2 : W.E (fun n => ind (F (n + 1) ≠ F n)) = W.D 1 := rfl
    rw [h2] at this
    push_cast at this
    linarith
  have hfrac : 0 ≤ 4 / (W.lo * W.len) := by have := hA.lo_pos; positivity
  have s3 : W.E (fun n => P (n + (2 * h - 1))) ≤ W.D 1 + W.edge := by
    have := (abs_le.mp (E_shift_le hη hA (2 * h - 1) P 1 fun n => by
      rw [abs_of_nonneg (ind_nonneg _)]; exact ind_le_one _)).2
    have h2 : W.E P = W.D 1 := rfl
    rw [h2] at this
    have h3 : ((2 * h - 1 : ℕ) : ℝ) ≤ 2 * h := by exact_mod_cast Nat.sub_le _ _
    have h4 : ((2 * h - 1 : ℕ) : ℝ) * 1 * (4 / (W.lo * W.len)) ≤ 2 * h * (4 / (W.lo * W.len)) := by
      rw [mul_one]; gcongr
    linarith
  have s4 : W.E (fun n => ind (n + h ∈ G2)) ≤ W.mu G2 + W.edge := by
    have := (abs_le.mp (E_shift_le hη hA h (fun n => ind (n ∈ G2)) 1 fun n => by
      rw [abs_of_nonneg (ind_nonneg _)]; exact ind_le_one _)).2
    have h2 : W.E (fun n => ind (n ∈ G2)) = W.mu G2 := rfl
    rw [h2] at this
    have h4 : (h : ℝ) * 1 * (4 / (W.lo * W.len)) ≤ 2 * h * (4 / (W.lo * W.len)) := by
      rw [mul_one]
      have : (0 : ℝ) ≤ h := Nat.cast_nonneg _
      gcongr
      linarith
    linarith
  have hE : W.E Kall = W.E (ev K1) + W.E (ev K2') + W.E (ev K3) := by
    simp only [hKall]; rw [Win.E_add, Win.E_add]
  have d1 := dil K1 (fun _ => ind_nonneg _) fun _ => ind_le_one _
  have d2 := dil K2' (fun _ => ind_nonneg _) fun _ => ind_le_one _
  have d3 := dil K3 (fun _ => ind_nonneg _) fun _ => ind_le_one _
  have r1 : W.E K1 = W.mu G2 := rfl
  have r3 : W.E K3 = W.D h := rfl
  have r2 : W.E K2' ≤ W.mu G2 + W.edge := s4
  have r4 : W.E (fun n => Kall n) = W.E Kall := rfl
  rw [r1] at d1
  rw [r3] at d3
  rw [r4] at hpt
  linarith

end E424
end

section
/-
# Section 5: auxiliary lemmas for L25 and Proposition D (iii)

Weighted Hölder (4/3, 4), the shift argument of Lemma 25 for one divisor family, and asymptotics.
-/

open Finset Filter

namespace E424

/-- Hölder with exponents 4/3 and 4 for the window average, first factor with values in `[0,1]`. -/
theorem E_holder {W : Win} (hL : 0 < W.len) {g h : ℕ → ℝ} {y V : ℝ} (hg : ∀ n, 0 ≤ g n)
    (hg1 : ∀ n, g n ≤ 1) (hy : W.E g ≤ y) (hV : W.E (fun n => h n ^ 4) ≤ V) :
    W.E (fun n => g n * |h n|) ≤ y ^ (3 / 4 : ℝ) * V ^ (1 / 4 : ℝ) := by
  have hw : ∀ n, 0 ≤ g n / n / W.len := fun n => by have := hg n; positivity
  have key := Real.inner_le_weight_mul_Lp_of_nonneg W.pts (p := 4) (by norm_num)
    (fun n => g n / n / W.len) (fun n => |h n|) hw (fun n => abs_nonneg _)
  have e1 : W.E (fun n => g n * |h n|) = ∑ n ∈ W.pts, g n / n / W.len * |h n| := by
    unfold Win.E Win.sum; rw [sum_div]; exact sum_congr rfl fun n _ => by ring
  have e2 : W.E g = ∑ n ∈ W.pts, g n / n / W.len := by
    unfold Win.E Win.sum; rw [sum_div]
  have e3 : ∑ n ∈ W.pts, g n / n / W.len * |h n| ^ (4 : ℝ) ≤ V := by
    refine le_trans ?_ hV
    unfold Win.E Win.sum; rw [sum_div]
    refine sum_le_sum fun n _ => ?_
    have h4 : |h n| ^ (4 : ℝ) = h n ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact (by decide : Even 4).pow_abs _
    rw [h4]
    have : g n / n / W.len * h n ^ 4 = g n * (h n ^ 4 / n / W.len) := by ring
    rw [this]
    have h0 : 0 ≤ h n ^ 4 / n / W.len := by positivity
    exact mul_le_of_le_one_left h0 (hg1 n)
  have h3 : 0 ≤ ∑ n ∈ W.pts, g n / n / W.len * |h n| ^ (4 : ℝ) :=
    sum_nonneg fun n _ => mul_nonneg (hw n) (by positivity)
  rw [e1]
  refine key.trans ?_
  rw [← e2, show (1 - (4 : ℝ)⁻¹) = 3 / 4 by norm_num, show (4 : ℝ)⁻¹ = 1 / 4 by norm_num]
  have hE0 : 0 ≤ W.E g := by rw [e2]; exact sum_nonneg fun n _ => hw n
  have hy0 := hE0.trans hy
  exact mul_le_mul (Real.rpow_le_rpow hE0 hy (by norm_num))
    (Real.rpow_le_rpow h3 e3 (by norm_num)) (by positivity) (by positivity)

theorem rpow34_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (3 / 4 : ℝ) ≤ a ^ (3 / 4 : ℝ) + b ^ (3 / 4 : ℝ) := by
  lift a to NNReal using ha
  lift b to NNReal using hb
  exact_mod_cast NNReal.rpow_add_le_add_rpow a b (by norm_num) (by norm_num)

theorem abs_E_le {W : Win} (hL : 0 < W.len) {g h : ℕ → ℝ} (hgh : ∀ n ∈ W.pts, |g n| ≤ h n) :
    |W.E g| ≤ W.E h := by
  unfold Win.E
  rw [abs_div, abs_of_pos hL]
  exact div_le_div_of_nonneg_right (Win.abs_sum_le.trans (Win.sum_mono hgh)) hL.le

theorem rc_le_card (T : Finset ℕ) (n : ℕ) : rc T n ≤ T.card := by
  unfold rc; exact_mod_cast card_filter_le _ _

/-- The shift argument of Lemma 25 for a divisor family `T` and a 54-periodic weight `c`. -/
theorem shift_core {η N0 : ℝ} (hη : 0 < η) {W : Win} (hW : W.Adm η N0) (T : Finset ℕ) {H : ℕ}
    (hH : 1 ≤ H) (c : ℕ → ℝ) (hc0 : ∀ n, 0 ≤ c n) (hc1 : ∀ n, c n ≤ 1)
    (hcp : ∀ n i, c (n + 54 * i) = c n) {y V v e t : ℝ} (ht : 0 < t)
    (he : e = 4 / (W.lo * W.len)) (hD : ∀ i ∈ Icc 1 H, W.D (54 * i) ≤ y) (hG : W.mu G1 ≤ y)
    (h4 : W.E (fun n => (rc T n - ms T) ^ 4) ≤ V)
    (h2 : W.E (fun n => ((∑ i ∈ Icc 1 H, rc T (n + 54 * i)) / H - ms T) ^ 2) ≤ v) :
    |W.E fun n => c n * f (n - 1) * (ms T - rc T n)| ≤
      2 * ((y + e) ^ (3 / 4 : ℝ) * (V + 54 * H * (ms T + T.card) ^ 4 * e) ^ (1 / 4 : ℝ)) +
        54 * H * (ms T + T.card) * e + (t * v + (1 + e) / t) := by
  have hL := hW.len_pos hη
  have hlo := hW.lo_pos
  have he0 : 0 < e := by rw [he]; positivity
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  set M := ms T with hM
  set b : ℝ := M + T.card with hb
  have hM0 : 0 ≤ M := ms_nonneg T
  have hb0 : 0 ≤ b := by positivity
  have hu : ∀ n, |M - rc T n| ≤ b := fun n => by
    have h1 := rc_nonneg T n
    have h2 := rc_le_card T n
    rw [abs_le]; constructor <;> linarith
  set p : ℕ → ℝ := fun n => c n * ind (n % 3 ≠ 2) with hp
  have hp0 : ∀ n, 0 ≤ p n := fun n => mul_nonneg (hc0 n) (ind_nonneg _)
  have hp1 : ∀ n, p n ≤ 1 := fun n => mul_le_one₀ (hc1 n) (ind_nonneg _) (ind_le_one _)
  have hpp : ∀ n i, p (n + 54 * i) = p n := fun n i => by
    simp only [hp, hcp]; congr 2; rw [show (n + 54 * i) % 3 = n % 3 by omega]
  have hV : 0 ≤ V := (Win.E_nonneg hL.le fun _ _ => by positivity).trans h4
  have hVe : V ≤ V + 54 * H * b ^ 4 * e := by
    have : 0 ≤ 54 * H * b ^ 4 * e := by positivity
    linarith
  -- step 1: `f(n-1)` to `F(n-1)`
  set X := W.E fun n => p n * F (n - 1) * (M - rc T n) with hX
  set Q := (y + e) ^ (3 / 4 : ℝ) * (V + 54 * H * b ^ 4 * e) ^ (1 / 4 : ℝ) with hQ
  have s1 : |W.E (fun n => c n * f (n - 1) * (M - rc T n)) - X| ≤ Q := by
    rw [hX, ← Win.E_sub]
    have hg : W.E (fun n => ind (n - 1 ∈ G1)) ≤ y + e := by
      have := (abs_le.mp (E_shift_le hη hW 1 (fun n => ind (n - 1 ∈ G1)) 1 fun n => by
        rw [abs_of_nonneg (ind_nonneg _)]; exact ind_le_one _)).1
      simp only [Nat.add_sub_cancel, Nat.cast_one, one_mul, ← he] at this
      have h' : W.E (fun n => ind (n ∈ G1)) ≤ y := hG
      linarith
    refine le_trans (abs_E_le hL (h := fun n => ind (n - 1 ∈ G1) * |M - rc T n|) ?_)
      (E_holder hL (fun _ => ind_nonneg _) (fun _ => ind_le_one _) hg ?_)
    · intro n hn
      have hn3 : 2 ≤ n := by
        have h1 := Win.lo_lt_of_mem_pts hlo.le hn
        have h2 : (2 : ℝ) < n := by linarith [hW.three_le]
        exact_mod_cast h2.le
      rw [← sub_mul, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      simp only [hp]
      by_cases h3 : n % 3 = 2
      · rw [ind_false (p := n % 3 ≠ 2) (by simpa using h3),
          f_eq_zero_of_not_U (n := n - 1) (fun h => h.2 (by omega))]
        simpa using ind_nonneg _
      · rw [ind_true h3, mul_one, ← mul_sub, abs_mul, abs_of_nonneg (hc0 n)]
        by_cases hG1 : n - 1 ∈ G1
        · rw [ind_true hG1]
          have hab : |f (n - 1) - F (n - 1)| ≤ 1 := by
            rw [abs_le]
            constructor <;> linarith [f_nonneg (n - 1), f_le_one (n - 1), F_nonneg (n - 1), F_le_one (n - 1)]
          exact mul_le_one₀ (hc1 n) (abs_nonneg _) hab
        · have : F (n - 1) = f (n - 1) := by
            by_contra h
            exact hG1 ⟨⟨by omega, by omega⟩, h⟩
          rw [this, sub_self, abs_zero, mul_zero]; exact ind_nonneg _
    · refine le_trans (le_of_eq ?_) (h4.trans hVe)
      congr 1; funext n; ring
  -- step 2: shift by `54 i`
  set q : ℕ → ℝ := fun i => W.E fun n => p n * F (n - 1) * (M - rc T (n + 54 * i)) with hq
  have s2 : ∀ i ∈ Icc 1 H, |X - q i| ≤ 54 * H * b * e + Q := by
    intro i hi
    have hiH : (i : ℝ) ≤ H := by exact_mod_cast (mem_Icc.mp hi).2
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have a1 := E_shift_le hη hW (54 * i) (fun n => p n * F (n - 1) * (M - rc T n)) b fun n => by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (hp0 n) (F_nonneg _))]
      refine le_trans (mul_le_of_le_one_left (abs_nonneg _) ?_) (hu n)
      exact mul_le_one₀ (hp1 n) (F_nonneg _) (F_le_one _)
    rw [← he] at a1
    have a2 : ((54 * i : ℕ) : ℝ) * b * e ≤ 54 * H * b * e := by
      push_cast; gcongr
    have a3 : |W.E (fun n => p (n + 54 * i) * F (n + 54 * i - 1) * (M - rc T (n + 54 * i))) - q i| ≤ Q := by
      rw [hq, ← Win.E_sub]
      have hg : W.E (fun n => ind (F (n - 1 + 54 * i) ≠ F (n - 1))) ≤ y + e := by
        have := (abs_le.mp (E_shift_le hη hW 1 (fun n => ind (F (n - 1 + 54 * i) ≠ F (n - 1))) 1
          fun n => by rw [abs_of_nonneg (ind_nonneg _)]; exact ind_le_one _)).1
        simp only [Nat.add_sub_cancel, Nat.cast_one, one_mul, ← he] at this
        have h' : W.E (fun n => ind (F (n + 54 * i) ≠ F n)) ≤ y := hD i hi
        linarith
      refine le_trans (abs_E_le hL
        (h := fun n => ind (F (n - 1 + 54 * i) ≠ F (n - 1)) * |M - rc T (n + 54 * i)|) ?_)
        (E_holder hL (fun _ => ind_nonneg _) (fun _ => ind_le_one _) hg ?_)
      · intro n hn
        have hn1 := one_le_of_mem_pts hW hn
        rw [hpp, ← sub_mul, abs_mul, ← mul_sub, abs_mul, abs_of_nonneg (hp0 n),
          show n + 54 * i - 1 = n - 1 + 54 * i by omega]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        refine le_trans (mul_le_of_le_one_left (abs_nonneg _) (hp1 n)) ?_
        by_cases h : F (n - 1 + 54 * i) = F (n - 1)
        · rw [h, sub_self, abs_zero]; exact ind_nonneg _
        · rw [ind_true h, abs_le]
          constructor <;> linarith [F_nonneg (n - 1), F_le_one (n - 1), F_nonneg (n - 1 + 54 * i),
            F_le_one (n - 1 + 54 * i)]
      · have a4 := (abs_le.mp (E_shift_le hη hW (54 * i) (fun n => (M - rc T n) ^ 4) (b ^ 4) fun n => by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hu n) 4)).2
        rw [← he] at a4
        have a5 : ((54 * i : ℕ) : ℝ) * b ^ 4 * e ≤ 54 * H * b ^ 4 * e := by
          push_cast; gcongr
        have a6 : W.E (fun n => (M - rc T n) ^ 4) ≤ V := by
          refine le_trans (le_of_eq ?_) h4
          congr 1; funext n; ring
        linarith
    rw [abs_le] at a1 a3 ⊢
    constructor <;> linarith [a1.1, a1.2, a3.1, a3.2]
  -- step 3: average over `i`
  have s3 : |X - (∑ i ∈ Icc 1 H, q i) / H| ≤ 54 * H * b * e + Q := by
    have e1 : X - (∑ i ∈ Icc 1 H, q i) / H = (∑ i ∈ Icc 1 H, (X - q i)) / H := by
      rw [sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      field_simp
    rw [e1, abs_div, abs_of_pos hH0, div_le_iff₀ hH0]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum s2).trans (le_of_eq ?_))
    rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
  have s4 : |(∑ i ∈ Icc 1 H, q i) / H| ≤ t * v + (1 + e) / t := by
    have e1 : (∑ i ∈ Icc 1 H, q i) / H =
        W.E fun n => p n * F (n - 1) * (M - (∑ i ∈ Icc 1 H, rc T (n + 54 * i)) / H) := by
      have e2 : ∑ i ∈ Icc 1 H, q i =
          W.E fun n => ∑ i ∈ Icc 1 H, p n * F (n - 1) * (M - rc T (n + 54 * i)) := by
        simp only [hq]; unfold Win.E; rw [Win.sum_finset_sum, sum_div]
      rw [e2, div_eq_inv_mul, ← Win.E_const_mul]
      congr 1; funext n
      rw [← mul_sum, sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      field_simp
    rw [e1]
    refine (abs_E_le hL (h := fun n =>
      t * ((∑ i ∈ Icc 1 H, rc T (n + 54 * i)) / H - M) ^ 2 + 1 / t * 1) fun n _ => ?_).trans ?_
    · rw [abs_mul, abs_of_nonneg (mul_nonneg (hp0 n) (F_nonneg _))]
      refine le_trans (mul_le_of_le_one_left (abs_nonneg _)
        (mul_le_one₀ (hp1 n) (F_nonneg _) (F_le_one _))) ?_
      rw [abs_sub_comm]
      set z := (∑ i ∈ Icc 1 H, rc T (n + 54 * i)) / (H : ℝ) - M with hz
      rw [← sq_abs z, mul_one]
      have hz0 := abs_nonneg z
      have : t * (t * |z| ^ 2 + 1 / t - |z|) = (t * |z| - 1) ^ 2 + t * |z| := by
        field_simp; ring
      have h3 : 0 ≤ t * (t * |z| ^ 2 + 1 / t - |z|) := by rw [this]; positivity
      linarith [nonneg_of_mul_nonneg_right h3 ht]
    · rw [Win.E_add, Win.E_const_mul, Win.E_const_mul]
      have h1 : W.E (fun _ => (1 : ℝ)) ≤ 1 + e := by
        refine (E_le_const hη hW (c := 1) zero_le_one fun _ _ => le_rfl).trans ?_
        rw [one_mul, he, mul_comm W.len]
        gcongr; norm_num
      have : 1 / t * W.E (fun _ => (1 : ℝ)) ≤ (1 + e) / t := by
        rw [one_div, inv_mul_eq_div]; gcongr
      gcongr
  rw [abs_le] at s1 s3 s4 ⊢
  constructor <;> linarith [s1.1, s1.2, s3.1, s3.2, s4.1, s4.2]

/-- Powers of `log lo` are small against `lo^0.01`. -/
theorem log_pow_small (a : ℝ) (k : ℕ) : ∃ N0 : ℝ, ∀ lo ≥ N0, 1 ≤ lo →
    a * Real.log lo ^ k * lo ^ (-(0.01 : ℝ)) ≤ 1 := by
  have h := isLittleO_log_rpow_rpow_atTop (k : ℝ) (show (0 : ℝ) < 0.01 by norm_num)
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (h.bound (show 0 < 1 / (|a| + 1) by positivity))
  refine ⟨N0, fun lo hlo h1 => ?_⟩
  have hb := hN0 lo hlo
  have hl : 0 ≤ Real.log lo := Real.log_nonneg h1
  have hlo0 : 0 < lo := by linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Real.rpow_natCast] at hb
  rw [Real.rpow_neg hlo0.le, ← div_eq_mul_inv, div_le_one (by positivity)]
  have hk : 0 ≤ Real.log lo ^ k := by positivity
  calc a * Real.log lo ^ k ≤ (|a| + 1) * (1 / (|a| + 1) * lo ^ (0.01 : ℝ)) := by
        refine mul_le_mul (by linarith [le_abs_self a]) hb hk (by positivity)
    _ = _ := by field_simp

/-- All error terms with the factor `4 / (lo len)` are tiny. -/
theorem tiny_le (η : ℝ) (hη : 0 < η) (a : ℝ) (k : ℕ) : ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 →
    a * Real.log W.lo ^ k * Real.exp (Real.sqrt (Real.log W.lo)) ^ 4 * (4 / (W.lo * W.len)) ≤
      W.lo ^ (-(0.01 : ℝ)) := by
  obtain ⟨N1, h1⟩ := log_pow_small (|a| * (4 / η)) k
  refine ⟨max N1 (Real.exp 256), fun W hW => ?_⟩
  have hlo := hW.lo_pos
  have hl := hW.one_lt_log
  have hL := hW.len_pos hη
  have hs := h1 W.lo ((le_max_left _ _).trans hW.le_lo) (by linarith [hW.three_le])
  have hl2 : 256 ≤ Real.log W.lo := by
    rw [Real.le_log_iff_exp_le hlo]; exact (le_max_right _ _).trans hW.le_lo
  set l := Real.log W.lo with hldef
  have e1 : Real.exp (Real.sqrt l) ^ 4 ≤ W.lo ^ (1 / 4 : ℝ) := by
    rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hlo, ← hldef, Real.exp_le_exp]
    have h16 : 16 ≤ Real.sqrt l := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have := Real.sq_sqrt (show 0 ≤ l by linarith)
    push_cast; nlinarith
  have e2 : 4 / (W.lo * W.len) ≤ 4 / η * W.lo ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_div]
    have : η ≤ W.len := by have := hW.le_len; nlinarith
    rw [mul_comm η]
    gcongr
  have hlk : 0 ≤ l ^ k := by positivity
  calc a * l ^ k * Real.exp (Real.sqrt l) ^ 4 * (4 / (W.lo * W.len))
      ≤ |a| * l ^ k * W.lo ^ (1 / 4 : ℝ) * (4 / η * W.lo ^ (-1 : ℝ)) := by
        gcongr; exact le_abs_self a
    _ = (|a| * (4 / η) * l ^ k * W.lo ^ (-(0.01 : ℝ))) * W.lo ^ (-0.74 : ℝ) := by
        have : W.lo ^ (1 / 4 : ℝ) * W.lo ^ (-1 : ℝ) = W.lo ^ (-(0.01 : ℝ)) * W.lo ^ (-0.74 : ℝ) := by
          rw [← Real.rpow_add hlo, ← Real.rpow_add hlo]; norm_num
        linear_combination (|a| * (4 / η) * l ^ k) * this
    _ ≤ 1 * W.lo ^ (-0.74 : ℝ) := by gcongr
    _ ≤ W.lo ^ (-(0.01 : ℝ)) := by
        rw [one_mul]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [hW.three_le]) (by norm_num)

/-- `lo^{-0.01} ≤ (log lo)^{-k}/a` for large `lo`. -/
theorem lo_rpow_le (η a : ℝ) (k : ℕ) (ha : 0 < a) : ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 →
    W.lo ^ (-(0.01 : ℝ)) ≤ 1 / (a * Real.log W.lo ^ k) := by
  obtain ⟨N1, h1⟩ := log_pow_small a k
  refine ⟨N1, fun W hW => ?_⟩
  have hs := h1 W.lo hW.le_lo (by linarith [hW.three_le])
  have hl := hW.one_lt_log
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem inv_log_le_edge {η N0 : ℝ} {W : Win} (hW : W.Adm η N0) : 1 / Real.log W.lo ≤ W.edge ^ 2 := by
  have hl := hW.one_lt_log
  rw [one_div, ← Real.rpow_neg_one, Win.edge, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hl.le (by norm_num)

theorem edge_le_one {η N0 : ℝ} {W : Win} (hW : W.Adm η N0) : W.edge ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hW.one_lt_log.le (by norm_num)

/-- `a ≤ log lo` and `x ≤ a / log lo` with `x^{3/4}`: `(a / log lo)^{3/4} ≤ C edge`. -/
theorem rpow34_le_edge {η N0 : ℝ} {W : Win} (hW : W.Adm η N0) {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a)
    (h : x ≤ a * (1 / Real.log W.lo)) : x ^ (3 / 4 : ℝ) ≤ a ^ (3 / 4 : ℝ) * W.edge := by
  have hl := hW.one_lt_log
  refine (Real.rpow_le_rpow hx h (by norm_num)).trans ?_
  rw [Real.mul_rpow ha (by positivity)]
  gcongr
  rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_mul (by linarith), Win.edge]
  exact Real.rpow_le_rpow_of_exponent_le hl.le (by norm_num)

/-- A finite set of positive integers up to `E` has at most `E` elements. -/
theorem card_le_of_le {T : Finset ℕ} {x : ℝ} (hx : 0 ≤ x) (h : ∀ s ∈ T, 1 ≤ s ∧ (s : ℝ) ≤ x) :
    (T.card : ℝ) ≤ x := by
  have : T ⊆ Icc 1 ⌊x⌋₊ := fun s hs => mem_Icc.mpr ⟨(h s hs).1, Nat.le_floor (h s hs).2⟩
  have h1 := card_le_card this
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
  exact le_trans (by exact_mod_cast h1) (Nat.floor_le hx)

end E424
end

section
/-
# Section 5: existence of the block families
-/

open Finset Filter

namespace E424

/-- The scales: for `t = log log lo` large, `J = ⌊t/20⌋` blocks fit below `exp √(log lo) = exp(e^{t/2})`. -/
theorem scales_fit : ∃ t0 : ℝ, ∀ t ≥ t0, t ^ 3 * 200 ^ ⌊t / 20⌋₊ ≤ Real.exp (t / 2) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 (1 / 10) (by norm_num)
  obtain ⟨t0, ht0⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds one_pos))
  refine ⟨max t0 1, fun t ht => ?_⟩
  have h1 := ht0 t ((le_max_left _ _).trans ht)
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
  have e0 : (200 : ℝ) ≤ Real.exp 8 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (200 : ℝ) ≤ 2 ^ 8 := by norm_num
      _ ≤ Real.exp 1 ^ 8 := by gcongr
      _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
  have e1 : (200 : ℝ) ^ ⌊t / 20⌋₊ ≤ Real.exp (2 * t / 5) := by
    calc (200 : ℝ) ^ ⌊t / 20⌋₊ ≤ Real.exp 8 ^ ⌊t / 20⌋₊ := by gcongr
      _ = Real.exp (⌊t / 20⌋₊ * 8) := by rw [← Real.exp_nat_mul]
      _ ≤ _ := by
        rw [Real.exp_le_exp]
        have := Nat.floor_le (show 0 ≤ t / 20 by positivity)
        linarith
  have e2 : t ^ 3 ≤ Real.exp (t / 10) := by
    have : t ^ 3 = t ^ 3 * Real.exp (-(1 / 10) * t) * Real.exp (t / 10) := by
      rw [mul_assoc, ← Real.exp_add, show -(1 / 10) * t + t / 10 = 0 by ring, Real.exp_zero, mul_one]
    rw [this]
    exact mul_le_of_le_one_left (Real.exp_pos _).le h1.le
  calc t ^ 3 * 200 ^ ⌊t / 20⌋₊ ≤ Real.exp (t / 10) * Real.exp (2 * t / 5) := by gcongr
    _ = Real.exp (t / 2) := by rw [← Real.exp_add]; congr 1; ring

/-- Mass of a union of blocks. -/
theorem ms_blocks {J : ℕ} {z : ℕ → ℝ} {S : ℕ → Finset ℕ} (hz : ∀ j, 1 ≤ z j)
    (hS : ∀ j < J, IsFam (z j) (S j)) (hzz : ∀ j, z j ^ 200 = z (j + 1)) :
    ms ((range J).biUnion S) = ∑ j ∈ range J, ms (S j) := by
  have hmono : Monotone z := monotone_nat_of_le_succ fun j => by
    rw [← hzz]; exact le_self_pow₀ (hz j) (by norm_num)
  have key : ∀ i j, i < j → i < J → j < J → Disjoint (S i) (S j) := by
    intro i j hij hi hj
    refine disjoint_left.mpr fun s hs hs' => ?_
    have h1 := (hS i hi s hs).2.1
    have h2 := (hS j hj s hs').1
    rw [hzz] at h1
    have h3 : z (i + 1) ≤ z j := hmono hij
    linarith
  unfold ms
  rw [sum_biUnion]
  intro i hi j hj hij
  have hi := mem_range.mp hi
  have hj := mem_range.mp hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h hi hj
  · exact (key j i h hj hi).symm

set_option maxHeartbeats 1000000 in
/-- Existence of the block families (from L11, L15, L16, L12; `z_1 = exp((log log lo)^3)`,
`z_{j+1} = z_j^200`). `K` is absolute. -/
theorem exists_rig (hL11_in : ∃ cS > 0, ∃ z0 : ℝ, ∀ z ≥ z0, ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 → ∃ S : Finset ℕ, BlockFam cS z ρ S) : ∃ K ≥ (1 : ℝ), ∀ η : ℝ, 0 < η → ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 →
    ∃ (J : ℕ) (T : ℕ → Finset ℕ), 3 ≤ J ∧ (J : ℝ) ≤ K * Real.log (Real.log W.lo) ∧
      Real.log (Real.log W.lo) ≤ K * J ∧
      ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 → RigHyp K W J ρ (T ρ) := by
  obtain ⟨cS, hcS, z0, h11⟩ := hL11_in
  obtain ⟨Cm, hCm, hmass⟩ := L12_mass
  obtain ⟨C15, hC15, h15⟩ := L15
  obtain ⟨C16, hC16, h16⟩ := L16
  obtain ⟨t0, hfit⟩ := scales_fit
  set K : ℝ := 40 + 1 / cS + Cm + C15 + (C16 + 1) with hKdef
  have hcS' : 0 < 1 / cS := by positivity
  refine ⟨K, by linarith, fun η hη => ?_⟩
  obtain ⟨N1, h1⟩ := tiny_le η hη 4 0
  have hll : Tendsto (fun lo : ℝ => Real.log (Real.log lo)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  obtain ⟨N2, h2⟩ := eventually_atTop.mp (hll.eventually_ge_atTop (max (max t0 60) (|z0| + 3)))
  refine ⟨max N1 N2, fun W hW => ?_⟩
  have hL := hW.len_pos hη
  have hlo := hW.lo_pos
  have hl := hW.one_lt_log
  have hq := h1 W (hW.mono (le_max_left _ _))
  have ht := h2 W.lo ((le_max_right _ _).trans hW.le_lo)
  set l := Real.log W.lo with hldef
  set t := Real.log l with htdef
  have ht0 : t0 ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have ht60 : 60 ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have htz : |z0| + 3 ≤ t := (le_max_right _ _).trans ht
  set J := ⌊t / 20⌋₊ with hJ
  have hJle : (J : ℝ) ≤ t / 20 := Nat.floor_le (by positivity)
  have hJge : t / 20 < J + 1 := Nat.lt_floor_add_one _
  have hJ3 : 3 ≤ J := Nat.le_floor (by push_cast; linarith)
  have hJ0 : (0 : ℝ) < J := by positivity
  have hfitt := hfit t ht0
  have hsqrt : Real.exp (t / 2) = Real.sqrt l := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith), ← htdef]; congr 1; ring
  set z : ℕ → ℝ := fun j => Real.exp (t ^ 3 * 200 ^ j) with hz
  have hzz : ∀ j, z j ^ 200 = z (j + 1) := fun j => by
    simp only [hz]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hzt : ∀ j, t ≤ z j := fun j => by
    have e1 : t ≤ t ^ 3 * 200 ^ j := by
      have : t ≤ t ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
      have h3 : (1 : ℝ) ≤ 200 ^ j := one_le_pow₀ (by norm_num)
      have : t ^ 3 * 1 ≤ t ^ 3 * 200 ^ j := by gcongr
      linarith
    have := Real.add_one_le_exp (t ^ 3 * 200 ^ j)
    simp only [hz]; linarith
  have hz1 : ∀ j, 1 ≤ z j := fun j => by linarith [hzt j]
  have hex : ∀ ρ j : ℕ, ∃ S : Finset ℕ, (ρ = 53 ∨ ρ = 23) → BlockFam cS (z j) ρ S := fun ρ j => by
    by_cases hρ : ρ = 53 ∨ ρ = 23
    · obtain ⟨S, hS⟩ := h11 (z j) (by linarith [hzt j, le_abs_self z0]) ρ hρ
      exact ⟨S, fun _ => hS⟩
    · exact ⟨∅, fun h => absurd h hρ⟩
  choose S hS using hex
  refine ⟨J, fun ρ => (range J).biUnion (S ρ), hJ3, ?_, ?_, fun ρ hρ => ?_⟩
  · have : 1 * t ≤ K * t := by gcongr; linarith
    linarith
  · have h40 : t ≤ 40 * J := by linarith
    have : 40 * (J : ℝ) ≤ K * J := by gcongr; linarith
    linarith
  have hfam : ∀ j, IsFam (z j) (S ρ j) := fun j => (hS ρ j hρ).fam
  set T := (range J).biUnion (S ρ) with hT
  have hmsT : ms T = ∑ j ∈ range J, ms (S ρ j) := ms_blocks hz1 (fun j _ => hfam j) hzz
  have hblocks : IsBlocks J T := ⟨z, S ρ, fun j _ => ⟨by linarith [hzt j], hfam j⟩,
    fun j _ => (hzz j).le, hT⟩
  have hmem : ∀ s ∈ T, s ∈ A ∧ s % 54 = ρ ∧ (s : ℝ) ≤ Real.exp (Real.sqrt l) := by
    intro s hs
    obtain ⟨j, hj, hsj⟩ := mem_biUnion.mp hs
    have hj := mem_range.mp hj
    obtain ⟨a1, a2, -⟩ := (hS ρ j hρ).mem s hsj
    refine ⟨a1, a2, (hfam j s hsj).2.1.trans ?_⟩
    rw [hzz]; simp only [hz]
    rw [Real.exp_le_exp, ← hsqrt]
    refine le_trans ?_ hfitt
    have : (200 : ℝ) ^ (j + 1) ≤ 200 ^ J := pow_le_pow_right₀ (by norm_num) hj
    gcongr
  set E := Real.exp (Real.sqrt l) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (Real.sqrt_nonneg _)
  have hcard : (T.card : ℝ) ≤ E := card_le_of_le (by positivity) fun s hs =>
    ⟨by have := (hmem s hs).2.1; omega, (hmem s hs).2.2⟩
  have hlow1 : 1 ≤ W.lo := by linarith [hW.three_le]
  have hq1 : W.lo ^ (-(0.01 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlow1 (by norm_num)
  set q := W.lo ^ (-(0.01 : ℝ)) with hqdef
  have hq' : 16 * E ^ 4 / (W.lo * W.len) ≤ q := by
    refine le_trans (le_of_eq ?_) hq
    ring
  have hlohi := hW.lo_lt.le
  refine ⟨hmem, ?_, ?_, ?_, fun H hH => ?_⟩
  · have h3 : (J : ℝ) * cS ≤ ms T := by
      rw [hmsT, ← nsmul_eq_mul, ← card_range J, ← sum_const, card_range]
      exact sum_le_sum fun j _ => (hS ρ j hρ).mass
    calc (J : ℝ) = 1 / cS * (J * cS) := by field_simp
      _ ≤ 1 / cS * ms T := by gcongr
      _ ≤ K * ms T := by
        have := ms_nonneg T
        gcongr; linarith
  · have h3 : ms T ≤ J * Cm := by
      rw [hmsT, ← nsmul_eq_mul, ← card_range J, ← sum_const, card_range]
      exact sum_le_sum fun j _ => hmass (z j) (by linarith [hzt j]) _ (hfam j)
    have : Cm * (J : ℝ) ≤ K * J := by gcongr; linarith
    linarith
  · have h3 := h16 J T hblocks W hlow1 hlohi
    have e1 : W.E (fun n => (rc T n - ms T) ^ 4) ≤
        C16 * (J : ℝ) ^ 2 + 16 * (T.card : ℝ) ^ 4 / (W.lo * W.len) := by
      unfold Win.E
      rw [div_le_iff₀ hL]
      refine h3.trans (le_of_eq ?_)
      field_simp
    have e2 : 16 * (T.card : ℝ) ^ 4 / (W.lo * W.len) ≤ 16 * E ^ 4 / (W.lo * W.len) := by gcongr
    have e3 : 1 ≤ (J : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ J))
    have e4 : (C16 + 1) * (J : ℝ) ^ 2 ≤ K * (J : ℝ) ^ 2 := by gcongr; linarith
    linarith
  · have h3 := h15 J T hblocks W hlow1 hlohi H hH 54 (Or.inr rfl)
    have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
    have e1 : W.E (fun n => ((∑ i ∈ Icc 1 H, rc T (n + 54 * i)) / H - ms T) ^ 2) ≤
        C15 * J / H + 4 * (T.card : ℝ) ^ 2 / (W.lo * W.len) := by
      unfold Win.E
      rw [div_le_iff₀ hL]
      refine h3.trans (le_of_eq ?_)
      field_simp
    have e2 : 4 * (T.card : ℝ) ^ 2 / (W.lo * W.len) ≤ 16 * E ^ 4 / (W.lo * W.len) := by
      have : (T.card : ℝ) ^ 2 ≤ E ^ 4 := by
        calc (T.card : ℝ) ^ 2 ≤ E ^ 2 := by gcongr
          _ ≤ E ^ 4 := pow_le_pow_right₀ hE1 (by norm_num)
      gcongr; norm_num
    have e3 : C15 * J / H ≤ K * J / H := by gcongr; linarith
    linarith

end E424
end

section
/-
# Section 5: Lemma 25, one bootstrap step
-/

open Finset

namespace E424

set_option maxHeartbeats 1000000 in
/-- **Lemma 25**, one step of the bootstrap: `y` bounds all `D_W h`, `h ≤ 54 J^6`, and `μ_W(G1)`. -/
theorem L25_step (K η : ℝ) (hη : 0 < η) : ∃ C > 0, ∃ N0 : ℝ, ∀ W J T x, Setup K η N0 W J T x →
    ∀ y : ℝ, (∀ h ≤ 54 * J ^ 6, W.D h ≤ y) → W.mu G1 ≤ y →
    ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 → ∀ a < 54,
      Dl W (T ρ) a ≤ C * ((J : ℝ) ^ (-(2 : ℝ)) + (J : ℝ) ^ (-(1 / 2) : ℝ) * y ^ (3 / 4 : ℝ) + W.edge) := by
  set a : ℝ := 54 * K ^ 6 * (K ^ 2 + 1) ^ 4 + 1 with ha
  have ha1 : 1 ≤ a := by
    have : 0 ≤ 54 * K ^ 6 * (K ^ 2 + 1) ^ 4 := by positivity
    linarith
  obtain ⟨N1, h1⟩ := tiny_le η hη a 10
  obtain ⟨N2, h2⟩ := lo_rpow_le η 1 2 one_pos
  refine ⟨4 * (|K| * (|K| + 1)) + |K| + |K| * (|K| + 2) + |K| ^ 2 + 1, by positivity, max N1 N2,
    fun W J T x hS y hD hG ρ hρ r hr => ?_⟩
  have hA := hS.adm
  have hL := hA.len_pos hη
  have hlo := hA.lo_pos
  have hl := hA.one_lt_log
  have hR := hS.rig ρ hρ
  have hM := hR.ms_pos hS.three_le
  have hK := hR.K_pos hS.three_le
  have hJ0 : (0 : ℝ) < J := by have := hS.three_le; positivity
  have hJ1 : (1 : ℝ) ≤ J := by have := hS.three_le; exact_mod_cast (by omega : 1 ≤ J)
  have hy : 0 ≤ y := (D_nonneg hη hA 0).trans (hD 0 (by positivity))
  have hq := h1 W (hA.mono (le_max_left _ _))
  have hq2 := h2 W (hA.mono (le_max_right _ _))
  rw [abs_of_pos hK]
  set q := W.lo ^ (-(0.01 : ℝ)) with hqdef
  have hq0 : 0 < q := Real.rpow_pos_of_pos hlo _
  set l := Real.log W.lo with hldef
  set E := Real.exp (Real.sqrt l) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (Real.sqrt_nonneg _)
  set e := 4 / (W.lo * W.len) with he
  have he0 : 0 < e := by positivity
  have hJl : (J : ℝ) ≤ K * l := hS.J_le.trans (by
    gcongr; exact Real.log_le_self (by linarith))
  have hcard : ((T ρ).card : ℝ) ≤ E := card_le_of_le (by positivity) fun s hs =>
    ⟨by have := (hR.mem s hs).2.1; omega, (hR.mem s hs).2.2⟩
  set M := ms (T ρ) with hMdef
  set b : ℝ := M + (T ρ).card with hb
  have hb0 : 0 ≤ b := by positivity
  have hbB : b ≤ (K ^ 2 + 1) * l * E := by
    have e1 : M ≤ K * (K * l) := hR.ms_le.trans (by gcongr)
    have e2 : K * (K * l) ≤ K ^ 2 * l * E := by
      calc K * (K * l) = K ^ 2 * l * 1 := by ring
        _ ≤ _ := by gcongr
    have e3 : 1 * E ≤ l * E := by gcongr
    calc b ≤ K ^ 2 * l * E + l * E := by rw [hb]; linarith
      _ = _ := by ring
  have hBig1 : 1 ≤ (K ^ 2 + 1) * l * E := by
    have : 1 ≤ K ^ 2 + 1 := by nlinarith
    have : 1 ≤ (K ^ 2 + 1) * l := by nlinarith
    nlinarith
  have hH6 : ((J ^ 6 : ℕ) : ℝ) ≤ K ^ 6 * l ^ 6 := by
    push_cast
    calc (J : ℝ) ^ 6 ≤ (K * l) ^ 6 := by gcongr
      _ = _ := by ring
  have hmain : ∀ u : ℝ, 0 ≤ u → u ≤ ((K ^ 2 + 1) * l * E) ^ 4 → 54 * ((J ^ 6 : ℕ) : ℝ) * u * e ≤ q := by
    intro u hu0 hu
    refine le_trans ?_ hq
    calc 54 * ((J ^ 6 : ℕ) : ℝ) * u * e ≤ 54 * (K ^ 6 * l ^ 6) * ((K ^ 2 + 1) * l * E) ^ 4 * e := by
          gcongr
      _ = (54 * K ^ 6 * (K ^ 2 + 1) ^ 4) * l ^ 10 * E ^ 4 * e := by ring
      _ ≤ a * l ^ 10 * E ^ 4 * e := by gcongr; linarith
  have t1 := hmain (b ^ 4) (by positivity) (by gcongr)
  have t2 := hmain b hb0 (hbB.trans (le_self_pow₀ hBig1 (by norm_num)))
  have heq : e ≤ q := by
    refine le_trans ?_ hq
    calc e = 1 * 1 ^ 10 * 1 ^ 4 * e := by ring
      _ ≤ a * l ^ 10 * E ^ 4 * e := by gcongr
  -- `q ≤ 1/l² ≤ 1/l ≤ edge²`
  have hed := edge_pos hA
  have hed1 := edge_le_one hA
  have hil := inv_log_le_edge hA
  have hil' : 1 / l ≤ W.edge := hil.trans (by
    rw [sq]; exact mul_le_of_le_one_left hed.le hed1)
  have hqil : l * q ≤ 1 / l := by
    rw [one_mul] at hq2
    calc l * q ≤ l * (1 / l ^ 2) := by gcongr
      _ = 1 / l := by field_simp
  have hql : q ≤ 1 / l := (le_mul_of_one_le_left hq0.le hl.le).trans hqil
  have hq1 : q ≤ 1 := by linarith
  have hcore := shift_core hη hA (T ρ) (H := J ^ 6) (Nat.one_le_pow _ _ (by have := hS.three_le; omega))
    (fun n => ind (n % 54 = r)) (fun _ => ind_nonneg _) (fun _ => ind_le_one _)
    (fun n i => by simp only [Nat.add_mul_mod_self_left]) (y := y) (t := (J : ℝ) ^ 2) (by positivity) he
    (fun i hi => hD _ (by have := (mem_Icc.mp hi).2; gcongr)) hG hR.m4
    (hR.m2 (J ^ 6) (Nat.one_le_pow _ _ (by have := hS.three_le; omega)))
  -- simplify the three terms
  have hV : (K * (J : ℝ) ^ 2 + 54 * ((J ^ 6 : ℕ) : ℝ) * b ^ 4 * e) ^ (1 / 4 : ℝ) ≤
      (K + 1) * (J : ℝ) ^ (1 / 2 : ℝ) := by
    have e1 : K * (J : ℝ) ^ 2 + 54 * ((J ^ 6 : ℕ) : ℝ) * b ^ 4 * e ≤ (K + 1) * (J : ℝ) ^ 2 := by
      have : 1 ≤ (J : ℝ) ^ 2 := one_le_pow₀ hJ1
      linarith
    refine (Real.rpow_le_rpow (by positivity) e1 (by norm_num)).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]
    norm_num
    gcongr
    calc (K + 1) ^ (1 / 4 : ℝ) ≤ (K + 1) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = K + 1 := Real.rpow_one _
  have hy34 : (y + e) ^ (3 / 4 : ℝ) ≤ y ^ (3 / 4 : ℝ) + W.edge := by
    refine (rpow34_add hy he0.le).trans ?_
    have := rpow34_le_edge hA he0.le zero_le_one (by rw [one_mul]; exact heq.trans hql)
    rw [Real.one_rpow, one_mul] at this
    linarith
  have hy340 : 0 ≤ y ^ (3 / 4 : ℝ) := by positivity
  set Y := y ^ (3 / 4 : ℝ) with hY
  set R := (J : ℝ) ^ (-(1 / 2) : ℝ) with hRdef
  have hR0 : 0 < R := Real.rpow_pos_of_pos hJ0 _
  have hR1 : R ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have hJR : (J : ℝ) ^ (1 / 2 : ℝ) = R * J := by
    rw [hRdef]; nth_rewrite 3 [← Real.rpow_one (J : ℝ)]
    rw [← Real.rpow_add hJ0]; norm_num
  have hP : (J : ℝ) ^ (-(2 : ℝ)) = 1 / (J : ℝ) ^ 2 := by
    rw [Real.rpow_neg hJ0.le, one_div]; norm_num
  rw [hP]
  set P := 1 / (J : ℝ) ^ 2 with hPdef
  have hP0 : 0 < P := by positivity
  have hP1 : P ≤ 1 := by rw [hPdef, div_le_one (by positivity)]; exact one_le_pow₀ hJ1
  have c1 : 2 * ((y + e) ^ (3 / 4 : ℝ) * (K * (J : ℝ) ^ 2 + 54 * ((J ^ 6 : ℕ) : ℝ) * b ^ 4 * e) ^ (1 / 4 : ℝ)) ≤
      2 * (K + 1) * (R * Y + W.edge) * J := by
    calc _ ≤ 2 * ((Y + W.edge) * ((K + 1) * (J : ℝ) ^ (1 / 2 : ℝ))) := by gcongr
      _ = 2 * (K + 1) * (R * Y + R * W.edge) * J := by rw [hJR]; ring
      _ ≤ 2 * (K + 1) * (R * Y + 1 * W.edge) * J := by gcongr
      _ = _ := by rw [one_mul]
  have c2 : 54 * ((J ^ 6 : ℕ) : ℝ) * b * e ≤ W.edge * J := by
    have : W.edge * 1 ≤ W.edge * J := by gcongr
    linarith
  have c3 : (J : ℝ) ^ 2 * (K * J / ((J ^ 6 : ℕ) : ℝ) + q) + (1 + e) / (J : ℝ) ^ 2 ≤
      ((K + 2) * P + K * W.edge) * J := by
    have d1 : (J : ℝ) ^ 2 * (K * J / ((J ^ 6 : ℕ) : ℝ)) ≤ K * P * J := by
      have : (J : ℝ) ^ 2 * (K * J / ((J ^ 6 : ℕ) : ℝ)) = K * P * (1 / J) := by
        rw [hPdef]; push_cast; field_simp
      rw [this]
      gcongr
      rw [div_le_iff₀ hJ0]; nlinarith
    have d2 : (J : ℝ) ^ 2 * q ≤ K * W.edge * J := by
      calc (J : ℝ) ^ 2 * q = J * q * J := by ring
        _ ≤ (K * l) * q * J := by gcongr
        _ = K * (l * q) * J := by ring
        _ ≤ K * W.edge * J := by gcongr; linarith
    have d3 : (1 + e) / (J : ℝ) ^ 2 ≤ 2 * P * J := by
      calc (1 + e) / (J : ℝ) ^ 2 = (1 + e) * P := by rw [hPdef]; ring
        _ ≤ 2 * P := by gcongr; linarith
        _ ≤ 2 * P * J := le_mul_of_one_le_right (by positivity) hJ1
    linarith
  unfold Dl
  rw [div_le_iff₀ hM]
  refine hcore.trans ((add_le_add (add_le_add c1 c2) c3).trans ?_)
  have hJM := hR.le_ms
  have hed0 := hed.le
  set D := W.edge with hDdef
  have hRY : 0 ≤ R * Y := by positivity
  calc 2 * (K + 1) * (R * Y + D) * J + D * J + ((K + 2) * P + K * D) * J
      = (2 * (K + 1) * (R * Y + D) + D + ((K + 2) * P + K * D)) * J := by ring
    _ ≤ (2 * (K + 1) * (R * Y + D) + D + ((K + 2) * P + K * D)) * (K * M) := by gcongr
    _ = (K * (2 * (K + 1) * (R * Y + D) + D + ((K + 2) * P + K * D))) * M := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hM.le
        set C := 4 * (K * (K + 1)) + K + K * (K + 2) + K ^ 2 + 1 with hC
        have hCe : C = 6 * K ^ 2 + 7 * K + 1 := by rw [hC]; ring
        have hKK : 0 ≤ K ^ 2 := sq_nonneg K
        have f1 : K * (2 * (K + 1)) ≤ C := by
          have : K * (2 * (K + 1)) = 2 * K ^ 2 + 2 * K := by ring
          linarith
        have f2 : K * (K + 2) ≤ C := by
          have : K * (K + 2) = K ^ 2 + 2 * K := by ring
          linarith
        have f3 : K * (2 * (K + 1)) + K + K * K ≤ C := by
          have : K * (2 * (K + 1)) + K + K * K = 3 * K ^ 2 + 3 * K := by ring
          linarith
        have g1 := mul_le_mul_of_nonneg_right f1 hRY
        have g2 := mul_le_mul_of_nonneg_right f2 hP0.le
        have g3 := mul_le_mul_of_nonneg_right f3 hed0
        linarith

end E424
end

section
/-
# Section 5: Proposition D (iii) from (i), (ii)
-/

open Finset

namespace E424

/-- Chain of Lemma 22, summed over the divisors of `n` in the family. -/
theorem badCount_le {η N0 : ℝ} {W : Win} (hA : W.Adm η N0) {S : Finset ℕ}
    (hsq : Real.exp (Real.sqrt (Real.log W.lo)) ^ 2 < W.lo)
    (hS : ∀ s ∈ S, s ∈ A ∧ s % 3 = 2 ∧ (s : ℝ) ≤ Real.exp (Real.sqrt (Real.log W.lo))) {n : ℕ}
    (hn : n ∈ W.pts) :
    badCount S n ≤ ind (3 * n ∈ Es 3) * |rc S n| +
      ∑ s ∈ S with s ∣ n, (f (9 * (n / s)) - f (9 * n - 1)) + ∑ s ∈ S with s ∣ n, ind (n / s ∈ G3) := by
  have hn1 := one_le_of_mem_pts hA hn
  have hnlo := Win.lo_lt_of_mem_pts hA.lo_pos.le hn
  have h1 : badCount S n ≤ ∑ s ∈ S with s ∣ n,
      (ind (3 * n ∈ Es 3) + (f (9 * (n / s)) - f (9 * n - 1)) + ind (n / s ∈ G3)) := by
    refine sum_le_sum fun s hs => ?_
    rw [mem_filter] at hs
    have hmem := hS s hs.1
    refine bad_le hn1 ?_
    have h9 : 9 * (n / s) = 9 * n / s := (Nat.mul_div_assoc 9 hs.2).symm
    rw [h9]
    refine defect_nonneg hmem.1 hmem.2.1 (by omega) (hs.2.mul_left 9) fun h => ?_
    have h2 : ((9 * n : ℕ) : ℝ) ≤ Real.exp (Real.sqrt (Real.log W.lo)) ^ 2 := by
      rw [← h]; push_cast; rw [sq]
      exact mul_le_mul hmem.2.2 hmem.2.2 (Nat.cast_nonneg _) (Real.exp_pos _).le
    push_cast at h2
    linarith [hA.lo_pos]
  refine h1.trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, abs_of_nonneg (rc_nonneg S n), rc]
  ring

set_option maxHeartbeats 1000000 in
/-- The `f`-defect of one θ-family. -/
theorem fam_defect (η : ℝ) (hη : 0 < η) : ∃ C > 0, ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → ∀ y : ℝ,
    0 ≤ y → y ≤ 1 → W.mu G1 ≤ y →
    (∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ 100 * Real.log W.lo → W.D h ≤ y) →
    ∀ (z : ℝ) (S : Finset ℕ), 3 ≤ z → IsFam z S → (∀ s ∈ S, s ∈ A ∧ s % 3 = 2) →
      z ^ 200 ≤ Real.exp (Real.sqrt (Real.log W.lo)) →
      W.E (fun n => ∑ s ∈ S with s ∣ n, (f (n / s) - f (n - 1))) ≤ C * (y ^ (3 / 4 : ℝ) + W.edge) := by
  obtain ⟨Cm, hCm, hmass⟩ := L12_mass
  obtain ⟨C15, hC15, h15⟩ := L15
  obtain ⟨C16, hC16, h16⟩ := L16
  set a : ℝ := 54 * (Cm + 1) ^ 4 + 16 with ha
  obtain ⟨N1, h1⟩ := tiny_le η hη a 1
  obtain ⟨N2, h2⟩ := lo_rpow_le η 1 1 one_pos
  obtain ⟨N3, hfam⟩ := E_family_le η hη
  set Cc : ℝ := 2 * (C16 + 2) + 1 + (2 * C15 + 1) + 2 + 2 * Cm with hCc
  refine ⟨Cc, by positivity, max (max N1 N2) N3, fun W hA y hy hy1 hG hD z S hz hS hSA hzE => ?_⟩
  have hL := hA.len_pos hη
  have hlo := hA.lo_pos
  have hl := hA.one_lt_log
  have hq := h1 W (hA.mono (by simp))
  have hq2 := h2 W (hA.mono (by simp))
  set q := W.lo ^ (-(0.01 : ℝ)) with hqdef
  have hq0 : 0 < q := Real.rpow_pos_of_pos hlo _
  set l := Real.log W.lo with hldef
  set E := Real.exp (Real.sqrt l) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (Real.sqrt_nonneg _)
  set e := 4 / (W.lo * W.len) with he
  have he0 : 0 < e := by positivity
  have hmem : ∀ s ∈ S, 1 ≤ s ∧ (s : ℝ) ≤ E := fun s hs =>
    ⟨by have := (hSA s hs).2; omega, ((hS s hs).2.1).trans hzE⟩
  have hcard : (S.card : ℝ) ≤ E := card_le_of_le (by positivity) hmem
  have hms : ms S ≤ Cm := hmass z (by linarith) S hS
  have hms0 := ms_nonneg S
  have hblocks : IsBlocks 1 S := ⟨fun _ => z, fun _ => S, fun _ _ => ⟨hz, hS⟩,
    fun j hj => by omega, by simp⟩
  have hlow1 : 1 ≤ W.lo := by linarith [hA.three_le]
  have hed := edge_pos hA
  have hed1 := edge_le_one hA
  have hil := inv_log_le_edge hA
  have hil' : 1 / l ≤ W.edge := hil.trans (by rw [sq]; exact mul_le_of_le_one_left hed.le hed1)
  rw [one_mul, pow_one] at hq2
  have hil1 : 1 / l ≤ 1 := by rw [div_le_one (by linarith)]; exact hl.le
  have hq1 : q ≤ 1 := hq2.trans hil1
  -- `H = ⌊log lo⌋`
  set H := ⌊l⌋₊ with hH
  have hH1 : 1 ≤ H := Nat.le_floor (by push_cast; exact hl.le)
  have hHl : (H : ℝ) ≤ l := Nat.floor_le (by linarith)
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH1
  have hlH : l < H + 1 := Nat.lt_floor_add_one _
  have hlH2 : 1 / (H : ℝ) ≤ 2 * (1 / l) := by
    have : (1 : ℝ) ≤ H := by exact_mod_cast hH1
    rw [mul_one_div, div_le_div_iff₀ hH0 (by linarith)]; linarith
  set b : ℝ := ms S + S.card with hb
  have hb0 : 0 ≤ b := by positivity
  have hbB : b ≤ (Cm + 1) * E := by
    have : Cm * 1 ≤ Cm * E := by gcongr
    rw [hb]; linarith
  have hBig1 : 1 ≤ (Cm + 1) * E := by nlinarith
  have ha0 : 54 * (Cm + 1) ^ 4 ≤ a := by rw [ha]; linarith
  have hmain : ∀ u : ℝ, 0 ≤ u → u ≤ ((Cm + 1) * E) ^ 4 → 54 * (H : ℝ) * u * e ≤ q := by
    intro u hu0 hu
    refine le_trans ?_ hq
    calc 54 * (H : ℝ) * u * e ≤ 54 * l * ((Cm + 1) * E) ^ 4 * e := by gcongr
      _ = (54 * (Cm + 1) ^ 4) * l ^ 1 * E ^ 4 * e := by ring
      _ ≤ a * l ^ 1 * E ^ 4 * e := by gcongr
  have t1 := hmain (b ^ 4) (by positivity) (by gcongr)
  have t2 := hmain b hb0 (hbB.trans (le_self_pow₀ hBig1 (by norm_num)))
  have ha16 : 16 ≤ a := by rw [ha]; have : 0 ≤ 54 * (Cm + 1) ^ 4 := by positivity
                           linarith
  have hE4 : 16 * E ^ 4 * e ≤ q := by
    refine le_trans ?_ hq
    calc 16 * E ^ 4 * e = 16 * 1 ^ 1 * E ^ 4 * e := by ring
      _ ≤ a * l ^ 1 * E ^ 4 * e := by gcongr
  have heq : e ≤ q := by
    refine le_trans ?_ hE4
    have : 1 ≤ 16 * E ^ 4 := by have := one_le_pow₀ (n := 4) hE1; linarith
    exact le_mul_of_one_le_left he0.le this
  -- moments
  have m4 : W.E (fun n => (rc S n - ms S) ^ 4) ≤ C16 + 1 := by
    have e1 : W.E (fun n => (rc S n - ms S) ^ 4) ≤ C16 + 4 * (S.card : ℝ) ^ 4 * e := by
      unfold Win.E
      rw [div_le_iff₀ hL]
      refine (h16 1 S hblocks W hlow1 hA.lo_lt.le).trans (le_of_eq ?_)
      rw [he]; push_cast; field_simp; ring
    have e2 : 4 * (S.card : ℝ) ^ 4 * e ≤ 16 * E ^ 4 * e := by gcongr; norm_num
    linarith
  have m2 : W.E (fun n => ((∑ i ∈ Icc 1 H, rc S (n + 54 * i)) / H - ms S) ^ 2) ≤
      (2 * C15 + 1) * (1 / l) := by
    have e1 : W.E (fun n => ((∑ i ∈ Icc 1 H, rc S (n + 54 * i)) / H - ms S) ^ 2) ≤
        C15 * (1 / H) + (S.card : ℝ) ^ 2 * e := by
      unfold Win.E
      rw [div_le_iff₀ hL]
      refine (h15 1 S hblocks W hlow1 hA.lo_lt.le H hH1 54 (Or.inr rfl)).trans (le_of_eq ?_)
      rw [he]; push_cast; field_simp
    have e2 : (S.card : ℝ) ^ 2 * e ≤ 16 * E ^ 4 * e := by
      have : (S.card : ℝ) ^ 2 ≤ 16 * E ^ 4 := by
        calc (S.card : ℝ) ^ 2 ≤ E ^ 2 := by gcongr
          _ ≤ E ^ 4 := pow_le_pow_right₀ hE1 (by norm_num)
          _ ≤ 16 * E ^ 4 := by have : 0 ≤ E ^ 4 := by positivity
                               linarith
      gcongr
    have e3 : C15 * (1 / H) ≤ C15 * (2 * (1 / l)) := by gcongr
    linarith
  have hcore := shift_core hη hA S (H := H) hH1 (fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl)
    (fun _ _ => rfl) (y := y) (t := 1 / W.edge) (by positivity) he
    (fun i hi => hD _ (by have := (mem_Icc.mp hi).1; omega) (by
      have : (i : ℝ) ≤ H := by exact_mod_cast (mem_Icc.mp hi).2
      push_cast; linarith)) hG m4 m2
  have c1 : 2 * ((y + e) ^ (3 / 4 : ℝ) * (C16 + 1 + 54 * (H : ℝ) * b ^ 4 * e) ^ (1 / 4 : ℝ)) ≤
      2 * (C16 + 2) * (y ^ (3 / 4 : ℝ) + W.edge) := by
    have e1 : (C16 + 1 + 54 * (H : ℝ) * b ^ 4 * e) ^ (1 / 4 : ℝ) ≤ C16 + 2 := by
      calc (C16 + 1 + 54 * (H : ℝ) * b ^ 4 * e) ^ (1 / 4 : ℝ) ≤ (C16 + 2) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
        _ ≤ (C16 + 2) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = C16 + 2 := Real.rpow_one _
    have e2 : (y + e) ^ (3 / 4 : ℝ) ≤ y ^ (3 / 4 : ℝ) + W.edge := by
      refine (rpow34_add hy he0.le).trans ?_
      have := rpow34_le_edge hA he0.le zero_le_one (by rw [one_mul]; exact heq.trans hq2)
      rw [Real.one_rpow, one_mul] at this
      linarith
    have e3 : 0 ≤ y ^ (3 / 4 : ℝ) := by positivity
    calc _ ≤ 2 * ((y ^ (3 / 4 : ℝ) + W.edge) * (C16 + 2)) := by gcongr
      _ = _ := by ring
  have c3 : 1 / W.edge * ((2 * C15 + 1) * (1 / l)) + (1 + e) / (1 / W.edge) ≤
      (2 * C15 + 1) * W.edge + 2 * W.edge := by
    have d1 : 1 / W.edge * ((2 * C15 + 1) * (1 / l)) ≤ (2 * C15 + 1) * W.edge := by
      calc 1 / W.edge * ((2 * C15 + 1) * (1 / l)) ≤ 1 / W.edge * ((2 * C15 + 1) * W.edge ^ 2) := by
            gcongr
        _ = _ := by field_simp
    have d2 : (1 + e) / (1 / W.edge) ≤ 2 * W.edge := by
      rw [div_div_eq_mul_div, div_one]; gcongr; linarith
    linarith
  -- identity
  have hid : W.E (fun n => ∑ s ∈ S with s ∣ n, (f (n / s) - f (n - 1))) =
      (W.E (fun n => ∑ s ∈ S with s ∣ n, f (n / s)) - ms S * W.E f) +
      ms S * (W.E f - W.E (fun n => f (n - 1))) +
      W.E (fun n => 1 * f (n - 1) * (ms S - rc S n)) := by
    have e1 : W.E (fun n => 1 * f (n - 1) * (ms S - rc S n)) =
        ms S * W.E (fun n => f (n - 1)) - W.E (fun n => f (n - 1) * rc S n) := by
      rw [← Win.E_const_mul, ← Win.E_sub]; congr 1; funext n; ring
    have e2 : W.E (fun n => ∑ s ∈ S with s ∣ n, (f (n / s) - f (n - 1))) =
        W.E (fun n => ∑ s ∈ S with s ∣ n, f (n / s)) - W.E (fun n => f (n - 1) * rc S n) := by
      rw [← Win.E_sub]; congr 1; funext n
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, rc]; ring
    rw [e1, e2]; ring
  have b1 := (abs_le.mp (hfam W (hA.mono (by simp)) S hmem f f_nonneg f_le_one)).2
  have b2 : W.E f - W.E (fun n => f (n - 1)) ≤ W.edge := by
    have := (abs_le.mp (E_shift_le hη hA 1 (fun n => f (n - 1)) 1 fun n => by
      rw [abs_of_nonneg (f_nonneg _)]; exact f_le_one _)).2
    simp only [Nat.add_sub_cancel, Nat.cast_one, one_mul, ← he] at this
    have h' : W.E (fun n => f n) = W.E f := rfl
    linarith
  have b3 := (abs_le.mp hcore).2
  have f1 : ms S * W.edge ≤ Cm * W.edge := by gcongr
  have f2 : ms S * (W.E f - W.E (fun n => f (n - 1))) ≤ Cm * W.edge := by
    refine le_trans ?_ f1
    gcongr
  have hY : 0 ≤ y ^ (3 / 4 : ℝ) := by positivity
  set Y := y ^ (3 / 4 : ℝ) with hYdef
  rw [hid]
  have g1 : 0 ≤ (1 + (2 * C15 + 1) + 2 + 2 * Cm) * Y := by positivity
  have : Cc * (Y + W.edge) = 2 * (C16 + 2) * (Y + W.edge) + W.edge + ((2 * C15 + 1) * W.edge + 2 * W.edge)
      + 2 * (Cm * W.edge) + (1 + (2 * C15 + 1) + 2 + 2 * Cm) * Y := by rw [hCc]; ring
  linarith

/-- **Proposition D (iii)** from (i), (ii): one θ-family. -/
theorem famRigid (η : ℝ) (hη : 0 < η) : ∃ C > 0, ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → ∀ y : ℝ,
    0 ≤ y → y ≤ 1 → W.mu (Es 3) ≤ y → W.mu (Es 9) ≤ y → W.mu G1 ≤ y → W.mu G3 ≤ y →
    (∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ 100 * Real.log W.lo → W.D h ≤ y) →
    ∀ (z : ℝ) (S : Finset ℕ), 3 ≤ z → IsFam z S → (∀ s ∈ S, s ∈ A ∧ s % 3 = 2) →
      z ^ 200 ≤ Real.exp (Real.sqrt (Real.log W.lo)) →
      W.E (badCount S) ≤ C * (y ^ (3 / 4 : ℝ) + W.edge) := by
  obtain ⟨Cm, hCm, hmass⟩ := L12_mass
  obtain ⟨C14, hC14, h14⟩ := L14
  obtain ⟨Cd, hCd, N1, hdef⟩ := fam_defect η hη
  obtain ⟨N2, h9⟩ := defect_nine η hη
  obtain ⟨N3, hfam⟩ := E_family_le η hη
  obtain ⟨N4, hsq⟩ := exp_sq_lt
  obtain ⟨N5, h5⟩ := tiny_le η hη 1 0
  set k : ℝ := (9 / η) ^ (3 / 4 : ℝ) with hk
  have hk0 : 0 < k := by positivity
  refine ⟨(3 + k) * (C14 + 1) + (9 * Cd + 9 * Cm) + 2 * Cm, by positivity,
    max (max N1 N2) (max N3 (max N4 N5)),
    fun W hA y hy hy1 hE3 _ hG1 hG3 hD z S hz hS hSA hzE => ?_⟩
  have hL := hA.len_pos hη
  have hlo := hA.lo_pos
  have hl := hA.one_lt_log
  have hlow1 : 1 ≤ W.lo := by linarith [hA.three_le]
  have hed := edge_pos hA
  have hmem : ∀ s ∈ S, s ∈ A ∧ s % 3 = 2 ∧ (s : ℝ) ≤ Real.exp (Real.sqrt (Real.log W.lo)) :=
    fun s hs => ⟨(hSA s hs).1, (hSA s hs).2, ((hS s hs).2.1).trans hzE⟩
  have hmem1 : ∀ s ∈ S, 1 ≤ s ∧ (s : ℝ) ≤ Real.exp (Real.sqrt (Real.log W.lo)) :=
    fun s hs => ⟨by have := (hmem s hs).2.1; omega, (hmem s hs).2.2⟩
  have hcard := card_le_of_le (Real.exp_pos _).le hmem1
  have hms : ms S ≤ Cm := hmass z (by linarith) S hS
  have hms0 := ms_nonneg S
  have hpt := Win.E_mono (W := W) hL.le fun n hn =>
    badCount_le hA (hsq W.lo (le_trans (by simp) hA.le_lo)) hmem hn
  rw [Win.E_add, Win.E_add] at hpt
  have hY : 0 ≤ y ^ (3 / 4 : ℝ) := by positivity
  have hyY : y ≤ y ^ (3 / 4 : ℝ) := by
    nth_rewrite 1 [← Real.rpow_one y]
    exact Real.rpow_le_rpow_of_exponent_ge' hy hy1 (by norm_num) (by norm_num)
  set Y := y ^ (3 / 4 : ℝ) with hYdef
  -- first term
  have t1 : W.E (fun n => ind (3 * n ∈ Es 3) * |rc S n|) ≤ (3 + k) * (C14 + 1) * (Y + W.edge) := by
    have e1 : W.E (fun n => ind (3 * n ∈ Es 3)) ≤ 3 * y + 9 / η * (1 / Real.log W.lo) := by
      have h3 := L17_mul W hlow1 hA.lo_lt.le 3 (by norm_num) (fun n => ind (n ∈ Es 3))
        (fun _ => ind_nonneg _) fun _ => ind_le_one _
      have hmu : W.sum (fun n => ind (n ∈ Es 3)) ≤ y * W.len := by
        have : W.sum (fun n => ind (n ∈ Es 3)) / W.len ≤ y := hE3
        rwa [div_le_iff₀ hL] at this
      have hlog3 : Real.log ((3 : ℕ) : ℝ) ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
        push_cast; linarith
      have hlo1 : 1 / W.lo ≤ 1 := by rw [div_le_one hlo]; exact hlow1
      have hlen : 1 ≤ 1 / η * (1 / Real.log W.lo) * W.len := by
        rw [one_div_mul_one_div, one_div_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
        exact hA.le_len
      unfold Win.E
      rw [div_le_iff₀ hL]
      push_cast at h3 hlog3
      have e9 : (3 * y + 9 / η * (1 / Real.log W.lo)) * W.len =
        3 * (y * W.len) + 9 * (1 / η * (1 / Real.log W.lo) * W.len) := by ring
      rw [e9]
      linarith
    have e2 : W.E (fun n => rc S n ^ 4) ≤ C14 + 1 := by
      have e3 : W.E (fun n => rc S n ^ 4) ≤ C14 + (S.card : ℝ) ^ 4 / (W.lo * W.len) := by
        unfold Win.E
        rw [div_le_iff₀ hL]
        refine (h14 z (by linarith) S hS W hlow1 hA.lo_lt.le).trans (le_of_eq ?_)
        field_simp
      have e4 := h5 W (hA.mono (by simp))
      have e5 : W.lo ^ (-(0.01 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlow1 (by norm_num)
      have e6 : (S.card : ℝ) ^ 4 / (W.lo * W.len) ≤
          1 * Real.log W.lo ^ 0 * Real.exp (Real.sqrt (Real.log W.lo)) ^ 4 * (4 / (W.lo * W.len)) := by
        rw [pow_zero, one_mul, one_mul, div_eq_mul_one_div]
        gcongr; norm_num
      linarith
    refine (E_holder hL (fun _ => ind_nonneg _) (fun _ => ind_le_one _) e1 e2).trans ?_
    have e7 : (C14 + 1) ^ (1 / 4 : ℝ) ≤ C14 + 1 := by
      calc (C14 + 1) ^ (1 / 4 : ℝ) ≤ (C14 + 1) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = C14 + 1 := Real.rpow_one _
    have e8 : (3 * y + 9 / η * (1 / Real.log W.lo)) ^ (3 / 4 : ℝ) ≤ (3 + k) * (Y + W.edge) := by
      have g0 : 0 ≤ 9 / η * (1 / Real.log W.lo) := by positivity
      refine (rpow34_add (by positivity) g0).trans ?_
      have g1 : (3 * y) ^ (3 / 4 : ℝ) ≤ 3 * Y := by
        rw [Real.mul_rpow (by norm_num) hy]
        gcongr
        calc (3 : ℝ) ^ (3 / 4 : ℝ) ≤ 3 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 3 := Real.rpow_one _
      have g2 := rpow34_le_edge hA g0 (a := 9 / η) (by positivity) le_rfl
      rw [← hk] at g2
      have g3 : 0 ≤ k * Y := by positivity
      linarith
    calc _ ≤ (3 + k) * (Y + W.edge) * (C14 + 1) := by gcongr
      _ = _ := by ring
  -- second term
  have t2 : W.E (fun n => ∑ s ∈ S with s ∣ n, (f (9 * (n / s)) - f (9 * n - 1))) ≤
      (9 * Cd + 9 * Cm) * (Y + W.edge) := by
    have b1 := h9 W (hA.mono (by simp)) S hmem
    have b2 := hdef W (hA.mono (by simp)) y hy hy1 hG1 hD z S hz hS hSA hzE
    have b3 : ms S * W.edge ≤ Cm * W.edge := by gcongr
    have b4 : 0 ≤ 9 * Cm * Y := by positivity
    linarith
  -- third term
  have t3 : W.E (fun n => ∑ s ∈ S with s ∣ n, ind (n / s ∈ G3)) ≤ 2 * Cm * (Y + W.edge) := by
    have b1 := (abs_le.mp (hfam W (hA.mono (by simp)) S hmem1 (fun z => ind (z ∈ G3))
      (fun _ => ind_nonneg _) fun _ => ind_le_one _)).2
    have b2 : W.E (fun z => ind (z ∈ G3)) ≤ Y := le_trans hG3 hyY
    have b3 : ms S * W.edge ≤ Cm * W.edge := by gcongr
    have b4 : ms S * W.E (fun z => ind (z ∈ G3)) ≤ Cm * Y :=
      (mul_le_mul_of_nonneg_left b2 hms0).trans (mul_le_mul_of_nonneg_right hms hY)
    have b5 : 0 ≤ Cm * Y := by positivity
    have b6 : 0 ≤ Cm * W.edge := by positivity
    linarith
  have hb : W.E (badCount S) = W.E (fun n => badCount S n) := rfl
  rw [hb]
  linarith

end E424
end

section
/-
# Section 5: rigidity on a window (Lemmas 18-25), umbrella
-/
end

section
/-
# Proposition D, proved from the lemmas of section 5
-/

open Finset Filter

namespace E424

theorem D_add {η N0 : ℝ} (hη : 0 < η) {W : Win} (h : W.Adm η N0) (a b : ℕ) :
    W.D (a + b) ≤ W.D a + W.D b + 4 * a / (W.lo * W.len) := by
  have hL := h.len_pos hη
  have hlo := h.lo_pos
  have h1 : W.D (a + b) ≤ W.D a + W.E fun n => ind (F (n + a + b) ≠ F (n + a)) := by
    unfold Win.D
    rw [← Win.E_add]
    refine Win.E_mono hL.le fun n _ => ?_
    refine le_trans (ind_mono ?_) (ind_or_le _ _)
    intro hne
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    exact hne (by rw [← add_assoc, hcon.2, hcon.1])
  have h2 := abs_le.mp (L17_shift W (by linarith [h.three_le]) h.lo_lt.le a
    (fun n => ind (F (n + b) ≠ F n)) 1 fun n => by
      rw [abs_of_nonneg (ind_nonneg _)]; exact ind_le_one _)
  have h3 : (W.E fun n => ind (F (n + a + b) ≠ F (n + a))) ≤ W.D b + 4 * a / (W.lo * W.len) := by
    unfold Win.D Win.E
    rw [← div_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hL.le
    have := h2.2
    beta_reduce at this
    rw [mul_one] at this
    linarith
  linarith

theorem D_zero (W : Win) : W.D 0 = 0 := by
  simp [Win.D, Win.E, Win.sum, ind]

/-- **Lemma 24**, final form. -/
theorem L24 (K η : ℝ) (hη : 0 < η) : ∃ C > 0, ∃ N0 : ℝ, ∀ W J T x, Setup K η N0 W J T x →
    ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ W.lo ^ (0.01 : ℝ) →
      W.D h ≤ C * (1 + Real.log h) * dp W J x := by
  obtain ⟨C1, hC1, N1, h1⟩ := L23 K η hη
  obtain ⟨C2, hC2, N2, h2⟩ := L24_double K η hη
  refine ⟨2 * (C1 + C2 + 1), by positivity, max (max N1 N2) (4 / η), fun W J T x hS => ?_⟩
  have hS1 := hS.mono ((le_max_left N1 N2).trans (le_max_left _ (4 / η)))
  have hS2 := hS.mono ((le_max_right N1 N2).trans (le_max_left _ (4 / η)))
  have hd := hS.dp_pos
  have hD1 := h1 W J T x hS1
  have hsm := (small_le_edge hη (hS.adm.mono (le_max_right _ _)) le_rfl).trans hS.edge_le_dp
  have key : ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ W.lo ^ (0.01 : ℝ) →
      W.D h ≤ (C1 + C2 + 1) * (1 + Nat.log 2 h) * dp W J x := by
    intro h
    induction h using Nat.strong_induction_on with
    | _ h ih =>
      intro hh hle
      rcases Nat.lt_or_ge h 2 with hlt | hge
      · have : h = 1 := by omega
        subst this
        simp only [Nat.log_one_right, Nat.cast_zero, add_zero, mul_one]
        nlinarith
      · obtain ⟨m, hm⟩ : ∃ m, m = h / 2 := ⟨_, rfl⟩
        have hm1 : 1 ≤ m := by omega
        have hmh : m < h := by omega
        have hmle : (m : ℝ) ≤ W.lo ^ (0.01 : ℝ) := le_trans (by exact_mod_cast hmh.le) hle
        have hlog : Nat.log 2 h = Nat.log 2 m + 1 := by
          rw [Nat.log_of_one_lt_of_le (by norm_num) hge, hm]
        have e1 := ih m hmh hm1 hmle
        have e2 := h2 W J T x hS2 m hm1 hmle
        have e3 : W.D h ≤ W.D (2 * m) + (C1 + 1) * dp W J x := by
          rcases Nat.even_or_odd' h with ⟨c, hc | hc⟩
          · have : 2 * m = h := by omega
            rw [this]; nlinarith
          · have : h = 1 + 2 * m := by omega
            rw [this]
            have := D_add hη hS.adm 1 (2 * m)
            rw [Nat.cast_one, mul_one] at this
            linarith
        rw [hlog]; push_cast
        nlinarith
  intro h hh hle
  refine (key h hh hle).trans ?_
  have hlog : (Nat.log 2 h : ℝ) ≤ 2 * Real.log h := by
    have e1 : (2 : ℝ) ^ Nat.log 2 h ≤ h := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have e2 := Real.log_le_log (by positivity) e1
    rw [Real.log_pow] at e2
    have := Real.log_two_gt_d9
    have : (0 : ℝ) ≤ Nat.log 2 h := Nat.cast_nonneg _
    nlinarith
  have hlogh : 0 ≤ Real.log h := Real.log_nonneg (by exact_mod_cast hh)
  have : 1 + (Nat.log 2 h : ℝ) ≤ 2 * (1 + Real.log h) := by linarith
  calc (C1 + C2 + 1) * (1 + Nat.log 2 h) * dp W J x
      ≤ (C1 + C2 + 1) * (2 * (1 + Real.log h)) * dp W J x := by gcongr
    _ = _ := by ring

/-- `x ≤ A + B x^{3/4}` implies `x ≤ 2A + 16 B^4`. -/
theorem bootstrap {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a)
    (h : x ≤ a + b * x ^ (3 / 4 : ℝ)) : x ≤ 2 * a + 16 * b ^ 4 := by
  rcases le_or_gt (x / 2) a with h1 | h1
  · have : 0 ≤ 16 * b ^ 4 := by positivity
    linarith
  · have hx0 : 0 < x := by linarith
    have h2 : x / 2 ≤ b * x ^ (3 / 4 : ℝ) := by linarith
    set u := x ^ (1 / 4 : ℝ) with hu
    have hu0 : 0 < u := Real.rpow_pos_of_pos hx0 _
    have hx4 : x = u ^ 4 := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
    have hx3 : x ^ (3 / 4 : ℝ) = u ^ 3 := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
    rw [hx3, hx4] at h2
    have h3 : u ≤ 2 * b := by
      have : u ^ 3 * u ≤ u ^ 3 * (2 * b) := by nlinarith
      exact le_of_mul_le_mul_left this (by positivity)
    have h4 : u ^ 4 ≤ (2 * b) ^ 4 := pow_le_pow_left₀ hu0.le h3 4
    rw [hx4]; nlinarith

/-- **Lemma 25**: `δ' ≤ C (J⁻² log³ J + edge)` for the least admissible `x`. -/
theorem L25 (K η : ℝ) (hη : 0 < η) : ∃ C > 0, ∃ N0 : ℝ, ∀ (W : Win) (J : ℕ) (T : ℕ → Finset ℕ),
    W.Adm η N0 → 3 ≤ J → (J : ℝ) ≤ K * Real.log (Real.log W.lo) →
    (54 * (J : ℝ) ^ 6 ≤ W.lo ^ (0.01 : ℝ)) →
    (∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 → RigHyp K W J ρ (T ρ)) →
    ∃ x, Setup K η N0 W J T x ∧ dp W J x ≤ C * (Real.log J ^ 3 / (J : ℝ) ^ 2 + W.edge) := by
  obtain ⟨C1, hC1, N1, h21⟩ := L21 K η hη
  obtain ⟨C2, hC2, N2, h24⟩ := L24 K η hη
  obtain ⟨C3, hC3, N3, h25⟩ := L25_step K η hη
  set Cy := C1 + 12 * C2 with hCy
  have hCy0 : 0 < Cy := by positivity
  set Cb := C3 * Cy ^ (3 / 4 : ℝ) with hCb
  have hCb0 : 0 < Cb := by positivity
  refine ⟨4 * (C3 + 1) + 16 * Cb ^ 4, by positivity, max (max N1 N2) N3, ?_⟩
  intro W J T hW hJ3 hJK hJ6 hrig
  -- choose `x` as the maximum of the unknowns
  set I : Finset (ℕ × ℕ) := ({53, 23} : Finset ℕ) ×ˢ range 54 with hI
  have hIne : I.Nonempty := ⟨(53, 0), by simp [hI]⟩
  obtain ⟨p0, hp0, hmax⟩ := exists_max_image I (fun p => Dl W (T p.1) p.2) hIne
  set x := Dl W (T p0.1) p0.2 with hx
  have hρ0 : p0.1 = 53 ∨ p0.1 = 23 := by
    have := (mem_product.mp hp0).1; simpa using this
  have ha0 : p0.2 < 54 := mem_range.mp (mem_product.mp hp0).2
  have hx0 : 0 ≤ x := div_nonneg (abs_nonneg _) (ms_nonneg _)
  have hS : Setup K η (max (max N1 N2) N3) W J T x := by
    refine ⟨hW, hJ3, hJK, hrig, hx0, fun ρ hρ a ha => hmax (ρ, a) ?_⟩
    simp only [hI, mem_product, mem_range]
    exact ⟨by simpa using hρ, ha⟩
  refine ⟨x, hS, ?_⟩
  have hS1 := hS.mono ((le_max_left N1 N2).trans (le_max_left _ N3))
  have hS2 := hS.mono ((le_max_right N1 N2).trans (le_max_left _ N3))
  have hS3 := hS.mono (le_max_right _ N3)
  have hd := hS.dp_pos
  have hedge := edge_pos hW
  have hJ0 : (0 : ℝ) < J := by positivity
  have hJ3' : (3 : ℝ) ≤ J := by exact_mod_cast hJ3
  have hlJ : 1 ≤ Real.log J := by
    rw [Real.le_log_iff_exp_le hJ0]; linarith [Real.exp_one_lt_d9]
  set d := dp W J x with hdd
  set y := Cy * Real.log J * d with hy
  have hyD : ∀ h ≤ 54 * J ^ 6, W.D h ≤ y := by
    intro h hh
    rcases Nat.eq_zero_or_pos h with rfl | hpos
    · rw [D_zero]; positivity
    · have hhR : (h : ℝ) ≤ 54 * (J : ℝ) ^ 6 := by exact_mod_cast hh
      refine (h24 W J T x hS2 h hpos (hhR.trans hJ6)).trans ?_
      have hh0 : (0 : ℝ) < h := by exact_mod_cast hpos
      have hl : Real.log h ≤ 10 * Real.log J := by
        have e1 : (h : ℝ) ≤ (J : ℝ) ^ 10 := by
          refine hhR.trans ?_
          have : (54 : ℝ) ≤ (J : ℝ) ^ 4 := by
            calc (54 : ℝ) ≤ 3 ^ 4 := by norm_num
              _ ≤ _ := by gcongr
          calc 54 * (J : ℝ) ^ 6 ≤ (J : ℝ) ^ 4 * (J : ℝ) ^ 6 := by gcongr
            _ = (J : ℝ) ^ 10 := by ring
        have e2 := Real.log_le_log hh0 e1
        rw [Real.log_pow] at e2
        exact_mod_cast e2
      have : C2 * (1 + Real.log h) ≤ Cy * Real.log J := by rw [hCy]; nlinarith
      rw [hy]
      exact mul_le_mul_of_nonneg_right this hd.le
  have hyG : W.mu G1 ≤ y := by
    refine (h21 W J T x hS1).1.trans ?_
    rw [hy]
    refine mul_le_mul_of_nonneg_right ?_ hd.le
    rw [hCy]; nlinarith
  have hstep := h25 W J T x hS3 y hyD hyG p0.1 hρ0 p0.2 ha0
  rw [← hx] at hstep
  have hJ2 : (J : ℝ) ^ (-(2 : ℝ)) = 1 / (J : ℝ) ^ 2 := by
    rw [Real.rpow_neg hJ0.le, one_div]; norm_num
  rw [hJ2] at hstep
  have hypow : y ^ (3 / 4 : ℝ) = Cy ^ (3 / 4 : ℝ) * Real.log J ^ (3 / 4 : ℝ) * d ^ (3 / 4 : ℝ) := by
    rw [hy, Real.mul_rpow (by positivity) hd.le, Real.mul_rpow hCy0.le (by linarith)]
  set b := Cb * ((J : ℝ) ^ (-(1 / 2) : ℝ) * Real.log J ^ (3 / 4 : ℝ)) with hb
  have hb0 : 0 ≤ b := by
    have : 0 ≤ Real.log J := by linarith
    positivity
  have hineq : d ≤ (C3 + 1) * (1 / (J : ℝ) ^ 2 + W.edge) + b * d ^ (3 / 4 : ℝ) := by
    have e : C3 * ((J : ℝ) ^ (-(1 / 2) : ℝ) * y ^ (3 / 4 : ℝ)) = b * d ^ (3 / 4 : ℝ) := by
      rw [hypow, hb, hCb]; ring
    have e2 : d = x + 1 / (J : ℝ) ^ 2 + W.edge := rfl
    nlinarith
  have hfin := bootstrap hd.le (by positivity) hineq
  have hb4 : b ^ 4 = Cb ^ 4 * (Real.log J ^ 3 / (J : ℝ) ^ 2) := by
    have e1 : ((J : ℝ) ^ (-(1 / 2) : ℝ)) ^ 4 = 1 / (J : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le,
        show (-(1 / 2) : ℝ) * ((4 : ℕ) : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hJ0.le,
        Real.rpow_natCast, one_div]
    have e2 : (Real.log J ^ (3 / 4 : ℝ)) ^ 4 = Real.log J ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
        show (3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have e3 : b ^ 4 = Cb ^ 4 * (((J : ℝ) ^ (-(1 / 2) : ℝ)) ^ 4 * (Real.log J ^ (3 / 4 : ℝ)) ^ 4) := by
      rw [hb]; ring
    rw [e3, e1, e2]; ring
  rw [hb4] at hfin
  have hlog3 : 1 / (J : ℝ) ^ 2 ≤ Real.log J ^ 3 / (J : ℝ) ^ 2 := by
    gcongr; exact one_le_pow₀ hlJ
  have hq0 : 0 ≤ Real.log J ^ 3 / (J : ℝ) ^ 2 := by positivity
  have hCb4 : 0 ≤ Cb ^ 4 := by positivity
  nlinarith

/-- The function controlling all of Proposition D, in `t = log log lo`, tends to 0. -/
theorem rate_tendsto (a b c : ℝ) : Tendsto
    (fun t : ℝ => a * (1 + b * t) * (c * t ^ (-(3 / 2) : ℝ) + Real.exp (-(1 / 3) * t))) atTop (nhds 0) := by
  have h1 : Tendsto (fun t : ℝ => t ^ (-(3 / 2) : ℝ)) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have h2 : Tendsto (fun t : ℝ => t ^ (-(1 / 2) : ℝ)) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have h3 : Tendsto (fun t : ℝ => Real.exp (-(1 / 3) * t)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have h4 : Tendsto (fun t : ℝ => t * Real.exp (-(1 / 3) * t)) atTop (nhds 0) := by
    have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1 / 3) (by norm_num)
    refine this.congr fun t => ?_
    rw [Real.rpow_one]
  have h5 : Tendsto (fun t : ℝ => a * c * t ^ (-(3 / 2) : ℝ) + a * b * c * t ^ (-(1 / 2) : ℝ) +
      a * Real.exp (-(1 / 3) * t) + a * b * (t * Real.exp (-(1 / 3) * t))) atTop (nhds 0) := by
    simpa using (((h1.const_mul (a * c)).add (h2.const_mul (a * b * c))).add (h3.const_mul a)).add
      (h4.const_mul (a * b))
  refine h5.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have : t ^ (-(1 / 2) : ℝ) = t * t ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_one_add' ht.le (by norm_num)]; norm_num
  rw [this]; ring

set_option maxHeartbeats 2000000 in
/-- **Proposition D.** -/
theorem PropD (hL11_in : ∃ cS > 0, ∃ z0 : ℝ, ∀ z ≥ z0, ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 → ∃ S : Finset ℕ, BlockFam cS z ρ S) (η : ℝ) (hη : 0 < η) (C3 : ℕ) (e : ℝ) (he : 0 < e) : ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 →
    (W.mu (Es 2) ≤ e ∧ W.mu (Es 3) ≤ e ∧ W.mu (Es 9) ≤ e ∧
      W.mu G1 ≤ e ∧ W.mu G2 ≤ e ∧ W.mu G3 ≤ e) ∧
    (∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ Real.log W.lo ^ C3 → W.D h ≤ e) ∧
    (∀ (z : ℝ) (S : Finset ℕ), 3 ≤ z → IsFam z S → (∀ s ∈ S, s ∈ A ∧ s % 3 = 2) →
      z ^ 200 ≤ Real.exp (Real.sqrt (Real.log W.lo)) → W.E (badCount S) ≤ e) := by
  obtain ⟨K, hK1, hrig⟩ := exists_rig hL11_in
  obtain ⟨N1, hrig⟩ := hrig η hη
  obtain ⟨C20, hC20, N2, h20⟩ := L20 K η hη
  obtain ⟨C21, hC21, N3, h21⟩ := L21 K η hη
  obtain ⟨C24, hC24, N4, h24⟩ := L24 K η hη
  obtain ⟨C25, hC25, N5, h25⟩ := L25 K η hη
  obtain ⟨Cf, hCf, N6, hfam⟩ := famRigid η hη
  -- the target smallness `y`
  set y : ℝ := min (min 1 e) ((e / (2 * Cf)) ^ (4 / 3 : ℝ)) with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hye : y ≤ e := (min_le_left _ _).trans (min_le_right _ _)
  have hyf : Cf * y ^ (3 / 4 : ℝ) ≤ e / 2 := by
    have e1 : y ^ (3 / 4 : ℝ) ≤ ((e / (2 * Cf)) ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow hy0.le (min_le_right _ _) (by norm_num)
    rw [← Real.rpow_mul (by positivity)] at e1
    norm_num at e1
    calc Cf * y ^ (3 / 4 : ℝ) ≤ Cf * (e / (2 * Cf)) := by gcongr
      _ = e / 2 := by field_simp
  set Cm : ℝ := (C20 + C21 + C24) * C25 with hCm
  have hCm0 : 0 < Cm := by positivity
  set c : ℝ := 216 * K ^ (3 / 2 : ℝ) with hc
  -- everything that has to hold for large `lo`
  have hll : Tendsto (fun lo : ℝ => Real.log (Real.log lo)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have ev1 := hll.eventually ((rate_tendsto Cm (C3 + 2) c).eventually (gt_mem_nhds hy0))
  have ev2 : ∀ᶠ lo : ℝ in atTop, 54 * (K * Real.log (Real.log lo)) ^ 6 ≤ lo ^ (0.01 : ℝ) := by
    have h := isLittleO_log_rpow_rpow_atTop (6 : ℝ) (show (0 : ℝ) < 0.01 by norm_num)
    have h' := h.bound (show 0 < 1 / (54 * K ^ 6) by positivity)
    filter_upwards [h', eventually_ge_atTop (Real.exp 1), hll.eventually_ge_atTop 0] with lo h1 h2 h3
    have hlo : 0 < lo := (Real.exp_pos 1).trans_le h2
    have hl : 1 ≤ Real.log lo := by rwa [Real.le_log_iff_exp_le hlo]
    have hl2 : Real.log (Real.log lo) ≤ Real.log lo := Real.log_le_self (by linarith)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
    calc 54 * (K * Real.log (Real.log lo)) ^ 6 ≤ 54 * (K * Real.log lo) ^ 6 := by gcongr
      _ = 54 * K ^ 6 * Real.log lo ^ 6 := by ring
      _ ≤ 54 * K ^ 6 * (1 / (54 * K ^ 6) * lo ^ (0.01 : ℝ)) := by gcongr
      _ = lo ^ (0.01 : ℝ) := by field_simp
  have ev3 : ∀ᶠ lo : ℝ in atTop, Real.log lo ^ C3 ≤ lo ^ (0.01 : ℝ) ∧ Real.log lo ^ 2 ≤ lo ^ (0.01 : ℝ) := by
    have h := isLittleO_log_rpow_rpow_atTop (C3 : ℝ) (show (0 : ℝ) < 0.01 by norm_num)
    have g := isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0 : ℝ) < 0.01 by norm_num)
    filter_upwards [h.bound one_pos, g.bound one_pos, eventually_ge_atTop 1] with lo h1 h2 h3
    have hl : 0 ≤ Real.log lo := Real.log_nonneg h3
    have hlo : 0 ≤ lo := by linarith
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul,
      Real.rpow_natCast] at h1
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
    exact ⟨h1, h2⟩
  have ev4 := Real.tendsto_log_atTop.eventually_ge_atTop (100 : ℝ)
  have ev5 := hll.eventually_ge_atTop (1 : ℝ)
  have ev6 := Real.tendsto_log_atTop.eventually
    ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).eventually
      (gt_mem_nhds (show 0 < e / (2 * Cf) by positivity)))
  obtain ⟨Nv, hNv⟩ := eventually_atTop.mp
    (((ev1.and ev2).and (ev3.and ev4)).and (ev5.and ev6))
  refine ⟨max Nv (max N1 (max N2 (max N3 (max N4 (max N5 N6))))), fun W hW => ?_⟩
  have m0 : Nv ≤ W.lo := (le_max_left _ _).trans hW.le_lo
  obtain ⟨⟨⟨a1, a2⟩, ⟨a3, a3'⟩, a4⟩, a5, a6⟩ := hNv W.lo m0
  have hW1 : W.Adm η N1 := hW.mono (by simp)
  have hW2 : W.Adm η N2 := hW.mono (by simp)
  have hW3 : W.Adm η N3 := hW.mono (by simp)
  have hW4 : W.Adm η N4 := hW.mono (by simp)
  have hW5 : W.Adm η N5 := hW.mono (by simp)
  have hW6 : W.Adm η N6 := hW.mono (by simp)
  obtain ⟨J, T, hJ3, hJK, hKJ, hR⟩ := hrig W hW1
  set t := Real.log (Real.log W.lo) with ht
  have ht0 : 0 < t := by linarith
  have hJ0 : (0 : ℝ) < J := by positivity
  obtain ⟨x, hS, hd⟩ := h25 W J T hW5 hJ3 hJK (le_trans (by gcongr) a2) hR
  have hdpos := hS.dp_pos
  set d := dp W J x with hdd
  -- bound for `d`
  have hedge : W.edge = Real.exp (-(1 / 3) * t) := by
    unfold Win.edge
    rw [Real.rpow_def_of_pos (by linarith), ← ht, mul_comm]
  have hdt : d ≤ C25 * (c * t ^ (-(3 / 2) : ℝ) + Real.exp (-(1 / 3) * t)) := by
    refine hd.trans ?_
    rw [hedge]
    gcongr
    have hlJ : Real.log J ≤ 6 * (J : ℝ) ^ (1 / 6 : ℝ) := by
      have := Real.log_le_rpow_div hJ0.le (show (0 : ℝ) < 1 / 6 by norm_num)
      linarith [this]
    have hlJ0 : 0 ≤ Real.log J := Real.log_nonneg (by
      have : (3 : ℝ) ≤ J := by exact_mod_cast hJ3
      linarith)
    have e1 : Real.log J ^ 3 ≤ 216 * (J : ℝ) ^ (1 / 2 : ℝ) := by
      calc Real.log J ^ 3 ≤ (6 * (J : ℝ) ^ (1 / 6 : ℝ)) ^ 3 := pow_le_pow_left₀ hlJ0 hlJ 3
        _ = 216 * ((J : ℝ) ^ (1 / 6 : ℝ)) ^ 3 := by ring
        _ = 216 * (J : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]; norm_num
    have e2 : Real.log J ^ 3 / (J : ℝ) ^ 2 ≤ 216 * (J : ℝ) ^ (-(3 / 2) : ℝ) := by
      rw [div_le_iff₀ (by positivity), mul_assoc, ← Real.rpow_natCast (J : ℝ) 2, ← Real.rpow_add hJ0]
      refine e1.trans (le_of_eq ?_)
      norm_num
    refine e2.trans ?_
    rw [hc, mul_assoc]
    gcongr
    have e3 : t / K ≤ J := by rw [div_le_iff₀ (by linarith)]; linarith
    calc (J : ℝ) ^ (-(3 / 2) : ℝ) ≤ (t / K) ^ (-(3 / 2) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) e3 (by norm_num)
      _ = K ^ (3 / 2 : ℝ) * t ^ (-(3 / 2) : ℝ) := by
          rw [Real.div_rpow ht0.le (by linarith), Real.rpow_neg (by linarith : (0:ℝ) ≤ K)]
          field_simp
  have hC3 : (0 : ℝ) ≤ C3 := Nat.cast_nonneg _
  have hmain : (C20 + C21 + C24) * (1 + (C3 + 2) * t) * d ≤ y := by
    refine le_trans ?_ a1.le
    rw [hCm]
    calc (C20 + C21 + C24) * (1 + (C3 + 2) * t) * d
        ≤ (C20 + C21 + C24) * (1 + (C3 + 2) * t) *
          (C25 * (c * t ^ (-(3 / 2) : ℝ) + Real.exp (-(1 / 3) * t))) := by gcongr
      _ = _ := by ring
  have hfac : ∀ c' : ℝ, 0 ≤ c' → c' ≤ C20 + C21 + C24 → c' * d ≤ y := fun c' h0 h1 => by
    refine le_trans ?_ hmain
    refine mul_le_mul_of_nonneg_right ?_ hdpos.le
    have : 1 ≤ 1 + (C3 + 2) * t := by
      have : 0 ≤ (C3 + 2) * t := by positivity
      linarith
    nlinarith
  have hS' : ∀ N', W.Adm η N' → Setup K η N' W J T x := fun N' h =>
    ⟨h, hS.three_le, hS.J_le, hS.rig, hS.x_nonneg, hS.bound⟩
  have hlo1 : 1 ≤ Real.log W.lo := hW.one_lt_log.le
  have hDm : ∀ m : ℕ, m ≤ C3 + 2 → Real.log W.lo ^ m ≤ W.lo ^ (0.01 : ℝ) → ∀ h : ℕ, 1 ≤ h →
      (h : ℝ) ≤ Real.log W.lo ^ m → W.D h ≤ y := by
    intro m hm hm' h hh hle
    refine (h24 W J T x (hS' N4 hW4) h hh (hle.trans hm')).trans ?_
    refine le_trans ?_ hmain
    have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
    have hl : Real.log h ≤ (C3 + 2) * t := by
      have e1 := Real.log_le_log hh0 hle
      rw [Real.log_pow, ← ht] at e1
      refine e1.trans ?_
      gcongr
      exact_mod_cast hm
    have hl0 : 0 ≤ Real.log h := Real.log_nonneg (by exact_mod_cast hh)
    refine mul_le_mul_of_nonneg_right ?_ hdpos.le
    have : C24 ≤ C20 + C21 + C24 := by linarith
    gcongr
  have h21' := h21 W J T x (hS' N3 hW3)
  have hE : ∀ s : ℕ, s = 2 ∨ s = 3 ∨ s = 9 → W.mu (Es s) ≤ y := fun s hs =>
    (h20 W J T x (hS' N2 hW2) s hs).trans (hfac C20 hC20.le (by linarith))
  have hG : ∀ S : Set ℕ, W.mu S ≤ C21 * dp W J x → W.mu S ≤ y := fun S h =>
    h.trans (hfac C21 hC21.le (by linarith))
  refine ⟨⟨(hE 2 (by simp)).trans hye, (hE 3 (by simp)).trans hye, (hE 9 (by simp)).trans hye,
    (hG _ h21'.1).trans hye, (hG _ h21'.2.1).trans hye, (hG _ h21'.2.2).trans hye⟩,
    fun h hh hle => (hDm C3 (by omega) a3 h hh hle).trans hye, fun z S hz hfamS hSA hzs => ?_⟩
  have h100 : ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ 100 * Real.log W.lo → W.D h ≤ y := fun h hh hle =>
    hDm 2 (by omega) a3' h hh (hle.trans (by nlinarith))
  have := hfam W hW6 y hy0.le hy1 (hE 3 (by simp)) (hE 9 (by simp)) (hG _ h21'.1) (hG _ h21'.2.2)
    h100 z S hz hfamS hSA hzs
  refine this.trans ?_
  have a6' : W.edge < e / (2 * Cf) := a6
  have : Cf * W.edge ≤ e / 2 := by
    calc Cf * W.edge ≤ Cf * (e / (2 * Cf)) := by gcongr
      _ = e / 2 := by field_simp
  linarith

end E424
end

section
/-
# Section 6: extremal windows (`β*`, Lemma 26, cutting), all proved
-/

open Finset

namespace E424

/-- Cutting lemma: if `W.sum g ≤ c W.len` for all windows of ratio in `[η, tη]`, then for all windows of
ratio at least `η`. Pieces of length exactly `η log lo` are cut off from the left. -/
theorem cut_windows {η t c N : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 1000) (ht : 21 / 10 ≤ t) (g : ℕ → ℝ)
    (H : ∀ W : Win, 3 ≤ W.lo → W.lo < W.hi → N ≤ W.lo → η * Real.log W.lo ≤ W.len →
      W.len ≤ t * η * Real.log W.lo → W.sum g ≤ c * W.len) :
    ∀ W : Win, 3 ≤ W.lo → W.lo < W.hi → N ≤ W.lo → η * Real.log W.lo ≤ W.len →
      W.sum g ≤ c * W.len := by
  have key : ∀ n : ℕ, ∀ W : Win, W.len ≤ n * η → 3 ≤ W.lo → W.lo < W.hi → N ≤ W.lo →
      η * Real.log W.lo ≤ W.len → W.sum g ≤ c * W.len := by
    intro n
    induction n with
    | zero =>
        intro W hn h3 hlt _ hl
        exfalso
        have hl1 : 1 < Real.log W.lo := by
          rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith [Real.exp_one_lt_d9]
        have : W.len ≤ 0 := by simpa using hn
        nlinarith
    | succ n ih =>
        intro W hn h3 hlt hN hl
        by_cases hsmall : W.len ≤ t * η * Real.log W.lo
        · exact H W h3 hlt hN hl hsmall
        · rw [not_le] at hsmall
          have hlo : 0 < W.lo := by linarith
          have hl1 : 1 < Real.log W.lo := by
            rw [Real.lt_log_iff_exp_lt hlo]; linarith [Real.exp_one_lt_d9]
          set ℓ := η * Real.log W.lo with hℓ
          have hℓ0 : 0 < ℓ := by positivity
          set m := W.lo * Real.exp ℓ with hm
          have hm0 : 0 < m := by positivity
          have hlm : W.lo < m := by
            have := Real.add_one_lt_exp hℓ0.ne'
            rw [hm]; nlinarith
          have hlogm : Real.log m = Real.log W.lo + ℓ := by
            rw [hm, Real.log_mul hlo.ne' (Real.exp_pos _).ne', Real.log_exp]
          have hlen : W.len = Real.log W.hi - Real.log W.lo := Real.log_div (by linarith) hlo.ne'
          have hmhi : m < W.hi := by
            rw [← Real.log_lt_log_iff hm0 (by linarith), hlogm]
            have : ℓ < W.len := by
              refine lt_of_le_of_lt ?_ hsmall
              rw [hℓ, mul_assoc]; nlinarith
            linarith
          have h1len : (Win.mk W.lo m).len = ℓ := by
            simp only [Win.len]
            rw [Real.log_div hm0.ne' hlo.ne', hlogm]; ring
          have h2len : (Win.mk m W.hi).len = W.len - ℓ := by
            simp only [Win.len]
            rw [Real.log_div (by linarith) hm0.ne', Real.log_div (by linarith) hlo.ne', hlogm]; ring
          have hA := H ⟨W.lo, m⟩ h3 hlm hN h1len.ge (by
            rw [h1len, hℓ]; change _ ≤ t * η * Real.log W.lo; nlinarith)
          have hB := ih ⟨m, W.hi⟩ (by
              rw [h2len]; push_cast at hn
              have : η ≤ ℓ := by rw [hℓ]; nlinarith
              linarith) (by change 3 ≤ m; linarith) hmhi (by change N ≤ m; linarith) (by
              rw [h2len]; change η * Real.log m ≤ _
              rw [hlogm]
              have e1 : t * η * Real.log W.lo = t * ℓ := by rw [hℓ]; ring
              rw [e1] at hsmall
              have e2 : η * (Real.log W.lo + ℓ) = ℓ + η * ℓ := by rw [hℓ]; ring
              rw [e2]; nlinarith)
          have hsum := Win.sum_concat (g := g) hlm.le hmhi.le
          have : W.sum g = (Win.mk W.lo m).sum g + (Win.mk m W.hi).sum g := by rw [hsum]
          rw [this]
          rw [h1len] at hA
          rw [h2len] at hB
          nlinarith
  intro W h3 hlt hN hl
  obtain ⟨n, hn⟩ := exists_nat_ge (W.len / η)
  exact key n W (by rw [div_le_iff₀ hη] at hn; linarith) h3 hlt hN hl

/-- The window `(lo, lo^{1+η}]`. -/
theorem exists_adm {η : ℝ} (hη : 0 < η) (N : ℝ) : ∃ W : Win, W.Adm η N := by
  set lo := max 3 N with hlo
  have h3 : 3 ≤ lo := le_max_left _ _
  have hl0 : 0 < lo := by linarith
  have hl : 0 < Real.log lo := Real.log_pos (by linarith)
  have hlen : (Win.mk lo (lo * Real.exp (η * Real.log lo))).len = η * Real.log lo := by
    simp only [Win.len]
    rw [mul_div_cancel_left₀ _ hl0.ne', Real.log_exp]
  refine ⟨⟨lo, lo * Real.exp (η * Real.log lo)⟩, h3, ?_, le_max_right _ _, hlen.ge, ?_⟩
  · have := Real.add_one_lt_exp (show η * Real.log lo ≠ 0 by positivity)
    change lo < lo * _
    have : 0 < η * Real.log lo := by positivity
    nlinarith
  · rw [hlen]; change _ ≤ 8 * η * Real.log lo
    have : 0 < η * Real.log lo := by positivity
    linarith

/-- **β\*** (v2, section 6): upper and lower characterisation of the limsup. -/
theorem exists_beta (η : ℝ) (hη : 0 < η) : ∃ β : ℝ, 0 ≤ β ∧
    (∀ ε > 0, ∃ N : ℝ, ∀ W : Win, W.Adm η N → W.E F ≤ β + ε) ∧
    (∀ ε > 0, ∀ N : ℝ, ∃ W : Win, W.Adm η N ∧ β - ε ≤ W.E F) := by
  set V : ℕ → Set ℝ := fun N => {v | ∃ W : Win, W.Adm η N ∧ W.E F = v} with hV
  have hne : ∀ N, (V N).Nonempty := fun N => by
    obtain ⟨W, hW⟩ := exists_adm hη (N : ℝ); exact ⟨_, W, hW, rfl⟩
  have h0 : ∀ N, ∀ v ∈ V N, 0 ≤ v := by
    rintro N v ⟨W, hW, rfl⟩
    exact Win.E_nonneg (hW.len_pos hη).le fun n _ => F_nonneg n
  have hbd : ∀ N, BddAbove (V N) := fun N => by
    refine ⟨1 * (1 + 1 / (η * 3)), ?_⟩
    rintro v ⟨W, hW, rfl⟩
    refine (E_le_const hη hW zero_le_one fun n _ => F_le_one n).trans ?_
    have h1 := hW.three_le
    have h2 := hW.one_lt_log
    have h3 := hW.le_len
    gcongr
    all_goals nlinarith
  have hs0 : ∀ N, 0 ≤ sSup (V N) := fun N => by
    obtain ⟨v, hv⟩ := hne N
    exact (h0 N v hv).trans (le_csSup (hbd N) hv)
  have hbb : BddBelow (Set.range fun N => sSup (V N)) := ⟨0, by rintro _ ⟨N, rfl⟩; exact hs0 N⟩
  refine ⟨⨅ N, sSup (V N), le_ciInf hs0, fun ε hε => ?_, fun ε hε N => ?_⟩
  · obtain ⟨N, hN⟩ := exists_lt_of_ciInf_lt (show (⨅ N, sSup (V N)) < (⨅ N, sSup (V N)) + ε by linarith)
    exact ⟨N, fun W hW => (le_csSup (hbd N) ⟨W, hW, rfl⟩).trans hN.le⟩
  · obtain ⟨n, hn⟩ := exists_nat_ge N
    have h1 : (⨅ N, sSup (V N)) - ε < sSup (V n) := by
      have := ciInf_le hbb n
      linarith
    obtain ⟨v, ⟨W, hW, rfl⟩, hv⟩ := exists_lt_of_lt_csSup (hne n) h1
    exact ⟨W, hW.mono hn, hv.le⟩

/-- **Lemma 26**, choice of `W`, with ratio at most `2.1 η` (v2's `2η` is not attainable). -/
theorem L26 (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 1000) (β : ℝ)
    (hβ : ∀ ε > 0, ∀ N : ℝ, ∃ W : Win, W.Adm η N ∧ β - ε ≤ W.E F) (ε : ℝ) (hε : 0 < ε) (N : ℝ) :
    ∃ W : Win, W.Adm η N ∧ W.len ≤ 21 / 10 * η * Real.log W.lo ∧ β - ε ≤ W.E F := by
  by_contra hcon
  push Not at hcon
  obtain ⟨W, hW, hWE⟩ := hβ (ε / 2) (by positivity) N
  have := cut_windows hη hη1 le_rfl F (c := β - ε) (N := N) (fun W' h3 hlt hN hl hu => by
    have hl1 : 0 < η * Real.log W'.lo := mul_pos hη (Real.log_pos (by linarith))
    have hA : W'.Adm η N := ⟨h3, hlt, hN, hl, by linarith⟩
    have := hcon W' hA hu
    rw [Win.sum_eq_E_mul (hA.len_pos hη)]
    exact mul_le_mul_of_nonneg_right this.le (hA.len_pos hη).le) W hW.three_le hW.lo_lt hW.le_lo hW.le_len
  rw [Win.sum_eq_E_mul (hW.len_pos hη)] at this
  have := le_of_mul_le_mul_right this (hW.len_pos hη)
  linarith

/-- Extremality at level `N`: `E_W F ≤ β + ε` for all windows of `𝓦(N)`. -/
def Ext (η β ε Nε : ℝ) : Prop := ∀ W : Win, W.Adm η Nε → W.E F ≤ β + ε

end E424
end

section
/-
# Section 6: helpers for Lemma 27 (macroscopic rigidity)

`F_mul_le_of_not_bad` is the pointwise step of Lemma 27 (i). The other statements are the
analytic inputs of the proof, stated but not yet proved.
-/

open Finset

namespace E424

/-- Pointwise step of Lemma 27 (i). For `s ∈ A` with `9 ∤ s`, if `3n ∉ E_3` and `z ∉ G_3`
then `F (s z) ≤ F z`, where `n = s z`. -/
theorem F_mul_le_of_not_bad {s z : ℕ} (hs : s ∈ A) (hs9 : s % 9 ≠ 0) (hz : 1 ≤ z)
    (h3 : 3 * (s * z) ∉ Es 3) (hG : z ∉ G3) : F (s * z) ≤ F z := by
  by_cases hU : 3 * (s * z) ∈ U
  · have hfix : f (3 * (s * z)) = f (3 * (3 * (s * z)) - 1) := by
      by_contra hne
      exact h3 ⟨hU, hne⟩
    have h9U : 9 * z ∈ U := ⟨by omega, by omega⟩
    have hsne : s ≠ 9 * z := by
      intro h
      apply hs9
      rw [h]
      exact Nat.mul_mod_right 9 z
    have e1 : 3 * (3 * (s * z)) - 1 = s * (9 * z) - 1 := by
      rw [show 3 * (3 * (s * z)) = s * (9 * z) by ring]
    have hL4 : f (s * (9 * z) - 1) ≤ f (9 * z) := L4 hs h9U hsne
    have hFz : F (3 * z) = F z := by
      by_contra h
      exact hG h
    calc F (s * z) = f (3 * (s * z)) := rfl
      _ = f (3 * (3 * (s * z)) - 1) := hfix
      _ = f (s * (9 * z) - 1) := by rw [e1]
      _ ≤ f (9 * z) := hL4
      _ = F (3 * z) := by unfold F; rw [show 3 * (3 * z) = 9 * z by ring]
      _ = F z := hFz
  · have h0 : F (s * z) = 0 := by
      unfold F
      exact f_eq_zero_of_not_U hU
    rw [h0]
    exact F_nonneg z

/-- Family-sum identity: `E_W ∑_{s ∣ n} G(n/s) = ∑_s (1/s) E_{W/s} G`. Exact, no error term. -/
theorem E_family_eq (W : Win) (hlo : 0 < W.lo) (hhi : W.lo ≤ W.hi) (S : Finset ℕ)
    (hS : ∀ s ∈ S, 1 ≤ s) (G : ℕ → ℝ) :
    W.E (fun n => ∑ s ∈ S with s ∣ n, G (n / s)) = ∑ s ∈ S, 1 / (s : ℝ) * (W.div s).E G := by
  unfold Win.E
  rw [L17_family W hlo.le hhi S hS fun _ => G, sum_div]
  refine sum_congr rfl fun s hs => ?_
  have : (s : ℝ) ≠ 0 := by have := hS s hs; positivity
  rw [Win.len_div this]; ring

/-- Lemma 27 (step (c)): moving the window by `c` in log-scale changes `E_W G` by at most
`(2 log c + 4c/lo) / len`, for `0 ≤ G ≤ 1`. Used for `W/s` versus `W/Y`. -/
theorem E_div_diff (W : Win) (hlo : 0 < W.lo) (hhi : W.lo ≤ W.hi) (hL : 0 < W.len)
    (c : ℝ) (hc : 1 ≤ c) (G : ℕ → ℝ) (h0 : ∀ n, 0 ≤ G n) (h1 : ∀ n, G n ≤ 1) :
    |(W.div c).E G - W.E G| ≤ (2 * Real.log c + 4 * c / W.lo) / W.len := by
  have hc0 : 0 < c := by linarith
  have h := L17_div W hlo hhi c hc G h0 h1
  have hlg : 0 ≤ Real.log c := Real.log_nonneg hc
  unfold Win.E
  rw [Win.len_div hc0.ne', ← sub_div, abs_div, abs_of_pos hL]
  refine div_le_div_of_nonneg_right (h.trans ?_) hL.le
  have : c / W.lo ≤ 4 * c / W.lo := by gcongr; linarith
  linarith

end E424
end

section
/-
# Section 6: the shift argument of Lemma 27 (b)

`F_rc_ge`: `E_W[F r_T] ≥ m_T E_W F - error`, for a single family `T`, by shifting `n` by `h ≤ H` and
Lemma 15. The constant `C` is absolute.
-/

open Finset

namespace E424

/-- Lemma 27 (step (b)): `E_W[F r_T] ≥ m_T E_W F - error`, the error coming from `D_W(h)` for
`h ≤ H` (shifts by `h`) and Lemma 15 for the averaged `r_T`. `B` bounds `r_T` on `[1, hi + H]`. -/
theorem F_rc_ge : ∃ C > 0, ∀ (W : Win) (T : Finset ℕ), IsBlocks 1 T → 1 ≤ W.lo → W.lo ≤ W.hi →
    1 ≤ W.len → ∀ H : ℕ, 1 ≤ H → ∀ B : ℝ, 0 ≤ B →
    (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ W.hi + H → rc T n ≤ B) →
    ∀ M : ℝ, (∀ h : ℕ, 1 ≤ h → h ≤ H → W.D h ≤ M) →
    ms T * W.E F - C * (1 / Real.sqrt H + B * M + B * H / (W.lo * W.len)
      + (T.card : ℝ) ^ 2 * Real.sqrt H / (W.lo * W.len)) ≤ W.E (fun n => F n * rc T n) := by
  obtain ⟨C1, hC1, hL15⟩ := L15
  refine ⟨4 + C1, by positivity, fun W T hT hlo hhi hL H hH B hB0 hB M hM => ?_⟩
  have hlo0 : 0 < W.lo := by linarith
  have hhi0 : 0 ≤ W.hi := by linarith
  have hL0 : 0 < W.len := by linarith
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  set s0 := Real.sqrt H with hs0
  have hs0pos : 0 < s0 := Real.sqrt_pos.mpr hH0
  have hs0sq : s0 ^ 2 = H := Real.sq_sqrt hH0.le
  set rb : ℕ → ℝ := fun n => min (rc T n) B with hrb
  have rb0 : ∀ n, 0 ≤ rb n := fun n => le_min (rc_nonneg T n) hB0
  have rbB : ∀ n, rb n ≤ B := fun n => min_le_right _ _
  have rb_eq : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ W.hi + H → rb n = rc T n :=
    fun n h1 h2 => min_eq_left (hB n h1 h2)
  have hpts : ∀ n ∈ W.pts, 1 ≤ n ∧ (n : ℝ) ≤ W.hi := fun n hn => by
    rw [Win.mem_pts hlo0.le hhi0] at hn
    refine ⟨?_, hn.2⟩
    have : (0 : ℝ) < n := by linarith [hn.1]
    exact_mod_cast this
  have hM0 : 0 ≤ M := (Win.E_nonneg hL0.le fun _ _ => ind_nonneg _ : 0 ≤ W.D 1).trans (hM 1 le_rfl hH)
  -- one shift
  have hstep : ∀ h ∈ Icc 1 H, W.sum (fun n => F n * rb (n + h)) ≤
      W.sum (fun n => F n * rb n) + (B * M * W.len + 4 * H * B / W.lo) := by
    intro h hh
    rw [mem_Icc] at hh
    have a1 : W.sum (fun n => F n * rb (n + h)) ≤
        W.sum (fun n => F (n + h) * rb (n + h)) + B * W.sum (fun n => ind (F (n + h) ≠ F n)) := by
      rw [← Win.sum_const_mul, ← Win.sum_add]
      refine Win.sum_mono fun n _ => ?_
      by_cases hq : F (n + h) = F n
      · rw [hq, ind_false (by simp), mul_zero, add_zero]
      · rw [ind_true hq, mul_one]
        nlinarith [F_nonneg n, F_le_one n, F_nonneg (n + h), rb0 (n + h), rbB (n + h),
          mul_nonneg (F_nonneg (n + h)) (rb0 (n + h)), mul_nonneg (F_nonneg n) (rb0 (n + h)),
          mul_le_mul_of_nonneg_right (F_le_one n) (rb0 (n + h))]
    have a2 := L17_shift W hlo hhi h (fun n => F n * rb n) B fun n => by
      rw [abs_of_nonneg (mul_nonneg (F_nonneg n) (rb0 n))]
      exact (mul_le_of_le_one_left (rb0 n) (F_le_one n)).trans (rbB n)
    have a3 : W.sum (fun n => ind (F (n + h) ≠ F n)) = W.D h * W.len := Win.sum_eq_E_mul hL0
    have a4 : W.D h ≤ M := hM h hh.1 hh.2
    rw [abs_le] at a2
    have a5 : B * (W.D h * W.len) ≤ B * M * W.len := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a4 hB0) hL0.le
    have a6 : 4 * (h : ℝ) * B / W.lo ≤ 4 * H * B / W.lo := by
      have : (h : ℝ) ≤ H := by exact_mod_cast hh.2
      gcongr
    rw [a3] at a1
    linarith [a2.2]
  -- average over `h`
  have hsum : ∑ h ∈ Icc 1 H, W.sum (fun n => F n * rb (n + h)) ≤
      H * (W.sum (fun n => F n * rb n) + (B * M * W.len + 4 * H * B / W.lo)) := by
    refine (sum_le_sum hstep).trans (le_of_eq ?_)
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
  set avg : ℕ → ℝ := fun n => (∑ h ∈ Icc 1 H, rb (n + h)) / H with havg
  have hFavg : W.sum (fun n => F n * avg n) = (∑ h ∈ Icc 1 H, W.sum (fun n => F n * rb (n + h))) / H := by
    have : (fun n => F n * avg n) = fun n => (1 / (H : ℝ)) * ∑ h ∈ Icc 1 H, F n * rb (n + h) := by
      funext n; simp only [havg]; rw [← Finset.mul_sum]; ring
    rw [this, Win.sum_const_mul, Win.sum_finset_sum]; ring
  -- Lemma 15
  set δ : ℕ → ℝ := fun n => (∑ i ∈ Icc 1 H, rc T (n + 1 * i)) / H - ms T with hδ
  have hPδ := hL15 1 T hT W hlo hhi H hH 1 (Or.inl rfl)
  simp only [Nat.cast_one, mul_one] at hPδ
  have hQ : W.sum (fun _ => (1 : ℝ)) ≤ 2 * W.len := by
    have := (abs_le.mp (sum_one_le W hlo0 hhi)).2
    have h1 : 1 / W.lo ≤ 1 := by rw [div_le_one hlo0]; exact hlo
    linarith
  -- pointwise
  have hpt : ∀ n ∈ W.pts, ms T * F n - s0 / 2 * δ n ^ 2 - 1 / (2 * s0) * (fun _ : ℕ => (1 : ℝ)) n ≤
      F n * avg n := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := hpts n hn
    have hav : avg n = ms T + δ n := by
      simp only [havg, hδ]
      have : ∑ h ∈ Icc 1 H, rb (n + h) = ∑ i ∈ Icc 1 H, rc T (n + i) := by
        refine sum_congr rfl fun i hi => rb_eq _ (by omega) ?_
        rw [mem_Icc] at hi
        push_cast
        have : (i : ℝ) ≤ H := by exact_mod_cast hi.2
        linarith
      rw [this]; try simp only [one_mul]
      ring
    rw [hav]
    have h1 : |δ n| ≤ s0 / 2 * δ n ^ 2 + 1 / (2 * s0) := by
      have : 0 ≤ (s0 * |δ n| - 1) ^ 2 := sq_nonneg _
      have hsq : |δ n| ^ 2 = δ n ^ 2 := sq_abs _
      have : |δ n| ≤ (s0 * δ n ^ 2 + 1 / s0) / 2 := by
        rw [le_div_iff₀ (by norm_num), ← sub_nonneg]
        have : s0 * δ n ^ 2 + 1 / s0 - |δ n| * 2 = (s0 * |δ n| - 1) ^ 2 / s0 := by
          field_simp; rw [← hsq]; ring
        rw [this]; positivity
      calc |δ n| ≤ _ := this
        _ = _ := by field_simp
    have h2 : -(F n * |δ n|) ≤ F n * δ n :=
      by nlinarith [(mul_nonneg (F_nonneg n) (by linarith [neg_abs_le (δ n)] : 0 ≤ |δ n| + δ n) : 0 ≤ F n * (|δ n| + δ n))]
    have h3 : F n * |δ n| ≤ |δ n| := mul_le_of_le_one_left (abs_nonneg _) (F_le_one n)
    simp only [mul_one]
    nlinarith
  have hsumpt := Win.sum_mono hpt
  rw [Win.sum_sub, Win.sum_sub, Win.sum_const_mul, Win.sum_const_mul, Win.sum_const_mul] at hsumpt
  have hP : W.sum (fun n => δ n ^ 2) ≤ C1 / H * W.len + 4 * (T.card : ℝ) ^ 2 / W.lo := hPδ
  have hrcrb : W.sum (fun n => F n * rc T n) = W.sum (fun n => F n * rb n) :=
    Win.sum_congr fun n hn => by
      obtain ⟨hn1, hn2⟩ := hpts n hn
      rw [rb_eq n hn1 (by linarith)]
  have hFa : W.sum (fun n => F n * avg n) ≤
      W.sum (fun n => F n * rb n) + (B * M * W.len + 4 * H * B / W.lo) := by
    rw [hFavg, div_le_iff₀ hH0]; linarith
  -- atoms
  have a1 : 0 ≤ W.len / s0 := by positivity
  have a2 : 0 ≤ (T.card : ℝ) ^ 2 * s0 / W.lo := by positivity
  have a3 : 0 ≤ B * M * W.len := by positivity
  have a4 : 0 ≤ B * H / W.lo := by positivity
  have e1 : s0 / 2 * (C1 / H * W.len) = C1 / 2 * (W.len / s0) := by
    rw [← hs0sq]; field_simp
  have e2 : s0 / 2 * (4 * (T.card : ℝ) ^ 2 / W.lo) = 2 * ((T.card : ℝ) ^ 2 * s0 / W.lo) := by
    field_simp; ring
  have e3 : 1 / (2 * s0) * (2 * W.len) = W.len / s0 := by field_simp
  have e4 : 4 * (H : ℝ) * B / W.lo = 4 * (B * H / W.lo) := by ring
  have hQ' : 1 / (2 * s0) * W.sum (fun _ : ℕ => (1 : ℝ)) ≤ W.len / s0 := by
    rw [← e3]; gcongr
  have hP' : s0 / 2 * W.sum (fun n => δ n ^ 2) ≤ C1 / 2 * (W.len / s0) + 2 * ((T.card : ℝ) ^ 2 * s0 / W.lo) := by
    rw [← e1, ← e2, ← mul_add]; gcongr
  have hrhs : (4 + C1) * W.len * (1 / s0 + B * M + B * H / (W.lo * W.len)
      + (T.card : ℝ) ^ 2 * s0 / (W.lo * W.len)) =
      (4 + C1) * (W.len / s0 + B * M * W.len + B * H / W.lo + (T.card : ℝ) ^ 2 * s0 / W.lo) := by
    field_simp
  have key : ms T * W.sum F - (4 + C1) * W.len * (1 / s0 + B * M + B * H / (W.lo * W.len)
      + (T.card : ℝ) ^ 2 * s0 / (W.lo * W.len)) ≤ W.sum (fun n => F n * rc T n) := by
    rw [hrhs, hrcrb]
    rw [e4] at hFa
    linarith [mul_nonneg hC1.le a1, mul_nonneg hC1.le a2, mul_nonneg hC1.le a3, mul_nonneg hC1.le a4]
  unfold Win.E
  rw [show ms T * (W.sum F / W.len) - (4 + C1) * (1 / s0 + B * M + B * H / (W.lo * W.len)
      + (T.card : ℝ) ^ 2 * s0 / (W.lo * W.len)) =
      (ms T * W.sum F - (4 + C1) * W.len * (1 / s0 + B * M + B * H / (W.lo * W.len)
      + (T.card : ℝ) ^ 2 * s0 / (W.lo * W.len))) / W.len by field_simp]
  exact div_le_div_of_nonneg_right key hL0.le

end E424
end

section
/-
# Section 6: pointwise identities for Lemma 27 (a) and (c)
-/

open Finset

namespace E424

/-- `Bad⁺(n) = #{s ∣ n : F n > F (n/s)}` is controlled by `r_S(n) 1_{3n ∈ E_3}` and the sum
over `s ∣ n` of `1_{n/s ∈ G_3}`. -/
theorem badPlus_le (S : Finset ℕ) (hS : ∀ s ∈ S, s ∈ A ∧ s % 9 ≠ 0) (n : ℕ) (hn : 1 ≤ n) :
    ∑ s ∈ S with s ∣ n, ind (F n > F (n / s)) ≤
      rc S n * ind (3 * n ∈ Es 3) + ∑ s ∈ S with s ∣ n, ind (n / s ∈ G3) := by
  rw [rc_eq_sum', Finset.sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun s hs => ?_
  rw [mem_filter] at hs
  obtain ⟨hsS, hsd⟩ := hs
  obtain ⟨hsA, hs9⟩ := hS s hsS
  have hz : 1 ≤ n / s := Nat.div_pos (Nat.le_of_dvd (by omega) hsd) (Nat.pos_of_dvd_of_pos hsd (by omega))
  have hsn : s * (n / s) = n := Nat.mul_div_cancel' hsd
  rw [one_mul]
  refine (ind_mono (q := 3 * n ∈ Es 3 ∨ n / s ∈ G3) fun h => ?_).trans (ind_or_le _ _)
  by_contra hcon
  push Not at hcon
  have := F_mul_le_of_not_bad hsA hs9 hz (by rw [hsn]; exact hcon.1) hcon.2
  rw [hsn] at this
  exact absurd h (not_lt.mpr this)

/-- Pointwise form of the identity `|a - b| = (b - a) + 2 (a - b)⁺` for 0/1 values, summed over `s ∣ n`. -/
theorem badCount_eq_id (S : Finset ℕ) (n : ℕ) :
    badCount S n = (∑ s ∈ S with s ∣ n, F (n / s)) - F n * rc S n
      + 2 * ∑ s ∈ S with s ∣ n, ind (F n > F (n / s)) := by
  rw [rc_eq_sum', mul_sum, badCount, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rcases f_eq_zero_or_one (3 * n) with h | h <;>
  rcases f_eq_zero_or_one (3 * (n / s)) with h' | h' <;>
  simp [F, h, h', ind] <;> norm_num

/-- Error budget of Lemma 27: with `e0 = e a τ / (100 (B+1)(C+1))`, the Proposition D terms and the
three small terms (each at most `q = a τ e / 10` after multiplying by `C`) sum to at most `m e / 2`. -/
theorem L27_budget {B C e a τ m e0 q X1 X2 X3 : ℝ} (hB0 : 0 ≤ B) (hC : 0 < C) (he : 0 < e)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 100) (hm : a * τ ≤ m)
    (hmpos : 0 < m) (he0 : e0 = e * a * τ / (100 * (B + 1) * (C + 1))) (hq : q = a * τ * e / 10)
    (t1 : C * X1 ≤ q) (t2 : C * X2 ≤ q) (t3 : C * X3 ≤ q) :
    2 * (6 * B * e0 + m * e0) + C * (X1 + B * e0 + X2 + X3) ≤ m * e / 2 := by
  have hBC := mul_nonneg hB0 hC.le
  have hKexp : (B + 1) * (C + 1) = B * C + B + C + 1 := by ring
  have hKpos : 0 < (B + 1) * (C + 1) := by rw [hKexp]; linarith
  have hKge : 1 ≤ (B + 1) * (C + 1) := by rw [hKexp]; linarith
  have hKk : (12 + C) * B ≤ 12 * ((B + 1) * (C + 1)) := by rw [hKexp]; nlinarith
  have he0pos : 0 < e0 := by rw [he0]; positivity
  have hK : e0 * (100 * ((B + 1) * (C + 1))) = e * a * τ := by
    rw [he0]; field_simp
  have hr1 : (12 + C) * B * e0 ≤ 12 / 100 * (e * a * τ) :=
    calc (12 + C) * B * e0 ≤ 12 * ((B + 1) * (C + 1)) * e0 :=
          mul_le_mul_of_nonneg_right hKk he0pos.le
      _ = 12 / 100 * (e0 * (100 * ((B + 1) * (C + 1)))) := by ring
      _ = _ := by rw [hK]
  have haτ : a * τ ≤ 1 / 100 := by nlinarith
  have hr2 : e0 ≤ e / 10000 := by
    have h1 : e0 * 100 ≤ e0 * (100 * ((B + 1) * (C + 1))) := by nlinarith
    rw [hK] at h1
    nlinarith [mul_le_mul_of_nonneg_left haτ he.le]
  have h3 : e * (a * τ) ≤ e * m := mul_le_mul_of_nonneg_left hm he.le
  have e2 : m * e0 ≤ m * (e / 10000) := mul_le_mul_of_nonneg_left hr2 hmpos.le
  have e3 : q = a * τ * e / 10 := hq
  have e1 : C * (X1 + B * e0 + X2 + X3) = C * X1 + C * B * e0 + C * X2 + C * X3 := by ring
  nlinarith

/-- The edge term of `E_div_diff`: `4 c / lo' ≤ e / 2` for `c ≤ lo^0.01`, `lo' ≥ lo^0.5`, `lo^0.49 ≥ 8/e`. -/
theorem L27_small {lo e c lo' : ℝ} (hlo : 1 ≤ lo) (he : 0 < e) (hc : c ≤ lo ^ (0.01 : ℝ))
    (hlo' : lo ^ (0.5 : ℝ) ≤ lo') (hpos : 0 < lo') (h : 8 / e ≤ lo ^ (0.49 : ℝ)) :
    4 * c / lo' ≤ e / 2 := by
  have hlo0 : 0 < lo := by linarith
  rw [div_le_iff₀ hpos]
  have h8 : 8 ≤ lo ^ (0.49 : ℝ) * e := by
    have := (div_le_iff₀ he).mp h; linarith
  have h9 : lo ^ (0.5 : ℝ) = lo ^ (0.49 : ℝ) * lo ^ (0.01 : ℝ) := by
    rw [← Real.rpow_add hlo0]; norm_num
  have h10 : 0 ≤ lo ^ (0.01 : ℝ) := Real.rpow_nonneg hlo0.le _
  have h11 := mul_le_mul_of_nonneg_left hlo' (by positivity : 0 ≤ e / 2)
  have h12 := mul_le_mul_of_nonneg_right h8 h10
  rw [h9] at h11
  nlinarith

/-- Final arithmetic of Lemma 27, abstracted over the window averages. -/
theorem L27_final {m β ε ε' e t X Z Sig Efr err Bad Ebc : ℝ} (hm : 0 < m) (he : 0 < e) (hE : β - ε' ≤ X)
    (hid : Ebc = Sig - Efr + 2 * Bad) (hrc : m * X - err ≤ Efr) (hSig1 : Sig ≤ m * (β + ε))
    (hSig2 : Sig ≤ m * (Z + (t + e / 2))) (hbc0 : 0 ≤ Ebc) (hT : 2 * Bad + err ≤ m * e / 2) :
    Ebc / m ≤ ε + ε' + e ∧ β - ε' - e - t ≤ Z := by
  have h1 : m * (β - ε') ≤ m * X := mul_le_mul_of_nonneg_left hE hm.le
  constructor
  · rw [div_le_iff₀ hm]
    nlinarith [mul_pos hm he]
  · have : m * (β - ε' - e - t) ≤ m * Z := by nlinarith
    exact le_of_mul_le_mul_left this hm

end E424
end

section
/-
# Section 6: Lemma 27, macroscopic rigidity

Proof (section 6 of the outline). Helper statements live in
`MacroRigidity/L27Aux*.lean`.
-/

open Finset Filter

namespace E424

set_option maxHeartbeats 2000000 in
/-- **Lemma 27**, macroscopic rigidity. `N0` depends on `η, cS, τ, e` only, not on `β, ε, ε', Nε`. -/
theorem L27 (hL11_in : ∃ cS > 0, ∃ z0 : ℝ, ∀ z ≥ z0, ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 → ∃ S : Finset ℕ, BlockFam cS z ρ S) (η cS τ e : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 1000) (hc : 0 < cS) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1 / 100) (he : 0 < e) : ∃ N0 : ℝ, ∀ (β ε ε' Nε : ℝ), 0 ≤ ε → 0 ≤ ε' → Ext η β ε Nε →
    ∀ W : Win, W.Adm η N0 → W.len ≤ 4 * η * Real.log W.lo → β - ε' ≤ W.E F →
    ∀ κ : ℝ, 0.3 ≤ κ → κ ≤ 0.46 → Nε ≤ W.lo ^ (1 - κ * (1 + τ)) →
    ∀ (ρ : ℕ) (S : Finset ℕ), ρ = 53 ∨ ρ = 23 → MacroFam cS τ (W.lo ^ κ) ρ S →
      W.E (badCount S) / ms S ≤ ε + ε' + e ∧
      β - ε' - e - 2 * τ / η ≤ (W.div (W.lo ^ κ)).E F := by
  -- Constants. `C` is Lemma 15's absolute constant (through `F_rc_ge`), `B = 2^335` bounds `rc S`
  -- (Lemma 14, `k = 335`), `e0` is the Proposition D tolerance, `q` the budget of each small term.
  obtain ⟨C, hCpos, hRC⟩ := F_rc_ge
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = 2 ^ 335 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hBdef]; positivity
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = min cS 1 := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; exact lt_min hc one_pos
  have hac : a ≤ cS := by rw [ha]; exact min_le_left _ _
  have ha1 : a ≤ 1 := by rw [ha]; exact min_le_right _ _
  obtain ⟨e0, he0def⟩ : ∃ e0 : ℝ, e0 = e * a * τ / (100 * (B + 1) * (C + 1)) := ⟨_, rfl⟩
  have he0 : 0 < e0 := by rw [he0def]; positivity
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = a * τ * e / 10 := ⟨_, rfl⟩
  have hq : 0 < q := by rw [hqdef]; positivity
  obtain ⟨N1, hP⟩ := PropD hL11_in η hη 1 e0 he0
  obtain ⟨Nmm, hmm⟩ := mu_mul_le η hη
  obtain ⟨Nc3, hc3⟩ := const_le_exp 3
  have hev : ∀ᶠ lo : ℝ in atTop, (max N1 3) ^ 2 ≤ lo ∧ Nmm ≤ lo ∧ Nc3 ≤ lo ∧ 1 / η ≤ Real.log lo ∧
      Real.log lo ^ (-(1 / 3 : ℝ)) ≤ e0 ∧ 2 ≤ lo ^ (0.001 : ℝ) ∧ 3 ≤ lo ^ (0.003 : ℝ) ∧
      (C / q) ^ 2 + 1 ≤ Real.log lo ∧ C * B / (η * q) ≤ lo ∧ C / (η * q) ≤ lo ^ (0.06 : ℝ) ∧
      8 / e ≤ lo ^ (0.49 : ℝ) := by
    have hlog := Real.tendsto_log_atTop
    have h5 : ∀ᶠ lo : ℝ in atTop, Real.log lo ^ (-(1 / 3 : ℝ)) ≤ e0 :=
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hlog).eventually (ge_mem_nhds he0)
    filter_upwards [eventually_ge_atTop ((max N1 3) ^ 2), eventually_ge_atTop Nmm,
      eventually_ge_atTop Nc3, hlog.eventually_ge_atTop (1 / η), h5,
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.001)).eventually_ge_atTop 2,
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.003)).eventually_ge_atTop 3,
      hlog.eventually_ge_atTop ((C / q) ^ 2 + 1), eventually_ge_atTop (C * B / (η * q)),
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.06)).eventually_ge_atTop (C / (η * q)),
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.49)).eventually_ge_atTop (8 / e)]
      with lo h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  obtain ⟨N', hN'⟩ := eventually_atTop.mp hev
  refine ⟨max N' (max N1 Nmm), fun β ε ε' Nε hε hε' hExt W hW hlen hE κ hκ1 hκ2 hN ρ S hρ hS => ?_⟩
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := hN' W.lo (le_trans (le_max_left _ _) hW.le_lo)
  have hW1 : W.Adm η N1 := hW.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hWmm : W.Adm η Nmm := hW.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  have hlo3 := hW.three_le
  have hlo0 : 0 < W.lo := hW.lo_pos
  have hlo1 : 1 ≤ W.lo := by linarith
  have hl1 := hW.one_lt_log
  have hL0 := hW.len_pos hη
  have hlenl : η * Real.log W.lo ≤ W.len := hW.le_len
  have hhi : W.lo ≤ W.hi := hW.lo_lt.le
  have hhi0 : 0 < W.hi := hW.hi_pos
  have hlen1 : 1 ≤ W.len := by
    have : 1 ≤ η * Real.log W.lo := by rw [div_le_iff₀ hη] at f4; linarith
    linarith
  have hmem := hS.mem
  have hY1 : 1 ≤ W.lo ^ κ := Real.one_le_rpow hlo1 (by linarith)
  have hY0 : 0 < W.lo ^ κ := by linarith
  have hθ : κ * (1 + τ) ≤ 0.47 := by linarith [mul_nonneg (sub_nonneg.2 hκ2) hτ.le]
  -- every `s ∈ S` lies in `[1, lo^0.47]`
  have hs_sup' : ∀ s ∈ S, (s : ℝ) ≤ W.lo ^ (κ * (1 + τ)) := fun s hs => by
    refine ((hmem s hs).2.2.2.1).trans (le_of_eq ?_)
    rw [← Real.rpow_mul hlo0.le]
  have hs_sup : ∀ s ∈ S, (s : ℝ) ≤ W.lo ^ (0.47 : ℝ) := fun s hs =>
    (hs_sup' s hs).trans (Real.rpow_le_rpow_of_exponent_le hlo1 hθ)
  have hs_ge : ∀ s ∈ S, W.lo ^ κ ≤ s := fun s hs => (hmem s hs).2.2.1
  have hs_one : ∀ s ∈ S, 1 ≤ s := fun s hs => by
    have := hs_ge s hs
    have : (1 : ℝ) ≤ s := by linarith
    exact_mod_cast this
  have hs_pos : ∀ s ∈ S, (0 : ℝ) < s := fun s hs => by
    have := hs_one s hs; exact_mod_cast this
  have hN2 : max N1 3 ≤ W.lo ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    calc max N1 3 = Real.sqrt ((max N1 3) ^ 2) :=
          (Real.sqrt_sq (le_trans (by norm_num) (le_max_right _ _))).symm
      _ ≤ _ := Real.sqrt_le_sqrt f1
  have hlos : ∀ s ∈ S, W.lo ^ (1 / 2 : ℝ) ≤ W.lo / s := fun s hs => by
    calc W.lo ^ (1 / 2 : ℝ) ≤ W.lo ^ (1 - (0.47 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hlo1 (by norm_num)
      _ = W.lo / W.lo ^ (0.47 : ℝ) := by rw [Real.rpow_sub hlo0, Real.rpow_one]
      _ ≤ W.lo / s := div_le_div_of_nonneg_left hlo0.le (hs_pos s hs) (hs_sup s hs)
  have hlos' : ∀ s ∈ S, W.lo ^ (1 - κ * (1 + τ)) ≤ W.lo / s := fun s hs => by
    calc W.lo ^ (1 - κ * (1 + τ)) = W.lo / W.lo ^ (κ * (1 + τ)) := by
          rw [Real.rpow_sub hlo0, Real.rpow_one]
      _ ≤ W.lo / s := div_le_div_of_nonneg_left hlo0.le (hs_pos s hs) (hs_sup' s hs)
  have hAdm : ∀ s ∈ S, ∀ N' : ℝ, N' ≤ W.lo / s → (W.div s).Adm η N' := fun s hs N' hN' =>
    Win.Adm.div hη.le hW (t := 4) hlen (by exact_mod_cast hs_one s hs)
      ((le_max_right _ _).trans (hN2.trans (hlos s hs))) hN' (by
        have h1 : Real.log (W.lo ^ (1 / 2 : ℝ)) ≤ Real.log (W.lo / s) :=
          Real.log_le_log (by positivity) (hlos s hs)
        rw [Real.log_rpow hlo0] at h1
        linarith)
  have hext : ∀ s ∈ S, (W.div s).E F ≤ β + ε := fun s hs =>
    hExt _ (hAdm s hs Nε (hN.trans (hlos' s hs)))
  have hG3 : ∀ s ∈ S, (W.div s).mu G3 ≤ e0 := fun s hs =>
    (hP _ (hAdm s hs N1 (((le_max_left _ _).trans hN2).trans (hlos s hs)))).1.2.2.2.2.2
  have hPW := hP W hW1
  -- the bound `rc S ≤ B` on `[1, hi + H]`
  obtain ⟨H, hHdef⟩ : ∃ H : ℕ, H = ⌊Real.log W.lo⌋₊ := ⟨_, rfl⟩
  have hHl : (H : ℝ) ≤ Real.log W.lo := by rw [hHdef]; exact Nat.floor_le (by linarith)
  have hH1 : 1 ≤ H := by rw [hHdef]; exact Nat.le_floor (by simpa using hl1.le)
  have hlogle : Real.log W.lo ≤ W.lo := by linarith [Real.log_le_sub_one_of_pos hlo0]
  have hhi_le : W.hi ≤ W.lo ^ (1.004 : ℝ) := by
    have h1 : W.hi = W.lo * Real.exp W.len := by
      rw [Win.len, Real.exp_log (div_pos hhi0 hlo0)]; field_simp
    have h2 : Real.exp W.len ≤ W.lo ^ (0.004 : ℝ) := by
      rw [Real.rpow_def_of_pos hlo0]
      refine Real.exp_le_exp.mpr ?_
      linarith [mul_nonneg (sub_nonneg.2 hη1) (by linarith : 0 ≤ Real.log W.lo)]
    calc W.hi = W.lo * Real.exp W.len := h1
      _ ≤ W.lo * W.lo ^ (0.004 : ℝ) := by gcongr
      _ = W.lo ^ (1.004 : ℝ) := by
        rw [← Real.rpow_one_add' hlo0.le (by norm_num)]; norm_num
  have hz : W.lo ^ (κ / 100) = (W.lo ^ κ) ^ (1 / 100 : ℝ) := by
    rw [← Real.rpow_mul hlo0.le]; ring_nf
  have hz3 : 3 ≤ (W.lo ^ κ) ^ (1 / 100 : ℝ) := by
    rw [← hz]
    exact f7.trans (Real.rpow_le_rpow_of_exponent_le hlo1 (by linarith))
  have hrcB : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ W.hi + H → rc S n ≤ B := fun n hn hnh => by
    have hnz : (n : ℝ) ≤ ((W.lo ^ κ) ^ (1 / 100 : ℝ)) ^ 335 := by
      rw [← hz, ← Real.rpow_natCast, ← Real.rpow_mul hlo0.le]
      refine hnh.trans ?_
      calc W.hi + H ≤ 2 * W.hi := by linarith
        _ ≤ W.lo ^ (0.001 : ℝ) * W.lo ^ (1.004 : ℝ) := by
          calc 2 * W.hi ≤ W.lo ^ (0.001 : ℝ) * W.hi := mul_le_mul_of_nonneg_right f6 hhi0.le
            _ ≤ _ := mul_le_mul_of_nonneg_left hhi_le (Real.rpow_nonneg hlo0.le _)
        _ = W.lo ^ (1.005 : ℝ) := by rw [← Real.rpow_add hlo0]; norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hlo1 (by push_cast; linarith)
    rw [hBdef]
    exact L14_pointwise _ (by linarith) S (fun s hs => (hmem s hs).2.2.2.2) 335 n hn hnz
  clear hBdef
  -- Step 1: the bad set. `E_W Bad⁺ ≤ 6 B e0 + m e0`.
  have hmsmem : ∀ s ∈ S, s ∈ A ∧ s % 9 ≠ 0 := fun s hs =>
    ⟨(hmem s hs).1, by have := (hmem s hs).2.1; omega⟩
  have hBad : W.E (fun n => ∑ s ∈ S with s ∣ n, ind (F n > F (n / s))) ≤ 6 * B * e0 + ms S * e0 := by
    have h3 : W.E (fun n => ind (3 * n ∈ Es 3)) ≤ 3 * (e0 + e0) := by
      have := hmm W hWmm 3 (by norm_num) (by exact_mod_cast hc3 W.lo f3) (Es 3)
      refine this.trans ?_
      have h1 : W.mu (Es 3) ≤ e0 := hPW.1.2.1
      have h2 : W.edge ≤ e0 := f5
      push_cast; linarith
    have hmono1 := Win.E_mono (W := W) hL0.le
      (g := fun n => ∑ s ∈ S with s ∣ n, ind (F n > F (n / s)))
      (g' := fun n => rc S n * ind (3 * n ∈ Es 3) + ∑ s ∈ S with s ∣ n, ind (n / s ∈ G3))
      fun n hn => badPlus_le S hmsmem n (one_le_of_mem_pts hW hn)
    have hmono2 := Win.E_mono (W := W) hL0.le
      (g := fun n => rc S n * ind (3 * n ∈ Es 3) + ∑ s ∈ S with s ∣ n, ind (n / s ∈ G3))
      (g' := fun n => B * ind (3 * n ∈ Es 3) + ∑ s ∈ S with s ∣ n, ind (n / s ∈ G3))
      fun n hn => by
        have hn1 := one_le_of_mem_pts hW hn
        have hnh : (n : ℝ) ≤ W.hi := ((Win.mem_pts hlo0.le hhi0.le).mp hn).2
        have := hrcB n hn1 (by linarith [(Nat.cast_nonneg H : (0 : ℝ) ≤ H)])
        linarith [mul_le_mul_of_nonneg_right this (ind_nonneg (3 * n ∈ Es 3))]
    rw [Win.E_add, Win.E_add, Win.E_const_mul, E_family_eq W hlo0 hhi S hs_one (fun x => ind (x ∈ G3))] at hmono2
    rw [Win.E_add, E_family_eq W hlo0 hhi S hs_one (fun x => ind (x ∈ G3))] at hmono1
    have hfam : ∑ s ∈ S, 1 / (s : ℝ) * (W.div s).E (fun x => ind (x ∈ G3)) ≤ ms S * e0 := by
      rw [ms, Finset.sum_mul]
      exact sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hG3 s hs) (by positivity)
    have := mul_le_mul_of_nonneg_left h3 hB0
    linarith
  -- Step 3: the identity.
  have hid : W.E (badCount S) = ∑ s ∈ S, 1 / (s : ℝ) * (W.div s).E F
      - W.E (fun n => F n * rc S n)
      + 2 * W.E (fun n => ∑ s ∈ S with s ∣ n, ind (F n > F (n / s))) := by
    have e1 : badCount S = fun n => (∑ s ∈ S with s ∣ n, F (n / s)) - F n * rc S n
        + 2 * ∑ s ∈ S with s ∣ n, ind (F n > F (n / s)) := funext (badCount_eq_id S)
    rw [e1, Win.E_add, Win.E_sub, Win.E_const_mul, E_family_eq W hlo0 hhi S hs_one F]
  -- Step 2: `E_W[F r_S] ≥ m E_W F - error`.
  have hzY : ((W.lo ^ κ) ^ (1 / 100 : ℝ)) ^ 100 = W.lo ^ κ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have hblocks : IsBlocks 1 S := by
    refine ⟨fun _ => (W.lo ^ κ) ^ (1 / 100 : ℝ), fun _ => S, fun j hj => ⟨le_trans (by norm_num) hz3,
      fun s hs => ⟨?_, ?_, (hmem s hs).2.2.2.2⟩⟩, fun j hj => absurd hj (by omega), by simp⟩
    · have h1 := hs_ge s hs
      rw [← hzY] at h1
      refine lt_of_lt_of_le ?_ h1
      exact lt_self_pow₀ (by linarith) (by norm_num)
    · refine ((hmem s hs).2.2.2.1).trans ?_
      calc (W.lo ^ κ) ^ (1 + τ) ≤ (W.lo ^ κ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
        _ = (((W.lo ^ κ) ^ (1 / 100 : ℝ)) ^ 100) ^ 2 := by rw [hzY, Real.rpow_two]
        _ = ((W.lo ^ κ) ^ (1 / 100 : ℝ)) ^ 200 := by rw [← pow_mul]
  have hHM : ∀ h : ℕ, 1 ≤ h → h ≤ H → W.D h ≤ e0 := fun h h1 h2 =>
    hPW.2.1 h h1 (by rw [pow_one]; exact (Nat.cast_le.mpr h2).trans hHl)
  have hrc := hRC W S hblocks hlo1 hhi hlen1 H hH1 B hB0 hrcB e0 hHM
  -- Error budget: each small term is at most `q`.
  have hm : cS * τ ≤ ms S := hS.mass
  have hmpos : 0 < ms S := lt_of_lt_of_le (by positivity) hm
  have hHpos : (1 : ℝ) ≤ H := by exact_mod_cast hH1
  have hsqrtH : C / q ≤ Real.sqrt H := by
    have : Real.log W.lo < H + 1 := by rw [hHdef]; exact Nat.lt_floor_add_one _
    calc C / q = Real.sqrt ((C / q) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith)
  have t1 : C * (1 / Real.sqrt H) ≤ q := by
    calc C * (1 / Real.sqrt H) = C / Real.sqrt H := by ring
      _ ≤ C / (C / q) := div_le_div_of_nonneg_left hCpos.le (by positivity) hsqrtH
      _ = q := by field_simp
  have hHη : H * η ≤ W.len :=
    calc (H : ℝ) * η ≤ Real.log W.lo * η := mul_le_mul_of_nonneg_right hHl hη.le
      _ = η * Real.log W.lo := mul_comm _ _
      _ ≤ W.len := hlenl
  have t2 : C * (B * H / (W.lo * W.len)) ≤ q := by
    have h1 : B * H / (W.lo * W.len) ≤ B / (η * W.lo) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc B * H * (η * W.lo) = B * W.lo * (H * η) := by ring
        _ ≤ B * W.lo * W.len := mul_le_mul_of_nonneg_left hHη (by positivity)
        _ = B * (W.lo * W.len) := by ring
    have h2 := (div_le_iff₀ (by positivity)).mp f9
    calc C * (B * H / (W.lo * W.len)) ≤ C * (B / (η * W.lo)) := by gcongr
      _ = C * B / (η * W.lo) := by ring
      _ ≤ q := by rw [div_le_iff₀ (by positivity)]; linarith
  have hcard : (S.card : ℝ) ≤ W.lo ^ (0.47 : ℝ) := by
    have h1 : S.card ≤ (Icc 1 ⌊W.lo ^ (0.47 : ℝ)⌋₊).card :=
      card_le_card fun s hs => mem_Icc.mpr ⟨hs_one s hs, Nat.le_floor (hs_sup s hs)⟩
    rw [Nat.card_Icc] at h1
    have h2 : ((⌊W.lo ^ (0.47 : ℝ)⌋₊ : ℕ) : ℝ) ≤ W.lo ^ (0.47 : ℝ) := Nat.floor_le (by positivity)
    have h3 : (S.card : ℝ) ≤ ((⌊W.lo ^ (0.47 : ℝ)⌋₊ : ℕ) : ℝ) := by exact_mod_cast (by omega : S.card ≤ _)
    exact h3.trans h2
  have hc2 : (S.card : ℝ) ^ 2 ≤ W.lo ^ (0.94 : ℝ) := by
    calc (S.card : ℝ) ^ 2 ≤ (W.lo ^ (0.47 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
      _ = W.lo ^ (0.94 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlo0.le]; norm_num
  have hsqH : Real.sqrt H ≤ Real.log W.lo := by
    refine le_trans (Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ hHpos (by norm_num)⟩) hHl
  have t3 : C * ((S.card : ℝ) ^ 2 * Real.sqrt H / (W.lo * W.len)) ≤ q := by
    have h1 : W.lo ^ (0.06 : ℝ) * W.lo ^ (0.94 : ℝ) = W.lo := by
      rw [← Real.rpow_add hlo0]; norm_num
    have h2 : C ≤ W.lo ^ (0.06 : ℝ) * (η * q) := by
      have := (div_le_iff₀ (by positivity)).mp f10; linarith
    have key : C * ((S.card : ℝ) ^ 2 * Real.sqrt H) ≤ q * (W.lo * W.len) := by
      calc C * ((S.card : ℝ) ^ 2 * Real.sqrt H) ≤ C * (W.lo ^ (0.94 : ℝ) * Real.log W.lo) := by
            gcongr
        _ ≤ (W.lo ^ (0.06 : ℝ) * (η * q)) * (W.lo ^ (0.94 : ℝ) * Real.log W.lo) := by gcongr
        _ = (W.lo ^ (0.06 : ℝ) * W.lo ^ (0.94 : ℝ)) * (η * q * Real.log W.lo) := by ring
        _ = W.lo * (η * q * Real.log W.lo) := by rw [h1]
        _ = q * W.lo * (η * Real.log W.lo) := by ring
        _ ≤ q * W.lo * W.len := mul_le_mul_of_nonneg_left hlenl (by positivity)
        _ = q * (W.lo * W.len) := by ring
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    exact key
  have hT := L27_budget (X1 := 1 / Real.sqrt H) (X2 := B * H / (W.lo * W.len))
    (X3 := (S.card : ℝ) ^ 2 * Real.sqrt H / (W.lo * W.len)) hB0 hCpos he ha0 ha1 hτ hτ1
    ((mul_le_mul_of_nonneg_right hac hτ.le).trans hS.mass) hmpos he0def hqdef t1 t2 t3
  -- `W/s` versus `W/Y`, for `s ∈ S`.
  have hdiff : ∀ s ∈ S, (W.div s).E F ≤ (W.div (W.lo ^ κ)).E F + (2 * τ / η + e / 2) := fun s hs => by
    have hspos := hs_pos s hs
    have hc1 : 1 ≤ (s : ℝ) / W.lo ^ κ := by rw [le_div_iff₀ hY0]; linarith [hs_ge s hs]
    have hlo' : 0 < (W.div (W.lo ^ κ)).lo := div_pos hlo0 hY0
    have hd := E_div_diff (W.div (W.lo ^ κ)) hlo' (div_le_div_of_nonneg_right hhi hY0.le)
      (by rw [Win.len_div hY0.ne']; exact hL0) ((s : ℝ) / W.lo ^ κ) hc1 F F_nonneg F_le_one
    have hW' : (W.div (W.lo ^ κ)).div ((s : ℝ) / W.lo ^ κ) = W.div s := by
      simp only [Win.div]
      congr 1 <;> field_simp
    rw [hW', Win.len_div hY0.ne'] at hd
    have hd1 := (le_abs_self _).trans hd
    have hlogY : Real.log (W.lo ^ κ) = κ * Real.log W.lo := Real.log_rpow hlo0 κ
    have hlogc : Real.log ((s : ℝ) / W.lo ^ κ) ≤ τ * Real.log W.lo := by
      rw [Real.log_div hspos.ne' hY0.ne', hlogY]
      have h1 : Real.log (s : ℝ) ≤ κ * (1 + τ) * Real.log W.lo := by
        rw [← Real.log_rpow hlo0]; exact Real.log_le_log hspos (hs_sup' s hs)
      nlinarith [mul_nonneg hτ.le (by linarith : 0 ≤ Real.log W.lo)]
    have hcle : (s : ℝ) / W.lo ^ κ ≤ W.lo ^ (0.01 : ℝ) := by
      rw [div_le_iff₀ hY0]
      calc (s : ℝ) ≤ W.lo ^ (κ * (1 + τ)) := hs_sup' s hs
        _ = W.lo ^ κ * W.lo ^ (κ * τ) := by rw [← Real.rpow_add hlo0]; ring_nf
        _ ≤ W.lo ^ κ * W.lo ^ (0.01 : ℝ) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hlo1
              (by linarith [mul_nonneg (sub_nonneg.2 hκ2) hτ.le])) (Real.rpow_nonneg hlo0.le _)
        _ = _ := mul_comm _ _
    have hlo'ge : W.lo ^ (0.5 : ℝ) ≤ W.lo / W.lo ^ κ := by
      rw [← Real.rpow_one_sub' hlo0.le (by intro h; linarith)]
      exact Real.rpow_le_rpow_of_exponent_le hlo1 (by linarith)
    have hlo'pos : 0 < W.lo / W.lo ^ κ := div_pos hlo0 hY0
    have hlo'eq : (W.div (W.lo ^ κ)).lo = W.lo / W.lo ^ κ := rfl
    rw [hlo'eq] at hd1
    have hcpos : 0 < (s : ℝ) / W.lo ^ κ := by positivity
    have h1 : 2 * Real.log ((s : ℝ) / W.lo ^ κ) / W.len ≤ 2 * τ / η := by
      rw [div_le_div_iff₀ hL0 hη]
      have := mul_le_mul_of_nonneg_right hlogc hη.le
      have := mul_le_mul_of_nonneg_left hlenl hτ.le
      linarith
    have h2 : 4 * ((s : ℝ) / W.lo ^ κ) / (W.lo / W.lo ^ κ) / W.len ≤ e / 2 := by
      have h3 := L27_small hlo1 he hcle hlo'ge hlo'pos f11
      refine le_trans (div_le_self (by positivity) hlen1) h3
    have : (2 * Real.log ((s : ℝ) / W.lo ^ κ) + 4 * ((s : ℝ) / W.lo ^ κ) / (W.lo / W.lo ^ κ)) / W.len
        ≤ 2 * τ / η + e / 2 := by
      rw [add_div]; linarith
    linarith
  have hbc0 : 0 ≤ W.E (badCount S) :=
    Win.E_nonneg hL0.le fun n _ => Finset.sum_nonneg fun s _ => ind_nonneg _
  have hSig1 : ∑ s ∈ S, 1 / (s : ℝ) * (W.div s).E F ≤ ms S * (β + ε) := by
    rw [ms, Finset.sum_mul]
    exact sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hext s hs) (by positivity)
  have hSig2 : ∑ s ∈ S, 1 / (s : ℝ) * (W.div s).E F ≤
      ms S * ((W.div (W.lo ^ κ)).E F + (2 * τ / η + e / 2)) := by
    rw [ms, Finset.sum_mul]
    exact sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hdiff s hs) (by positivity)
  exact L27_final hmpos he hE hid hrc hSig1 hSig2 hbc0 (by linarith)

end E424
end

section
open scoped Classical
theorem OMA.solution : OMA.R_Erdos424_erdos_424_variants_exact_density_R3_H1_R1_H3_R1_H4_R1.H2 := by
  intro hL11_raw
  have hF : E424.F = fun n : ℕ => if 1 ≤ n ∧ 3 * n ∉ Erdos424.generatedSet then (1 : ℝ) else 0 :=
    funext E424.F_eq_clean
  have hL11 : ∃ cS > 0, ∃ z0 : ℝ, ∀ z ≥ z0, ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 →
      ∃ S : Finset ℕ, E424.BlockFam cS z ρ S := by
    obtain ⟨c, hc, z0, h⟩ := hL11_raw
    refine ⟨c, hc, z0, fun z hz ρ hρ => ?_⟩
    obtain ⟨S, hSm, hSmass⟩ := h z hz ρ hρ
    exact ⟨S, ⟨fun s hs => ⟨(hSm s hs).1, (hSm s hs).2.1, (hSm s hs).2.2.1⟩,
      fun s hs => ⟨(hSm s hs).2.2.2.1, (hSm s hs).2.2.2.2.1, (hSm s hs).2.2.2.2.2⟩, hSmass⟩⟩
  refine ⟨?_, ?_⟩
  · intro η hη C3 e he
    obtain ⟨N0, hN0⟩ := E424.PropD hL11 η hη C3 e he
    refine ⟨N0, fun lo hi hAdm => ?_⟩
    have hP := hN0 ⟨lo, hi⟩ ⟨hAdm.1, hAdm.2.1, hAdm.2.2.1, hAdm.2.2.2.1, hAdm.2.2.2.2⟩
    refine ⟨?_, ?_⟩
    · intro h hh1 hle
      simpa only [E424.Win.D, E424.Win.E, E424.Win.sum, E424.Win.pts, E424.Win.len, E424.ind, hF] using hP.2.1 h hh1 hle
    · intro z S hz hSm hzexp
      have hr := hP.2.2 z S hz (fun s hs => ⟨(hSm s hs).1, (hSm s hs).2.1, (hSm s hs).2.2.1⟩)
        (fun s hs => ⟨(hSm s hs).2.2.2.1, (hSm s hs).2.2.2.2⟩) hzexp
      simp only [E424.Win.E, E424.Win.sum, E424.Win.pts, E424.Win.len, E424.badCount, E424.ind, hF] at hr
      convert hr
      all_goals congr!
  · intro η c e hη hη1 hc he
    obtain ⟨N0, hN0⟩ := E424.L27 hL11 η c (1 / 100) e hη hη1 hc (by norm_num) (by norm_num) he
    refine ⟨N0, fun β ε ε' Nε hε hε' hext lo hi hAdm hlen hβ hNε ρ S hρ hSm hSmass => ?_⟩
    have hext' : E424.Ext η β ε Nε := fun W hW => by
      have h := hext W.lo W.hi ⟨hW.three_le, hW.lo_lt, hW.le_lo, hW.le_len, hW.len_le⟩
      simpa only [E424.Win.E, E424.Win.sum, E424.Win.pts, E424.Win.len, hF] using h
    have hβ' : β - ε' ≤ (E424.Win.mk lo hi).E E424.F := by
      simpa only [E424.Win.E, E424.Win.sum, E424.Win.pts, E424.Win.len, hF] using hβ
    have hlo1 : (1 : ℝ) ≤ lo := by linarith [hAdm.1]
    have hκN : Nε ≤ lo ^ (1 - (0.45 : ℝ) * (1 + 1 / 100)) :=
      hNε.trans (Real.rpow_le_rpow_of_exponent_le hlo1 (by norm_num))
    have hS : E424.MacroFam c (1 / 100) (lo ^ (0.45 : ℝ)) ρ S :=
      ⟨fun s hs => by
        obtain ⟨a1, a2, a3, a4, a5⟩ := hSm s hs
        refine ⟨a1, a2, a3, ?_, ?_⟩
        · simpa only [show (1.01 : ℝ) = 1 + 1 / 100 by norm_num] using a4
        · simpa only [E424.Rough, show (0.01 : ℝ) = 1 / 100 by norm_num] using a5,
       by unfold E424.ms; dsimp only at hSmass; linarith⟩
    have hres := (hN0 β ε ε' Nε hε hε' hext' ⟨lo, hi⟩ ⟨hAdm.1, hAdm.2.1, hAdm.2.2.1, hAdm.2.2.2.1, hAdm.2.2.2.2⟩
      hlen hβ' 0.45 (by norm_num) (by norm_num) hκN ρ S hρ hS).1
    simp only [E424.Win.E, E424.Win.sum, E424.Win.pts, E424.Win.len,
      E424.badCount, E424.ms, E424.ind, hF] at hres
    convert hres
    all_goals congr!
end
