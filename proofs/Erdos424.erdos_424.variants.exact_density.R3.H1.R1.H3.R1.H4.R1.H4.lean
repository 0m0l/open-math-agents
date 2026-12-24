import OMAReductions.R_Erdos424_erdos_424_variants_exact_density_R3_H1_R1_H3_R1_H4_R1
import Mathlib

/-
Adapted from Dominik Opwis, Hofstadter's set has natural density 2/3.
Source: https://github.com/Dominik-O22/erdos424-density/tree/d60a2da731ba52bc0f9f6a06926595bd75979c32/E424
Licensed under the Apache License, Version 2.0. See LICENSE and
https://www.apache.org/licenses/LICENSE-2.0

Proof of R3.H1.R1.H3.R1.H4.R1.H4: Lemma 29(b) (Dirichlet error bound for macroscopic families) from Proposition D and Lemma 27.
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

namespace E424
def Ext (η β ε Nε : ℝ) : Prop := ∀ W : Win, W.Adm η Nε → W.E F ≤ β + ε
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
# Section 7 of the outline: Basic
-/

open Finset MeasureTheory

namespace E424

theorem gw_nonneg (x : ℝ) : 0 ≤ gw x := by
  unfold gw; split_ifs
  · have := Real.smoothTransition.monotone (show Real.logb 2 x - 1 ≤ Real.logb 2 x by linarith)
    linarith
  · exact le_rfl

theorem gw_le_one (x : ℝ) : gw x ≤ 1 := by
  unfold gw; split_ifs
  · have := Real.smoothTransition.le_one (Real.logb 2 x)
    have := Real.smoothTransition.nonneg (Real.logb 2 x - 1)
    linarith
  · exact zero_le_one

theorem gw_eq_zero {x : ℝ} (h : x ≤ 1 ∨ 4 ≤ x) : gw x = 0 := by
  unfold gw; split_ifs with hx
  · rcases h with h | h
    · have : Real.logb 2 x ≤ 0 := Real.logb_nonpos (by norm_num) hx.le h
      rw [Real.smoothTransition.zero_of_nonpos this,
        Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
    · have : 2 ≤ Real.logb 2 x := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) hx]; norm_num; exact h
      rw [Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith), sub_self]
  · rfl

/-- `gw` is smooth: it vanishes on `(-∞, 1]`, and on `(0, ∞)` it is a difference of smooth
transitions of `logb 2 x`, which is smooth away from `0`. -/
theorem gw_contDiff : ContDiff ℝ 3 gw := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge x 1 with hx | hx
  · have hev : gw =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact gw_eq_zero (Or.inl (le_of_lt hy))
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hx0 : 0 < x := by linarith
    have hev : gw =ᶠ[nhds x] fun y => Real.smoothTransition (Real.logb 2 y)
        - Real.smoothTransition (Real.logb 2 y - 1) := by
      filter_upwards [Ioi_mem_nhds hx0] with y hy
      unfold gw
      rw [if_pos (Set.mem_Ioi.1 hy)]
    have hlog : ContDiffAt ℝ 3 (fun y : ℝ => Real.logb 2 y) x := by
      have : (fun y : ℝ => Real.logb 2 y) = fun y => Real.log y / Real.log 2 := rfl
      rw [this]
      exact ((Real.contDiffAt_log.2 hx0.ne').div_const _)
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    exact (Real.smoothTransition.contDiffAt.comp x hlog).sub
      (Real.smoothTransition.contDiffAt.comp x (hlog.sub contDiffAt_const))

/-- The partition of unity: for `x > 0`, `∑_{k<n} gw(x/2^k) = 1` as soon as `4 ≤ x ≤ 2^n`. -/
theorem gw_sum (x : ℝ) (n : ℕ) (hx : 4 ≤ x) (hn : x ≤ 2 ^ n) : ∑ k ∈ range n, gw (x / 2 ^ k) = 1 := by
  have hx0 : 0 < x := by linarith
  have hL : 2 ≤ Real.logb 2 x := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hx0]; norm_num; exact hx
  have hLn : Real.logb 2 x ≤ n := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hx0, Real.rpow_natCast]; exact hn
  have hterm : ∀ k ∈ range n, gw (x / 2 ^ k) =
      Real.smoothTransition (Real.logb 2 x - k) - Real.smoothTransition (Real.logb 2 x - (k + 1 : ℕ)) := by
    intro k _
    have : Real.logb 2 (x / 2 ^ k) = Real.logb 2 x - k := by
      rw [Real.logb_div hx0.ne' (by positivity), Real.logb_pow, Real.logb_self_eq_one (by norm_num),
        mul_one]
    rw [gw, if_pos (by positivity), this]
    push_cast
    rw [sub_sub]
  rw [sum_congr rfl hterm, sum_range_sub' (fun k : ℕ => Real.smoothTransition (Real.logb 2 x - k))]
  rw [Nat.cast_zero, sub_zero, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem nit_mul (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (t : ℝ) : nit (m * n) t = nit m t * nit n t := by
  unfold nit
  rw [← Complex.exp_add]
  congr 1
  have h1 : (m : ℝ) ≠ 0 := by positivity
  have h2 : (n : ℝ) ≠ 0 := by positivity
  push_cast
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast]
  rw [← Complex.ofReal_mul, Real.log_mul h1 h2]
  push_cast; ring


theorem continuous_nit (n : ℕ) : Continuous (nit n) := by
  unfold nit
  fun_prop

theorem continuous_Fp (N : ℝ) : Continuous (Fp N) := by
  unfold Fp
  exact continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_nit n)

theorem continuous_Err (S : Finset ℕ) (N : ℝ) : Continuous (Err S N) := by
  unfold Err
  refine (continuous_Fp N).sub (continuous_const.mul (continuous_finsetSum _ fun s _ => ?_))
  exact (continuous_const.mul (continuous_nit s)).mul (continuous_Fp _)

theorem continuous_Pv (lo : ℝ) (S : Finset ℕ) (v : ℕ) : Continuous (Pv lo S v) := by
  unfold Pv
  exact continuous_finsetSum _ fun s _ => continuous_const.mul (continuous_nit s)

theorem isOpen_Ubad (lo : ℝ) (S : Finset ℕ) : IsOpen (Ubad lo S) := by
  have : Ubad lo S = ⋃ v, {t | (Real.log lo ^ 200)⁻¹ < ‖Pv lo S v t‖} := by
    ext t; simp [Ubad]
  rw [this]
  exact isOpen_iUnion fun v => isOpen_lt continuous_const (continuous_Pv lo S v).norm

end E424
end

section
/-
# Section 7 of the outline: L28
-/

open Finset MeasureTheory

namespace E424

/-- One dilated polynomial as a sum over multiples of `s`. -/
theorem Fp_dilate (s : ℕ) (hs : 1 ≤ s) (N t : ℝ) (hN : 0 < N) :
    ((1 / s : ℝ) : ℂ) * nit s t * Fp (N / s) t = ∑ n ∈ Icc 1 ⌊4 * N⌋₊,
      if s ∣ n then ((gw (n / N) / n * F (n / s) : ℝ) : ℂ) * nit n t else 0 := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  rw [← sum_filter, Fp, mul_sum]
  refine sum_bij' (fun m _ => s * m) (fun n _ => n / s) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rw [mem_Icc, Nat.le_floor_iff (by positivity)] at hm
    rw [mem_filter, mem_Icc, Nat.le_floor_iff (by positivity)]
    refine ⟨⟨Nat.mul_pos hs hm.1, ?_⟩, dvd_mul_right s m⟩
    have := hm.2
    rw [mul_div_assoc', le_div_iff₀ hs0] at this
    push_cast; linarith
  · intro n hn
    rw [mem_filter, mem_Icc, Nat.le_floor_iff (by positivity)] at hn
    obtain ⟨⟨h1, h2⟩, m, rfl⟩ := hn
    rw [Nat.mul_div_cancel_left m hs, mem_Icc, Nat.le_floor_iff (by positivity)]
    refine ⟨Nat.pos_of_ne_zero fun h => by simp [h] at h1, ?_⟩
    rw [mul_div_assoc', le_div_iff₀ hs0]
    push_cast at h2; linarith
  · intro m _; exact Nat.mul_div_cancel_left m hs
  · intro n hn; exact Nat.mul_div_cancel' (mem_filter.mp hn).2
  · intro m hm
    have hm1 := (mem_Icc.mp hm).1
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    rw [Nat.mul_div_cancel_left m hs, nit_mul s m hs hm1]
    have e : gw ((m : ℝ) / (N / s)) = gw (((s * m : ℕ) : ℝ) / N) := by
      congr 1; push_cast; field_simp
    have e2 : gw (((s * m : ℕ) : ℝ) / N) / ((s * m : ℕ) : ℝ) * F m =
        (1 / s) * (gw ((m : ℝ) / (N / s)) * F m / m) := by
      rw [e]; push_cast; field_simp
    rw [e2]; push_cast; ring

/-- **Lemma 28**, exact identity: `Err_N^S(t) = ∑ gw(n/N) e^S(n) n^{-1-it}` with
`e^S(n) = F n - m⁻¹ ∑_{s ∣ n} F(n/s)`. -/
theorem L28 (S : Finset ℕ) (hS : ∀ s ∈ S, 1 ≤ s) (N t : ℝ) (hN : 0 < N) :
    Err S N t = ∑ n ∈ Icc 1 ⌊4 * N⌋₊,
      ((gw (n / N) / n * (F n - (ms S)⁻¹ * ∑ s ∈ S with s ∣ n, F (n / s)) : ℝ) : ℂ) * nit n t := by
  rw [Err, sum_congr rfl fun s hs => Fp_dilate s (hS s hs) N t hN, sum_comm, mul_sum, Fp,
    ← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [← sum_filter, ← sum_mul, ← Complex.ofReal_sum, ← mul_sum]
  push_cast; ring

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
# Erdős 424: helpers for tool T11 (Fourier transform of the triangle kernel).
Derivative and piecewise-integration facts for `tri`, used by `T11_fourier_tri`.
-/

open Complex MeasureTheory

namespace E424


/-- Antiderivative of `(p + q x) e^{cx}` for `c ≠ 0`. -/
lemma hasDerivAt_linExp (p q c : ℂ) (hc : c ≠ 0) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (p + q * y) * exp (c * y) / c - q * exp (c * y) / c ^ 2)
      ((p + q * x) * exp (c * x)) x := by
  have hy : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have he : HasDerivAt (fun y : ℝ => exp (c * y)) (exp (c * x) * (c * 1)) x :=
    (hy.const_mul c).cexp
  have h1 := (((hy.const_mul q).const_add p).mul he).div_const c
  have h2 := (he.const_mul q).div_const (c ^ 2)
  refine HasDerivAt.congr_deriv (h1.sub h2) ?_
  field_simp
  ring

lemma tri_eq_neg (Q x : ℝ) (hQ : 0 < Q) (hx : x ≤ 0) (hxa : -Q⁻¹ ≤ x) :
    tri Q x = Q + Q ^ 2 * x := by
  have hQx : -1 ≤ Q * x := by
    have := mul_le_mul_of_nonneg_left hxa hQ.le
    rwa [mul_neg, mul_inv_cancel₀ hQ.ne'] at this
  unfold tri
  rw [abs_of_nonpos hx, max_eq_right (by nlinarith)]
  ring

lemma tri_eq_pos (Q x : ℝ) (hQ : 0 < Q) (hx : 0 ≤ x) (hxa : x ≤ Q⁻¹) :
    tri Q x = Q - Q ^ 2 * x := by
  have hQx : Q * x ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hxa hQ.le
    rwa [mul_inv_cancel₀ hQ.ne'] at this
  unfold tri
  rw [abs_of_nonneg hx, max_eq_right (by nlinarith)]
  ring

lemma tri_eq_zero (Q x : ℝ) (hQ : 0 < Q) (hx : Q⁻¹ ≤ |x|) : tri Q x = 0 := by
  have : Q * |x| ≥ 1 := by
    have := mul_le_mul_of_nonneg_left hx hQ.le
    rwa [mul_inv_cancel₀ hQ.ne'] at this
  unfold tri
  rw [max_eq_left (by linarith), mul_zero]



/-- Integral over `ℝ` of a function vanishing off `[-Q⁻¹, Q⁻¹]`, split at `0`. -/
lemma integral_split_tri {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Q : ℝ) (hQ : 0 < Q)
    (g : ℝ → E) (hg : Continuous g) (hz : ∀ x, Q⁻¹ ≤ |x| → g x = 0) :
    ∫ x, g x = (∫ x in (-Q⁻¹)..0, g x) + ∫ x in (0)..Q⁻¹, g x := by
  have hpos : 0 ≤ Q⁻¹ := by positivity
  have hle : -Q⁻¹ ≤ Q⁻¹ := by linarith
  have h1 : ∫ x, g x = ∫ x in Set.Icc (-Q⁻¹) Q⁻¹, g x := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
    intro x hx
    apply hz
    rcases le_or_gt (-Q⁻¹) x with h | h
    · have : Q⁻¹ < x := by
        by_contra h'
        exact hx ⟨h, not_lt.mp h'⟩
      exact le_abs.mpr (Or.inl this.le)
    · exact le_abs.mpr (Or.inr (by linarith))
  rw [h1, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]

lemma integral_poly (p q a b : ℝ) :
    ∫ x in a..b, (p + q * x) = (p * b + q * b ^ 2 / 2) - (p * a + q * a ^ 2 / 2) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => p * x + q * x ^ 2 / 2)
    (fun x _ => by
      have h := (((hasDerivAt_id x).const_mul p).add
        ((((hasDerivAt_pow 2 x)).const_mul q).div_const 2))
      refine HasDerivAt.congr_deriv h ?_
      ring)
    (by apply Continuous.intervalIntegrable; fun_prop)]

lemma tri_continuous (Q : ℝ) : Continuous (tri Q) := by
  unfold tri
  fun_prop


/-- Algebra closing the `t ≠ 0` case of the triangle transform: the four exponential
terms collapse to `Q² (e^{ca} + e^{-ca} - 2) / c²`, which is the squared sinc. -/
lemma tri_fourier_alg (Q t : ℝ) (hQ : 0 < Q) (ht : t ≠ 0) (c : ℂ) (hc : c = -(t : ℂ) * I) :
    (((Q : ℂ) + (Q : ℂ) ^ 2 * (0 : ℝ)) * exp (c * (0 : ℝ)) / c - (Q : ℂ) ^ 2 * exp (c * (0 : ℝ)) / c ^ 2)
      - (((Q : ℂ) + (Q : ℂ) ^ 2 * (-Q⁻¹ : ℝ)) * exp (c * (-Q⁻¹ : ℝ)) / c - (Q : ℂ) ^ 2 * exp (c * (-Q⁻¹ : ℝ)) / c ^ 2)
      + (((Q : ℂ) + (-(Q : ℂ) ^ 2) * (Q⁻¹ : ℝ)) * exp (c * (Q⁻¹ : ℝ)) / c - (-(Q : ℂ) ^ 2) * exp (c * (Q⁻¹ : ℝ)) / c ^ 2)
      - (((Q : ℂ) + (-(Q : ℂ) ^ 2) * (0 : ℝ)) * exp (c * (0 : ℝ)) / c - (-(Q : ℂ) ^ 2) * exp (c * (0 : ℝ)) / c ^ 2)
      = ((Real.sinc (t / (2 * Q)) ^ 2 : ℝ) : ℂ) := by
  have hQ0 : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have hcne : c ≠ 0 := by rw [hc]; simp [ht0]
  have hc2 : c ^ 2 = -(t : ℂ) ^ 2 := by
    rw [hc]; linear_combination (t : ℂ) ^ 2 * Complex.I_sq
  have hsum : exp (c * (-Q⁻¹ : ℝ)) + exp (c * (Q⁻¹ : ℝ))
      = 2 * (1 - 2 * Complex.sin ((t : ℂ) / (2 * Q)) ^ 2) := by
    have e1 : exp (c * ((-Q⁻¹ : ℝ) : ℂ)) = exp ((t : ℂ) / Q * I) := by
      congr 1; rw [hc]; push_cast; ring
    have e2 : exp (c * ((Q⁻¹ : ℝ) : ℂ)) = exp (-((t : ℂ) / Q) * I) := by
      congr 1; rw [hc]; push_cast; ring
    have hx : (t : ℂ) / Q = 2 * ((t : ℂ) / (2 * Q)) := by field_simp
    rw [e1, e2, ← Complex.two_cos, hx, Complex.cos_two_mul, Complex.sin_sq]
    ring
  have hy : t / (2 * Q) ≠ 0 := div_ne_zero ht (by positivity)
  rw [Real.sinc_of_ne_zero hy]
  push_cast at hsum ⊢
  generalize exp (c * (Q : ℂ)⁻¹) = u at *
  generalize exp (c * -(Q : ℂ)⁻¹) = v at *
  generalize Complex.sin ((t : ℂ) / (2 * Q)) = S at *
  have hv : v = 2 * (1 - 2 * S ^ 2) - u := by linear_combination hsum
  subst hv
  have hQi : (Q : ℂ) + -(Q : ℂ) ^ 2 * (Q : ℂ)⁻¹ = 0 := by field_simp; ring
  simp only [mul_zero, zero_mul, add_zero, Complex.exp_zero, mul_one, hQi, zero_div]
  rw [hc2]
  field_simp
  ring

/-- `sinc² y ≤ 2 / (1 + y²)`, the integrable majorant of `sinc²`. -/
lemma sinc_sq_le (y : ℝ) : Real.sinc y ^ 2 ≤ 2 * (1 + y ^ 2)⁻¹ := by
  by_cases hy : |y| ≤ 1
  · have h1 : Real.sinc y ^ 2 ≤ 1 := by
      have := Real.abs_sinc_le_one y
      nlinarith [abs_nonneg (Real.sinc y), sq_abs (Real.sinc y)]
    have hy2 : y ^ 2 ≤ 1 := by nlinarith [sq_abs y, abs_nonneg y]
    have h2 : 1 ≤ 2 * (1 + y ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      linarith
    linarith
  · have hy0 : y ≠ 0 := by rintro rfl; simp at hy
    have hy2 : 1 < y ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
    rw [Real.sinc_of_ne_zero hy0, div_pow]
    calc Real.sin y ^ 2 / y ^ 2 ≤ 1 / y ^ 2 :=
          div_le_div_of_nonneg_right (Real.sin_sq_le_one y) (by positivity)
      _ ≤ 2 * (1 + y ^ 2)⁻¹ := by
          rw [div_le_iff₀ (by positivity)]
          rw [← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          nlinarith

/-- `t ↦ sinc (t / (2 Q))²` is integrable on `ℝ` for `Q > 0`. -/
lemma integrable_sinc_sq (Q : ℝ) (hQ : 0 < Q) :
    Integrable (fun t : ℝ => Real.sinc (t / (2 * Q)) ^ 2) := by
  refine Integrable.mono' (g := fun t : ℝ => 2 * (1 + (t / (2 * Q)) ^ 2)⁻¹) ?_ ?_ ?_
  · have := (integrable_inv_one_add_sq.comp_mul_left' (R := 1 / (2 * Q))
      (by positivity)).const_mul 2
    convert this using 1
    funext t
    ring_nf
  · exact (by fun_prop : Continuous fun t : ℝ =>
      Real.sinc (t / (2 * Q)) ^ 2).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sinc_sq_le _

end E424
end

section
/-
# Erdős 424: tool T11. Absolute existential constants; Mathlib only.
-/

open Finset Complex MeasureTheory Filter Topology
open scoped FourierTransform

namespace E424

/-- **T11**, Fourier transform of the triangle. -/
theorem T11_fourier_tri (Q t : ℝ) (hQ : 0 < Q) :
    ∫ x, (tri Q x : ℂ) * Complex.exp (-(t * x : ℝ) * Complex.I) =
      ((Real.sinc (t / (2 * Q)) ^ 2 : ℝ) : ℂ) := by
  have hcont : Continuous (fun x : ℝ => (tri Q x : ℂ) * Complex.exp (-(t * x : ℝ) * Complex.I)) := by
    have := tri_continuous Q
    fun_prop
  rw [integral_split_tri Q hQ _ hcont
    (fun x hx => by simp only [tri_eq_zero Q x hQ hx, Complex.ofReal_zero, zero_mul])]
  have hle : -Q⁻¹ ≤ 0 := by have := inv_pos.mpr hQ; linarith
  have hle' : (0 : ℝ) ≤ Q⁻¹ := (inv_pos.mpr hQ).le
  have hQ0 : Q ≠ 0 := hQ.ne'
  by_cases ht : t = 0
  · subst ht
    have r1 : ∫ x in (-Q⁻¹)..0, tri Q x = 1 / 2 := by
      rw [intervalIntegral.integral_congr (g := fun x => Q + Q ^ 2 * x)
        (fun x hx => by
          rw [Set.uIcc_of_le hle] at hx
          exact tri_eq_neg Q x hQ hx.2 hx.1), integral_poly]
      field_simp
      ring
    have r2 : ∫ x in (0)..Q⁻¹, tri Q x = 1 / 2 := by
      rw [intervalIntegral.integral_congr (g := fun x => Q + (-Q ^ 2) * x)
        (fun x hx => by
          rw [Set.uIcc_of_le hle'] at hx
          rw [tri_eq_pos Q x hQ hx.1 hx.2]
          ring), integral_poly]
      field_simp
      ring
    simp only [zero_mul, Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one]
    rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, r1, r2]
    norm_num
  · obtain ⟨c, hc⟩ : ∃ c : ℂ, c = -(t : ℂ) * I := ⟨_, rfl⟩
    have hcne : c ≠ 0 := by rw [hc]; simp [ht]
    have hexp : ∀ x : ℝ, Complex.exp (-(t * x : ℝ) * Complex.I) = Complex.exp (c * x) := by
      intro x; congr 1; rw [hc]; push_cast; ring
    simp only [hexp]
    have hL : ∫ x in (-Q⁻¹)..0, (tri Q x : ℂ) * exp (c * x) =
        ∫ x in (-Q⁻¹)..0, ((Q : ℂ) + (Q : ℂ) ^ 2 * x) * exp (c * x) :=
      intervalIntegral.integral_congr (fun x hx => by
        rw [Set.uIcc_of_le hle] at hx
        simp only [tri_eq_neg Q x hQ hx.2 hx.1]
        push_cast
        ring)
    have hR : ∫ x in (0)..Q⁻¹, (tri Q x : ℂ) * exp (c * x) =
        ∫ x in (0)..Q⁻¹, ((Q : ℂ) + (-(Q : ℂ) ^ 2) * x) * exp (c * x) :=
      intervalIntegral.integral_congr (fun x hx => by
        rw [Set.uIcc_of_le hle'] at hx
        simp only [tri_eq_pos Q x hQ hx.1 hx.2]
        push_cast
        ring)
    have f1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -Q⁻¹) (b := 0)
      (f := fun y : ℝ => ((Q : ℂ) + (Q : ℂ) ^ 2 * y) * exp (c * y) / c - (Q : ℂ) ^ 2 * exp (c * y) / c ^ 2)
      (f' := fun x : ℝ => ((Q : ℂ) + (Q : ℂ) ^ 2 * x) * exp (c * x))
      (fun x _ => hasDerivAt_linExp _ _ c hcne x)
      (by apply Continuous.intervalIntegrable; fun_prop)
    have f2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := Q⁻¹)
      (f := fun y : ℝ => ((Q : ℂ) + (-(Q : ℂ) ^ 2) * y) * exp (c * y) / c - (-(Q : ℂ) ^ 2) * exp (c * y) / c ^ 2)
      (f' := fun x : ℝ => ((Q : ℂ) + (-(Q : ℂ) ^ 2) * x) * exp (c * x))
      (fun x _ => hasDerivAt_linExp _ _ c hcne x)
      (by apply Continuous.intervalIntegrable; fun_prop)
    rw [hL, hR, f1, f2]
    linear_combination tri_fourier_alg Q t hQ ht c hc

/-- **T11**, Fejér's identity, the inverse transform. It gives T4 and T6 by expanding squares. -/
theorem T11_fejer (T u : ℝ) (hT : 0 < T) :
    ∫ t, ((Real.sinc (t / (2 * T)) ^ 2 : ℝ) : ℂ) * Complex.exp ((t * u : ℝ) * Complex.I) =
      ((2 * Real.pi * tri T u : ℝ) : ℂ) := by
  set g : ℝ → ℂ := fun x => ((tri T x : ℝ) : ℂ) with hg_def
  have hgc : Continuous g := Complex.continuous_ofReal.comp (tri_continuous T)
  have hgi : Integrable g := by
    refine Continuous.integrable_of_hasCompactSupport hgc
      (HasCompactSupport.intro (isCompact_Icc (a := -T⁻¹) (b := T⁻¹)) fun x hx => ?_)
    have hx' : T⁻¹ ≤ |x| := by
      by_contra h
      exact hx (Set.mem_Icc.mpr ⟨(abs_lt.mp (not_le.mp h)).1.le, (abs_lt.mp (not_le.mp h)).2.le⟩)
    simp only [hg_def, tri_eq_zero T x hT hx', Complex.ofReal_zero]
  have hFT : ∀ w : ℝ, FourierTransform.fourier g w = ((Real.sinc (2 * Real.pi * w / (2 * T)) ^ 2 : ℝ) : ℂ) := by
    intro w
    rw [Real.fourier_real_eq_integral_exp_smul, ← T11_fourier_tri T (2 * Real.pi * w) hT]
    congr 1
    funext v
    simp only [smul_eq_mul, hg_def]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  have hFTint : Integrable (FourierTransform.fourier g) := by
    have e : FourierTransform.fourier g = fun w : ℝ =>
        ((Real.sinc (2 * Real.pi * w / (2 * T)) ^ 2 : ℝ) : ℂ) := funext hFT
    rw [e]
    apply Integrable.ofReal
    refine Integrable.mono' (g := fun w : ℝ => 2 * (1 + (2 * Real.pi * w / (2 * T)) ^ 2)⁻¹) ?_ ?_ ?_
    · have := (integrable_inv_one_add_sq.comp_mul_left' (R := 2 * Real.pi / (2 * T))
        (by positivity)).const_mul 2
      convert this using 1
      funext w
      ring_nf
    · exact (by fun_prop : Continuous fun w : ℝ =>
        Real.sinc (2 * Real.pi * w / (2 * T)) ^ 2).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sinc_sq_le _
  have hinv := Continuous.fourierInv_fourier_eq hgc hgi hFTint
  have hu := congrFun hinv u
  rw [Real.fourierInv_eq'] at hu
  simp_rw [hFT, smul_eq_mul, RCLike.inner_apply, conj_trivial] at hu
  set F : ℝ → ℂ := fun t => ((Real.sinc (t / (2 * T)) ^ 2 : ℝ) : ℂ) * Complex.exp ((t * u : ℝ) * Complex.I)
    with hF
  have key : ∫ w, F (2 * Real.pi * w) = ((tri T u : ℝ) : ℂ) := by
    rw [show ((tri T u : ℝ) : ℂ) = g u from rfl, ← hu]
    congr 1
    funext w
    simp only [hF]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  have hc := MeasureTheory.Measure.integral_comp_mul_left F (2 * Real.pi)
  rw [key, abs_of_pos (by positivity), Complex.real_smul] at hc
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [Complex.ofReal_mul, hc]
  push_cast
  field_simp

theorem T11_sinc (x : ℝ) : 0 ≤ 1 - Real.sinc (x / 2) ^ 2 ∧ 1 - Real.sinc (x / 2) ^ 2 ≤ min 1 |x| := by
  have h1 : Real.sinc (x / 2) ≤ 1 := Real.sinc_le_one _
  have h2 : -1 ≤ Real.sinc (x / 2) := Real.neg_one_le_sinc _
  have h3 : 1 - Real.sinc (x / 2) ≤ x ^ 2 / 24 := by
    by_cases hx : x = 0
    · simp [hx]
    · have hy : x / 2 ≠ 0 := by positivity
      rw [Real.sinc_of_ne_zero hy]
      have key := Real.abs_sub_sin_le (x / 2)
      have e : 1 - Real.sin (x / 2) / (x / 2) = (x / 2 - Real.sin (x / 2)) / (x / 2) := by
        field_simp
      have hpos : 0 < |x / 2| := abs_pos.mpr hy
      calc 1 - Real.sin (x / 2) / (x / 2)
          ≤ |(x / 2 - Real.sin (x / 2)) / (x / 2)| := by rw [← e]; exact le_abs_self _
        _ = |x / 2 - Real.sin (x / 2)| / |x / 2| := abs_div _ _
        _ ≤ (|x / 2| ^ 3 / 6) / |x / 2| := div_le_div_of_nonneg_right key hpos.le
        _ = x ^ 2 / 24 := by
          rw [show |x / 2| ^ 3 / 6 / |x / 2| = |x / 2| ^ 2 / 6 by field_simp]
          rw [sq_abs]
          ring
  have h4 : 1 - Real.sinc (x / 2) ^ 2 ≤ x ^ 2 / 12 := by nlinarith
  refine ⟨by nlinarith, le_min ?_ ?_⟩
  · nlinarith [sq_nonneg (Real.sinc (x / 2))]
  · by_cases hx : |x| ≤ 1
    · have : x ^ 2 ≤ |x| := by
        rw [← sq_abs]
        nlinarith [abs_nonneg x]
      nlinarith
    · have : 1 ≤ |x| := by linarith
      nlinarith [sq_nonneg (Real.sinc (x / 2))]

/-- Fourier transform with kernel `e^{-itx}`. -/
noncomputable def uhat (u : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ x, u x * Complex.exp (-(t * x : ℝ) * Complex.I)

lemma norm_negexp (a : ℝ) : ‖Complex.exp (-(a : ℂ) * Complex.I)‖ = 1 := by
  rw [show -(a : ℂ) * Complex.I = ((-a : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

section
variable {u : ℝ → ℂ}

lemma uhat_cont (hu : Continuous u) (hi : Integrable u) : Continuous (uhat u) := by
  unfold uhat
  refine continuous_of_dominated (bound := fun x => ‖u x‖) (fun t => ?_) (fun t => ?_) hi.norm ?_
  · exact (by fun_prop : Continuous fun x : ℝ =>
      u x * Complex.exp (-(t * x : ℝ) * Complex.I)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [norm_mul, norm_negexp, mul_one]
  · exact Filter.Eventually.of_forall fun x => by fun_prop

lemma uhat_bound (t : ℝ) : ‖uhat u t‖ ≤ ∫ x, ‖u x‖ := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)))
  simp only [norm_mul, norm_negexp, mul_one]

lemma conj_uhat (t : ℝ) :
    (starRingEnd ℂ) (uhat u t) = ∫ y, (starRingEnd ℂ) (u y) * Complex.exp ((t * y : ℝ) * Complex.I) := by
  unfold uhat
  rw [← integral_conj]
  congr 1; funext y
  rw [map_mul, ← Complex.exp_conj]
  simp


lemma exp_mul_exp (t x y : ℝ) :
    Complex.exp (-(t * x : ℝ) * Complex.I) * Complex.exp ((t * y : ℝ) * Complex.I) =
      Complex.exp ((t * (y - x) : ℝ) * Complex.I) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma norm_posexp (a : ℝ) : ‖Complex.exp ((a : ℝ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- Inner transform of `uhat` against the Fejér weight, collapsed by `T11_fejer`. -/
lemma inner_fejer (hu : Continuous u) (hi : Integrable u) (T y : ℝ) (hT : 0 < T) :
    ∫ t, ((Real.sinc (t / (2 * T)) ^ 2 : ℝ) : ℂ) * uhat u t * Complex.exp ((t * y : ℝ) * Complex.I) =
      2 * Real.pi * ∫ x, u x * ((tri T (y - x) : ℝ) : ℂ) := by
  have hK := integrable_sinc_sq T hT
  have h1 : ∀ t : ℝ, ((Real.sinc (t / (2 * T)) ^ 2 : ℝ) : ℂ) * uhat u t *
      Complex.exp ((t * y : ℝ) * Complex.I) =
      ∫ x, ((Real.sinc (t / (2 * T)) ^ 2 : ℝ) : ℂ) * (u x * Complex.exp ((t * (y - x) : ℝ) * Complex.I)) := by
    intro t
    unfold uhat
    rw [← integral_const_mul, ← integral_mul_const]
    congr 1; funext x
    rw [← exp_mul_exp t x y]; ring
  simp_rw [h1]
  have hint : Integrable (Function.uncurry fun (t : ℝ) (x : ℝ) =>
      ((Real.sinc (t / (2 * T)) ^ 2 : ℝ) : ℂ) * (u x * Complex.exp ((t * (y - x) : ℝ) * Complex.I)))
      (volume.prod volume) := by
    refine Integrable.mono' (g := fun z : ℝ × ℝ => Real.sinc (z.1 / (2 * T)) ^ 2 * ‖u z.2‖)
      (hK.mul_prod hi.norm) ?_ (Filter.Eventually.of_forall fun z => ?_)
    · exact (by fun_prop : Continuous fun z : ℝ × ℝ =>
        ((Real.sinc (z.1 / (2 * T)) ^ 2 : ℝ) : ℂ) *
          (u z.2 * Complex.exp ((z.1 * (y - z.2) : ℝ) * Complex.I))).aestronglyMeasurable
    · simp only [Function.uncurry, norm_mul, Complex.norm_real, norm_posexp, mul_one,
        Real.norm_eq_abs]
      rw [abs_of_nonneg (sq_nonneg _)]
  rw [integral_integral_swap hint, ← integral_const_mul]
  congr 1; funext x
  have := T11_fejer T (y - x) hT
  calc _ = u x * ∫ t, ((Real.sinc (t / (2 * T)) ^ 2 : ℝ) : ℂ) * Complex.exp ((t * (y - x) : ℝ) * Complex.I) := by
        rw [← integral_const_mul]; congr 1; funext t; ring
    _ = _ := by rw [this]; push_cast; ring

/-- Fejér-weighted Plancherel identity, before letting `T → ∞`. -/
lemma weighted_identity (hu : Continuous u) (hi : Integrable u) (T : ℝ) (hT : 0 < T) :
    ∫ t, ((Real.sinc (t / (2 * T)) ^ 2 : ℝ) : ℂ) * (uhat u t * (starRingEnd ℂ) (uhat u t)) =
      2 * Real.pi * ∫ y, (starRingEnd ℂ) (u y) * ∫ x, u x * ((tri T (y - x) : ℝ) : ℂ) := by
  have hK := integrable_sinc_sq T hT
  have hc := uhat_cont hu hi
  set C := ∫ x, ‖u x‖
  have h1 : ∀ t : ℝ, ((Real.sinc (t / (2 * T)) ^ 2 : ℝ) : ℂ) * (uhat u t * (starRingEnd ℂ) (uhat u t)) =
      ∫ y, ((Real.sinc (t / (2 * T)) ^ 2 : ℝ) : ℂ) * uhat u t *
        ((starRingEnd ℂ) (u y) * Complex.exp ((t * y : ℝ) * Complex.I)) := by
    intro t
    rw [integral_const_mul, ← conj_uhat]; ring
  simp_rw [h1]
  have hint : Integrable (Function.uncurry fun (t : ℝ) (y : ℝ) =>
      ((Real.sinc (t / (2 * T)) ^ 2 : ℝ) : ℂ) * uhat u t *
        ((starRingEnd ℂ) (u y) * Complex.exp ((t * y : ℝ) * Complex.I)))
      (volume.prod volume) := by
    refine Integrable.mono' (g := fun z : ℝ × ℝ => (Real.sinc (z.1 / (2 * T)) ^ 2 * C) * ‖u z.2‖)
      ((hK.mul_const C).mul_prod hi.norm) ?_ (Filter.Eventually.of_forall fun z => ?_)
    · exact (by fun_prop : Continuous fun z : ℝ × ℝ =>
        ((Real.sinc (z.1 / (2 * T)) ^ 2 : ℝ) : ℂ) * uhat u z.1 *
          ((starRingEnd ℂ) (u z.2) * Complex.exp ((z.1 * z.2 : ℝ) * Complex.I))).aestronglyMeasurable
    · simp only [Function.uncurry, norm_mul, Complex.norm_real, norm_posexp, mul_one,
        Real.norm_eq_abs, RCLike.norm_conj]
      rw [abs_of_nonneg (sq_nonneg _)]
      have := uhat_bound (u := u) z.1
      gcongr
  rw [integral_integral_swap hint, ← integral_const_mul]
  congr 1; funext y
  have := inner_fejer hu hi T y hT
  calc _ = (starRingEnd ℂ) (u y) * ∫ t, ((Real.sinc (t / (2 * T)) ^ 2 : ℝ) : ℂ) * uhat u t *
        Complex.exp ((t * y : ℝ) * Complex.I) := by
        rw [← integral_const_mul]; congr 1; funext t; ring
    _ = _ := by rw [this]; ring

lemma tri_nonneg (Q x : ℝ) (hQ : 0 ≤ Q) : 0 ≤ tri Q x := by
  unfold tri; positivity

lemma tri_integral (Q : ℝ) (hQ : 0 < Q) : ∫ x, tri Q x = 1 := by
  have h := T11_fourier_tri Q 0 hQ
  simp only [zero_mul, Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one,
    zero_div, Real.sinc_zero, one_pow, Complex.ofReal_one] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

lemma tri_support (Q x : ℝ) (hQ : 0 < Q) (hx : tri Q x ≠ 0) : |x| < Q⁻¹ := by
  by_contra h
  exact hx (tri_eq_zero Q x hQ (not_lt.mp h))

/-- Approximate identity: `∫ u x · tri_{n+1}(y - x) dx → u y`. -/
lemma tri_conv_tendsto (hu : Continuous u) (y : ℝ) :
    Tendsto (fun n : ℕ => ∫ x, u x * ((tri ((n : ℝ) + 1) (y - x) : ℝ) : ℂ)) atTop (𝓝 (u y)) := by
  have h := convolution_tendsto_right (μ := volume) (l := atTop) (g := fun _ : ℕ => u)
    (x₀ := y) (z₀ := u y) (φ := fun n : ℕ => tri ((n : ℝ) + 1)) (k := fun _ => y)
    (Filter.Eventually.of_forall fun n x => tri_nonneg _ _ (by positivity))
    (Filter.Eventually.of_forall fun n => tri_integral _ (by positivity))
    ?_ (Filter.Eventually.of_forall fun _ => hu.aestronglyMeasurable)
    ((hu.tendsto y).comp tendsto_snd) tendsto_const_nhds
  · refine h.congr fun n => ?_
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply]
    rw [← integral_sub_left_eq_self (fun t => tri ((n : ℝ) + 1) t • u (y - t)) volume y]
    congr 1; funext x
    simp only [sub_sub_cancel, Complex.real_smul]
    ring
  · rw [tendsto_smallSets_iff]
    intro t ht
    obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.mp ht
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    filter_upwards [eventually_ge_atTop N] with n hn x hx
    apply hεt
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    have h1 := tri_support _ x (by positivity) hx
    refine h1.trans ?_
    rw [inv_lt_comm₀ (by positivity) hε]
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    have := inv_lt_of_inv_lt₀ (by positivity) hN
    linarith

lemma tri_integrable (Q : ℝ) (hQ : 0 < Q) : Integrable (tri Q) := by
  refine Continuous.integrable_of_hasCompactSupport (tri_continuous Q)
    (HasCompactSupport.intro (isCompact_Icc (a := -Q⁻¹) (b := Q⁻¹)) fun x hx => ?_)
  exact tri_eq_zero Q x hQ (by
    by_contra h
    exact hx (Set.mem_Icc.mpr ⟨(abs_lt.mp (not_le.mp h)).1.le, (abs_lt.mp (not_le.mp h)).2.le⟩))

/-- The autocorrelation side converges to `∫ ‖u‖²`. -/
lemma rhs_tendsto (hu : Continuous u) (hs : HasCompactSupport u) :
    Tendsto (fun n : ℕ => ∫ y, (starRingEnd ℂ) (u y) * ∫ x, u x * ((tri ((n : ℝ) + 1) (y - x) : ℝ) : ℂ))
      atTop (𝓝 (((∫ x, ‖u x‖ ^ 2 : ℝ)) : ℂ)) := by
  obtain ⟨M, hM⟩ := hu.bounded_above_of_compact_support hs
  have hi : Integrable u := hu.integrable_of_hasCompactSupport hs
  rw [← integral_complex_ofReal]
  refine tendsto_integral_of_dominated_convergence (fun y => ‖u y‖ * M) ?_ (hi.norm.mul_const M) ?_ ?_
  · intro n
    have hc : Continuous fun p : ℝ × ℝ => u p.2 * ((tri ((n : ℝ) + 1) (p.1 - p.2) : ℝ) : ℂ) := by
      have := tri_continuous ((n : ℝ) + 1)
      fun_prop
    exact (Complex.continuous_conj.comp hu).aestronglyMeasurable.mul hc.aestronglyMeasurable.integral_prod_right'
  · intro n
    refine Filter.Eventually.of_forall fun y => ?_
    rw [norm_mul, RCLike.norm_conj]
    gcongr
    have hQ : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hI := tri_integrable _ hQ
    calc ‖∫ x, u x * ((tri ((n : ℝ) + 1) (y - x) : ℝ) : ℂ)‖
        ≤ ∫ x, M * tri ((n : ℝ) + 1) (y - x) := by
          refine norm_integral_le_of_norm_le ((hI.comp_sub_left y).const_mul M)
            (Filter.Eventually.of_forall fun x => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tri_nonneg _ _ hQ.le)]
          exact mul_le_mul_of_nonneg_right (hM x) (tri_nonneg _ _ hQ.le)
      _ = M := by
          rw [integral_const_mul, integral_sub_left_eq_self (tri ((n : ℝ) + 1)) volume y,
            tri_integral _ hQ, mul_one]
  · refine Filter.Eventually.of_forall fun y => ?_
    have := (tri_conv_tendsto hu y).const_mul ((starRingEnd ℂ) (u y))
    convert this using 2
    rw [Complex.conj_mul', Complex.ofReal_pow]

lemma sinc_weight_tendsto (t : ℝ) :
    Tendsto (fun n : ℕ => Real.sinc (t / (2 * ((n : ℝ) + 1))) ^ 2) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ => t / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    apply Filter.Tendsto.const_mul_atTop (by norm_num)
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have := ((Real.continuous_sinc.tendsto 0).comp h0).pow 2
  simpa using this

lemma sinc_sq_le_one (y : ℝ) : Real.sinc y ^ 2 ≤ 1 := by
  have h1 := Real.sinc_le_one y
  have h2 := Real.neg_one_le_sinc y
  nlinarith

/-- **T11**, Plancherel for continuous compactly supported functions (via Fejér weights). -/
theorem plancherel_core (u : ℝ → ℂ) (hu : Continuous u) (hs : HasCompactSupport u) :
    ∫ t, ‖uhat u t‖ ^ 2 = 2 * Real.pi * ∫ x, ‖u x‖ ^ 2 := by
  have hi : Integrable u := hu.integrable_of_hasCompactSupport hs
  have hc := uhat_cont hu hi
  set f : ℝ → ℝ := fun t => ‖uhat u t‖ ^ 2 with hf
  have hfc : Continuous f := by simp only [hf]; fun_prop
  have hf0 : ∀ t, 0 ≤ f t := fun t => by positivity
  set K : ℕ → ℝ → ℝ := fun n t => Real.sinc (t / (2 * ((n : ℝ) + 1))) ^ 2 with hK
  have hKc : ∀ n, Continuous (K n) := fun n => by simp only [hK]; fun_prop
  have hK1 : ∀ n t, K n t ≤ 1 := fun n t => sinc_sq_le_one _
  have hK0 : ∀ n t, 0 ≤ K n t := fun n t => sq_nonneg _
  have hKint : ∀ n, Integrable (fun t => K n t * f t) := by
    intro n
    have hQ : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hKi := integrable_sinc_sq _ hQ
    have hb := uhat_bound (u := u)
    refine Integrable.mono' (g := fun t => K n t * (∫ x, ‖u x‖) ^ 2) (hKi.mul_const _)
      ((hKc n).mul hfc).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK0 n t) (hf0 t))]
    refine mul_le_mul_of_nonneg_left ?_ (hK0 n t)
    simp only [hf]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb t) 2
  -- the weighted integrals converge to `2π ∫ ‖u‖²`
  have hL : Tendsto (fun n : ℕ => ∫ t, K n t * f t) atTop (𝓝 (2 * Real.pi * ∫ x, ‖u x‖ ^ 2)) := by
    have h := (rhs_tendsto hu hs).const_mul (2 * (Real.pi : ℂ))
    have h2 := (Complex.continuous_re.tendsto _).comp h
    simp only [Function.comp_def] at h2
    rw [show (2 * (Real.pi : ℂ) * ((∫ x, ‖u x‖ ^ 2 : ℝ) : ℂ)) = ((2 * Real.pi * ∫ x, ‖u x‖ ^ 2 : ℝ) : ℂ) by
      push_cast; ring, Complex.ofReal_re] at h2
    refine h2.congr fun n => ?_
    have hQ : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have := weighted_identity hu hi _ hQ
    have e : ∀ t, ((Real.sinc (t / (2 * ((n : ℝ) + 1))) ^ 2 : ℝ) : ℂ) * (uhat u t * (starRingEnd ℂ) (uhat u t))
        = ((K n t * f t : ℝ) : ℂ) := by
      intro t; rw [Complex.mul_conj']; simp [hK, hf]
    simp_rw [e, integral_complex_ofReal] at this
    rw [← this]
    simp
  -- Fatou
  have hfin : Integrable f := by
    refine ⟨hfc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf0)]
    have hfat := lintegral_liminf_le (μ := volume) (u := atTop)
      (f := fun n t => ENNReal.ofReal (K n t * f t))
      (fun n => ((hKc n).mul hfc).measurable.ennreal_ofReal)
    have e1 : ∀ t, liminf (fun n => ENNReal.ofReal (K n t * f t)) atTop = ENNReal.ofReal (f t) := by
      intro t
      refine Tendsto.liminf_eq ?_
      refine ENNReal.tendsto_ofReal ?_
      simpa using (sinc_weight_tendsto t).mul_const (f t)
    have e2 : ∀ n, ∫⁻ t, ENNReal.ofReal (K n t * f t) = ENNReal.ofReal (∫ t, K n t * f t) := fun n =>
      (ofReal_integral_eq_lintegral_ofReal (hKint n)
        (Filter.Eventually.of_forall fun t => mul_nonneg (hK0 n t) (hf0 t))).symm
    simp_rw [e1, e2] at hfat
    have e3 : liminf (fun n : ℕ => ENNReal.ofReal (∫ t, K n t * f t)) atTop =
        ENNReal.ofReal (2 * Real.pi * ∫ x, ‖u x‖ ^ 2) :=
      Tendsto.liminf_eq (ENNReal.tendsto_ofReal hL)
    rw [e3] at hfat
    exact lt_of_le_of_lt hfat ENNReal.ofReal_lt_top
  have hD := tendsto_integral_of_dominated_convergence (μ := volume) f
    (fun n => ((hKc n).mul hfc).aestronglyMeasurable) hfin
    (fun n => Filter.Eventually.of_forall fun t => by
      show ‖K n t * f t‖ ≤ f t
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK0 n t) (hf0 t))]
      exact mul_le_of_le_one_left (hf0 t) (hK1 n t))
    (Filter.Eventually.of_forall fun t => by
      simpa using (sinc_weight_tendsto t).mul_const (f t))
  exact tendsto_nhds_unique hD hL

end

/-- **T11**, Plancherel for continuous compactly supported functions, kernel `e^{-itx}`. -/
theorem T11_plancherel (u : ℝ → ℂ) (hu : Continuous u) (hs : HasCompactSupport u) :
    ∫ t, ‖∫ x, u x * Complex.exp (-(t * x : ℝ) * Complex.I)‖ ^ 2 =
      2 * Real.pi * ∫ x, ‖u x‖ ^ 2 :=
  plancherel_core u hu hs

end E424
end

section
/-
# Erdős 424: helpers for tool T4 (mean value of Dirichlet polynomials).
Elementary bounds on the triangle kernel over integers in `[N, 16 N]`, and the Schur test.
-/

open Finset

namespace E424

lemma tri_neg_arg (Q u : ℝ) : tri Q (-u) = tri Q u := by
  unfold tri; rw [abs_neg]

lemma tri_nonneg' (Q u : ℝ) (hQ : 0 < Q) : 0 ≤ tri Q u := by
  unfold tri
  exact mul_nonneg hQ.le (le_max_left _ _)

lemma tri_le_self (Q u : ℝ) (hQ : 0 < Q) : tri Q u ≤ Q := by
  unfold tri
  refine mul_le_of_le_one_right hQ.le (max_le zero_le_one ?_)
  nlinarith [abs_nonneg u]

/-- Outside the window `Q |u| < 1` the triangle vanishes. -/
lemma tri_ne_zero_imp (Q u : ℝ) (hQ : 0 < Q) (h : tri Q u ≠ 0) : Q * |u| < 1 := by
  by_contra hc
  push_neg at hc
  apply h
  apply tri_eq_zero Q u hQ
  rw [inv_eq_one_div, div_le_iff₀ hQ]
  linarith

/-- Logarithm comparison: `(y - x) / y ≤ log y - log x` for `0 < x ≤ y`. -/
lemma log_sub_ge' (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) : (y - x) / y ≤ Real.log y - Real.log x := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at *
  have e : (y - x) / y = 1 - (y / x)⁻¹ := by
    field_simp
  rw [e]
  linarith

/-- `|log m - log n| ≥ |m - n| / (16 N)` on `[N, 16 N]`. -/
lemma abs_log_sub_ge (N m n : ℝ) (hN : 1 ≤ N) (hm : N ≤ m) (hn : N ≤ n)
    (hm' : m ≤ 16 * N) (hn' : n ≤ 16 * N) :
    |m - n| / (16 * N) ≤ |Real.log m - Real.log n| := by
  have hm0 : 0 < m := by linarith
  have hn0 : 0 < n := by linarith
  rcases le_total m n with h | h
  · have h1 := log_sub_ge' m n hm0 h
    have h2 : (n - m) / (16 * N) ≤ (n - m) / n :=
      div_le_div_of_nonneg_left (by linarith) hn0 hn'
    have hl : Real.log m ≤ Real.log n := Real.log_le_log hm0 h
    rw [abs_sub_comm m n, abs_of_nonneg (by linarith : (0 : ℝ) ≤ n - m),
      abs_of_nonpos (by linarith : Real.log m - Real.log n ≤ 0)]
    linarith
  · have h1 := log_sub_ge' n m hn0 h
    have h2 : (m - n) / (16 * N) ≤ (m - n) / m :=
      div_le_div_of_nonneg_left (by linarith) hm0 hm'
    have hl : Real.log n ≤ Real.log m := Real.log_le_log hn0 h
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ m - n),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ Real.log m - Real.log n)]
    linarith

/-- Row sums of the Dirichlet kernel: for `c ∈ [N, 16 N]` and `s ⊆ [N, 16 N]`,
`∑_{m ∈ s} tri Q (log m - log c) ≤ 32 N + 3 Q`. Only the `≈ 16 N / Q` integers near `c` contribute. -/
lemma row_sum_le (N Q : ℝ) (hN : 1 ≤ N) (hQ : 0 < Q) (s : Finset ℕ) (c : ℕ)
    (hs : ∀ m ∈ s, N ≤ (m : ℝ) ∧ (m : ℝ) ≤ 16 * N) (hc : N ≤ (c : ℝ) ∧ (c : ℝ) ≤ 16 * N) :
    ∑ m ∈ s, tri Q (Real.log m - Real.log c) ≤ 32 * N + 3 * Q := by
  set R : ℕ := ⌈16 * N / Q⌉₊ with hR
  set W : Finset ℕ := Finset.Icc (c - R) (c + R) with hW
  have hpt : ∀ m ∈ s, tri Q (Real.log m - Real.log c) ≤ if m ∈ W then Q else 0 := by
    intro m hm
    split_ifs with hmW
    · exact tri_le_self Q _ hQ
    · rcases eq_or_ne (tri Q (Real.log m - Real.log c)) 0 with h0 | hne
      · exact h0.le
      exfalso
      have hlt := tri_ne_zero_imp Q _ hQ hne
      have hab := abs_log_sub_ge N m c hN (hs m hm).1 hc.1 (hs m hm).2 hc.2
      have e1 : Q * (|(m : ℝ) - c| / (16 * N)) ≤ Q * |Real.log m - Real.log c| :=
        mul_le_mul_of_nonneg_left hab hQ.le
      have e3 : Q * |(m : ℝ) - c| < 16 * N := by
        have h := lt_of_le_of_lt e1 hlt
        rw [mul_div_assoc', div_lt_one (by linarith)] at h
        linarith
      have e4 : |(m : ℝ) - c| < R := by
        have : |(m : ℝ) - c| < 16 * N / Q := (lt_div_iff₀ hQ).mpr (by linarith)
        exact lt_of_lt_of_le this (Nat.le_ceil _)
      rw [abs_sub_lt_iff] at e4
      apply hmW
      rw [hW, Finset.mem_Icc]
      have h5 : m < c + R := by exact_mod_cast (by linarith [e4.1] : (m : ℝ) < c + R)
      have h6 : c < m + R := by exact_mod_cast (by linarith [e4.2] : (c : ℝ) < m + R)
      omega
  have hcard : (W.card : ℝ) ≤ 2 * R + 1 := by
    have : W.card ≤ 2 * R + 1 := by rw [hW, Nat.card_Icc]; omega
    exact_mod_cast this
  have hRle : (R : ℝ) ≤ 16 * N / Q + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  calc ∑ m ∈ s, tri Q (Real.log m - Real.log c)
      ≤ ∑ m ∈ s, (if m ∈ W then Q else 0) := Finset.sum_le_sum hpt
    _ = ∑ m ∈ s ∩ W, Q := Finset.sum_ite_mem _ _ _
    _ ≤ ∑ m ∈ W, Q := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun _ _ _ => hQ.le)
    _ = (W.card : ℝ) * Q := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * R + 1) * Q := mul_le_mul_of_nonneg_right hcard hQ.le
    _ ≤ (2 * (16 * N / Q + 1) + 1) * Q := mul_le_mul_of_nonneg_right (by linarith) hQ.le
    _ = 32 * N + 3 * Q := by field_simp; ring

/-- Schur test for a kernel with row and column sums at most `B`. -/
lemma schur_bound (s : Finset ℕ) (b : ℕ → ℝ) (K : ℕ → ℕ → ℝ) (hK : ∀ m n, 0 ≤ K m n) (B : ℝ)
    (hrow : ∀ m ∈ s, ∑ n ∈ s, K m n ≤ B) (hcol : ∀ n ∈ s, ∑ m ∈ s, K m n ≤ B) :
    ∑ m ∈ s, ∑ n ∈ s, b m * b n * K m n ≤ B * ∑ m ∈ s, b m ^ 2 := by
  have h1 : ∑ m ∈ s, ∑ n ∈ s, b m * b n * K m n ≤
      ∑ m ∈ s, ∑ n ∈ s, (b m ^ 2 * K m n + b n ^ 2 * K m n) / 2 := by
    apply Finset.sum_le_sum; intro m _
    apply Finset.sum_le_sum; intro n _
    nlinarith [mul_nonneg (sq_nonneg (b m - b n)) (hK m n)]
  have h2 : ∑ m ∈ s, ∑ n ∈ s, (b m ^ 2 * K m n + b n ^ 2 * K m n) / 2 =
      (∑ m ∈ s, b m ^ 2 * ∑ n ∈ s, K m n + ∑ n ∈ s, b n ^ 2 * ∑ m ∈ s, K m n) / 2 := by
    simp only [← Finset.sum_div, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun m n => b n ^ 2 * K m n)]
  have h3 : ∑ m ∈ s, b m ^ 2 * ∑ n ∈ s, K m n ≤ B * ∑ m ∈ s, b m ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro m hm
    exact mul_le_mul_of_nonneg_left (hrow m hm) (sq_nonneg _) |>.trans_eq (by ring)
  have h4 : ∑ n ∈ s, b n ^ 2 * ∑ m ∈ s, K m n ≤ B * ∑ m ∈ s, b m ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro n hn
    exact mul_le_mul_of_nonneg_left (hcol n hn) (sq_nonneg _) |>.trans_eq (by ring)
  linarith

end E424
end

section
/-
# Erdős 424: tool T4. Absolute existential constants; Mathlib only.

Mean value of a Dirichlet polynomial over `[-T, T]`. The window `sinc²(t/(4T))` is at least `1/2`
on `[-T, T]`, and its Fourier transform is the triangle `tri (2T)` (`T11_fejer`). The double sum
`∑ a_m conj(a_n) tri(2T, log n - log m)` is then bounded by the Schur test, since each row sum over
`[N, 16 N]` is `≤ 32 N + 6 T` (`row_sum_le`).
-/

open Finset Complex MeasureTheory

namespace E424


lemma nit_mul_conj (m n : ℕ) (t : ℝ) :
    nit m t * (starRingEnd ℂ) (nit n t) =
      Complex.exp (((t * (Real.log n - Real.log m) : ℝ) : ℂ) * I) := by
  unfold nit
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- The Fejér-weighted exponential `sinc²(t/(2Q)) e^{i t u}` is integrable. -/
lemma integrable_W_exp (Q u : ℝ) (hQ : 0 < Q) :
    Integrable (fun t : ℝ => ((Real.sinc (t / (2 * Q)) ^ 2 : ℝ) : ℂ) *
      Complex.exp (((t * u : ℝ) : ℂ) * I)) := by
  have h := Integrable.bdd_mul (f := fun t : ℝ => Complex.exp (((t * u : ℝ) : ℂ) * I))
    (g := fun t : ℝ => ((Real.sinc (t / (2 * Q)) ^ 2 : ℝ) : ℂ)) (c := 1)
    (integrable_sinc_sq Q hQ).ofReal
    (by fun_prop : Continuous fun t : ℝ => Complex.exp (((t * u : ℝ) : ℂ) * I)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => (Complex.norm_exp_ofReal_mul_I _).le)
  exact h.congr (Filter.Eventually.of_forall fun t => mul_comm _ _)

/-- **T4**, mean value of a Dirichlet polynomial supported in `[N, 16N]`. -/
theorem T4_mean_value : ∃ C > 0, ∀ (N T : ℝ), 1 ≤ N → 0 ≤ T → ∀ (s : Finset ℕ) (a : ℕ → ℂ),
    (∀ n ∈ s, N ≤ n ∧ (n : ℝ) ≤ 16 * N) →
    ∫ t in (-T)..T, ‖∑ n ∈ s, a n * nit n t‖ ^ 2 ≤ C * (T + N) * ∑ n ∈ s, ‖a n‖ ^ 2 := by
  refine ⟨128 * Real.pi, by positivity, fun N T hN hT s a hs => ?_⟩
  rcases hT.eq_or_lt with rfl | hT0
  · rw [neg_zero, intervalIntegral.integral_same]
    exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (sum_nonneg fun _ _ => by positivity)
  -- the Fejér window has width `Q = 2T`
  set Q : ℝ := 2 * T with hQdef
  have hQ : 0 < Q := by positivity
  set P : ℝ → ℂ := fun t => ∑ n ∈ s, a n * nit n t with hP
  have hPcont : Continuous P := by
    apply continuous_finsetSum
    intro n _
    unfold nit
    fun_prop
  have hPb : ∀ t, ‖P t‖ ≤ ∑ n ∈ s, ‖a n‖ := fun t => by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    apply sum_congr rfl
    intro n _
    rw [norm_mul, norm_nit, mul_one]
  -- `W ≥ 1/2` on `[-T, T]`
  have hWwin : ∀ t ∈ Set.Icc (-T) T, 1 / 2 ≤ Real.sinc (t / (2 * Q)) ^ 2 := by
    intro t ht
    have hax : |t| ≤ T := abs_le.mpr ht
    have e : t / (2 * T) / 2 = t / (2 * Q) := by rw [hQdef]; ring
    have h := (T11_sinc (t / (2 * T))).2
    rw [e] at h
    have hx : |t / (2 * T)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * T), div_le_iff₀ (by positivity)]
      linarith
    have hmin : min 1 |t / (2 * T)| ≤ 1 / 2 := (min_le_right _ _).trans hx
    linarith
  have hWint : Integrable (fun t => (Real.sinc (t / (2 * Q)) ^ 2) * ‖P t‖ ^ 2) := by
    have h := Integrable.bdd_mul (f := fun t => ‖P t‖ ^ 2) (g := fun t => Real.sinc (t / (2 * Q)) ^ 2) (c := (∑ n ∈ s, ‖a n‖) ^ 2)
      (integrable_sinc_sq Q hQ)
      (by fun_prop : Continuous fun t => ‖P t‖ ^ 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hPb t) 2)
    exact h.congr (Filter.Eventually.of_forall fun t => mul_comm _ _)
  -- Step 1: the Fejér window dominates `[-T, T]`
  have hstep1 : ∫ t in (-T)..T, ‖P t‖ ^ 2 ≤ ∫ t in (-T)..T, 2 * ((Real.sinc (t / (2 * Q)) ^ 2) * ‖P t‖ ^ 2) := by
    apply intervalIntegral.integral_mono_on (by linarith)
    · exact (by fun_prop : Continuous fun t => ‖P t‖ ^ 2).intervalIntegrable _ _
    · exact (hWint.const_mul 2).intervalIntegrable
    · intro t ht
      have hw := hWwin t ht
      have hn : 0 ≤ ‖P t‖ ^ 2 := sq_nonneg _
      nlinarith
  have hstep1b : ∫ t in (-T)..T, 2 * ((Real.sinc (t / (2 * Q)) ^ 2) * ‖P t‖ ^ 2) ≤ 2 * ∫ t, (Real.sinc (t / (2 * Q)) ^ 2) * ‖P t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact setIntegral_le_integral hWint
      (Filter.Eventually.of_forall fun t => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  -- Step 2: the integral over `ℝ` is the double sum `∑ a_m conj(a_n) · 2π tri(Q, log n - log m)`
  set J : ℝ := ∫ t, Real.sinc (t / (2 * Q)) ^ 2 * ‖P t‖ ^ 2 with hIdef
  have hInn : 0 ≤ J := integral_nonneg fun t => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hpt : ∀ t, ((Real.sinc (t / (2 * Q)) ^ 2 * ‖P t‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ s, ∑ n ∈ s, (a m * (starRingEnd ℂ) (a n)) *
        (((Real.sinc (t / (2 * Q)) ^ 2 : ℝ) : ℂ) *
          Complex.exp (((t * (Real.log n - Real.log m) : ℝ) : ℂ) * I)) := by
    intro t
    have hsq : ((‖P t‖ ^ 2 : ℝ) : ℂ) = P t * (starRingEnd ℂ) (P t) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hPP : P t * (starRingEnd ℂ) (P t) =
        ∑ m ∈ s, ∑ n ∈ s, a m * (starRingEnd ℂ) (a n) * (nit m t * (starRingEnd ℂ) (nit n t)) := by
      simp only [hP, map_sum, map_mul]
      rw [Finset.sum_mul_sum]
      apply sum_congr rfl; intro m _; apply sum_congr rfl; intro n _
      ring
    rw [Complex.ofReal_mul, hsq, hPP, Finset.mul_sum]
    apply sum_congr rfl; intro m _
    rw [Finset.mul_sum]
    apply sum_congr rfl; intro n _
    rw [nit_mul_conj]
    ring
  have hIcast : (J : ℂ) = ∑ m ∈ s, ∑ n ∈ s, (a m * (starRingEnd ℂ) (a n)) *
      ((2 * Real.pi * tri Q (Real.log n - Real.log m) : ℝ) : ℂ) := by
    have hcast : (J : ℂ) = ∫ t, ((Real.sinc (t / (2 * Q)) ^ 2 * ‖P t‖ ^ 2 : ℝ) : ℂ) :=
      integral_ofReal.symm
    rw [hcast]
    simp_rw [hpt]
    rw [integral_finset_sum]
    · apply sum_congr rfl; intro m _
      rw [integral_finset_sum]
      · apply sum_congr rfl; intro n _
        rw [integral_const_mul, T11_fejer Q (Real.log n - Real.log m) hQ]
      · intro n _
        exact (integrable_W_exp Q _ hQ).const_mul _
    · intro m _
      exact integrable_finset_sum _ fun n _ => (integrable_W_exp Q _ hQ).const_mul _
  -- Step 3: the norm of the double sum, then Schur
  have hJle : J ≤ 2 * Real.pi * ∑ m ∈ s, ∑ n ∈ s, ‖a m‖ * ‖a n‖ * tri Q (Real.log n - Real.log m) := by
    calc J = ‖(J : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hInn]
      _ = ‖∑ m ∈ s, ∑ n ∈ s, (a m * (starRingEnd ℂ) (a n)) *
            ((2 * Real.pi * tri Q (Real.log n - Real.log m) : ℝ) : ℂ)‖ := by rw [hIcast]
      _ ≤ ∑ m ∈ s, ‖∑ n ∈ s, (a m * (starRingEnd ℂ) (a n)) *
            ((2 * Real.pi * tri Q (Real.log n - Real.log m) : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ s, ∑ n ∈ s, ‖(a m * (starRingEnd ℂ) (a n)) *
            ((2 * Real.pi * tri Q (Real.log n - Real.log m) : ℝ) : ℂ)‖ :=
          sum_le_sum fun m _ => norm_sum_le _ _
      _ = ∑ m ∈ s, ∑ n ∈ s, 2 * Real.pi * (‖a m‖ * ‖a n‖ * tri Q (Real.log n - Real.log m)) := by
          apply sum_congr rfl; intro m _; apply sum_congr rfl; intro n _
          rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
            Real.norm_of_nonneg (by
              have := tri_nonneg' Q (Real.log n - Real.log m) hQ
              positivity)]
          ring
      _ = 2 * Real.pi * ∑ m ∈ s, ∑ n ∈ s, ‖a m‖ * ‖a n‖ * tri Q (Real.log n - Real.log m) := by
          rw [Finset.mul_sum]
          apply sum_congr rfl; intro m _
          rw [Finset.mul_sum]
  have hrow : ∀ m ∈ s, ∑ n ∈ s, tri Q (Real.log n - Real.log m) ≤ 32 * N + 3 * Q :=
    fun m hm => row_sum_le N Q hN hQ s m (fun n hn => hs n hn) (hs m hm)
  have hcol : ∀ n ∈ s, ∑ m ∈ s, tri Q (Real.log n - Real.log m) ≤ 32 * N + 3 * Q := by
    intro n hn
    have e : ∀ m, tri Q (Real.log n - Real.log m) = tri Q (Real.log m - Real.log n) := fun m => by
      rw [← tri_neg_arg Q (Real.log m - Real.log n)]
      congr 1
      ring
    simp only [e]
    exact row_sum_le N Q hN hQ s n (fun m hm => hs m hm) (hs n hn)
  have hschur : ∑ m ∈ s, ∑ n ∈ s, ‖a m‖ * ‖a n‖ * tri Q (Real.log n - Real.log m) ≤
      (32 * N + 3 * Q) * ∑ m ∈ s, ‖a m‖ ^ 2 :=
    schur_bound s (fun m => ‖a m‖) (fun m n => tri Q (Real.log n - Real.log m))
      (fun m n => tri_nonneg' Q _ hQ) (32 * N + 3 * Q) hrow hcol
  -- Step 4: assemble
  have hS : 0 ≤ ∑ m ∈ s, ‖a m‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hpi : 0 < Real.pi := Real.pi_pos
  have hJbound : J ≤ 2 * Real.pi * ((32 * N + 3 * Q) * ∑ m ∈ s, ‖a m‖ ^ 2) :=
    hJle.trans (mul_le_mul_of_nonneg_left hschur (by positivity))
  show ∫ t in (-T)..T, ‖P t‖ ^ 2 ≤ 128 * Real.pi * (T + N) * ∑ n ∈ s, ‖a n‖ ^ 2
  have hQT : Q = 2 * T := hQdef
  have hmain : 4 * Real.pi * (32 * N + 6 * T) * ∑ m ∈ s, ‖a m‖ ^ 2 ≤
      128 * Real.pi * (T + N) * ∑ m ∈ s, ‖a m‖ ^ 2 := by
    have : 0 ≤ Real.pi * T * ∑ m ∈ s, ‖a m‖ ^ 2 := by positivity
    nlinarith
  have hfin : 2 * J ≤ 4 * Real.pi * (32 * N + 6 * T) * ∑ m ∈ s, ‖a m‖ ^ 2 := by
    rw [hQT] at hJbound
    nlinarith
  linarith [hstep1, hstep1b]

end E424
end

section
/-
# Erdős 424: helpers for T6 (Gallagher). Mathlib only.

Sinc bounds, integrability of `sinc²`, and the log-scale kernel: the triangle `tri T (log n - log m)`
is `T²` times the integral over `y > 0` of `1/y` on the set where both `m` and `n` lie in `(y, e^{1/T} y]`.
-/

open Finset MeasureTheory Set

namespace E424

/-- `sinc² y ≤ 2/(1+y²)`, so `sinc²` is integrable. -/
lemma sinc_sq_le_inv (y : ℝ) : Real.sinc y ^ 2 ≤ 2 * (1 + y ^ 2)⁻¹ := by
  by_cases hy : |y| ≤ 1
  · have h1 : Real.sinc y ^ 2 ≤ 1 := by
      have := Real.abs_sinc_le_one y
      nlinarith [abs_nonneg (Real.sinc y), sq_abs (Real.sinc y)]
    have hy2 : y ^ 2 ≤ 1 := by nlinarith [sq_abs y, abs_nonneg y]
    have h2 : 1 ≤ 2 * (1 + y ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      linarith
    linarith
  · have hy0 : y ≠ 0 := by rintro rfl; simp at hy
    have hy2 : 1 < y ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
    rw [Real.sinc_of_ne_zero hy0, div_pow]
    calc Real.sin y ^ 2 / y ^ 2 ≤ 1 / y ^ 2 :=
          div_le_div_of_nonneg_right (Real.sin_sq_le_one y) (by positivity)
      _ ≤ 2 * (1 + y ^ 2)⁻¹ := by
          rw [div_le_iff₀ (by positivity)]
          rw [← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          nlinarith

/-- `t ↦ sinc²(t/(2T))` is integrable on `ℝ`. -/
lemma sinc_sq_integrable (T : ℝ) (hT : 0 < T) :
    Integrable (fun t : ℝ => Real.sinc (t / (2 * T)) ^ 2) := by
  have hint := (integrable_inv_one_add_sq.comp_mul_left' (R := 1 / (2 * T)) (by positivity)).const_mul 2
  refine Integrable.mono' (g := fun t : ℝ => 2 * (1 + (1 / (2 * T) * t) ^ 2)⁻¹) hint
    (by fun_prop : Continuous fun t : ℝ => Real.sinc (t / (2 * T)) ^ 2).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun t => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have := sinc_sq_le_inv (t / (2 * T))
  rw [show 1 / (2 * T) * t = t / (2 * T) by ring]
  exact this

/-- On `|t| ≤ T`, `sinc²(t/(2T)) ≥ 1/2`. -/
lemma half_le_sinc_sq (T t : ℝ) (hT : 0 < T) (ht : |t| ≤ T) :
    1 / 2 ≤ Real.sinc (t / (2 * T)) ^ 2 := by
  -- `y = t/(2T)` lies in `[-1/2, 1/2]` and `sinc y ≥ 1 - y²/6 ≥ 23/24` there
  set y := t / (2 * T) with hy
  have hy' : |y| ≤ 1 / 2 := by
    rw [hy, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * T), div_le_iff₀ (by positivity)]
    linarith
  -- for `0 < z ≤ 1/2`: `sin z / z ≥ 1 - z²/6 ≥ 23/24`
  have pos : ∀ z : ℝ, 0 < z → z ≤ 1 / 2 → 23 / 24 ≤ Real.sin z / z := by
    intro z hz hz2
    rw [le_div_iff₀ hz]
    have := Real.sin_gt_sub_cube hz
    have h2 : z ^ 2 ≤ 1 / 4 := by nlinarith
    have h3 : z ^ 3 ≤ z / 4 := by nlinarith
    nlinarith
  have hs : 23 / 24 ≤ Real.sinc y := by
    by_cases h0 : y = 0
    · rw [h0]; norm_num
    rw [Real.sinc_of_ne_zero h0]
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · have hyb : -y ≤ 1 / 2 := by rw [abs_of_neg hneg] at hy'; linarith
      rw [show Real.sin y / y = Real.sin (-y) / (-y) by rw [Real.sin_neg, neg_div_neg_eq]]
      exact pos (-y) (by linarith) hyb
    · have hyb : y ≤ 1 / 2 := by rw [abs_of_pos hpos] at hy'; linarith
      exact pos y hpos hyb
  have h23 : (23 / 24 : ℝ) ^ 2 ≥ 1 / 2 := by norm_num
  nlinarith [sq_nonneg (Real.sinc y)]

/-- `∫_{y>0} 1[A ≤ y < B] / y = max 0 (log B - log A)` for `0 < A`, `0 < B`. -/
lemma kernel_integral (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∫ y in Ioi (0 : ℝ), (if A ≤ y ∧ y < B then y⁻¹ else 0) = max 0 (Real.log B - Real.log A) := by
  have hind : (fun y : ℝ => if A ≤ y ∧ y < B then y⁻¹ else 0) =
      (Ico A B).indicator (fun y => y⁻¹) := by
    funext y; simp only [Set.indicator_apply, Set.mem_Ico]
  rw [hind, setIntegral_indicator measurableSet_Ico]
  rcases lt_or_ge A B with hAB | hAB
  · rw [show Ioi (0:ℝ) ∩ Ico A B = Ico A B from
      Set.Subset.antisymm Set.inter_subset_right (fun y hy => ⟨lt_of_lt_of_le hA hy.1, hy⟩)]
    rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hAB.le, integral_inv_of_pos hA hB,
      Real.log_div hB.ne' hA.ne', max_eq_right]
    linarith [Real.log_lt_log hA hAB]
  · rw [Set.Ico_eq_empty (not_lt.mpr hAB), Set.inter_empty, setIntegral_empty,
      max_eq_left (by linarith [Real.log_le_log hB hAB])]

lemma exp_mul_le_iff (L m y : ℝ) : m ≤ Real.exp L * y ↔ Real.exp (-L) * m ≤ y := by
  constructor
  · intro h
    calc Real.exp (-L) * m ≤ Real.exp (-L) * (Real.exp L * y) :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos (-L)).le
      _ = y := by rw [← mul_assoc, ← Real.exp_add]; simp
  · intro h
    calc m = Real.exp L * (Real.exp (-L) * m) := by rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp L * y := mul_le_mul_of_nonneg_left h (Real.exp_pos L).le

/-- The `log`-length of the set of `y` with `m, n ∈ (y, e^{1/T} y]`: `1/T - |log n - log m|`. -/
lemma log_gap (T m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
    Real.log (min m n) - Real.log (Real.exp (-(1 / T)) * max m n) =
      1 / T - |Real.log n - Real.log m| := by
  rw [Real.log_mul (Real.exp_pos _).ne' (lt_max_of_lt_left hm).ne', Real.log_exp]
  rcases le_total m n with h | h
  · rw [min_eq_left h, max_eq_right h, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hm h))]
    ring
  · rw [min_eq_right h, max_eq_left h, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hn h))]
    ring

/-- The pair condition `m, n ∈ (y, e^{1/T} y]` is the window `e^{-1/T} max(m,n) ≤ y < min(m,n)`. -/
lemma pair_cond_iff (T m n : ℝ) (y : ℝ) :
    ((y < m ∧ m ≤ Real.exp (1 / T) * y) ∧ (y < n ∧ n ≤ Real.exp (1 / T) * y)) ↔
      (Real.exp (-(1 / T)) * max m n ≤ y ∧ y < min m n) := by
  rw [exp_mul_le_iff, exp_mul_le_iff]
  rcases le_total m n with h | h
  · rw [max_eq_right h, min_eq_left h]
    constructor
    · rintro ⟨⟨h1, _⟩, ⟨_, h4⟩⟩; exact ⟨h4, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h2, le_trans (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le) h1⟩,
        ⟨by linarith, h1⟩⟩
  · rw [max_eq_left h, min_eq_right h]
    constructor
    · rintro ⟨⟨_, h3⟩, ⟨h2, _⟩⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by linarith, h1⟩,
        ⟨h2, le_trans (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le) h1⟩⟩

/-- The triangle kernel as a `1/y` integral over the log-scale window. -/
lemma pair_kernel (T m n : ℝ) (hT : 0 < T) (hm : 0 < m) (hn : 0 < n) :
    T ^ 2 * ∫ y in Ioi (0 : ℝ),
        (if (y < m ∧ m ≤ Real.exp (1 / T) * y) ∧ (y < n ∧ n ≤ Real.exp (1 / T) * y)
          then y⁻¹ else 0)
      = tri T (Real.log n - Real.log m) := by
  simp only [pair_cond_iff T m n]
  have hA : 0 < Real.exp (-(1 / T)) * max m n := mul_pos (Real.exp_pos _) (lt_max_of_lt_left hm)
  have hB : 0 < min m n := lt_min hm hn
  rw [kernel_integral _ _ hA hB, log_gap T m n hm hn]
  unfold tri
  rw [show ∀ x : ℝ, T ^ 2 * max 0 (1 / T - x) = T * max 0 (1 - T * x) from fun x => by
    rw [mul_max_of_nonneg _ _ (sq_nonneg T), mul_max_of_nonneg _ _ hT.le]
    congr 1
    · ring
    · field_simp]

/-- The kernel `1[A ≤ y < B] / y` is integrable on `(0, ∞)` when `0 < A`. -/
lemma kernel_integrableOn (A B : ℝ) (hA : 0 < A) :
    IntegrableOn (fun y : ℝ => if A ≤ y ∧ y < B then y⁻¹ else 0) (Ioi (0 : ℝ)) := by
  have hind : (fun y : ℝ => if A ≤ y ∧ y < B then y⁻¹ else 0) =
      (Ico A B).indicator (fun y => y⁻¹) := by
    funext y; simp only [Set.indicator_apply, Set.mem_Ico]
  rw [hind]
  refine ((integrable_indicator_iff measurableSet_Ico).mpr ?_).integrableOn
  refine IntegrableOn.mono_set ?_ Set.Ico_subset_Icc_self
  refine ContinuousOn.integrableOn_Icc (ContinuousOn.inv₀ continuousOn_id fun y hy => ?_)
  exact (lt_of_lt_of_le hA hy.1).ne'

/-- `t ↦ sinc²(t/(2T)) · exp(i t u)` is integrable on `ℝ`. -/
lemma sinc_sq_mul_exp_integrable (T u : ℝ) (hT : 0 < T) :
    Integrable (fun t : ℝ => ((Real.sinc (t / (2 * T)) ^ 2 : ℝ) : ℂ) *
      Complex.exp (((t * u : ℝ) : ℂ) * Complex.I)) := by
  have h1 : Integrable (fun t : ℝ => ((Real.sinc (t / (2 * T)) ^ 2 : ℝ) : ℂ)) :=
    (sinc_sq_integrable T hT).ofReal
  refine h1.mul_bdd (c := 1) ?_ ?_
  · exact (by fun_prop : Continuous fun t : ℝ =>
      Complex.exp (((t * u : ℝ) : ℂ) * Complex.I)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t => ?_
    rw [Complex.norm_exp_ofReal_mul_I]

/-- The pair kernel is integrable on `(0, ∞)`. -/
lemma pair_kernel_integrableOn (T m n : ℝ) (hm : 0 < m) :
    IntegrableOn (fun y : ℝ => if (y < m ∧ m ≤ Real.exp (1 / T) * y) ∧
        (y < n ∧ n ≤ Real.exp (1 / T) * y) then y⁻¹ else 0) (Ioi (0 : ℝ)) := by
  simp only [pair_cond_iff T m n]
  exact kernel_integrableOn _ _ (mul_pos (Real.exp_pos _) (lt_max_of_lt_left hm))

end E424
end

section
/-
# Erdős 424: tool T6. Absolute existential constants; Mathlib only.

Gallagher's lemma with `C = 4π`. Proof: `sinc²(t/(2T)) ≥ 1/2` on `[-T, T]`, so
`∫_{-T}^T |F|² ≤ 2 ∫ sinc² |F|²`. Expanding `|F|²` gives a double sum, and Fejér's identity (T11)
turns each `∫ sinc² e^{it(log n - log m)}` into `2π tri T (log n - log m)`, which is `2π T²` times a
`1/y` integral over the log-scale window (`pair_kernel`). Summing over the pairs gives `|S(y)|²`.
-/

open Finset MeasureTheory Set

namespace E424

/-- `‖z‖² = z · conj z` as a complex number. -/
lemma ofReal_norm_sq_eq_mul_star (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]

/-- Expansion of `|Σ a_n n^{-it}|²` as a double sum over pairs. -/
lemma norm_sq_expand (s : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) :
    ((‖∑ n ∈ s, a n * nit n t‖ ^ 2 : ℝ) : ℂ) = ∑ m ∈ s, ∑ n ∈ s,
      a m * star (a n) * Complex.exp (((t * (Real.log n - Real.log m) : ℝ) : ℂ) * Complex.I) := by
  have hnit : ∀ m n : ℕ, nit m t * star (nit n t) =
      Complex.exp (((t * (Real.log n - Real.log m) : ℝ) : ℂ) * Complex.I) := by
    intro m n
    unfold nit
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  rw [ofReal_norm_sq_eq_mul_star, Complex.star_def, map_sum]
  simp only [map_mul, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  rw [← hnit m n]
  simp only [Complex.star_def] at *
  ring

/-- Fourier side: `∫ sinc² |F|²` equals `2π` times the sum of triangle kernels. -/
lemma fourier_side (T : ℝ) (hT : 0 < T) (s : Finset ℕ) (a : ℕ → ℂ) :
    ((∫ t, Real.sinc (t / (2 * T)) ^ 2 * ‖∑ n ∈ s, a n * nit n t‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ s, ∑ n ∈ s, a m * star (a n) *
        ((2 * Real.pi * tri T (Real.log n - Real.log m) : ℝ) : ℂ) := by
  have hpt : ∀ t : ℝ, ((Real.sinc (t / (2 * T)) ^ 2 * ‖∑ n ∈ s, a n * nit n t‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ s, ∑ n ∈ s, (a m * star (a n)) *
        (((Real.sinc (t / (2 * T)) ^ 2 : ℝ) : ℂ) *
          Complex.exp (((t * (Real.log n - Real.log m) : ℝ) : ℂ) * Complex.I)) := by
    intro t
    rw [Complex.ofReal_mul, norm_sq_expand, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [← integral_complex_ofReal, funext hpt]
  rw [integral_finsetSum s fun m _ =>
    integrable_finsetSum s fun n _ => (sinc_sq_mul_exp_integrable T _ hT).const_mul _]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_finsetSum s fun n _ => (sinc_sq_mul_exp_integrable T _ hT).const_mul _]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_const_mul, T11_fejer T _ hT]

/-- Sum side: the pair kernels against `a_m conj a_n` give `∫ |S(y)|² / y`. -/
lemma y_side (T : ℝ) (s : Finset ℕ) (a : ℕ → ℂ) (hs : ∀ n ∈ s, 1 ≤ n) :
    ∑ m ∈ s, ∑ n ∈ s, a m * star (a n) *
        ((∫ y in Ioi (0 : ℝ), (if (y < m ∧ m ≤ Real.exp (1 / T) * y) ∧
            (y < n ∧ n ≤ Real.exp (1 / T) * y) then y⁻¹ else 0) : ℝ) : ℂ)
      = ((∫ y in Ioi (0 : ℝ),
          ‖∑ n ∈ s.filter (fun n : ℕ => y < (n : ℝ) ∧ (n : ℝ) ≤ Real.exp (1 / T) * y), a n‖ ^ 2 / y
          : ℝ) : ℂ) := by
  have hpos : ∀ n ∈ s, (0 : ℝ) < n := fun n hn => by
    have := hs n hn
    exact_mod_cast (show 0 < n from by omega)
  have hint : ∀ m ∈ s, ∀ n ∈ s,
      a m * star (a n) * ((∫ y in Ioi (0 : ℝ), (if (y < m ∧ m ≤ Real.exp (1 / T) * y) ∧
            (y < n ∧ n ≤ Real.exp (1 / T) * y) then y⁻¹ else 0) : ℝ) : ℂ) =
        ∫ y in Ioi (0 : ℝ), a m * star (a n) * (((if (y < m ∧ m ≤ Real.exp (1 / T) * y) ∧
            (y < n ∧ n ≤ Real.exp (1 / T) * y) then y⁻¹ else 0) : ℝ) : ℂ) := by
    intro m hm n hn
    rw [← integral_complex_ofReal, integral_const_mul]
  have hI : ∀ m ∈ s, ∀ n ∈ s, IntegrableOn (fun y : ℝ => a m * star (a n) *
      (((if (y < m ∧ m ≤ Real.exp (1 / T) * y) ∧ (y < n ∧ n ≤ Real.exp (1 / T) * y)
        then y⁻¹ else 0) : ℝ) : ℂ)) (Ioi (0 : ℝ)) := fun m hm n hn =>
    (Integrable.ofReal (pair_kernel_integrableOn T m n (hpos m hm))).const_mul _
  rw [Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => hint m hm n hn]
  have hsum : ∑ m ∈ s, ∑ n ∈ s, ∫ y in Ioi (0 : ℝ), a m * star (a n) *
        (((if (y < m ∧ m ≤ Real.exp (1 / T) * y) ∧ (y < n ∧ n ≤ Real.exp (1 / T) * y)
          then y⁻¹ else 0) : ℝ) : ℂ)
      = ∫ y in Ioi (0 : ℝ), ∑ m ∈ s, ∑ n ∈ s, a m * star (a n) *
        (((if (y < m ∧ m ≤ Real.exp (1 / T) * y) ∧ (y < n ∧ n ≤ Real.exp (1 / T) * y)
          then y⁻¹ else 0) : ℝ) : ℂ) := by
    rw [integral_finsetSum s fun m hm => integrable_finsetSum s fun n hn => hI m hm n hn]
    exact Finset.sum_congr rfl fun m hm => (integral_finsetSum s fun n hn => hI m hm n hn).symm
  rw [hsum, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy' : (0 : ℝ) < y := hy
  rw [Finset.sum_filter, Complex.ofReal_div, ofReal_norm_sq_eq_mul_star, div_eq_mul_inv _ (y : ℂ)]
  have hstar : star (∑ n ∈ s, if (y < n ∧ (n : ℝ) ≤ Real.exp (1 / T) * y) then a n else 0) =
      ∑ n ∈ s, if (y < n ∧ (n : ℝ) ≤ Real.exp (1 / T) * y) then star (a n) else 0 := by
    rw [Complex.star_def, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  rw [hstar, Finset.sum_mul_sum]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  by_cases h1 : y < m ∧ (m : ℝ) ≤ Real.exp (1 / T) * y <;>
    by_cases h2 : y < n ∧ (n : ℝ) ≤ Real.exp (1 / T) * y
  · rw [if_pos (And.intro h1 h2), if_pos h1, if_pos h2, Complex.ofReal_inv]
  · rw [if_neg (fun h => h2 h.2), if_pos h1, if_neg h2]; simp
  · rw [if_neg (fun h => h1 h.1), if_neg h1, if_pos h2]; simp
  · rw [if_neg (fun h => h1 h.1), if_neg h1, if_neg h2]; simp


open Classical in
/-- **T6**, Gallagher's lemma. -/
theorem T6_gallagher : ∃ C > 0, ∀ (T : ℝ), 0 < T → ∀ (s : Finset ℕ) (a : ℕ → ℂ),
    (∀ n ∈ s, 1 ≤ n) →
    ∫ t in (-T)..T, ‖∑ n ∈ s, a n * nit n t‖ ^ 2 ≤
      C * T ^ 2 * ∫ y in Set.Ioi (0 : ℝ),
        ‖∑ n ∈ s.filter (fun n : ℕ => y < (n : ℝ) ∧ (n : ℝ) ≤ Real.exp (1 / T) * y), a n‖ ^ 2 / y := by
  refine ⟨4 * Real.pi, by positivity, fun T hT s a hs => ?_⟩
  set F : ℝ → ℂ := fun t => ∑ n ∈ s, a n * nit n t with hF
  -- `|F|²` is bounded and continuous, so `sinc² |F|²` is integrable
  have hbound : ∀ t : ℝ, ‖F t‖ ^ 2 ≤ (∑ n ∈ s, ‖a n‖) ^ 2 := by
    intro t
    have h1 : ‖F t‖ ≤ ∑ n ∈ s, ‖a n‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_))
      rw [norm_mul, norm_nit, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hcont : Continuous F := by
    simp only [hF]
    unfold nit
    fun_prop
  have hint : Integrable (fun t : ℝ => Real.sinc (t / (2 * T)) ^ 2 * ‖F t‖ ^ 2) := by
    refine (sinc_sq_integrable T hT).mul_bdd (c := (∑ n ∈ s, ‖a n‖) ^ 2) ?_ ?_
    · exact (hcont.norm.pow 2).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun t => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hbound t
  -- Step 1: on `[-T, T]`, `sinc² ≥ 1/2`, so the interval integral is at most twice the weighted one
  have hA : ∫ t in (-T)..T, ‖F t‖ ^ 2 ≤ 2 * ∫ t, Real.sinc (t / (2 * T)) ^ 2 * ‖F t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    calc ∫ t in Ioc (-T) T, ‖F t‖ ^ 2
        ≤ ∫ t in Ioc (-T) T, 2 * (Real.sinc (t / (2 * T)) ^ 2 * ‖F t‖ ^ 2) := by
          refine setIntegral_mono_on ((hcont.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
            (hint.const_mul 2).integrableOn measurableSet_Ioc
            fun t ht => ?_
          have hsq := half_le_sinc_sq T t hT (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
          nlinarith [mul_nonneg (sub_nonneg.mpr hsq) (sq_nonneg ‖F t‖)]
      _ ≤ ∫ t, 2 * (Real.sinc (t / (2 * T)) ^ 2 * ‖F t‖ ^ 2) :=
          setIntegral_le_integral (hint.const_mul 2)
            (Filter.Eventually.of_forall fun t => by positivity)
      _ = 2 * ∫ t, Real.sinc (t / (2 * T)) ^ 2 * ‖F t‖ ^ 2 := integral_const_mul _ _
  -- Step 2: the weighted integral is `2π T²` times the `1/y` integral, by Fejér and the kernel identity
  have hF2 : ((∫ t, Real.sinc (t / (2 * T)) ^ 2 * ‖F t‖ ^ 2 : ℝ) : ℂ) =
      (2 * Real.pi * T ^ 2 : ℂ) * ∑ m ∈ s, ∑ n ∈ s, a m * star (a n) *
        ((∫ y in Ioi (0 : ℝ), (if (y < m ∧ m ≤ Real.exp (1 / T) * y) ∧
            (y < n ∧ n ≤ Real.exp (1 / T) * y) then y⁻¹ else 0) : ℝ) : ℂ) := by
    have hpos : ∀ n ∈ s, (0 : ℝ) < n := fun n hn => by
      have := hs n hn
      exact_mod_cast (show 0 < n from by omega)
    rw [fourier_side T hT s a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [← pair_kernel T m n hT (hpos m hm) (hpos n hn)]
    push_cast
    ring
  rw [y_side T s a hs] at hF2
  have hI : ∫ t, Real.sinc (t / (2 * T)) ^ 2 * ‖F t‖ ^ 2 = 2 * Real.pi * T ^ 2 *
      ∫ y in Ioi (0 : ℝ), ‖∑ n ∈ s.filter (fun n : ℕ => y < (n : ℝ) ∧ (n : ℝ) ≤ Real.exp (1 / T) * y), a n‖ ^ 2 / y := by
    exact_mod_cast hF2
  rw [hI] at hA
  show ∫ t in (-T)..T, ‖F t‖ ^ 2 ≤ _
  linarith

end E424
end

section
/-
# L29, step 1: Gallagher's lemma in discrete form
-/

open Finset MeasureTheory

namespace E424

/-- `∑_{h=1}^ℓ a (p + h)`. -/
noncomputable def Sh (a : ℕ → ℝ) (p l : ℕ) : ℝ := ∑ h ∈ Icc 1 l, a (p + h)

/-- `L` with `p ∈ (L/δ, (L+1)/δ]`. -/
noncomputable def Lp (δ : ℝ) (p : ℕ) : ℕ := ⌈δ * p⌉₊ - 1

theorem Sh_eq_Ioc (a : ℕ → ℝ) (p l : ℕ) : Sh a p l = ∑ n ∈ Ioc p (p + l), a n := by
  unfold Sh
  refine sum_bij' (fun h _ => p + h) (fun n _ => n - p) ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> simp_all <;> omega

theorem Lp_spec {δ : ℝ} {p : ℕ} (h : 0 < δ * p) : (Lp δ p : ℝ) < δ * p ∧ δ * p ≤ Lp δ p + 1 := by
  have h1 : 1 ≤ ⌈δ * p⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr h).ne'
  have h2 := Nat.ceil_lt_add_one h.le
  have h3 := Nat.le_ceil (δ * p)
  unfold Lp
  rw [Nat.cast_sub h1]; push_cast
  constructor <;> linarith

theorem exp_inv_bounds {T : ℝ} (hT : 4 ≤ T) :
    1 / T < Real.exp (1 / T) - 1 ∧ Real.exp (1 / T) - 1 ≤ 1 / T + (1 / T) ^ 2 ∧
      Real.exp (1 / T) ≤ 3 / 2 := by
  have hT0 : 0 < T := by linarith
  have h0 : 0 < 1 / T := by positivity
  have h1 : 1 / T ≤ 1 / 4 := by gcongr
  have h2 := Real.abs_exp_sub_one_sub_id_le (x := 1 / T) (by rw [abs_of_pos h0]; linarith)
  have h3 := (abs_le.mp h2).2
  have h4 := Real.add_one_lt_exp h0.ne'
  refine ⟨by linarith, by linarith, by nlinarith⟩

/-- The step value majorising Gallagher's integrand on `[p, p+1)`. -/
noncomputable def stepC (T : ℝ) (a : ℕ → ℝ) (p : ℕ) : ℝ :=
  (∑ j ∈ range 4, Sh a p (Lp (Real.exp (1 / T) - 1) p + j) ^ 2) / p

theorem stepC_nonneg (T : ℝ) (a : ℕ → ℝ) (p : ℕ) : 0 ≤ stepC T a p := by
  unfold stepC; exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg p)

theorem gallagher_pointwise {N T : ℝ} (hN : 12 ≤ N) (hT : 4 ≤ T) (a : ℕ → ℝ)
    (ha : ∀ n, a n ≠ 0 → N < n ∧ (n : ℝ) < 4 * N) (y : ℝ) (hy : 0 < y) (s : Finset ℕ)
    (hs : ∀ n, n ∈ s ↔ n ∈ Icc 1 ⌊4 * N⌋₊ ∧ y < (n : ℝ) ∧ (n : ℝ) ≤ Real.exp (1 / T) * y) :
    (∑ n ∈ s, a n) ^ 2 / y ≤
      if ⌊y⌋₊ ∈ Icc ⌈N / 2⌉₊ ⌊4 * N⌋₊ then stepC T a ⌊y⌋₊ else 0 := by
  obtain ⟨hd1, -, hphi⟩ := exp_inv_bounds hT
  set φ := Real.exp (1 / T) with hφ
  have hd0 : 0 < φ - 1 := lt_trans (by positivity) hd1
  set p := ⌊y⌋₊ with hp
  have hp1 : (p : ℝ) ≤ y := Nat.floor_le hy.le
  have hp2 : y < p + 1 := Nat.lt_floor_add_one y
  have hφy : y ≤ φ * y := by nlinarith
  have hle : p ≤ ⌊φ * y⌋₊ := Nat.floor_mono hφy
  have hsum : ∑ n ∈ s, a n = Sh a p (⌊φ * y⌋₊ - p) := by
    rw [Sh_eq_Ioc, Nat.add_sub_cancel' hle]
    refine sum_subset ?_ ?_
    · intro n hn
      obtain ⟨-, h2, h3⟩ := (hs n).mp hn
      rw [mem_Ioc, Nat.floor_lt hy.le, Nat.le_floor_iff (by positivity)]
      exact ⟨h2, h3⟩
    · intro n hn hns
      rw [mem_Ioc, Nat.floor_lt hy.le, Nat.le_floor_iff (by positivity)] at hn
      by_contra h
      refine hns ((hs n).mpr ⟨?_, hn⟩)
      rw [mem_Icc, Nat.le_floor_iff (by linarith)]
      refine ⟨?_, (ha n h).2.le⟩
      have : (0 : ℝ) < n := by linarith [hn.1]
      exact_mod_cast this
  rw [hsum]
  by_cases h0 : Sh a p (⌊φ * y⌋₊ - p) = 0
  · rw [h0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    split_ifs
    · exact stepC_nonneg _ _ _
    · exact le_rfl
  · rw [Sh_eq_Ioc, Nat.add_sub_cancel' hle] at h0
    obtain ⟨n, hn, hne⟩ := exists_ne_zero_of_sum_ne_zero h0
    rw [mem_Ioc, Nat.floor_lt hy.le, Nat.le_floor_iff (by positivity)] at hn
    obtain ⟨hn1, hn2⟩ := ha n hne
    have hy1 : y < 4 * N := by linarith [hn.1]
    have hy2 : N < 3 / 2 * y := by nlinarith [hn.2]
    have hmem : p ∈ Icc ⌈N / 2⌉₊ ⌊4 * N⌋₊ := by
      rw [mem_Icc]
      exact ⟨Nat.ceil_le.mpr (by linarith), (Nat.le_floor_iff (by linarith)).mpr (by linarith)⟩
    rw [if_pos hmem]
    have hpos : (0 : ℝ) < p := by linarith
    obtain ⟨hL1, hL2⟩ := Lp_spec (mul_pos hd0 hpos)
    set L := Lp (φ - 1) p with hLdef
    have hA : p + L ≤ ⌊φ * y⌋₊ := by
      rw [Nat.le_floor_iff (by positivity)]; push_cast; nlinarith
    have hB : ⌊φ * y⌋₊ < p + L + 4 := by
      rw [Nat.floor_lt (by positivity)]; push_cast; nlinarith
    have hj : ⌊φ * y⌋₊ - p = L + (⌊φ * y⌋₊ - p - L) := by omega
    unfold stepC
    rw [hj]
    have h1 : Sh a p (L + (⌊φ * y⌋₊ - p - L)) ^ 2 ≤ ∑ j ∈ range 4, Sh a p (L + j) ^ 2 :=
      single_le_sum (f := fun j => Sh a p (L + j) ^ 2) (fun _ _ => sq_nonneg _)
        (mem_range.mpr (by omega))
    have h2 : 0 ≤ ∑ j ∈ range 4, Sh a p (L + j) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    exact div_le_div₀ h2 h1 hpos hp1

/-- Gallagher's lemma, discretised. -/
theorem gallagher_disc : ∃ C > 0, ∀ N T : ℝ, 12 ≤ N → 4 ≤ T → ∀ a : ℕ → ℝ,
    (∀ n, a n ≠ 0 → N < n ∧ (n : ℝ) < 4 * N) →
    ∫ t in (-T)..T, ‖∑ n ∈ Icc 1 ⌊4 * N⌋₊, (a n : ℂ) * nit n t‖ ^ 2 ≤
      C * T ^ 2 * ∑ p ∈ Icc ⌈N / 2⌉₊ ⌊4 * N⌋₊, stepC T a p := by
  obtain ⟨C, hC, h⟩ := T6_gallagher
  refine ⟨C, hC, fun N T hN hT a ha => ?_⟩
  refine (h T (by linarith) (Icc 1 ⌊4 * N⌋₊) (fun n => (a n : ℂ))
    fun n hn => (mem_Icc.mp hn).1).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set P := Icc ⌈N / 2⌉₊ ⌊4 * N⌋₊ with hP
  let g : ℝ → ℝ := fun y => ∑ p ∈ P, (Set.Ico (p : ℝ) (p + 1)).indicator (fun _ => stepC T a p) y
  have hgi : ∀ p ∈ P, Integrable ((Set.Ico (p : ℝ) (p + 1)).indicator fun _ => stepC T a p) := by
    intro p _
    rw [integrable_indicator_iff measurableSet_Ico]
    exact integrableOn_const (by simp)
  have hgint : ∫ y, g y = ∑ p ∈ P, stepC T a p := by
    rw [integral_finsetSum _ hgi]
    refine sum_congr rfl fun p _ => ?_
    rw [integral_indicator measurableSet_Ico, setIntegral_const]
    simp
  have hg0 : ∀ y, 0 ≤ g y := fun y => sum_nonneg fun p _ =>
    Set.indicator_nonneg (fun _ _ => stepC_nonneg _ _ _) _
  rw [← hgint, ← integral_indicator measurableSet_Ioi]
  refine integral_mono_of_nonneg ?_ (integrable_finsetSum _ hgi) ?_
  · exact Filter.Eventually.of_forall fun y =>
      Set.indicator_nonneg (fun y hy => div_nonneg (by positivity) (le_of_lt hy)) y
  · refine Filter.Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hy]
      have hy0 : 0 < y := hy
      rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      refine (gallagher_pointwise hN hT a ha y hy0 _ fun n => ?_).trans ?_
      · rw [mem_filter]
      · split_ifs with hm
        · refine le_trans (le_of_eq ?_) (single_le_sum (f := fun p : ℕ =>
            (Set.Ico (p : ℝ) (p + 1)).indicator (fun _ => stepC T a p) y)
            (fun p _ => Set.indicator_nonneg (fun _ _ => stepC_nonneg _ _ _) _) hm)
          rw [Set.indicator_of_mem]
          exact ⟨Nat.floor_le hy0.le, Nat.lt_floor_add_one y⟩
        · exact hg0 y
    · rw [Set.indicator_of_notMem hy]; exact hg0 y

end E424
end

section
/-
# L29, step 2: the variance along intervals of variable length, from Lemma 15
-/

open Finset

namespace E424

/-- Range of `Lp` for `N < p < 4N`, `T = N / H`. -/
theorem Lp_bounds {N H : ℝ} (hH : 1 ≤ H) (hN : 40 * H ≤ N) {p : ℕ} (hp1 : N < p) (hp2 : (p : ℝ) < 4 * N) :
    let δ := Real.exp (1 / (N / H)) - 1
    0 < δ ∧ δ * N ≤ 41 / 40 * H ∧ 1 ≤ Lp δ p ∧ H < 2 * Lp δ p ∧ (Lp δ p : ℝ) + 3 ≤ 8 * H ∧
      (Lp δ p : ℝ) < δ * p ∧ δ * p ≤ Lp δ p + 1 := by
  intro δ
  have hN0 : 0 < N := by linarith
  have hT : 4 ≤ N / H := by rw [le_div_iff₀ (by linarith)]; linarith
  obtain ⟨h1, h2, -⟩ := exp_inv_bounds hT
  have e : 1 / (N / H) = H / N := by rw [one_div_div]
  change 1 / (N / H) < δ at h1
  change δ ≤ _ at h2
  rw [e] at h1 h2
  have h3 : H < δ * N := by rwa [div_lt_iff₀ hN0] at h1
  have h4 : δ * N ≤ 41 / 40 * H := by
    have : (H / N) ≤ 1 / 40 := by rw [div_le_iff₀ hN0]; linarith
    calc δ * N ≤ (H / N + (H / N) ^ 2) * N := by gcongr
      _ = H * (1 + H / N) := by field_simp
      _ ≤ _ := by nlinarith
  have hd : 0 < δ := lt_trans (by positivity) h1
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨h5, h6⟩ := Lp_spec (mul_pos hd hp0)
  have h7 : H < δ * p := h3.trans (by gcongr)
  have h8 : δ * p ≤ 41 / 10 * H := by nlinarith
  have h9 : 1 ≤ Lp δ p := by
    by_contra h
    have : Lp δ p = 0 := by omega
    rw [this] at h6; norm_num at h6; linarith
  have h10 : (1 : ℝ) ≤ Lp δ p := by exact_mod_cast h9
  exact ⟨hd, h4, h9, by linarith, by linarith, h5, h6⟩

theorem Sh_sq_eq (S : Finset ℕ) (n l : ℕ) (hl : 1 ≤ l) :
    Sh (fun n => ms S - rc S n) n l ^ 2 =
      (l : ℝ) ^ 2 * ((∑ i ∈ Icc 1 l, rc S (n + 1 * i)) / l - ms S) ^ 2 := by
  have hl0 : (l : ℝ) ≠ 0 := by positivity
  have : Sh (fun n => ms S - rc S n) n l = -(l * ((∑ i ∈ Icc 1 l, rc S (n + 1 * i)) / l - ms S)) := by
    unfold Sh
    rw [sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_sub, mul_div_cancel₀ _ hl0]
    simp only [one_mul, Nat.add_sub_cancel]; ring
  rw [this]; ring

theorem variance_sum : ∃ C > 0, ∀ (z : ℝ) (S : Finset ℕ), 3 ≤ z → IsFam z S → ∀ N H : ℝ, 1 ≤ H →
    40 * H ≤ N → ∑ p ∈ Icc ⌈N / 2⌉₊ ⌊4 * N⌋₊ with N < (p : ℕ) ∧ (p : ℝ) < 4 * N,
      stepC (N / H) (fun n => ms S - rc S n) p ≤ C * (H + H ^ 3 * (S.card : ℝ) ^ 2 / N) := by
  obtain ⟨C, hC, h15⟩ := L15
  refine ⟨512 * C + 24576, by positivity, fun z S hz hS N H hH hN => ?_⟩
  have hN0 : 0 < N := by linarith
  have hblock : IsBlocks 1 S := ⟨fun _ => z, fun _ => S, fun _ _ => ⟨hz, hS⟩, fun j hj => by omega,
    by simp⟩
  set δ := Real.exp (1 / (N / H)) - 1 with hδ
  set Q := (Icc ⌈N / 2⌉₊ ⌊4 * N⌋₊).filter fun p : ℕ => N < (p : ℕ) ∧ (p : ℝ) < 4 * N with hQ
  set X := H ^ 2 * (S.card : ℝ) ^ 2 / N with hX
  have hX0 : 0 ≤ X := by positivity
  have hmaps : ∀ p ∈ Q, Lp δ p ∈ Icc 1 ⌊8 * H⌋₊ := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := (mem_filter.mp hp).2
    obtain ⟨-, -, h3, -, h5, -⟩ := Lp_bounds hH hN hp1 hp2
    rw [← hδ] at h3 h5
    rw [mem_Icc, Nat.le_floor_iff (by linarith)]
    exact ⟨h3, by linarith⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  have key : ∀ L ∈ Icc 1 ⌊8 * H⌋₊, ∑ p ∈ Q with Lp δ p = L,
      stepC (N / H) (fun n => ms S - rc S n) p ≤ 4 * (16 * C + 768 * X) := by
    intro L _
    rcases (Q.filter fun p => Lp δ p = L).eq_empty_or_nonempty with he | ⟨p0, hp0⟩
    · rw [he, sum_empty]; positivity
    · obtain ⟨hp0Q, hp0L⟩ := mem_filter.mp hp0
      obtain ⟨hp1, hp2⟩ := (mem_filter.mp hp0Q).2
      obtain ⟨hd, hdN, hL1, hL2, hL3, -, -⟩ := Lp_bounds hH hN hp1 hp2
      rw [← hδ, hp0L] at hL1 hL2 hL3
      rw [← hδ] at hd hdN
      have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
      set W : Win := ⟨L / δ, (L + 1) / δ⟩ with hW
      have hlo : N / 3 ≤ W.lo := by
        change N / 3 ≤ L / δ
        rw [le_div_iff₀ hd]; linarith
      have hhi : W.lo ≤ W.hi := by
        change L / δ ≤ (L + 1) / δ
        gcongr; linarith
      have hlen : W.len ≤ 2 / H := by
        have : W.hi / W.lo = 1 + 1 / L := by
          change ((L + 1) / δ) / (L / δ) = _
          field_simp
        rw [Win.len, this]
        refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
        rw [add_sub_cancel_left, div_le_div_iff₀ hL0 (by linarith)]
        linarith
      have hsub : ∑ p ∈ Q with Lp δ p = L, stepC (N / H) (fun n => ms S - rc S n) p ≤
          W.sum fun n => ∑ j ∈ range 4, Sh (fun n => ms S - rc S n) n (L + j) ^ 2 := by
        unfold Win.sum
        have e1 : ∀ p ∈ Q.filter (fun p => Lp δ p = L), stepC (N / H) (fun n => ms S - rc S n) p =
            (∑ j ∈ range 4, Sh (fun n => ms S - rc S n) p (L + j) ^ 2) / p := fun p hp => by
          rw [stepC, ← hδ, (mem_filter.mp hp).2]
        rw [sum_congr rfl e1]
        refine sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro p hp
          obtain ⟨hpQ, hpL⟩ := mem_filter.mp hp
          obtain ⟨hq1, hq2⟩ := (mem_filter.mp hpQ).2
          obtain ⟨-, -, -, -, -, h6, h7⟩ := Lp_bounds hH hN hq1 hq2
          rw [← hδ, hpL] at h6 h7
          rw [Win.mem_pts (by linarith) (by linarith)]
          change L / δ < p ∧ (p : ℝ) ≤ (L + 1) / δ
          rw [div_lt_iff₀ hd, le_div_iff₀ hd]
          constructor <;> linarith
        · intro n _ _
          exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg n)
      refine hsub.trans ?_
      rw [Win.sum_finset_sum]
      have hj : ∀ j ∈ range 4, W.sum (fun n => Sh (fun n => ms S - rc S n) n (L + j) ^ 2) ≤
          16 * C + 768 * X := by
        intro j hj
        have hj3 : (j : ℝ) ≤ 3 := by
          have := mem_range.mp hj
          exact_mod_cast (by omega : j ≤ 3)
        have hl1 : 1 ≤ L + j := by omega
        have hl8 : ((L + j : ℕ) : ℝ) ≤ 8 * H := by push_cast; linarith
        set l := L + j with hl
        have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
        have e : (fun n => Sh (fun n => ms S - rc S n) n l ^ 2) = fun n =>
            (l : ℝ) ^ 2 * ((∑ i ∈ Icc 1 l, rc S (n + 1 * i)) / l - ms S) ^ 2 :=
          funext fun n => Sh_sq_eq S n l hl1
        rw [e, Win.sum_const_mul]
        have h := h15 1 S hblock W (by linarith) hhi l hl1 1 (Or.inl rfl)
        have hlo0 : 0 < W.lo := by linarith
        calc (l : ℝ) ^ 2 * W.sum _ ≤ (l : ℝ) ^ 2 *
              (C * (1 : ℕ) / l * W.len + 4 * (S.card : ℝ) ^ 2 / W.lo) := by gcongr
          _ ≤ (l : ℝ) ^ 2 * (C * (1 : ℕ) / l * (2 / H) + 4 * (S.card : ℝ) ^ 2 / (N / 3)) := by gcongr
          _ = C * 2 * (l / H) + 12 * (l ^ 2 * (S.card : ℝ) ^ 2 / N) := by
              push_cast; field_simp; ring
          _ ≤ C * 2 * 8 + 12 * ((8 * H) ^ 2 * (S.card : ℝ) ^ 2 / N) := by
              have : (l : ℝ) / H ≤ 8 := by rw [div_le_iff₀ (by linarith)]; linarith
              gcongr
          _ = 16 * C + 768 * X := by rw [hX]; ring
      refine (sum_le_sum hj).trans ?_
      rw [sum_const, card_range, nsmul_eq_mul]; norm_num
  refine (sum_le_sum key).trans ?_
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hfl : (⌊8 * H⌋₊ : ℝ) ≤ 8 * H := Nat.floor_le (by linarith)
  calc (⌊8 * H⌋₊ : ℝ) * (4 * (16 * C + 768 * X)) ≤ 8 * H * (4 * (16 * C + 768 * X)) := by gcongr
    _ = 512 * C * H + 24576 * (H ^ 3 * (S.card : ℝ) ^ 2 / N) := by rw [hX]; ring
    _ ≤ _ := by
      have : 0 ≤ H ^ 3 * (S.card : ℝ) ^ 2 / N := by positivity
      nlinarith

end E424
end

section
/-
# L29, step 3: freezing the weight, splitting off `F p`, one dyadic scale of `e_1`
-/

open Finset

namespace E424

theorem gw_lipschitz : ∃ K > 0, ∀ x y : ℝ, |gw x - gw y| ≤ K * |x - y| := by
  have hc : HasCompactSupport gw := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (1 : ℝ)) (b := 4)) fun x hx => gw_eq_zero ?_
    rw [Set.mem_Icc, not_and_or] at hx
    rcases hx with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc gw_contDiff (by norm_num)
  refine ⟨K + 1, by positivity, fun x y => ?_⟩
  have := hK.dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq] at this
  nlinarith [abs_nonneg (x - y)]

/-- The weight `gw(n/N)/n`. -/
noncomputable def wt (N : ℝ) (n : ℕ) : ℝ := gw (n / N) / n

theorem wt_nonneg (N : ℝ) (n : ℕ) : 0 ≤ wt N n := div_nonneg (gw_nonneg _) (Nat.cast_nonneg n)

theorem wt_supp {N : ℝ} (hN : 0 < N) {n : ℕ} (h : wt N n ≠ 0) : N < n ∧ (n : ℝ) < 4 * N := by
  by_contra hc
  refine h ?_
  rw [wt, gw_eq_zero, zero_div]
  rw [not_and_or, not_lt, not_lt] at hc
  rcases hc with hc | hc
  · exact Or.inl ((div_le_one hN).mpr hc)
  · exact Or.inr ((le_div_iff₀ hN).mpr hc)

theorem wt_le {N : ℝ} (hN : 0 < N) (n : ℕ) : wt N n ≤ 1 / N := by
  by_cases h : wt N n = 0
  · rw [h]; positivity
  · have := (wt_supp hN h).1
    unfold wt
    exact div_le_div₀ zero_le_one (gw_le_one _) hN this.le

theorem wt_lip : ∃ K > 0, ∀ N : ℝ, 0 < N → ∀ p h : ℕ, N / 2 ≤ p →
    |wt N (p + h) - wt N p| ≤ K * h / N ^ 2 := by
  obtain ⟨K, hK, hg⟩ := gw_lipschitz
  refine ⟨2 * K + 4, by positivity, fun N hN p h hp => ?_⟩
  have hp0 : (0 : ℝ) < p := by linarith
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have e : wt N (p + h) - wt N p =
      (gw (((p + h : ℕ) : ℝ) / N) - gw (p / N)) / p - gw (((p + h : ℕ) : ℝ) / N) * (h / (p * (p + h))) := by
    unfold wt; push_cast; field_simp; ring
  rw [e]
  have h1 : |(gw (((p + h : ℕ) : ℝ) / N) - gw (p / N)) / p| ≤ 2 * K * h / N ^ 2 := by
    rw [abs_div, abs_of_pos hp0, div_le_iff₀ hp0]
    refine (hg _ _).trans ?_
    have : ((p + h : ℕ) : ℝ) / N - p / N = h / N := by push_cast; ring
    rw [this, abs_of_nonneg (by positivity)]
    calc K * (h / N) = 2 * K * h / N ^ 2 * (N / 2) := by field_simp
      _ ≤ _ := by gcongr
  have h2 : |gw (((p + h : ℕ) : ℝ) / N) * (h / (p * (p + h)))| ≤ 4 * h / N ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg (gw_nonneg _) (by positivity))]
    calc gw (((p + h : ℕ) : ℝ) / N) * (h / (p * (p + h))) ≤ 1 * (h / (N / 2 * (N / 2))) := by
          gcongr
          · exact gw_le_one _
          · linarith
      _ = 4 * h / N ^ 2 := by field_simp; ring
  calc _ ≤ 2 * K * h / N ^ 2 + 4 * h / N ^ 2 := (abs_sub _ _).trans (add_le_add h1 h2)
    _ = _ := by ring

theorem Sh_freeze (w E : ℕ → ℝ) (p l : ℕ) (κ R : ℝ) (hκ : 0 ≤ κ)
    (hw : ∀ h ∈ Icc 1 l, |w (p + h) - w p| ≤ κ) (hE : ∀ n, |E n| ≤ R) :
    Sh (fun n => w n * E n) p l ^ 2 ≤ 2 * (w p * Sh E p l) ^ 2 + 2 * (l * (κ * R)) ^ 2 := by
  have e : Sh (fun n => w n * E n) p l =
      w p * Sh E p l + ∑ h ∈ Icc 1 l, (w (p + h) - w p) * E (p + h) := by
    unfold Sh; rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun h _ => by ring
  have h1 : |∑ h ∈ Icc 1 l, (w (p + h) - w p) * E (p + h)| ≤ l * (κ * R) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ h ∈ Icc 1 l, κ * R := sum_le_sum fun h hh => by
          rw [abs_mul]; exact mul_le_mul (hw h hh) (hE _) (abs_nonneg _) hκ
      _ = _ := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  have h2 := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
  rw [e]
  nlinarith [sq_nonneg (w p * Sh E p l - ∑ h ∈ Icc 1 l, (w (p + h) - w p) * E (p + h))]

theorem F_sub_sq_le (a b : ℕ) : (F a - F b) ^ 2 ≤ ind (F a ≠ F b) := by
  by_cases h : F a = F b
  · rw [h]; simp [ind]
  · rw [ind_true h]
    have := F_nonneg a; have := F_nonneg b; have := F_le_one a; have := F_le_one b
    nlinarith

theorem Sh_split (g : ℕ → ℝ) (p l : ℕ) :
    Sh (fun n => F n * g n) p l ^ 2 ≤ 2 * Sh g p l ^ 2 +
      2 * (l * ∑ h ∈ Icc 1 l, ind (F (p + h) ≠ F p) * g (p + h) ^ 2) := by
  have e : Sh (fun n => F n * g n) p l =
      F p * Sh g p l + ∑ h ∈ Icc 1 l, (F (p + h) - F p) * g (p + h) := by
    unfold Sh; rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun h _ => by ring
  have h1 : (∑ h ∈ Icc 1 l, (F (p + h) - F p) * g (p + h)) ^ 2 ≤
      l * ∑ h ∈ Icc 1 l, ind (F (p + h) ≠ F p) * g (p + h) ^ 2 := by
    refine (sq_sum_le_card_mul_sum_sq).trans ?_
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun h _ => ?_) (Nat.cast_nonneg l)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (F_sub_sq_le _ _) (sq_nonneg _)
  have h2 : (F p * Sh g p l) ^ 2 ≤ Sh g p l ^ 2 := by
    rw [mul_pow]
    have := F_nonneg p; have := F_le_one p
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  rw [e]
  nlinarith [sq_nonneg (F p * Sh g p l - ∑ h ∈ Icc 1 l, (F (p + h) - F p) * g (p + h))]

theorem abs_ms_sub_rc_le (S : Finset ℕ) (n : ℕ) : |ms S - rc S n| ≤ S.card := by
  have h1 : ms S ≤ S.card := by
    unfold ms
    refine (sum_le_sum (g := fun _ => (1 : ℝ)) fun s _ => ?_).trans (by simp)
    rcases Nat.eq_zero_or_pos s with h | h
    · simp [h]
    · exact div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)
  have h2 : rc S n ≤ S.card := by
    unfold rc; exact_mod_cast card_filter_le _ _
  rw [abs_le]
  constructor <;> linarith [ms_nonneg S, rc_nonneg S n]

/-- The part of the main term that needs `D_W`: `∑_{h ≤ 8H} ∑_{N<p<4N} 1(F(p+h) ≠ F p)(m - r(p+h))²/p`. -/
noncomputable def Dsum (S : Finset ℕ) (N H : ℝ) : ℝ :=
  ∑ h ∈ Icc 1 ⌊8 * H⌋₊, ∑ p ∈ Icc ⌈N / 2⌉₊ ⌊4 * N⌋₊ with N < (p : ℕ) ∧ (p : ℝ) < 4 * N,
    ind (F (p + h) ≠ F p) * (ms S - rc S (p + h)) ^ 2 / p

theorem step_bound {N H K : ℝ} (hK : 0 < K) (S : Finset ℕ)
    (hlip : ∀ p h : ℕ, N / 2 ≤ p → |wt N (p + h) - wt N p| ≤ K * h / N ^ 2)
    (hH : 1 ≤ H) (hN : 40 * H ≤ N) (p : ℕ) (hp : p ∈ Icc ⌈N / 2⌉₊ ⌊4 * N⌋₊) :
    stepC (N / H) (fun n => wt N n * (F n * (ms S - rc S n))) p ≤
      (if N < (p : ℕ) ∧ (p : ℝ) < 4 * N then 4 / N ^ 2 * (stepC (N / H) (fun n => ms S - rc S n) p +
        32 * H * ∑ h ∈ Icc 1 ⌊8 * H⌋₊, ind (F (p + h) ≠ F p) * (ms S - rc S (p + h)) ^ 2 / p) else 0) +
      16 * (8 * H * (K * (8 * H) / N ^ 2 * S.card)) ^ 2 / N := by
  have hN0 : 0 < N := by linarith
  rw [mem_Icc, Nat.ceil_le, Nat.le_floor_iff (by linarith)] at hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hT : 4 ≤ N / H := by rw [le_div_iff₀ (by linarith)]; linarith
  set δ := Real.exp (1 / (N / H)) - 1 with hδ
  set g : ℕ → ℝ := fun n => ms S - rc S n with hg
  set Z := (8 * H * (K * (8 * H) / N ^ 2 * S.card)) ^ 2 with hZ
  have hZ0 : 0 ≤ Z := sq_nonneg _
  have hd1 : 1 / (N / H) < δ := (exp_inv_bounds hT).1
  have hd2 : δ ≤ 1 / (N / H) + (1 / (N / H)) ^ 2 := (exp_inv_bounds hT).2.1
  have hd : 0 < δ := lt_trans (by positivity) hd1
  have hL : (Lp δ p : ℝ) + 3 ≤ 8 * H := by
    have h1 := (Lp_spec (mul_pos hd hp0)).1
    rw [one_div_div] at hd2
    have h4 : δ * N ≤ 41 / 40 * H := by
      have : (H / N) ≤ 1 / 40 := by rw [div_le_iff₀ hN0]; linarith
      calc δ * N ≤ (H / N + (H / N) ^ 2) * N := by gcongr
        _ = H * (1 + H / N) := by field_simp
        _ ≤ _ := by nlinarith
    nlinarith
  have hj : ∀ j ∈ range 4, ((Lp δ p + j : ℕ) : ℝ) ≤ 8 * H := fun j hj => by
    have : (j : ℝ) ≤ 3 := by
      have := mem_range.mp hj
      exact_mod_cast (by omega : j ≤ 3)
    push_cast; linarith
  have hfr : ∀ j ∈ range 4, Sh (fun n => wt N n * (F n * g n)) p (Lp δ p + j) ^ 2 ≤
      2 * (wt N p * Sh (fun n => F n * g n) p (Lp δ p + j)) ^ 2 + 2 * Z := by
    intro j hj'
    have hl := hj j hj'
    refine (Sh_freeze (wt N) (fun n => F n * g n) p _ (K * (8 * H) / N ^ 2) S.card (by positivity)
      ?_ ?_).trans ?_
    · intro h hh
      refine (hlip p h hp.1).trans ?_
      have : (h : ℝ) ≤ ((Lp δ p + j : ℕ) : ℝ) := by exact_mod_cast (mem_Icc.mp hh).2
      gcongr; linarith
    · intro n
      rw [abs_mul, abs_of_nonneg (F_nonneg n)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (F_le_one n)).trans (abs_ms_sub_rc_le S n)
    · rw [hZ]
      gcongr
  have hdiv : 8 * Z / p ≤ 16 * Z / N := by
    rw [div_le_div_iff₀ hp0 hN0]; nlinarith
  unfold stepC
  rw [← hδ]
  split_ifs with hc
  · have hmain : ∀ j ∈ range 4, Sh (fun n => wt N n * (F n * g n)) p (Lp δ p + j) ^ 2 ≤
        4 / N ^ 2 * (Sh g p (Lp δ p + j) ^ 2 + 8 * H * ∑ h ∈ Icc 1 ⌊8 * H⌋₊,
          ind (F (p + h) ≠ F p) * g (p + h) ^ 2) + 2 * Z := by
      intro j hj'
      refine (hfr j hj').trans (add_le_add_left ?_ _)
      have h1 := Sh_split g p (Lp δ p + j)
      have h2 : ∑ h ∈ Icc 1 (Lp δ p + j), ind (F (p + h) ≠ F p) * g (p + h) ^ 2 ≤
          ∑ h ∈ Icc 1 ⌊8 * H⌋₊, ind (F (p + h) ≠ F p) * g (p + h) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg
          (Icc_subset_Icc_right ((Nat.le_floor_iff (by linarith)).mpr (hj j hj')))
          fun _ _ _ => mul_nonneg (ind_nonneg _) (sq_nonneg _)
      have h3 : 0 ≤ ∑ h ∈ Icc 1 (Lp δ p + j), ind (F (p + h) ≠ F p) * g (p + h) ^ 2 :=
        sum_nonneg fun _ _ => mul_nonneg (ind_nonneg _) (sq_nonneg _)
      have h4 := mul_le_mul (hj j hj') h2 h3 (by linarith)
      have h5 : wt N p ^ 2 ≤ 1 / N ^ 2 := by
        rw [← one_div_pow]; exact pow_le_pow_left₀ (wt_nonneg N p) (wt_le hN0 p) 2
      rw [mul_pow]
      calc 2 * (wt N p ^ 2 * Sh (fun n => F n * g n) p (Lp δ p + j) ^ 2)
          ≤ 2 * (1 / N ^ 2 * (2 * Sh g p (Lp δ p + j) ^ 2 + 2 * (8 * H * ∑ h ∈ Icc 1 ⌊8 * H⌋₊,
          ind (F (p + h) ≠ F p) * g (p + h) ^ 2))) := by gcongr; linarith
        _ = _ := by ring
    have h6 := sum_le_sum hmain
    rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, sum_const, card_range, nsmul_eq_mul,
      nsmul_eq_mul] at h6
    have h7 := div_le_div_of_nonneg_right h6 hp0.le
    refine h7.trans ?_
    rw [← sum_div]
    refine le_trans (le_of_eq ?_) (add_le_add_right hdiv _)
    push_cast; ring
  · have hw : wt N p = 0 := by
      by_contra h; exact hc (wt_supp hN0 h)
    have h6 := sum_le_sum hfr
    simp only [hw, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add, sum_const, card_range, nsmul_eq_mul] at h6
    have h7 := div_le_div_of_nonneg_right h6 hp0.le
    rw [zero_add]
    refine h7.trans (le_trans (le_of_eq ?_) hdiv)
    push_cast; ring

/-- All of `e_1` on one scale. -/
theorem e1_step : ∃ C > 0, ∀ (z : ℝ) (S : Finset ℕ), 3 ≤ z → IsFam z S → ∀ N H : ℝ, 1 ≤ H →
    40 * H ≤ N → ∑ p ∈ Icc ⌈N / 2⌉₊ ⌊4 * N⌋₊,
      stepC (N / H) (fun n => wt N n * (F n * (ms S - rc S n))) p ≤
    C / N ^ 2 * (H + H ^ 3 * (S.card : ℝ) ^ 2 / N + H * Dsum S N H) := by
  obtain ⟨K, hK, hlip⟩ := wt_lip
  obtain ⟨C, hC, hvar⟩ := variance_sum
  refine ⟨4 * C + 128 + 262144 * K ^ 2, by positivity, fun z S hz hS N H hH hN => ?_⟩
  have hN0 : 0 < N := by linarith
  have h1 := hvar z S hz hS N H hH hN
  refine (sum_le_sum fun p hp => step_bound hK S (hlip N hN0) hH hN p hp).trans ?_
  rw [sum_add_distrib, ← sum_filter, ← mul_sum, sum_add_distrib, ← mul_sum, sum_comm, sum_const,
    nsmul_eq_mul]
  change 4 / N ^ 2 * (_ + 32 * H * Dsum S N H) + _ ≤ _
  set D := Dsum S N H with hD
  have hD0 : 0 ≤ D := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    div_nonneg (mul_nonneg (ind_nonneg _) (sq_nonneg _)) (Nat.cast_nonneg _)
  set X := H ^ 3 * (S.card : ℝ) ^ 2 / N with hX
  have hX0 : 0 ≤ X := by positivity
  have hcard : ((Icc ⌈N / 2⌉₊ ⌊4 * N⌋₊).card : ℝ) ≤ 4 * N := by
    rw [Nat.card_Icc]
    have h2 : 1 ≤ ⌈N / 2⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
    have h3 : ⌊4 * N⌋₊ + 1 - ⌈N / 2⌉₊ ≤ ⌊4 * N⌋₊ := by omega
    exact (Nat.cast_le.mpr h3).trans (Nat.floor_le (by linarith))
  have h4 : ((Icc ⌈N / 2⌉₊ ⌊4 * N⌋₊).card : ℝ) *
      (16 * (8 * H * (K * (8 * H) / N ^ 2 * S.card)) ^ 2 / N) ≤ 262144 * K ^ 2 / N ^ 2 * X := by
    calc _ ≤ 4 * N * (16 * (8 * H * (K * (8 * H) / N ^ 2 * S.card)) ^ 2 / N) := by gcongr
      _ = 262144 * K ^ 2 / N ^ 2 * (H ^ 4 * (S.card : ℝ) ^ 2 / N ^ 2) := by field_simp; ring
      _ ≤ _ := by
        gcongr
        rw [hX]
        calc H ^ 4 * (S.card : ℝ) ^ 2 / N ^ 2 = H ^ 3 * (S.card : ℝ) ^ 2 / N * (H / N) := by field_simp
          _ ≤ H ^ 3 * (S.card : ℝ) ^ 2 / N * 1 := by
            gcongr; rw [div_le_one hN0]; linarith
          _ = _ := mul_one _
  have h5 : 4 / N ^ 2 * (∑ p ∈ Icc ⌈N / 2⌉₊ ⌊4 * N⌋₊ with N < (p : ℕ) ∧ (p : ℝ) < 4 * N,
      stepC (N / H) (fun n => ms S - rc S n) p + 32 * H * D) ≤
      4 / N ^ 2 * (C * (H + X) + 32 * H * D) := by gcongr
  refine (add_le_add h5 h4).trans ?_
  have h6 : 4 / N ^ 2 * (C * (H + X) + 32 * H * D) + 262144 * K ^ 2 / N ^ 2 * X =
      1 / N ^ 2 * (4 * C * (H + X) + 128 * (H * D) + 262144 * K ^ 2 * X) := by ring
  have h7 : (4 * C + 128 + 262144 * K ^ 2) / N ^ 2 * (H + X + H * D) =
      1 / N ^ 2 * ((4 * C + 128 + 262144 * K ^ 2) * (H + X + H * D)) := by ring
  rw [h6, h7]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have : 0 ≤ H * D := mul_nonneg (by linarith) hD0
  have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
  nlinarith [mul_nonneg hK2 this, mul_nonneg hC.le this, mul_nonneg hK2 (by linarith : (0:ℝ) ≤ H)]

end E424
end

section
/-
# L29, step 4: summation over the dyadic scales of a window, and `e_2` by the mean value theorem
-/

open Finset MeasureTheory

namespace E424

theorem dy_spec {W : Win} {k : ℕ} (hk : k ∈ W.dy) : 4 * W.lo ≤ 2 ^ k ∧ 16 * (2 : ℝ) ^ k ≤ W.hi :=
  (mem_filter.mp hk).2

/-- The dyadic pieces overlap at most twice. -/
theorem dy_overlap (W : Win) (hlo : 0 < W.lo) (s : ℕ → Finset ℕ)
    (hs : ∀ k ∈ W.dy, ∀ p ∈ s k, (2 : ℝ) ^ k < p ∧ (p : ℝ) < 4 * 2 ^ k) (G : ℕ → ℝ)
    (hG : ∀ n, 0 ≤ G n) : ∑ k ∈ W.dy, ∑ p ∈ s k, G p / p ≤ 2 * W.sum G := by
  have hG' : ∀ p : ℕ, 0 ≤ G p / p := fun p => div_nonneg (hG p) (Nat.cast_nonneg p)
  have h1 : ∀ k ∈ W.dy, ∑ p ∈ s k, G p / p ≤
      ∑ p ∈ W.pts, if 2 ^ k < p ∧ p < 2 ^ (k + 2) then G p / p else 0 := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := dy_spec hk
    have hpow : (0 : ℝ) < 2 ^ k := by positivity
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => hG' p
    obtain ⟨h2, h3⟩ := hs k hk p hp
    rw [mem_filter, Win.mem_pts hlo.le (by linarith)]
    refine ⟨⟨by linarith, by linarith⟩, by exact_mod_cast h2, ?_⟩
    have : (p : ℝ) < 2 ^ (k + 2) := by rw [pow_add]; linarith
    exact_mod_cast this
  refine (sum_le_sum h1).trans ?_
  rw [sum_comm, Win.sum, mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hG' p)
  have hsub : (W.dy.filter fun k => 2 ^ k < p ∧ p < 2 ^ (k + 2)) ⊆
      Icc (Nat.log 2 p - 1) (Nat.log 2 p) := by
    intro k hk
    obtain ⟨-, h2, h3⟩ := mem_filter.mp hk
    have hp : p ≠ 0 := by rintro rfl; exact absurd h2 (Nat.not_lt_zero _)
    have h4 := Nat.le_log_of_pow_le (by norm_num) h2.le
    have h5 := Nat.log_lt_of_lt_pow hp h3
    rw [mem_Icc]; omega
  have := (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega : _ ≤ 2)
  exact_mod_cast this

theorem dy_card (W : Win) (hlo : 0 < W.lo) (hlen : 0 ≤ W.len) : (W.dy.card : ℝ) ≤ 2 * W.len := by
  rcases W.dy.eq_empty_or_nonempty with he | hne
  · rw [he, card_empty]; push_cast; linarith
  · obtain ⟨k0, hk0⟩ := hne
    obtain ⟨h1, h2⟩ := dy_spec hk0
    have hp : (0 : ℝ) < 2 ^ k0 := by positivity
    have hhi : 0 < W.hi := by linarith
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hl2' : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    set a := W.dy.min' ⟨k0, hk0⟩ with ha
    set b := W.dy.max' ⟨k0, hk0⟩ with hb
    have hab : a ≤ b := min'_le_max' _ _
    obtain ⟨ha1, -⟩ := dy_spec (W.dy.min'_mem ⟨k0, hk0⟩)
    obtain ⟨-, hb2⟩ := dy_spec (W.dy.max'_mem ⟨k0, hk0⟩)
    rw [← ha] at ha1
    rw [← hb] at hb2
    have hcard : W.dy.card ≤ b + 1 - a := by
      rw [← Nat.card_Icc]
      exact card_le_card fun k hk => mem_Icc.mpr ⟨min'_le _ _ hk, le_max' _ _ hk⟩
    have hcard' : (W.dy.card : ℝ) ≤ b + 1 - a := by
      refine (Nat.cast_le.mpr hcard).trans (le_of_eq ?_)
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h3 : (2 : ℝ) ^ b * 64 ≤ W.hi / W.lo * 2 ^ a := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlo]
      have : (0 : ℝ) < 2 ^ b := by positivity
      nlinarith [mul_le_mul hb2 ha1 (by positivity) hhi.le]
    have h4 := Real.log_le_log (by positivity) h3
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow] at h4
    change _ ≤ W.len + _ at h4
    push_cast at h4
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    nlinarith

/-- Cauchy-Schwarz for window averages of `ind * u²`. -/
theorem window_cs (W : Win) (hlen : 0 < W.len) (q : ℕ → Prop) (u : ℕ → ℝ) {y V : ℝ}
    (hy : W.E (fun n => ind (q n)) ≤ y) (hV : W.E (fun n => u n ^ 4) ≤ V) :
    W.sum (fun n => ind (q n) * u n ^ 2) ≤ W.len * Real.sqrt (y * V) := by
  have hy0 : 0 ≤ W.E (fun n => ind (q n)) := Win.E_nonneg hlen.le fun _ _ => ind_nonneg _
  have hV0 : 0 ≤ W.E (fun n => u n ^ 4) := Win.E_nonneg hlen.le fun _ _ => by positivity
  have hind : ∀ n, ind (q n) ^ 2 = ind (q n) := fun n => by unfold ind; split_ifs <;> norm_num
  have h := Real.sum_mul_le_sqrt_mul_sqrt W.pts (fun n => ind (q n) / Real.sqrt n)
    (fun n => u n ^ 2 / Real.sqrt n)
  have e1 : ∀ n ∈ W.pts, ind (q n) / Real.sqrt n * (u n ^ 2 / Real.sqrt n) =
      ind (q n) * u n ^ 2 / n := fun n _ => by
    rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  have e2 : ∀ n ∈ W.pts, (ind (q n) / Real.sqrt n) ^ 2 = ind (q n) / n := fun n _ => by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n), hind]
  have e3 : ∀ n ∈ W.pts, (u n ^ 2 / Real.sqrt n) ^ 2 = u n ^ 4 / n := fun n _ => by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
  rw [sum_congr rfl e1, sum_congr rfl e2, sum_congr rfl e3] at h
  change W.sum (fun n => ind (q n) * u n ^ 2) ≤ Real.sqrt (W.sum fun n => ind (q n)) *
    Real.sqrt (W.sum fun n => u n ^ 4) at h
  refine h.trans ?_
  rw [Win.sum_eq_E_mul hlen, Win.sum_eq_E_mul hlen, ← Real.sqrt_mul (by positivity)]
  have e4 : W.len * Real.sqrt (y * V) = Real.sqrt (W.len ^ 2 * (y * V)) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlen.le]
  rw [e4]
  refine Real.sqrt_le_sqrt ?_
  calc _ = W.len ^ 2 * (W.E (fun n => ind (q n)) * W.E (fun n => u n ^ 4)) := by ring
    _ ≤ _ := by gcongr; exact hy0.trans hy

/-- Sum of `Dsum` over the dyadic scales. -/
theorem Dsum_total (W : Win) (hlo : 0 < W.lo) (hlen : 0 < W.len) (S : Finset ℕ) {H y V : ℝ} (hH : 1 ≤ H)
    (hy : ∀ h : ℕ, (h : ℝ) ≤ 8 * H → W.D h ≤ y)
    (hV : ∀ h : ℕ, (h : ℝ) ≤ 8 * H → W.E (fun n => (ms S - rc S (n + h)) ^ 4) ≤ V) :
    ∑ k ∈ W.dy, Dsum S (2 ^ k) H ≤ 16 * H * W.len * Real.sqrt (y * V) := by
  unfold Dsum
  rw [sum_comm]
  have h1 : ∀ h ∈ Icc 1 ⌊8 * H⌋₊, ∑ k ∈ W.dy, ∑ p ∈ Icc ⌈(2 : ℝ) ^ k / 2⌉₊ ⌊4 * (2 : ℝ) ^ k⌋₊ with
      (2 : ℝ) ^ k < (p : ℕ) ∧ (p : ℝ) < 4 * 2 ^ k,
      ind (F (p + h) ≠ F p) * (ms S - rc S (p + h)) ^ 2 / p ≤ 2 * (W.len * Real.sqrt (y * V)) := by
    intro h hh
    have hh' : (h : ℝ) ≤ 8 * H := (Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp hh).2
    refine (dy_overlap W hlo _ (fun k _ p hp => (mem_filter.mp hp).2)
      (fun p => ind (F (p + h) ≠ F p) * (ms S - rc S (p + h)) ^ 2)
      fun p => mul_nonneg (ind_nonneg _) (sq_nonneg _)).trans ?_
    exact mul_le_mul_of_nonneg_left (window_cs W hlen (fun n => F (n + h) ≠ F n)
      (fun n => ms S - rc S (n + h)) (hy h hh') (hV h hh')) (by norm_num)
  refine (sum_le_sum h1).trans ?_
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hfl : (⌊8 * H⌋₊ : ℝ) ≤ 8 * H := Nat.floor_le (by linarith)
  have : 0 ≤ W.len * Real.sqrt (y * V) := by positivity
  nlinarith

/-- `∑_{s ∣ n} (F n - F (n/s))`. -/
noncomputable def e2 (S : Finset ℕ) (n : ℕ) : ℝ := ∑ s ∈ S with s ∣ n, (F n - F (n / s))

theorem e2_sq_le (S : Finset ℕ) (n : ℕ) : e2 S n ^ 2 ≤ rc S n * badCount S n := by
  have h1 : |e2 S n| ≤ badCount S n := by
    rw [badCount_eq]; exact abs_sum_le_sum_abs _ _
  have h2 : badCount S n ≤ rc S n := by
    rw [rc_eq_sum']; exact sum_le_sum fun s _ => ind_le_one _
  have h3 := abs_nonneg (e2 S n)
  rw [← sq_abs]
  nlinarith

/-- `e_2` on one scale. -/
theorem e2_step : ∃ C > 0, ∀ (S : Finset ℕ) (N H : ℝ), 1 ≤ H → 40 * H ≤ N →
    ∫ t in (-(N / H))..(N / H), ‖∑ n ∈ Icc 1 ⌊4 * N⌋₊, ((wt N n * e2 S n : ℝ) : ℂ) * nit n t‖ ^ 2 ≤
      C * ∑ n ∈ Icc 1 ⌊4 * N⌋₊ with N < (n : ℕ) ∧ (n : ℝ) < 4 * N, rc S n * badCount S n / n := by
  obtain ⟨C, hC, h4⟩ := T4_mean_value
  refine ⟨2 * C, by positivity, fun S N H hH hN => ?_⟩
  have hN0 : 0 < N := by linarith
  have hT : 0 ≤ N / H := by positivity
  set s := (Icc 1 ⌊4 * N⌋₊).filter fun n : ℕ => N < (n : ℕ) ∧ (n : ℝ) < 4 * N with hs
  have e : ∀ t, ∑ n ∈ Icc 1 ⌊4 * N⌋₊, ((wt N n * e2 S n : ℝ) : ℂ) * nit n t =
      ∑ n ∈ s, ((wt N n * e2 S n : ℝ) : ℂ) * nit n t := by
    intro t
    refine (sum_subset (filter_subset _ _) fun n hn hns => ?_).symm
    have : wt N n = 0 := by
      by_contra h
      exact hns (mem_filter.mpr ⟨hn, wt_supp hN0 h⟩)
    rw [this]; simp
  simp only [e]
  refine (h4 N (N / H) (by linarith) hT s (fun n => ((wt N n * e2 S n : ℝ) : ℂ)) fun n hn => ?_).trans ?_
  · obtain ⟨-, h1, h2⟩ := mem_filter.mp hn
    constructor <;> linarith
  · have hTN : N / H + N ≤ 2 * N := by
      have : N / H ≤ N := div_le_self hN0.le hH
      linarith
    have hterm : ∀ n ∈ s, ‖((wt N n * e2 S n : ℝ) : ℂ)‖ ^ 2 ≤ 1 / N * (rc S n * badCount S n / n) := by
      intro n hn
      obtain ⟨-, h1, -⟩ := mem_filter.mp hn
      have hn0 : (0 : ℝ) < n := by linarith
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
      have h3 : wt N n ≤ 1 / n := by
        unfold wt; exact div_le_div_of_nonneg_right (gw_le_one _) hn0.le
      have h5 : wt N n ^ 2 ≤ 1 / N * (1 / n) := by
        rw [sq]; exact mul_le_mul (wt_le hN0 n) h3 (wt_nonneg N n) (by positivity)
      calc wt N n ^ 2 * e2 S n ^ 2 ≤ 1 / N * (1 / n) * (rc S n * badCount S n) :=
            mul_le_mul h5 (e2_sq_le S n) (sq_nonneg _) (by positivity)
        _ = _ := by ring
    have hnn : 0 ≤ ∑ n ∈ s, rc S n * badCount S n / n := sum_nonneg fun n _ =>
      div_nonneg ((sq_nonneg _).trans (e2_sq_le S n)) (Nat.cast_nonneg n)
    calc C * (N / H + N) * ∑ n ∈ s, ‖((wt N n * e2 S n : ℝ) : ℂ)‖ ^ 2
        ≤ C * (2 * N) * ∑ n ∈ s, 1 / N * (rc S n * badCount S n / n) := by
          gcongr with n hn
          exact hterm n hn
      _ = _ := by rw [← mul_sum]; field_simp

end E424
end

section
/-
# Section 7 of the outline: L29
-/

open Finset MeasureTheory

namespace E424

/-- `Err = m⁻¹ (e_1-part + e_2-part)`. -/
theorem Err_split (S : Finset ℕ) (hS : ∀ s ∈ S, 1 ≤ s) (hm : 0 < ms S) (N t : ℝ) (hN : 0 < N) :
    Err S N t = (((ms S)⁻¹ : ℝ) : ℂ) *
      (∑ n ∈ Icc 1 ⌊4 * N⌋₊, ((wt N n * (F n * (ms S - rc S n)) : ℝ) : ℂ) * nit n t +
        ∑ n ∈ Icc 1 ⌊4 * N⌋₊, ((wt N n * e2 S n : ℝ) : ℂ) * nit n t) := by
  rw [L28 S hS N t hN, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [← add_mul, ← mul_assoc, ← Complex.ofReal_add, ← Complex.ofReal_mul]
  congr 2
  have : e2 S n = rc S n * F n - ∑ s ∈ S with s ∣ n, F (n / s) := by
    unfold e2; rw [sum_sub_distrib, sum_const, nsmul_eq_mul]; rfl
  rw [this]; unfold wt
  field_simp
  ring

/-- One dyadic scale, before normalisation. -/
theorem L29_scale : ∃ C > 0, ∀ (z : ℝ) (S : Finset ℕ), 3 ≤ z → IsFam z S → 0 < ms S →
    ∀ N H : ℝ, 1 ≤ H → 40 * H ≤ N →
    ∫ t in (-(N / H))..(N / H), ‖Err S N t‖ ^ 2 ≤ C / ms S ^ 2 *
      (1 / H + H * (S.card : ℝ) ^ 2 / N + Dsum S N H / H +
        ∑ n ∈ Icc 1 ⌊4 * N⌋₊ with N < (n : ℕ) ∧ (n : ℝ) < 4 * N, rc S n * badCount S n / n) := by
  obtain ⟨C1, hC1, h1⟩ := gallagher_disc
  obtain ⟨C2, hC2, h2⟩ := e1_step
  obtain ⟨C3, hC3, h3⟩ := e2_step
  refine ⟨2 * (C1 * C2 + C3), by positivity, fun z S hz hS hm N H hH hN => ?_⟩
  have hN0 : 0 < N := by linarith
  have hH0 : 0 < H := by linarith
  have hT : 4 ≤ N / H := by rw [le_div_iff₀ hH0]; linarith
  have hS1 : ∀ s ∈ S, 1 ≤ s := fun s hs => by
    have : (1 : ℝ) < s := by linarith [(hS s hs).1]
    exact_mod_cast this.le
  set T := N / H with hTdef
  set P1 : ℝ → ℂ := fun t =>
    ∑ n ∈ Icc 1 ⌊4 * N⌋₊, ((wt N n * (F n * (ms S - rc S n)) : ℝ) : ℂ) * nit n t with hP1
  set P2 : ℝ → ℂ := fun t =>
    ∑ n ∈ Icc 1 ⌊4 * N⌋₊, ((wt N n * e2 S n : ℝ) : ℂ) * nit n t with hP2
  have c1 : Continuous P1 := continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_nit n)
  have c2 : Continuous P2 := continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_nit n)
  have hpt : ∀ t, ‖Err S N t‖ ^ 2 ≤ 2 / ms S ^ 2 * (‖P1 t‖ ^ 2 + ‖P2 t‖ ^ 2) := by
    intro t
    rw [Err_split S hS1 hm N t hN0, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity), mul_pow]
    have h4 : ‖P1 t + P2 t‖ ^ 2 ≤ 2 * (‖P1 t‖ ^ 2 + ‖P2 t‖ ^ 2) := by
      have h5 := norm_add_le (P1 t) (P2 t)
      nlinarith [norm_nonneg (P1 t + P2 t), sq_nonneg (‖P1 t‖ - ‖P2 t‖)]
    calc (ms S)⁻¹ ^ 2 * ‖P1 t + P2 t‖ ^ 2 ≤ (ms S)⁻¹ ^ 2 * (2 * (‖P1 t‖ ^ 2 + ‖P2 t‖ ^ 2)) := by gcongr
      _ = _ := by field_simp
  have i1 : IntervalIntegrable (fun t => ‖P1 t‖ ^ 2) volume (-T) T :=
    (c1.norm.pow 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => ‖P2 t‖ ^ 2) volume (-T) T :=
    (c2.norm.pow 2).intervalIntegrable _ _
  have hint : ∫ t in (-T)..T, ‖Err S N t‖ ^ 2 ≤
      2 / ms S ^ 2 * ((∫ t in (-T)..T, ‖P1 t‖ ^ 2) + ∫ t in (-T)..T, ‖P2 t‖ ^ 2) := by
    rw [← intervalIntegral.integral_add i1 i2, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith)
      (((continuous_Err S N).norm.pow 2).intervalIntegrable _ _) ((i1.add i2).const_mul _)
      fun t _ => hpt t
  have j1 : ∫ t in (-T)..T, ‖P1 t‖ ^ 2 ≤
      C1 * C2 * (1 / H + H * (S.card : ℝ) ^ 2 / N + Dsum S N H / H) := by
    refine (h1 N T (by linarith) hT (fun n => wt N n * (F n * (ms S - rc S n)))
      fun n hn => wt_supp hN0 (left_ne_zero_of_mul hn)).trans ?_
    calc _ ≤ C1 * T ^ 2 * (C2 / N ^ 2 * (H + H ^ 3 * (S.card : ℝ) ^ 2 / N + H * Dsum S N H)) :=
          mul_le_mul_of_nonneg_left (h2 z S hz hS N H hH hN) (by positivity)
      _ = _ := by rw [hTdef]; field_simp
  have j2 := h3 S N H hH hN
  change ∫ t in (-T)..T, ‖P2 t‖ ^ 2 ≤ _ at j2
  set B := ∑ n ∈ Icc 1 ⌊4 * N⌋₊ with N < (n : ℕ) ∧ (n : ℝ) < 4 * N, rc S n * badCount S n / n with hB
  have hB0 : 0 ≤ B := sum_nonneg fun n _ =>
      div_nonneg ((sq_nonneg _).trans (e2_sq_le S n)) (Nat.cast_nonneg n)
  have hD0 : 0 ≤ Dsum S N H := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    div_nonneg (mul_nonneg (ind_nonneg _) (sq_nonneg _)) (Nat.cast_nonneg _)
  set X := 1 / H + H * (S.card : ℝ) ^ 2 / N + Dsum S N H / H with hX
  have hX0 : 0 ≤ X := by positivity
  refine hint.trans ?_
  calc _ ≤ 2 / ms S ^ 2 * (C1 * C2 * X + C3 * B) := by gcongr
    _ ≤ 2 / ms S ^ 2 * ((C1 * C2 + C3) * (X + B)) := by
      gcongr
      nlinarith [mul_nonneg (mul_nonneg hC1.le hC2.le) hB0, mul_nonneg hC3.le hX0]
    _ = _ := by ring

/-- **Lemma 29**, error bound, for a θ-family of elements `≤ lo^0.49`. `V` bounds the shifted fourth
moments, `y` the discrepancies `D_W h`, `b` the last bracket of the outline. -/
theorem L29 : ∃ C > 0, ∃ N0 : ℝ, ∀ W : Win, 3 ≤ W.lo → N0 ≤ W.lo → 1 ≤ W.len →
    ∀ (z : ℝ) (S : Finset ℕ), 3 ≤ z → IsFam z S → (∀ s ∈ S, (s : ℝ) ≤ W.lo ^ (0.49 : ℝ)) → 0 < ms S →
    ∀ H : ℝ, 1 ≤ H → H ≤ W.lo ^ (0.001 : ℝ) → ∀ y V b : ℝ,
    (∀ h : ℕ, (h : ℝ) ≤ 8 * H → W.D h ≤ y) →
    (∀ h : ℕ, (h : ℝ) ≤ 8 * H → W.E (fun n => (ms S - rc S (n + h)) ^ 4) ≤ V) →
    W.E (fun n => rc S n * badCount S n) ≤ b →
    ∑ k ∈ W.dy, ∫ t in (-(2 ^ k / H))..(2 ^ k / H), ‖Err S (2 ^ k) t‖ ^ 2 ≤
      C * W.len / ms S ^ 2 * (1 / H + W.lo ^ (-(0.01 : ℝ)) + Real.sqrt (y * V) + b) := by
  obtain ⟨C, hC, hscale⟩ := L29_scale
  refine ⟨16 * C, by positivity, 100, fun W hlo3 hlo hlen z S hz hS hSle hm H hH hHle y V b hy hV hb => ?_⟩
  have hlo0 : 0 < W.lo := by linarith
  have hlen0 : 0 < W.len := by linarith
  have hH0 : 0 < H := by linarith
  have hH10 : 10 * H ≤ W.lo := by
    have h1 : H ≤ W.lo ^ (1 / 2 : ℝ) :=
      hHle.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    rw [← Real.sqrt_eq_rpow] at h1
    have h2 : 10 ≤ Real.sqrt W.lo := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.sq_sqrt hlo0.le]
  have hcard : (S.card : ℝ) ≤ W.lo ^ (0.49 : ℝ) := by
    have hp : 0 ≤ W.lo ^ (0.49 : ℝ) := by positivity
    have hsub : S ⊆ Icc 1 ⌊W.lo ^ (0.49 : ℝ)⌋₊ := fun s hs => by
      rw [mem_Icc, Nat.le_floor_iff hp]
      refine ⟨?_, hSle s hs⟩
      have : (1 : ℝ) < s := by linarith [(hS s hs).1]
      exact_mod_cast this.le
    have := card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    exact (Nat.cast_le.mpr this).trans (Nat.floor_le hp)
  have hX : ∀ k ∈ W.dy, H * (S.card : ℝ) ^ 2 / 2 ^ k ≤ W.lo ^ (-(0.01 : ℝ)) := by
    intro k hk
    obtain ⟨hk1, -⟩ := dy_spec hk
    have hk' : W.lo ≤ 2 ^ k := by linarith
    calc H * (S.card : ℝ) ^ 2 / 2 ^ k ≤ W.lo ^ (0.001 : ℝ) * (W.lo ^ (0.49 : ℝ)) ^ 2 / W.lo := by gcongr
      _ = W.lo ^ (-(0.019 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlo0.le, ← Real.rpow_add hlo0,
          ← Real.rpow_sub_one hlo0.ne']
        norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  set r := W.lo ^ (-(0.01 : ℝ)) with hr
  have hr0 : 0 ≤ r := by positivity
  have hb0 : 0 ≤ b := (Win.E_nonneg hlen0.le fun n _ => (sq_nonneg _).trans (e2_sq_le S n)).trans hb
  have hterm : ∀ k ∈ W.dy, ∫ t in (-(2 ^ k / H))..(2 ^ k / H), ‖Err S (2 ^ k) t‖ ^ 2 ≤
      C / ms S ^ 2 * ((1 / H + r) + 1 / H * Dsum S (2 ^ k) H +
        ∑ n ∈ Icc 1 ⌊4 * (2 : ℝ) ^ k⌋₊ with (2 : ℝ) ^ k < (n : ℕ) ∧ (n : ℝ) < 4 * 2 ^ k,
          rc S n * badCount S n / n) := by
    intro k hk
    obtain ⟨hk1, -⟩ := dy_spec hk
    refine (hscale z S hz hS hm (2 ^ k) H hH (by linarith)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := hX k hk
    rw [div_eq_mul_one_div (Dsum S (2 ^ k) H), mul_comm (Dsum S (2 ^ k) H)]
    linarith
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  have k1 : (W.dy.card : ℝ) * (1 / H + r) ≤ 2 * W.len * (1 / H + r) :=
    mul_le_mul_of_nonneg_right (dy_card W hlo0 hlen0.le) (by positivity)
  have k2 : 1 / H * ∑ k ∈ W.dy, Dsum S (2 ^ k) H ≤ 16 * W.len * Real.sqrt (y * V) := by
    calc _ ≤ 1 / H * (16 * H * W.len * Real.sqrt (y * V)) :=
          mul_le_mul_of_nonneg_left (Dsum_total W hlo0 hlen0 S hH hy hV) (by positivity)
      _ = _ := by field_simp
  have k3 : ∑ k ∈ W.dy, ∑ n ∈ Icc 1 ⌊4 * (2 : ℝ) ^ k⌋₊ with (2 : ℝ) ^ k < (n : ℕ) ∧ (n : ℝ) < 4 * 2 ^ k,
      rc S n * badCount S n / n ≤ 2 * (b * W.len) := by
    refine (dy_overlap W hlo0 _ (fun k _ p hp => (mem_filter.mp hp).2)
      (fun n => rc S n * badCount S n) fun n => (sq_nonneg _).trans (e2_sq_le S n)).trans ?_
    rw [Win.sum_eq_E_mul hlen0]
    gcongr
  have hsq : 0 ≤ Real.sqrt (y * V) := Real.sqrt_nonneg _
  calc _ ≤ C / ms S ^ 2 * (2 * W.len * (1 / H + r) + 16 * W.len * Real.sqrt (y * V) +
        2 * (b * W.len)) := by gcongr
    _ ≤ C / ms S ^ 2 * (16 * W.len * (1 / H + r + Real.sqrt (y * V) + b)) := by
      gcongr
      have : 0 ≤ W.len * (1 / H + r) := by positivity
      have : 0 ≤ W.len * b := by positivity
      nlinarith
    _ = _ := by ring

end E424
end

section
/-
# Helpers for Lemma 29 a/b (`L29ab.lean`)

Harmonic sums over windows, a constant-function bound for `Win.E`, and eventual power bounds.
-/

open Finset Filter

namespace E424

/-- `∑_{a < n ≤ b} 1/n ≤ log b - log a` for `1 ≤ a ≤ b`, by telescoping `1/n ≤ log n - log (n-1)`. -/
theorem sum_inv_Ioc_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Ioc a b, (1 : ℝ) / n ≤ Real.log b - Real.log a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [Finset.sum_Ioc_succ_top hb]
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast ha.trans hb
    have key : (1 : ℝ) / ((b : ℝ) + 1) ≤ Real.log ((b : ℝ) + 1) - Real.log b := by
      have h := Real.one_sub_inv_le_log_of_pos (x := ((b : ℝ) + 1) / b) (by positivity)
      rw [Real.log_div (by positivity) (by positivity)] at h
      have e : 1 - (((b : ℝ) + 1) / b)⁻¹ = 1 / ((b : ℝ) + 1) := by
        field_simp
        ring
      linarith
    push_cast
    linarith

/-- `∑_{n ∈ W.pts} 1/n ≤ len + log 2` for `1 ≤ lo ≤ hi`. -/
theorem pts_inv_sum_le (W : Win) (hlo : 1 ≤ W.lo) (hhi : W.lo ≤ W.hi) :
    ∑ n ∈ W.pts, (1 : ℝ) / n ≤ W.len + Real.log 2 := by
  have hlo0 : 0 < W.lo := by linarith
  have hhi0 : 0 < W.hi := by linarith
  have hfl : 1 ≤ ⌊W.lo⌋₊ := Nat.le_floor (by exact_mod_cast hlo)
  have hmono : ⌊W.lo⌋₊ ≤ ⌊W.hi⌋₊ := Nat.floor_mono hhi
  have hfl' : 1 ≤ ⌊W.hi⌋₊ := hfl.trans hmono
  refine (sum_inv_Ioc_le hfl hmono).trans ?_
  have hf : (1 : ℝ) ≤ ⌊W.lo⌋₊ := by exact_mod_cast hfl
  have h2 : W.lo / 2 ≤ (⌊W.lo⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one W.lo
    linarith
  have h3 : Real.log (W.lo / 2) ≤ Real.log ⌊W.lo⌋₊ :=
    Real.log_le_log (by positivity) h2
  have h4 : Real.log ⌊W.hi⌋₊ ≤ Real.log W.hi :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.floor_le hhi0.le)
  rw [Real.log_div hlo0.ne' (by norm_num)] at h3
  rw [Win.len, Real.log_div hhi0.ne' hlo0.ne']
  linarith

/-- The log-weighted average of a constant is at most twice the constant, once `log 2 ≤ len`. -/
theorem E_const_le (W : Win) (K : ℝ) (hK : 0 ≤ K) (hlo : 1 ≤ W.lo) (hhi : W.lo ≤ W.hi)
    (hl : Real.log 2 ≤ W.len) : W.E (fun _ => K) ≤ 2 * K := by
  have hlen : 0 < W.len := lt_of_lt_of_le (Real.log_pos one_lt_two) hl
  have hs : W.sum (fun _ => K) = K * ∑ n ∈ W.pts, (1 : ℝ) / n := by
    unfold Win.sum
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  have hsum := pts_inv_sum_le W hlo hhi
  unfold Win.E
  rw [hs, div_le_iff₀ hlen]
  nlinarith

/-- `c (log lo)^n ≤ lo^δ` for large `lo`, any `δ > 0`, `c > 0`. -/
theorem eventually_log_pow_le (n : ℕ) {δ : ℝ} (hδ : 0 < δ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ lo : ℝ in atTop, c * Real.log lo ^ n ≤ lo ^ δ := by
  have h := (isLittleO_log_rpow_rpow_atTop (n : ℝ) hδ).bound (inv_pos.mpr hc)
  filter_upwards [h, eventually_ge_atTop 1] with lo hlo hge
  have hl : 0 ≤ Real.log lo := Real.log_nonneg hge
  have hp : 0 ≤ lo ^ δ := Real.rpow_nonneg (by linarith) δ
  simp only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl n),
    abs_of_nonneg hp] at hlo
  calc c * Real.log lo ^ n ≤ c * (c⁻¹ * lo ^ δ) := mul_le_mul_of_nonneg_left hlo hc.le
    _ = lo ^ δ := by field_simp

/-- `8 x^N ≤ x^(N+3)` for `x ≥ 8`. -/
theorem eight_mul_pow_le (x : ℝ) (N : ℕ) (hx : 8 ≤ x) : 8 * x ^ N ≤ x ^ (N + 3) := by
  have h0 : 0 ≤ x ^ N := pow_nonneg (by linarith) N
  have h3 : (8 : ℝ) ≤ x ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hx 3)
  rw [pow_add]
  calc 8 * x ^ N = x ^ N * 8 := mul_comm _ _
    _ ≤ x ^ N * x ^ 3 := mul_le_mul_of_nonneg_left h3 h0

/-- Final algebra of Lemma 29(b): with `M ≥ cS/100`, `R < ηQ`, `δ = e/(3 C29 G)`, `G = (1 + 100B/cS)²`,
`e2 = e cS/(3 C29 100 B)`, `ηQ = e cS²/(3 C29 10⁴)`, the error bracket is at most `C(ε+ε') + e`. -/
theorem L29b_alg (C29 B cS e δ G e2 ηQ R M ε ε' len : ℝ)
    (hC29 : 0 < C29) (hB : 0 < B) (hc : 0 < cS) (he : 0 < e) (hM : cS / 100 ≤ M) (hMpos : 0 < M)
    (hε : 0 ≤ ε) (hε' : 0 ≤ ε') (he2 : 0 < e2) (hR : R < ηQ) (hR0 : 0 ≤ R)
    (hδ : δ = e / (3 * C29 * G)) (hG : G = (1 + 100 * B / cS) ^ 2)
    (hηQ : ηQ = e * cS ^ 2 / (3 * C29 * 10 ^ 4)) (he2d : e2 = e * cS / (3 * C29 * (100 * B)))
    (hδ0 : 0 < δ) (hlen : 0 ≤ len) :
    C29 * len / M ^ 2 * (R + δ * (M + B) ^ 2 + B * (M * (ε + ε' + e2))) ≤
      (C29 * (100 * B / cS) * (ε + ε') + e) * len := by
  have h100 : cS ≤ 100 * M := by linarith
  have hBM : B / M ≤ 100 * B / cS := by
    rw [div_le_div_iff₀ hMpos hc]
    calc B * cS ≤ B * (100 * M) := mul_le_mul_of_nonneg_left h100 hB.le
      _ = 100 * B * M := by ring
  have hG' : (M + B) ^ 2 / M ^ 2 ≤ G := by
    have hrw : (M + B) ^ 2 / M ^ 2 = (1 + B / M) ^ 2 := by field_simp
    rw [hrw, hG]
    gcongr
  have hinv : 1 / M ^ 2 ≤ 10 ^ 4 / cS ^ 2 := by
    rw [div_le_div_iff₀ (pow_pos hMpos 2) (pow_pos hc 2)]
    calc 1 * cS ^ 2 = cS ^ 2 := one_mul _
      _ ≤ (100 * M) ^ 2 := pow_le_pow_left₀ hc.le h100 2
      _ = 10 ^ 4 * M ^ 2 := by ring
  have hs0 : 0 ≤ ε + ε' + e2 := by linarith
  have hkey : C29 * len / M ^ 2 * (R + δ * (M + B) ^ 2 + B * (M * (ε + ε' + e2))) =
      C29 * len * (R / M ^ 2 + δ * ((M + B) ^ 2 / M ^ 2) + B / M * (ε + ε' + e2)) := by
    field_simp
  rw [hkey]
  have hA : R / M ^ 2 ≤ e / (3 * C29) := by
    have h1 : R / M ^ 2 ≤ ηQ * (10 ^ 4 / cS ^ 2) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul hR.le hinv (by positivity) (by linarith)
    refine h1.trans (le_of_eq ?_)
    rw [hηQ]
    field_simp
  have hB' : B / M * (ε + ε' + e2) ≤ 100 * B / cS * (ε + ε' + e2) :=
    mul_le_mul_of_nonneg_right hBM hs0
  have hD' : δ * ((M + B) ^ 2 / M ^ 2) ≤ δ * G := mul_le_mul_of_nonneg_left hG' hδ0.le
  have hinner : R / M ^ 2 + δ * ((M + B) ^ 2 / M ^ 2) + B / M * (ε + ε' + e2) ≤
      e / (3 * C29) + δ * G + 100 * B / cS * (ε + ε' + e2) := by linarith
  calc C29 * len * (R / M ^ 2 + δ * ((M + B) ^ 2 / M ^ 2) + B / M * (ε + ε' + e2))
      ≤ C29 * len * (e / (3 * C29) + δ * G + 100 * B / cS * (ε + ε' + e2)) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = (C29 * (100 * B / cS) * (ε + ε') + e) * len := by
        rw [hδ, hG, he2d]
        field_simp
        ring

/-- `r b ≤ t/2 + (t/2) r⁴ + b/(2t)` for `0 ≤ b ≤ r`, `t > 0` (AM-GM: `r ≤ (t/2) r² + 1/(2t)`, then `r³ ≤ 1 + r⁴`). -/
theorem pt_rb_le {r b t : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b) (hbr : b ≤ r) (ht : 0 < t) :
    r * b ≤ t / 2 + t / 2 * r ^ 4 + 1 / (2 * t) * b := by
  have key : r ≤ t / 2 * r ^ 2 + 1 / (2 * t) := by
    have e : t / 2 * r ^ 2 + 1 / (2 * t) - r = (t * r - 1) ^ 2 / (2 * t) := by
      field_simp
      ring
    have : 0 ≤ (t * r - 1) ^ 2 / (2 * t) := by positivity
    linarith
  have h3 : r ^ 3 ≤ 1 + r ^ 4 := by
    nlinarith [mul_nonneg (sq_nonneg (r - 1)) (show (0 : ℝ) ≤ 3 * r ^ 2 + 2 * r + 1 by positivity)]
  have h4 : r ^ 2 * b ≤ r ^ 3 := by
    calc r ^ 2 * b ≤ r ^ 2 * r := mul_le_mul_of_nonneg_left hbr (sq_nonneg r)
      _ = r ^ 3 := by ring
  calc r * b ≤ (t / 2 * r ^ 2 + 1 / (2 * t)) * b := mul_le_mul_of_nonneg_right key hb
    _ = t / 2 * (r ^ 2 * b) + 1 / (2 * t) * b := by ring
    _ ≤ t / 2 * (1 + r ^ 4) + 1 / (2 * t) * b :=
        by have := mul_le_mul_of_nonneg_left (h4.trans h3) (show (0 : ℝ) ≤ t / 2 by positivity); linarith
    _ = t / 2 + t / 2 * r ^ 4 + 1 / (2 * t) * b := by ring

/-- `bad_S(n) ≤ rc_S(n)`: the bad divisors are among the divisors in `S`. -/
theorem badCount_le_rc (S : Finset ℕ) (n : ℕ) : badCount S n ≤ rc S n := by
  unfold badCount rc
  calc ∑ s ∈ S.filter (· ∣ n), ind (F n ≠ F (n / s))
      ≤ ∑ s ∈ S.filter (· ∣ n), (1 : ℝ) := sum_le_sum fun s _ => by
        unfold ind; split_ifs <;> norm_num
    _ = _ := by simp

/-- `E_W[rc·bad] ≤ t(1 + K/2) + E_W[bad]/(2t)` when `E_W[rc⁴] ≤ K`. -/
theorem E_rb_le (W : Win) (S : Finset ℕ) {t K : ℝ} (ht : 0 < t) (hlo : 1 ≤ W.lo)
    (hhi : W.lo ≤ W.hi) (hl : Real.log 2 ≤ W.len) (h4 : W.E (fun n => rc S n ^ 4) ≤ K) :
    W.E (fun n => rc S n * badCount S n) ≤ t * (1 + K / 2) + 1 / (2 * t) * W.E (badCount S) := by
  have hw : 0 ≤ W.len := le_trans (Real.log_nonneg one_le_two) hl
  have h1 : W.E (fun n => rc S n * badCount S n) ≤
      W.E (fun n => (t / 2 + t / 2 * rc S n ^ 4) + 1 / (2 * t) * badCount S n) :=
    W.E_mono hw fun n _ => pt_rb_le (rc_nonneg S n) (Finset.sum_nonneg fun s _ => ind_nonneg _)
      (badCount_le_rc S n) ht
  have h2 : W.E (fun n => (t / 2 + t / 2 * rc S n ^ 4) + 1 / (2 * t) * badCount S n) =
      W.E (fun _ => t / 2) + t / 2 * W.E (fun n => rc S n ^ 4) + 1 / (2 * t) * W.E (badCount S) := by
    simp only [Win.E_add, Win.E_const_mul]
  have hc : W.E (fun _ => t / 2) ≤ t := by
    have := E_const_le W (t / 2) (by positivity) hlo hhi hl
    linarith
  have h5 : t / 2 * W.E (fun n => rc S n ^ 4) ≤ t / 2 * K :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  rw [h2] at h1
  linarith

/-- `E_W[(m - g)^4] ≤ 16 m⁴ + 8K` when `E_W[g⁴] ≤ K`, `log 2 ≤ len`. -/
theorem E_fourth_le (W : Win) (g : ℕ → ℝ) (m K : ℝ) (hlo : 1 ≤ W.lo) (hhi : W.lo ≤ W.hi)
    (hl : Real.log 2 ≤ W.len) (hK : W.E (fun n => g n ^ 4) ≤ K) :
    W.E (fun n => (m - g n) ^ 4) ≤ 16 * m ^ 4 + 8 * K := by
  have hw : 0 ≤ W.len := le_trans (Real.log_nonneg one_le_two) hl
  have hpt : ∀ n, (m - g n) ^ 4 ≤ (8 * m ^ 4) + 8 * g n ^ 4 := fun n => by
    nlinarith [sq_nonneg (m ^ 2 - g n ^ 2), sq_nonneg (m - g n), sq_nonneg (m ^ 2), sq_nonneg (g n ^ 2),
      sq_nonneg (m + g n), sq_nonneg (m * g n)]
  have h1 := W.E_mono hw fun n _ => hpt n
  have h2 : W.E (fun n => 8 * m ^ 4 + 8 * g n ^ 4) = 8 * W.E (fun _ => m ^ 4) + 8 * W.E (fun n => g n ^ 4) := by
    simp only [Win.E_add, Win.E_const_mul]
  have hc := E_const_le W (m ^ 4) (by positivity) hlo hhi hl
  rw [h2] at h1
  linarith

/-- The shifted fourth moment `E_W[rc(·+h)⁴]`, bounded by the window moment on `[lo, hi+h]`
(`n ↦ n+h` loses at most a factor `2` in `1/n` since `h ≤ lo`). -/
theorem E_shift4_le (W : Win) (S : Finset ℕ) {C : ℝ} (hC0 : 0 ≤ C) (h : ℕ)
    (hlo : 1 ≤ W.lo) (hhi : W.lo ≤ W.hi) (hl : 1 ≤ W.len) (hhlo : (h : ℝ) ≤ W.lo)
    (hhhi : (h : ℝ) ≤ W.hi) (hcard : (S.card : ℝ) ^ 4 ≤ W.lo)
    (hL : ∀ V : Win, 1 ≤ V.lo → V.lo ≤ V.hi →
      V.sum (fun n => rc S n ^ 4) ≤ C * V.len + (S.card : ℝ) ^ 4 / V.lo) :
    W.E (fun n => rc S (n + h) ^ 4) ≤ 2 * (2 * C + 1) := by
  have hlo0 : 0 < W.lo := by linarith
  have hhi0 : 0 < W.hi := by linarith
  set V : Win := ⟨W.lo, W.hi + h⟩ with hVdef
  have hVlo : V.lo = W.lo := rfl
  have hVhi : V.hi = W.hi + h := rfl
  -- the length grows by at most one
  have hVlen : V.len ≤ W.len + 1 := by
    have e1 : V.hi / V.lo = (V.hi / W.hi) * (W.hi / W.lo) := by
      rw [hVlo, hVhi]; field_simp
    have hA : Real.log (V.hi / V.lo) = Real.log (V.hi / W.hi) + Real.log (W.hi / W.lo) := by
      rw [e1, Real.log_mul (by rw [hVhi]; positivity) (by positivity)]
    have hB : Real.log (V.hi / W.hi) ≤ V.hi / W.hi - 1 :=
      Real.log_le_sub_one_of_pos (by rw [hVhi]; positivity)
    have hC2 : V.hi / W.hi ≤ 2 := by
      rw [div_le_iff₀ hhi0, hVhi]; linarith
    unfold Win.len
    linarith
  have hinj : Set.InjOn (fun n : ℕ => n + h) (W.pts : Set ℕ) := fun a _ b _ hab => by
    simpa using hab
  -- the sum over `W` is at most twice the sum over `V`
  have hsum : W.sum (fun n => rc S (n + h) ^ 4) ≤ 2 * V.sum (fun n => rc S n ^ 4) := by
    have step1 : ∀ n ∈ W.pts, rc S (n + h) ^ 4 / n ≤ 2 * (rc S (n + h) ^ 4 / ((n + h : ℕ) : ℝ)) := by
      intro n hn
      have hn' := Win.lo_lt_of_mem_pts hlo0.le hn
      have hnh : (h : ℝ) ≤ n := by linarith
      have hn0 : (0 : ℝ) < n := by linarith
      have hnh0 : (0 : ℝ) < ((n + h : ℕ) : ℝ) := by push_cast; linarith
      rw [mul_div_assoc', div_le_div_iff₀ hn0 hnh0]
      push_cast
      nlinarith [mul_nonneg (pow_nonneg (rc_nonneg S (n + h)) 4) (sub_nonneg.2 hnh)]
    have hsub : W.pts.image (fun n => n + h) ⊆ V.pts := by
      intro m hm
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hnlo, hnhi⟩ := (Win.mem_pts hlo0.le hhi0.le).mp hn
      refine (Win.mem_pts (by rw [hVlo]; exact hlo0.le) (by rw [hVhi]; positivity)).mpr ⟨?_, ?_⟩
      · rw [hVlo]; push_cast; linarith
      · rw [hVhi]; push_cast; linarith
    have hnn : ∀ m ∈ V.pts, ∀ _ : m ∉ W.pts.image (fun n => n + h),
        0 ≤ rc S m ^ 4 / (m : ℝ) := fun m _ _ => div_nonneg (pow_nonneg (rc_nonneg S m) 4) (Nat.cast_nonneg m)
    calc W.sum (fun n => rc S (n + h) ^ 4)
        = ∑ n ∈ W.pts, rc S (n + h) ^ 4 / (n : ℝ) := rfl
      _ ≤ ∑ n ∈ W.pts, 2 * (rc S (n + h) ^ 4 / ((n + h : ℕ) : ℝ)) := sum_le_sum step1
      _ = 2 * ∑ m ∈ W.pts.image (fun n => n + h), rc S m ^ 4 / (m : ℝ) := by
          rw [Finset.sum_image hinj, Finset.mul_sum]
      _ ≤ 2 * ∑ m ∈ V.pts, rc S m ^ 4 / (m : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub hnn) (by norm_num)
      _ = 2 * V.sum (fun n => rc S n ^ 4) := rfl
  have hV' := hL V (by rw [hVlo]; exact hlo) (by rw [hVlo, hVhi]; linarith)
  have hcard1 : (S.card : ℝ) ^ 4 / V.lo ≤ 1 := by
    rw [hVlo, div_le_one hlo0]; exact hcard
  have hlen0 : 0 < W.len := by linarith
  have hC1 : C * 1 ≤ C * W.len := mul_le_mul_of_nonneg_left hl hC0
  unfold Win.E
  rw [div_le_iff₀ hlen0]
  linarith [mul_le_mul_of_nonneg_left hVlen hC0]

/-- Lower-order pieces of Lemma 29(a): `(log lo)^N ≤ exp √(log lo)` for large `lo`. -/
theorem eventually_pow_le_exp_sqrt (N : ℕ) :
    ∀ᶠ lo : ℝ in atTop, Real.log lo ^ N ≤ Real.exp (Real.sqrt (Real.log lo)) := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop ((Nat.factorial (2 * N + 2) : ℕ) : ℝ)]
    with lo hx
  have hx0 : 0 ≤ Real.log lo := le_trans (Nat.cast_nonneg _) hx
  have hfac : (0 : ℝ) < ((Nat.factorial (2 * N + 2) : ℕ) : ℝ) := by positivity
  have h1 := Real.pow_div_factorial_le_exp (Real.sqrt (Real.log lo)) (Real.sqrt_nonneg _) (2 * N + 2)
  have h2 : Real.sqrt (Real.log lo) ^ (2 * N + 2) = Real.log lo ^ (N + 1) := by
    rw [show 2 * N + 2 = 2 * (N + 1) by ring, pow_mul, Real.sq_sqrt hx0]
  rw [h2] at h1
  have h3 : Real.log lo ^ N ≤ Real.log lo ^ (N + 1) / ((Nat.factorial (2 * N + 2) : ℕ) : ℝ) := by
    rw [le_div_iff₀ hfac, pow_succ]
    have hxN : 0 ≤ Real.log lo ^ N := pow_nonneg hx0 N
    nlinarith
  exact h3.trans h1

/-- Final algebra of Lemma 29(a): the error bracket is at most `e`. -/
theorem L29a_alg (C29 cS e m R s b len : ℝ) (hC29 : 0 < C29) (hc : 0 < cS) (he : 0 < e)
    (hm : cS ≤ m) (hm0 : 0 < m) (hlen : 0 ≤ len) (hR0 : 0 ≤ R) (hb0 : 0 ≤ b)
    (hR : R ≤ e * cS ^ 2 / (3 * C29)) (hb : b ≤ e * cS ^ 2 / (3 * C29))
    (hs : s ≤ e * m ^ 2 / (3 * C29)) :
    C29 * len / m ^ 2 * (R + s + b) ≤ e * len := by
  have hm2 : cS ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hc.le hm 2
  have hcS2 : 0 < cS ^ 2 := by positivity
  have hm2p : 0 < m ^ 2 := by positivity
  have hdiv : ∀ x : ℝ, 0 ≤ x → x / m ^ 2 ≤ x / cS ^ 2 := fun x hx =>
    div_le_div_of_nonneg_left hx hcS2 hm2
  have hR' : R / m ^ 2 ≤ e / (3 * C29) :=
    (hdiv R hR0).trans ((div_le_div_of_nonneg_right hR hcS2.le).trans (le_of_eq (by field_simp)))
  have hb' : b / m ^ 2 ≤ e / (3 * C29) :=
    (hdiv b hb0).trans ((div_le_div_of_nonneg_right hb hcS2.le).trans (le_of_eq (by field_simp)))
  have hs' : s / m ^ 2 ≤ e / (3 * C29) :=
    (div_le_div_of_nonneg_right hs hm2p.le).trans (le_of_eq (by field_simp))
  have key : C29 * len / m ^ 2 * (R + s + b) = C29 * len * (R / m ^ 2 + s / m ^ 2 + b / m ^ 2) := by
    ring
  rw [key]
  have hsum : R / m ^ 2 + s / m ^ 2 + b / m ^ 2 ≤ 3 * (e / (3 * C29)) := by linarith
  calc C29 * len * (R / m ^ 2 + s / m ^ 2 + b / m ^ 2) ≤ C29 * len * (3 * (e / (3 * C29))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = e * len := by field_simp

end E424
end

section
/-
# Section 7 of the outline: L29ab
-/

open Finset MeasureTheory Filter Topology

namespace E424

/-- `∑_{N ∈ 𝒩(W)} ∫_{|t| ≤ N/H1} |Err_N^S|²`. -/
noncomputable def errSum (W : Win) (S : Finset ℕ) : ℝ :=
  ∑ k ∈ W.dy, ∫ t in Low W.lo (2 ^ k), ‖Err S (2 ^ k) t‖ ^ 2

/-- **Lemma 29 (b)**: the macroscopic family `S3` at `lo^0.45`, `τ3 = 1/100`. Uses Lemma 27(i). -/
theorem L29b (hPropD_in : ∀ (η : ℝ), 0 < η → ∀ (C3 : ℕ) (e : ℝ), 0 < e → ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ Real.log W.lo ^ C3 → W.D h ≤ e) (hL27_in : ∀ (η cS e : ℝ), 0 < η → η ≤ 1 / 1000 → 0 < cS → 0 < e → ∃ N0 : ℝ, ∀ (β ε ε' Nε : ℝ), 0 ≤ ε → 0 ≤ ε' → Ext η β ε Nε → ∀ W : Win, W.Adm η N0 → W.len ≤ 4 * η * Real.log W.lo → β - ε' ≤ W.E F → Nε ≤ W.lo ^ (1 / 2 : ℝ) → ∀ (ρ : ℕ) (S : Finset ℕ), ρ = 53 ∨ ρ = 23 → MacroFam cS (1 / 100) (W.lo ^ (0.45 : ℝ)) ρ S → W.E (badCount S) / ms S ≤ ε + ε' + e) (η cS : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 1000) (hc : 0 < cS) : ∃ C > 0, ∀ e > 0,
    ∃ N0 : ℝ, ∀ (β ε ε' Nε : ℝ), 0 ≤ ε → 0 ≤ ε' → Ext η β ε Nε →
    ∀ W : Win, W.Adm η N0 → W.len ≤ 4 * η * Real.log W.lo → β - ε' ≤ W.E F →
    Nε ≤ W.lo ^ (1 / 2 : ℝ) →
    ∀ (ρ : ℕ) (S : Finset ℕ), ρ = 53 ∨ ρ = 23 → MacroFam cS (1 / 100) (W.lo ^ (0.45 : ℝ)) ρ S →
      errSum W S ≤ (C * (ε + ε') + e) * W.len := by
  obtain ⟨C29, hC29, N29, h29⟩ := L29
  set B : ℝ := 2 ^ 224 with hB
  have hB0 : 0 < B := by positivity
  clear_value B
  refine ⟨C29 * (100 * B / cS), by positivity, fun e he => ?_⟩
  -- tolerances: `δ` for the `sqrt(yV)` term, `e1` for `y = D` bound, `e2` for L27, `ηQ` for `1/H + lo^{-0.01}`
  set G : ℝ := (1 + 100 * B / cS) ^ 2 with hG
  have hG0 : 0 < G := by rw [hG]; positivity
  clear_value G
  set δ : ℝ := e / (3 * C29 * G) with hδ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  clear_value δ
  set e1 : ℝ := δ ^ 2 / 2 with he1
  have he10 : 0 < e1 := by rw [he1]; positivity
  clear_value e1
  set e2 : ℝ := e * cS / (3 * C29 * (100 * B)) with he2
  have he20 : 0 < e2 := by rw [he2]; positivity
  clear_value e2
  set ηQ : ℝ := e * cS ^ 2 / (3 * C29 * 10 ^ 4) with hηQ
  have hηQ0 : 0 < ηQ := by rw [hηQ]; positivity
  clear_value ηQ
  obtain ⟨N2, hN2⟩ := hPropD_in η hη (C2 * 200 + 3) e1 he10
  obtain ⟨N3, hN3⟩ := hL27_in η cS e2 hη hη1 hc he20
  -- eventual facts in `lo`
  have hQ : ∀ᶠ lo : ℝ in atTop, 1 / H1 lo < ηQ / 2 := by
    have hT : Tendsto (fun lo : ℝ => 1 / H1 lo) atTop (𝓝 0) := by
      have h1 : Tendsto (fun lo : ℝ => Real.log lo ^ (C2 * 200)) atTop atTop :=
        (tendsto_pow_atTop (by unfold C2; norm_num)).comp Real.tendsto_log_atTop
      have h2 : (fun lo : ℝ => 1 / H1 lo) = fun lo => (Real.log lo ^ (C2 * 200))⁻¹ := by
        funext lo; unfold H1 K2; rw [← pow_mul, one_div]
      rw [h2]
      exact tendsto_inv_atTop_zero.comp h1
    exact (tendsto_order.1 hT).2 _ (by positivity)
  have hR : ∀ᶠ lo : ℝ in atTop, lo ^ (-(0.01 : ℝ)) < ηQ / 2 :=
    (tendsto_order.1 (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.01))).2 _ (by positivity)
  have hH8 : ∀ᶠ lo : ℝ in atTop, 8 * H1 lo ≤ lo ^ (0.001 : ℝ) := by
    filter_upwards [eventually_log_pow_le (C2 * 200) (δ := 0.001) (by norm_num) (c := 8)
      (by norm_num)] with lo hlo
    unfold H1 K2
    rw [← pow_mul]
    exact hlo
  have hlo2 : ∀ᶠ lo : ℝ in atTop, 2 ≤ lo ^ (0.004 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.004)).eventually_ge_atTop 2
  have hz3 : ∀ᶠ lo : ℝ in atTop, 3 ≤ lo ^ (0.0045 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.0045)).eventually_ge_atTop 3
  have hlog8 : ∀ᶠ lo : ℝ in atTop, 8 ≤ Real.log lo :=
    Real.tendsto_log_atTop.eventually_ge_atTop 8
  have hηlog : ∀ᶠ lo : ℝ in atTop, 1 ≤ η * Real.log lo :=
    (Real.tendsto_log_atTop.const_mul_atTop hη).eventually_ge_atTop 1
  have hge3 : ∀ᶠ lo : ℝ in atTop, 3 ≤ lo := eventually_ge_atTop 3
  obtain ⟨N4, hN4⟩ := eventually_atTop.mp
    (hQ.and (hR.and (hH8.and (hlo2.and (hz3.and (hlog8.and (hηlog.and hge3)))))))
  refine ⟨max (max N29 N2) (max N3 N4), ?_⟩
  intro β ε ε' Nε hε hε' hext W hW hlen hβ hNε ρ S hρ hS
  have hWlo : max (max N29 N2) (max N3 N4) ≤ W.lo := hW.le_lo
  obtain ⟨hQW, hRW, hH8W, hlo2W, hz3W, hlog8W, hηlogW, hge3W⟩ :=
    hN4 W.lo (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hWlo)
  have hN29 : N29 ≤ W.lo := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hWlo
  have hW2 : W.Adm η N2 := hW.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have hW3 : W.Adm η N3 := hW.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hlo3 : 3 ≤ W.lo := hW.three_le
  have hlo1 : 1 ≤ W.lo := by linarith
  have hlo0 : 0 < W.lo := by linarith
  have hlenpos : 0 < W.len := hW.len_pos hη
  have hlen1 : 1 ≤ W.len := le_trans hηlogW hW.le_len
  have hloge : Real.log 2 ≤ W.len := le_trans (by linarith [Real.log_two_lt_d9]) hlen1
  have hlog0 : 0 ≤ Real.log W.lo := by linarith
  -- the block parameter `H = H1 lo = (log lo)^(C2 * 200)`
  set H := H1 W.lo with hHdef
  clear_value H
  have hH_eq : H = Real.log W.lo ^ (C2 * 200) := by
    rw [hHdef]; unfold H1 K2; rw [← pow_mul]
  have hHpos : 1 ≤ H := by rw [hH_eq]; exact one_le_pow₀ (by linarith)
  have hHle : H ≤ W.lo ^ (0.001 : ℝ) := by linarith [hH8W]
  -- `hi ≤ lo^1.004`, from `len ≤ 4 η log lo`
  have hhi : W.hi ≤ W.lo ^ (1.004 : ℝ) := by
    have hexp : W.hi = W.lo * Real.exp W.len := by
      rw [Win.len, Real.exp_log (div_pos hW.hi_pos hlo0)]
      field_simp
    have h1 : Real.exp W.len ≤ W.lo ^ (4 * η) := by
      rw [Real.rpow_def_of_pos hlo0]
      calc Real.exp W.len ≤ Real.exp (4 * η * Real.log W.lo) := Real.exp_le_exp.mpr hlen
        _ = Real.exp (Real.log W.lo * (4 * η)) := by ring_nf
    have h2 : W.lo * W.lo ^ (4 * η) = W.lo ^ (1 + 4 * η) := by
      rw [Real.rpow_add hlo0, Real.rpow_one]
    have h3 : W.lo ^ (1 + 4 * η) ≤ W.lo ^ (1.004 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hlo1 (by linarith)
    calc W.hi = W.lo * Real.exp W.len := hexp
      _ ≤ W.lo * W.lo ^ (4 * η) := mul_le_mul_of_nonneg_left h1 hlo0.le
      _ = W.lo ^ (1 + 4 * η) := h2
      _ ≤ W.lo ^ (1.004 : ℝ) := h3
  -- the family parameter `z = Y^(1/100)`, `Y = lo^0.45`
  set Y := W.lo ^ (0.45 : ℝ) with hY
  clear_value Y
  set z := Y ^ (1 / 100 : ℝ) with hz
  clear_value z
  have hY1 : 1 < Y := by rw [hY]; exact Real.one_lt_rpow (by linarith) (by norm_num)
  have hz_eq : z = W.lo ^ (0.0045 : ℝ) := by
    rw [hz, hY, ← Real.rpow_mul hlo0.le]; norm_num
  have hz3' : 3 ≤ z := by rw [hz_eq]; exact hz3W
  have hz224 : z ^ 224 = W.lo ^ (1.008 : ℝ) := by
    rw [hz_eq, ← Real.rpow_natCast, ← Real.rpow_mul hlo0.le]; norm_num
  have hWz : W.hi + 8 * H ≤ z ^ 224 := by
    rw [hz224]
    have h8 : 8 * H ≤ W.lo ^ (1.004 : ℝ) :=
      le_trans hH8W (Real.rpow_le_rpow_of_exponent_le hlo1 (by norm_num))
    have h5 : W.lo ^ (1.008 : ℝ) = W.lo ^ (0.004 : ℝ) * W.lo ^ (1.004 : ℝ) := by
      rw [← Real.rpow_add hlo0]; norm_num
    rw [h5]
    nlinarith [Real.rpow_nonneg hlo0.le (1.004 : ℝ)]
  -- the macroscopic family
  have hS_rough : ∀ s ∈ S, Rough z s := fun s hs => by
    rw [hz]; exact (hS.mem s hs).2.2.2.2
  have hrcAll : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ W.hi + 8 * H → rc S m ≤ B := fun m hm hmH => by
    rw [hB]; exact L14_pointwise z (by linarith) S hS_rough 224 m hm (hmH.trans hWz)
  have hfam : IsFam z S := fun s hs => by
    obtain ⟨-, -, hYs, hsY, hR⟩ := hS.mem s hs
    have hzY : z < Y := by
      have := Real.rpow_lt_rpow_of_exponent_lt hY1 (by norm_num : (1 / 100 : ℝ) < 1)
      rw [Real.rpow_one] at this
      rwa [hz]
    have hR' : Rough z s := by rw [hz]; exact hR
    have hz200 : z ^ 200 = Y ^ (2 : ℝ) := by
      rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    refine ⟨lt_of_lt_of_le hzY hYs, ?_, hR'⟩
    rw [hz200]
    exact hsY.trans (Real.rpow_le_rpow_of_exponent_le hY1.le (by norm_num))
  have hsle : ∀ s ∈ S, (s : ℝ) ≤ W.lo ^ (0.49 : ℝ) := fun s hs => by
    obtain ⟨-, -, -, hsY, -⟩ := hS.mem s hs
    have hpow : Y ^ (1 + 1 / 100 : ℝ) = W.lo ^ (0.45 * (1 + 1 / 100) : ℝ) := by
      rw [hY, ← Real.rpow_mul hlo0.le]
    refine hsY.trans ?_
    rw [hpow]
    exact Real.rpow_le_rpow_of_exponent_le hlo1 (by norm_num)
  have hmass : cS / 100 ≤ ms S := by have := hS.mass; linarith
  have hMpos : 0 < ms S := by linarith
  -- shifts stay below `hi + 8H`
  have hshift : ∀ n ∈ W.pts, ∀ h : ℕ, (h : ℝ) ≤ 8 * H →
      1 ≤ n + h ∧ ((n + h : ℕ) : ℝ) ≤ W.hi + 8 * H := by
    intro n hn h hh
    obtain ⟨hnlo, hnhi⟩ := (Win.mem_pts hlo0.le hW.hi_pos.le).mp hn
    have h1 : (1 : ℝ) ≤ n := by linarith
    have h1' : 1 ≤ n := by exact_mod_cast h1
    refine ⟨by omega, ?_⟩
    push_cast
    linarith
  have hrc_pt : ∀ n ∈ W.pts, rc S n ≤ B := fun n hn => by
    obtain ⟨hnlo, hnhi⟩ := (Win.mem_pts hlo0.le hW.hi_pos.le).mp hn
    have h1 : (1 : ℝ) ≤ n := by linarith
    have h1' : 1 ≤ n := by exact_mod_cast h1
    exact hrcAll n h1' (by linarith [show (0 : ℝ) ≤ 8 * H by linarith])
  -- fourth moments of the shifted divisor counts
  have hV : ∀ h : ℕ, (h : ℝ) ≤ 8 * H →
      W.E (fun n => (ms S - rc S (n + h)) ^ 4) ≤ 2 * (ms S + B) ^ 4 := by
    intro h hh
    refine le_trans (W.E_mono hlenpos.le (fun n hn => ?_))
      (E_const_le W _ (by positivity) hlo1 hW.lo_lt.le hloge)
    obtain ⟨hn1, hnH⟩ := hshift n hn h hh
    have hr := hrcAll (n + h) hn1 hnH
    have hr0 := rc_nonneg S (n + h)
    have h1 : |ms S - rc S (n + h)| ≤ ms S + B :=
      abs_le.mpr ⟨by linarith [ms_nonneg S], by linarith [ms_nonneg S]⟩
    calc (ms S - rc S (n + h)) ^ 4 = |ms S - rc S (n + h)| ^ 4 := (Even.pow_abs ⟨2, rfl⟩ _).symm
      _ ≤ (ms S + B) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) h1 4
  -- `D_W h ≤ e1` for `h ≤ 8H`, from Proposition D with `C3 = 200 C2 + 3`
  have hD : ∀ h : ℕ, (h : ℝ) ≤ 8 * H → W.D h ≤ e1 := by
    intro h hh
    rcases Nat.eq_zero_or_pos h with rfl | hpos
    · have : W.D 0 = 0 := by simp [Win.D, Win.E, Win.sum, ind]
      linarith
    · refine (hN2 W hW2) h hpos ?_
      calc (h : ℝ) ≤ 8 * H := hh
        _ = 8 * Real.log W.lo ^ (C2 * 200) := by rw [hH_eq]
        _ ≤ Real.log W.lo ^ (C2 * 200 + 3) := eight_mul_pow_le _ _ hlog8W
  -- the last bracket: `rc ≤ B` on the window, then Lemma 27(i) for `E(badCount)`
  have hbad0 : ∀ n : ℕ, 0 ≤ badCount S n := fun n => Finset.sum_nonneg fun s _ => ind_nonneg _
  have hb : W.E (fun n => rc S n * badCount S n) ≤ B * (ms S * (ε + ε' + e2)) := by
    have hL27 := hN3 β ε ε' Nε hε hε' hext W hW3 hlen hβ hNε ρ S hρ (by rw [← hY]; exact hS)
    have hbad : W.E (badCount S) ≤ ms S * (ε + ε' + e2) := by
      have h := (div_le_iff₀ hMpos).mp hL27
      linarith
    calc W.E (fun n => rc S n * badCount S n) ≤ W.E (fun n => B * badCount S n) :=
          W.E_mono hlenpos.le (fun n hn => mul_le_mul_of_nonneg_right (hrc_pt n hn) (hbad0 n))
      _ = B * W.E (badCount S) := by rw [Win.E_const_mul]
      _ ≤ B * (ms S * (ε + ε' + e2)) := mul_le_mul_of_nonneg_left hbad hB0.le
  have hL := h29 W hlo3 hN29 hlen1 z S hz3' hfam hsle hMpos H hHpos hHle e1
    (2 * (ms S + B) ^ 4) (B * (ms S * (ε + ε' + e2))) hD hV hb
  -- the statement's sum is the one of Lemma 29
  have hconv : errSum W S =
      ∑ k ∈ W.dy, ∫ t in (-(2 ^ k / H))..(2 ^ k / H), ‖Err S (2 ^ k) t‖ ^ 2 := by
    unfold errSum
    refine Finset.sum_congr rfl fun k _ => ?_
    have hN : 0 ≤ (2 : ℝ) ^ k / H := div_nonneg (by positivity) (by linarith)
    have hab : -((2 : ℝ) ^ k / H) ≤ (2 : ℝ) ^ k / H := by linarith
    unfold Low
    rw [← hHdef, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hsq : Real.sqrt (e1 * (2 * (ms S + B) ^ 4)) = δ * (ms S + B) ^ 2 := by
    rw [show e1 * (2 * (ms S + B) ^ 4) = (δ * (ms S + B) ^ 2) ^ 2 by rw [he1]; ring]
    exact Real.sqrt_sq (by positivity)
  rw [hconv]
  refine hL.trans ?_
  rw [hsq]
  have hR0 : 0 ≤ 1 / H + W.lo ^ (-(0.01 : ℝ)) :=
    add_nonneg (div_nonneg zero_le_one (by linarith)) (Real.rpow_nonneg hlo0.le _)
  exact L29b_alg C29 B cS e δ G e2 ηQ (1 / H + W.lo ^ (-(0.01 : ℝ))) (ms S) ε ε' W.len hC29
    hB0 hc he hmass hMpos hε hε' he20 (by linarith [hQW, hRW]) hR0 hδ hG hηQ he2 hδ0 hlenpos.le

end E424
end

section
open scoped Classical
theorem OMA.solution : OMA.R_Erdos424_erdos_424_variants_exact_density_R3_H1_R1_H3_R1_H4_R1.H4 := by
  intro hPropD_raw hL27_raw
  have hF : E424.F = fun n : ℕ => if 1 ≤ n ∧ 3 * n ∉ Erdos424.generatedSet then (1 : ℝ) else 0 :=
    funext E424.F_eq_clean
  have hPropD : ∀ (η : ℝ), 0 < η → ∀ (C3 : ℕ) (e : ℝ), 0 < e → ∃ N0 : ℝ, ∀ W : E424.Win, W.Adm η N0 →
      ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ Real.log W.lo ^ C3 → W.D h ≤ e := by
    intro η hη C3 e he
    obtain ⟨N0, hN0⟩ := hPropD_raw η hη C3 e he
    refine ⟨N0, fun W hW h hh1 hle => ?_⟩
    have hr := hN0 W.lo W.hi ⟨hW.three_le, hW.lo_lt, hW.le_lo, hW.le_len, hW.len_le⟩ h hh1 hle
    simpa only [E424.Win.D, E424.Win.E, E424.Win.sum, E424.Win.pts, E424.Win.len, E424.ind, hF] using hr
  have hL27 : ∀ (η cS e : ℝ), 0 < η → η ≤ 1 / 1000 → 0 < cS → 0 < e → ∃ N0 : ℝ,
      ∀ (β ε ε' Nε : ℝ), 0 ≤ ε → 0 ≤ ε' → E424.Ext η β ε Nε →
      ∀ W : E424.Win, W.Adm η N0 → W.len ≤ 4 * η * Real.log W.lo → β - ε' ≤ W.E E424.F → Nε ≤ W.lo ^ (1 / 2 : ℝ) →
      ∀ (ρ : ℕ) (S : Finset ℕ), ρ = 53 ∨ ρ = 23 → E424.MacroFam cS (1 / 100) (W.lo ^ (0.45 : ℝ)) ρ S →
      W.E (E424.badCount S) / E424.ms S ≤ ε + ε' + e := by
    intro η cS e hη hη1 hc he
    obtain ⟨N0, hN0⟩ := hL27_raw η cS e hη hη1 hc he
    refine ⟨N0, fun β ε ε' Nε hε hε' hext W hW hlen hβ hNε ρ S hρ hS => ?_⟩
    have hext' : ∀ a b : ℝ,
        (3 ≤ a ∧ a < b ∧ Nε ≤ a ∧ η * Real.log a ≤ Real.log (b / a) ∧ Real.log (b / a) ≤ 8 * η * Real.log a) →
        (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (if 1 ≤ n ∧ 3 * n ∉ Erdos424.generatedSet then (1 : ℝ) else 0) / n) / Real.log (b / a) ≤ β + ε := by
      intro a b hab
      have h := hext ⟨a, b⟩ ⟨hab.1, hab.2.1, hab.2.2.1, hab.2.2.2.1, hab.2.2.2.2⟩
      simpa only [E424.Win.E, E424.Win.sum, E424.Win.pts, E424.Win.len, hF] using h
    have hβ' : β - ε' ≤ (∑ n ∈ Finset.Ioc ⌊W.lo⌋₊ ⌊W.hi⌋₊, (if 1 ≤ n ∧ 3 * n ∉ Erdos424.generatedSet then (1 : ℝ) else 0) / n) / Real.log (W.hi / W.lo) := by
      simpa only [E424.Win.E, E424.Win.sum, E424.Win.pts, E424.Win.len, hF] using hβ
    have hr := hN0 β ε ε' Nε W.lo W.hi ρ S
      ⟨hε, hε', hext', ⟨hW.three_le, hW.lo_lt, hW.le_lo, hW.le_len, hW.len_le⟩, hlen, hβ', hNε, hρ,
        by have hm := hS.mass; unfold E424.ms at hm; dsimp only; linarith,
        fun s hs => by
          obtain ⟨a1, a2, a3, a4, a5⟩ := hS.mem s hs
          refine ⟨a1, a2, a3, ?_, ?_⟩
          · simpa only [show (1 : ℝ) + 1 / 100 = 1.01 by norm_num] using a4
          · simpa only [E424.Rough, show (1 : ℝ) / 100 = 0.01 by norm_num] using a5⟩
    simp only [E424.Win.E, E424.Win.sum, E424.Win.pts, E424.Win.len, E424.badCount, E424.ms, E424.ind, hF]
    convert hr
    all_goals congr!
  intro η c hη hη1 hc
  obtain ⟨C, hC, h29b⟩ := E424.L29b hPropD hL27 η c hη hη1 hc
  refine ⟨C, hC, fun e he => ?_⟩
  obtain ⟨N0, hN0⟩ := h29b e he
  refine ⟨N0, fun β ε ε' Nε lo hi ρ S hcnd => ?_⟩
  obtain ⟨hε, hε', hext, hAdm, hlen, hβ, hNε, hρ, hSmass, hSm⟩ := hcnd
  have hext' : E424.Ext η β ε Nε := fun W hW => by
    have h := hext W.lo W.hi ⟨hW.three_le, hW.lo_lt, hW.le_lo, hW.le_len, hW.len_le⟩
    simpa only [E424.Win.E, E424.Win.sum, E424.Win.pts, E424.Win.len, hF] using h
  have hβ' : β - ε' ≤ (E424.Win.mk lo hi).E E424.F := by
    simpa only [E424.Win.E, E424.Win.sum, E424.Win.pts, E424.Win.len, hF] using hβ
  have hS : E424.MacroFam c (1 / 100) (lo ^ (0.45 : ℝ)) ρ S :=
    ⟨fun s hs => by
      obtain ⟨a1, a2, a3, a4, a5⟩ := hSm s hs
      refine ⟨a1, a2, a3, ?_, ?_⟩
      · simpa only [show (1.01 : ℝ) = 1 + 1 / 100 by norm_num] using a4
      · simpa only [E424.Rough, show (0.01 : ℝ) = 1 / 100 by norm_num] using a5,
     by unfold E424.ms; dsimp only at hSmass; linarith⟩
  have hr := hN0 β ε ε' Nε hε hε' hext' ⟨lo, hi⟩ ⟨hAdm.1, hAdm.2.1, hAdm.2.2.1, hAdm.2.2.2.1, hAdm.2.2.2.2⟩
    hlen hβ' hNε ρ S hρ hS
  simp only [E424.errSum, E424.Win.dy, E424.Win.len, E424.Low, E424.H1, E424.K2, E424.C2,
    E424.Err, E424.Fp, E424.gw, E424.nit, E424.ms, hF] at hr
  convert hr
  all_goals congr!
end
