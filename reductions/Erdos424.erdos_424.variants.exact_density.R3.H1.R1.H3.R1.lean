import OMAReductions.R_Erdos424_erdos_424_variants_exact_density_R3_H1_R1
import Mathlib

/-
Adapted from Dominik Opwis, Hofstadter's set has natural density 2/3.
Source: https://github.com/Dominik-O22/erdos424-density/tree/d60a2da731ba52bc0f9f6a06926595bd75979c32/E424
Licensed under the Apache License, Version 2.0. See LICENSE and
https://www.apache.org/licenses/LICENSE-2.0

Reduction R1 of R3.H1.R1.H3 (Proposition G): combines L35, L34, and PropG from L10+L11 (H1), L30 (H2), L31+L33 (H3), and PropD_D+L29a+L29b (H4).
-/

section
/-
# Erdős 424: definitions used by the tools
-/

open Finset

namespace E424

/-- `n^{-it}` as `exp(-(t log n) i)`. -/
private noncomputable def nit (n : ℕ) (t : ℝ) : ℂ := Complex.exp (-(t * Real.log n : ℝ) * Complex.I)

/-- `e(x) = exp(2πix)`. -/
private noncomputable def ee (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

/-- Every prime factor of `n` exceeds `z`. (`0` is never rough for `z ≥ 2`, `1` always is.) -/
private def Rough (z : ℝ) (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → z < p

/-- The primes of `(u, v]` (`0 ≤ u`). -/
private noncomputable def primesIoc (u v : ℝ) : Finset ℕ := (Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime

/-- The triangle kernel `ψ_Q(u) = Q (1 - Q|u|)_+`. -/
private noncomputable def tri (Q u : ℝ) : ℝ := Q * max 0 (1 - Q * |u|)

private theorem norm_nit (n : ℕ) (t : ℝ) : ‖nit n t‖ = 1 := by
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
private def A : Set ℕ := Erdos424.generatedSet

/-- `U = {n ≥ 1 : n ≢ 1 mod 3}`. -/
private def U : Set ℕ := {n | 1 ≤ n ∧ n % 3 ≠ 1}

/-- `B = U \ A`. -/
private def B : Set ℕ := U \ A

open Classical in
/-- Real indicator of a proposition. -/
private noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0

/-- `f = 1_B`. -/
private noncomputable def f (n : ℕ) : ℝ := ind (n ∈ B)

/-- `F z = f (3 z)`. -/
private noncomputable def F (n : ℕ) : ℝ := f (3 * n)


private theorem ind_true {p : Prop} (h : p) : ind p = 1 := if_pos h
private theorem ind_false {p : Prop} (h : ¬ p) : ind p = 0 := if_neg h
private theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
private theorem ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num
private theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_true hp, ind_true (h hp)]
  · rw [ind_false hp]; exact ind_nonneg q
private theorem ind_or_le (p q : Prop) : ind (p ∨ q) ≤ ind p + ind q := by
  by_cases hp : p
  · rw [ind_true (Or.inl hp), ind_true hp]; linarith [ind_nonneg q]
  · rw [ind_false hp, zero_add]; exact ind_mono fun h => h.resolve_left hp
private theorem ind_congr {p q : Prop} (h : p ↔ q) : ind p = ind q := by rw [propext h]
private theorem f_nonneg (n : ℕ) : 0 ≤ f n := ind_nonneg _
private theorem f_le_one (n : ℕ) : f n ≤ 1 := ind_le_one _
private theorem F_nonneg (n : ℕ) : 0 ≤ F n := ind_nonneg _
private theorem F_le_one (n : ℕ) : F n ≤ 1 := ind_le_one _
private theorem f_eq_zero_or_one (n : ℕ) : f n = 0 ∨ f n = 1 := by
  by_cases h : n ∈ B
  · exact Or.inr (ind_true h)
  · exact Or.inl (ind_false h)

/- ## Windows -/

/-- A window: real endpoints, standing for the integers of `(lo, hi]`. -/
private structure Win where
  lo : ℝ
  hi : ℝ

namespace Win

/-- Logarithmic length. -/
private noncomputable def len (W : Win) : ℝ := Real.log (W.hi / W.lo)

/-- The integers of `(lo, hi]` (for `0 ≤ lo`). -/
private noncomputable def pts (W : Win) : Finset ℕ := Ioc ⌊W.lo⌋₊ ⌊W.hi⌋₊

/-- `∑_{lo < n ≤ hi} g n / n`. -/
private noncomputable def sum (W : Win) (g : ℕ → ℝ) : ℝ := ∑ n ∈ W.pts, g n / n

/-- The log-weighted average `E_W g`. -/
private noncomputable def E (W : Win) (g : ℕ → ℝ) : ℝ := W.sum g / W.len

/-- `μ_W`. -/
private noncomputable def mu (W : Win) (S : Set ℕ) : ℝ := W.E fun n => ind (n ∈ S)

/-- `W / c`. -/
private noncomputable def div (W : Win) (c : ℝ) : Win := ⟨W.lo / c, W.hi / c⟩

/-- `D_W h = μ_W {n : F (n + h) ≠ F n}`. -/
private noncomputable def D (W : Win) (h : ℕ) : ℝ := W.E fun n => ind (F (n + h) ≠ F n)

/-- The size of all boundary effects: `edge W = (log lo)^(-1/3)`. -/
private noncomputable def edge (W : Win) : ℝ := Real.log W.lo ^ (-(1/3) : ℝ)

/-- The class `𝓦(N)` of windows of ratio `η` (with `lo ≥ 3` built in). -/
private structure Adm (η N : ℝ) (W : Win) : Prop where
  three_le : 3 ≤ W.lo
  lo_lt : W.lo < W.hi
  le_lo : N ≤ W.lo
  le_len : η * Real.log W.lo ≤ W.len
  len_le : W.len ≤ 8 * η * Real.log W.lo

variable {W : Win} {g g' : ℕ → ℝ}

private theorem mem_pts (h0 : 0 ≤ W.lo) (h : 0 ≤ W.hi) {n : ℕ} :
    n ∈ W.pts ↔ W.lo < n ∧ (n : ℝ) ≤ W.hi := by
  rw [pts, mem_Ioc, Nat.le_floor_iff h, Nat.floor_lt h0]

private theorem lo_lt_of_mem_pts {n : ℕ} (h0 : 0 ≤ W.lo) (hn : n ∈ W.pts) : W.lo < n :=
  (Nat.floor_lt h0).mp (mem_Ioc.mp hn).1

private theorem sum_add : W.sum (fun n => g n + g' n) = W.sum g + W.sum g' := by
  simp only [sum, add_div, sum_add_distrib]

private theorem sum_sub : W.sum (fun n => g n - g' n) = W.sum g - W.sum g' := by
  simp only [sum, sub_div, sum_sub_distrib]

private theorem sum_const_mul (c : ℝ) : W.sum (fun n => c * g n) = c * W.sum g := by
  simp only [sum, mul_div_assoc, mul_sum]

private theorem sum_finset_sum {ι : Type*} (s : Finset ι) (G : ι → ℕ → ℝ) :
    W.sum (fun n => ∑ i ∈ s, G i n) = ∑ i ∈ s, W.sum (G i) := by
  simp only [sum, sum_div]; exact Finset.sum_comm

private theorem sum_mono (h : ∀ n ∈ W.pts, g n ≤ g' n) : W.sum g ≤ W.sum g' :=
  sum_le_sum fun n hn => div_le_div_of_nonneg_right (h n hn) (Nat.cast_nonneg n)

private theorem sum_nonneg (h : ∀ n ∈ W.pts, 0 ≤ g n) : 0 ≤ W.sum g :=
  Finset.sum_nonneg fun n hn => div_nonneg (h n hn) (Nat.cast_nonneg n)

private theorem sum_congr (h : ∀ n ∈ W.pts, g n = g' n) : W.sum g = W.sum g' :=
  Finset.sum_congr rfl fun n hn => by rw [h n hn]

private theorem abs_sum_le : |W.sum g| ≤ W.sum fun n => |g n| := by
  unfold sum
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_))
  rw [abs_div, Nat.abs_cast]

private theorem sum_concat {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    (Win.mk a b).sum g + (Win.mk b c).sum g = (Win.mk a c).sum g := by
  simp only [sum, pts]
  rw [← sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
  rw [Ioc_union_Ioc_eq_Ioc (Nat.floor_mono hab) (Nat.floor_mono hbc)]

private theorem len_concat {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    (Win.mk a b).len + (Win.mk b c).len = (Win.mk a c).len := by
  have hb := ha.trans_le hab
  have hc := hb.trans_le hbc
  simp only [len]
  rw [Real.log_div hb.ne' ha.ne', Real.log_div hc.ne' hb.ne', Real.log_div hc.ne' ha.ne']; ring

private theorem len_div {c : ℝ} (hc : c ≠ 0) : (W.div c).len = W.len := by
  simp only [len, div]; rw [div_div_div_cancel_right₀ hc]

private theorem E_add : W.E (fun n => g n + g' n) = W.E g + W.E g' := by
  simp only [E, sum_add, add_div]

private theorem E_sub : W.E (fun n => g n - g' n) = W.E g - W.E g' := by
  simp only [E, sum_sub, sub_div]

private theorem E_const_mul (c : ℝ) : W.E (fun n => c * g n) = c * W.E g := by
  simp only [E, sum_const_mul, mul_div_assoc]

private theorem E_mono (hL : 0 ≤ W.len) (h : ∀ n ∈ W.pts, g n ≤ g' n) : W.E g ≤ W.E g' :=
  div_le_div_of_nonneg_right (sum_mono h) hL

private theorem E_nonneg (hL : 0 ≤ W.len) (h : ∀ n ∈ W.pts, 0 ≤ g n) : 0 ≤ W.E g :=
  div_nonneg (sum_nonneg h) hL

private theorem sum_eq_E_mul (hL : 0 < W.len) : W.sum g = W.E g * W.len := by
  unfold E; rw [div_mul_cancel₀ _ hL.ne']

namespace Adm

variable {η N : ℝ} (h : Adm η N W)

include h
private theorem lo_pos : 0 < W.lo := by linarith [h.three_le]

private theorem one_lt_log : 1 < Real.log W.lo := by
  rw [Real.lt_log_iff_exp_lt h.lo_pos]
  linarith [h.three_le, Real.exp_one_lt_d9]

private theorem len_pos (hη : 0 < η) : 0 < W.len := by
  have := h.one_lt_log
  have := h.le_len
  nlinarith

private theorem mono {N' : ℝ} (hN : N' ≤ N) : Adm η N' W :=
  ⟨h.three_le, h.lo_lt, hN.trans h.le_lo, h.le_len, h.len_le⟩

private theorem hi_pos : 0 < W.hi := h.lo_pos.trans h.lo_lt

omit h in
/-- Dilating a window of ratio at most `tη` stays in the class as long as `log (lo / c)` keeps at least
the proportion `t / 8` of `log lo`. -/
private theorem div {t c : ℝ} (hη : 0 ≤ η) (h : Adm η N W) (ht : W.len ≤ t * η * Real.log W.lo) {N' : ℝ}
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
private noncomputable def ms (S : Finset ℕ) : ℝ := ∑ s ∈ S, 1 / (s : ℝ)

/-- `r_S n = #{s ∈ S : s ∣ n}`, as a real number. -/
private noncomputable def rc (S : Finset ℕ) (n : ℕ) : ℝ := ((S.filter (· ∣ n)).card : ℝ)

/-- A θ-family at `z` (`C0 = 200`). -/
private def IsFam (z : ℝ) (S : Finset ℕ) : Prop := ∀ s ∈ S, z < s ∧ (s : ℝ) ≤ z ^ 200 ∧ Rough z s

/-- `T` is a union of `J` θ-families ("blocks") at `z_0, z_1 ≥ z_0^200, ...`.
A single family is the case `J = 1`. -/
private def IsBlocks (J : ℕ) (T : Finset ℕ) : Prop :=
  ∃ (z : ℕ → ℝ) (S : ℕ → Finset ℕ), (∀ j < J, 3 ≤ z j ∧ IsFam (z j) (S j)) ∧
    (∀ j, j + 1 < J → z j ^ 200 ≤ z (j + 1)) ∧ T = (range J).biUnion S

/-- The macroscopic family of Lemma 10: `S ⊂ A ∩ [Y, Y^{1+τ}]`, `s ≡ ρ mod 54`, `Y^{1/100}`-rough,
of mass at least `c τ`. -/
private structure MacroFam (c τ Y : ℝ) (ρ : ℕ) (S : Finset ℕ) : Prop where
  mem : ∀ s ∈ S, s ∈ A ∧ s % 54 = ρ ∧ Y ≤ s ∧ (s : ℝ) ≤ Y ^ (1 + τ) ∧ Rough (Y ^ (1 / 100 : ℝ)) s
  mass : c * τ ≤ ms S

/-- The block of Lemma 11 at `z`. -/
private structure BlockFam (c z : ℝ) (ρ : ℕ) (S : Finset ℕ) : Prop where
  fam : IsFam z S
  mem : ∀ s ∈ S, s ∈ A ∧ s % 54 = ρ ∧ z ^ 100 ≤ s
  mass : c ≤ ms S

private theorem ms_nonneg (S : Finset ℕ) : 0 ≤ ms S := Finset.sum_nonneg fun _ _ => by positivity
private theorem rc_nonneg (S : Finset ℕ) (n : ℕ) : 0 ≤ rc S n := Nat.cast_nonneg _

private theorem rc_eq_sum (S : Finset ℕ) (n : ℕ) : rc S n = ∑ s ∈ S, if s ∣ n then (1 : ℝ) else 0 := by
  rw [rc, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]

private theorem rc_eq_sum' (S : Finset ℕ) (n : ℕ) : rc S n = ∑ s ∈ S with s ∣ n, (1 : ℝ) := by
  rw [rc, Finset.sum_const, nsmul_eq_mul, mul_one]

/- ## The exceptional sets of section 5 -/

/-- `E_s = {y ∈ U : f y ≠ f (s y - 1)}`. -/
private def Es (s : ℕ) : Set ℕ := {y | y ∈ U ∧ f y ≠ f (s * y - 1)}
private def G1 : Set ℕ := {w | w ∈ U ∧ F w ≠ f w}
private def G2 : Set ℕ := {z | F (2 * z) ≠ F z}
private def G3 : Set ℕ := {z | F (3 * z) ≠ F z}

/-- `#{s ∈ S : s ∣ n, F n ≠ F (n / s)}`. -/
private noncomputable def badCount (S : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ s ∈ S with s ∣ n, ind (F n ≠ F (n / s))

/-- `∑_{s ∣ n} |F n - F (n / s)|`; equal to `badCount` since `F` is 0/1 valued. -/
private theorem badCount_eq (S : Finset ℕ) (n : ℕ) :
    badCount S n = ∑ s ∈ S with s ∣ n, |F n - F (n / s)| := by
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases f_eq_zero_or_one (3 * n) with h | h <;>
  rcases f_eq_zero_or_one (3 * (n / s)) with h' | h' <;>
  simp [F, h, h', ind]

/- ## Dirichlet polynomials (sections 7, 8) -/

/-- Smooth dyadic partition of unity on the log scale: supported in `[1,4]`, values in `[0,1]`,
`∑_k gw (x / 2^k) = 1` for `x > 0`. -/
private noncomputable def gw (x : ℝ) : ℝ :=
  if 0 < x then Real.smoothTransition (Real.logb 2 x) - Real.smoothTransition (Real.logb 2 x - 1)
  else 0

/-- `F_N(t) = ∑ gw(n/N) F(n) n^{-1-it}`, any real `N > 0`. -/
private noncomputable def Fp (N t : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊4 * N⌋₊, ((gw (n / N) * F n / n : ℝ) : ℂ) * nit n t

/-- `Err_N^S(t) = F_N(t) - m_S^{-1} ∑_{s ∈ S} s^{-1-it} F_{N/s}(t)`. -/
private noncomputable def Err (S : Finset ℕ) (N t : ℝ) : ℂ :=
  Fp N t - ((ms S)⁻¹ : ℝ) * ∑ s ∈ S, ((1 / s : ℝ) : ℂ) * nit s t * Fp (N / s) t

/-- `𝒩(W)`: the exponents `k` with `[N/4, 16 N] ⊂ [lo, hi]`, `N = 2^k`. -/
private noncomputable def Win.dy (W : Win) : Finset ℕ :=
  (range (⌈W.hi⌉₊ + 1)).filter fun k => 4 * W.lo ≤ 2 ^ k ∧ 16 * 2 ^ k ≤ W.hi

/-- `C2 = 200000`. -/
private def C2 : ℕ := 200000

/-- `K2 = (log lo)^C2`. -/
private noncomputable def K2 (lo : ℝ) : ℝ := Real.log lo ^ C2

/-- `H1 = K2^C0`. -/
private noncomputable def H1 (lo : ℝ) : ℝ := K2 lo ^ 200

/-- `ξ = K2^{ϖ/2} = (log lo)^100` (`ϖ = 1/1000`). -/
private noncomputable def xi (lo : ℝ) : ℝ := Real.log lo ^ 100

/-- The cell polynomial `P_v(t)`, the sum over `s ∈ S` with `⌊ξ log s⌋ = v`. -/
private noncomputable def Pv (lo : ℝ) (S : Finset ℕ) (v : ℕ) (t : ℝ) : ℂ :=
  ∑ s ∈ S with ⌊xi lo * Real.log (s : ℕ)⌋₊ = v, ((1 / s : ℝ) : ℂ) * nit s t

/-- `𝒰`: some cell polynomial exceeds `K2^{-ϖ} = (log lo)^{-200}`. -/
private def Ubad (lo : ℝ) (S : Finset ℕ) : Set ℝ := {t | ∃ v, (Real.log lo ^ 200)⁻¹ < ‖Pv lo S v t‖}

/-- `Band_N = {N^0.58 ≤ |t| ≤ N / H1}`. -/
private def Band (lo N : ℝ) : Set ℝ := {t | N ^ (0.58 : ℝ) ≤ |t| ∧ |t| ≤ N / H1 lo}

/-- `|t| ≤ N / H1`. -/
private def Low (lo N : ℝ) : Set ℝ := Set.Icc (-(N / H1 lo)) (N / H1 lo)

/-- `F̄(x) = ∑_n F(n)/n ψ_Q(x - log n)`; for `Q ≥ 1` all nonzero terms have `n ≤ e^{x+1}`. -/
private noncomputable def Fb (Q x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊Real.exp (x + 1)⌋₊, F n / n * tri Q (x - Real.log n)

/-- `Q = lo^0.59`. -/
private noncomputable def Qs (lo : ℝ) : ℝ := lo ^ (0.59 : ℝ)

/-- `∫_{log lo + 3}^{log hi - 3} |F(⌊e^x⌋) - F̄(x)|² dx`, the quantity of Proposition G. -/
private noncomputable def L2err (W : Win) : ℝ :=
  ∫ x in (Real.log W.lo + 3)..(Real.log W.hi - 3), (F ⌊Real.exp x⌋₊ - Fb (Qs W.lo) x) ^ 2

end E424
end

section
open scoped Classical

namespace E424

private theorem F_eq_clean (n : ℕ) :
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

private theorem f_eq_clean (w : ℕ) :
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
private def Ext (η β ε Nε : ℝ) : Prop := ∀ W : Win, W.Adm η Nε → W.E F ≤ β + ε
end E424
end

section
/-!
# Section 2 (minimal): basic closure properties of `A = Erdos424.generatedSet`
-/

open Finset

namespace E424

private theorem sequenceSet_mono : Monotone Erdos424.sequenceSet :=
  monotone_nat_of_le_succ fun n x hx => by
    rw [Erdos424.sequenceSet]; exact Or.inl hx

private theorem two_mem : 2 ∈ A := Set.mem_iUnion.mpr ⟨0, by simp [Erdos424.sequenceSet]⟩
private theorem three_mem : 3 ∈ A := Set.mem_iUnion.mpr ⟨0, by simp [Erdos424.sequenceSet]⟩

private theorem mul_sub_one_mem_A {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) : a * b - 1 ∈ A := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hb
  refine Set.mem_iUnion.mpr ⟨max i j + 1, ?_⟩
  rw [Erdos424.sequenceSet]
  exact Or.inr ⟨a, b, sequenceSet_mono (le_max_left i j) hi,
    sequenceSet_mono (le_max_right i j) hj, hab, rfl⟩

private theorem five_mem : 5 ∈ A := by
  simpa using mul_sub_one_mem_A two_mem three_mem (by norm_num)

private theorem nine_mem : 9 ∈ A := by
  simpa using mul_sub_one_mem_A two_mem five_mem (by norm_num)

private theorem seventeen_mem : 17 ∈ A := by
  simpa using mul_sub_one_mem_A two_mem nine_mem (by norm_num)

private theorem mem_84 : 84 ∈ A := by
  simpa using mul_sub_one_mem_A five_mem seventeen_mem (by norm_num)

/-- The elements of `A` in `(u, v]`. -/
private noncomputable def AIoc (u v : ℝ) : Finset ℕ :=
  open Classical in (Ioc ⌊u⌋₊ ⌊v⌋₊).filter (· ∈ A)

/-- **Lemma 4**, `A ⊂ U`. -/
private theorem A_subset_U : A ⊆ U := by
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
private theorem L4 {s y : ℕ} (hs : s ∈ A) (hy : y ∈ U) (hne : s ≠ y) : f (s * y - 1) ≤ f y := by
  refine ind_mono fun h => ⟨hy, fun hyA => h.2 (mul_sub_one_mem_A hs hyA hne)⟩

private theorem f_eq_zero_of_not_U {n : ℕ} (h : n ∉ U) : f n = 0 := ind_false fun hB => h hB.1
private theorem f_eq_zero_of_mem_A {n : ℕ} (h : n ∈ A) : f n = 0 := ind_false fun hB => hB.2 h

/-- For `s ≡ 2 mod 3` the map `y ↦ s y - 1` preserves membership in `U` both ways. -/
private theorem mem_U_iff_of_mod {s y : ℕ} (hs : s % 3 = 2) (hy : 1 ≤ y) : s * y - 1 ∈ U ↔ y ∈ U := by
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

private theorem gw_nonneg (x : ℝ) : 0 ≤ gw x := by
  unfold gw; split_ifs
  · have := Real.smoothTransition.monotone (show Real.logb 2 x - 1 ≤ Real.logb 2 x by linarith)
    linarith
  · exact le_rfl

private theorem gw_le_one (x : ℝ) : gw x ≤ 1 := by
  unfold gw; split_ifs
  · have := Real.smoothTransition.le_one (Real.logb 2 x)
    have := Real.smoothTransition.nonneg (Real.logb 2 x - 1)
    linarith
  · exact zero_le_one

private theorem gw_eq_zero {x : ℝ} (h : x ≤ 1 ∨ 4 ≤ x) : gw x = 0 := by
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
private theorem gw_contDiff : ContDiff ℝ 3 gw := by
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
private theorem gw_sum (x : ℝ) (n : ℕ) (hx : 4 ≤ x) (hn : x ≤ 2 ^ n) : ∑ k ∈ range n, gw (x / 2 ^ k) = 1 := by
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

private theorem nit_mul (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (t : ℝ) : nit (m * n) t = nit m t * nit n t := by
  unfold nit
  rw [← Complex.exp_add]
  congr 1
  have h1 : (m : ℝ) ≠ 0 := by positivity
  have h2 : (n : ℝ) ≠ 0 := by positivity
  push_cast
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast]
  rw [← Complex.ofReal_mul, Real.log_mul h1 h2]
  push_cast; ring


private theorem continuous_nit (n : ℕ) : Continuous (nit n) := by
  unfold nit
  fun_prop

private theorem continuous_Fp (N : ℝ) : Continuous (Fp N) := by
  unfold Fp
  exact continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_nit n)

private theorem continuous_Err (S : Finset ℕ) (N : ℝ) : Continuous (Err S N) := by
  unfold Err
  refine (continuous_Fp N).sub (continuous_const.mul (continuous_finsetSum _ fun s _ => ?_))
  exact (continuous_const.mul (continuous_nit s)).mul (continuous_Fp _)

private theorem continuous_Pv (lo : ℝ) (S : Finset ℕ) (v : ℕ) : Continuous (Pv lo S v) := by
  unfold Pv
  exact continuous_finsetSum _ fun s _ => continuous_const.mul (continuous_nit s)

private theorem isOpen_Ubad (lo : ℝ) (S : Finset ℕ) : IsOpen (Ubad lo S) := by
  have : Ubad lo S = ⋃ v, {t | (Real.log lo ^ 200)⁻¹ < ‖Pv lo S v t‖} := by
    ext t; simp [Ubad]
  rw [this]
  exact isOpen_iUnion fun v => isOpen_lt continuous_const (continuous_Pv lo S v).norm

end E424
end

section
open Finset

namespace E424

private noncomputable def sS (Y : ℝ) : Finset ℕ := Ioc ⌊Y / 2⌋₊ ⌊8 * Y⌋₊

private noncomputable def errSum (W : Win) (S : Finset ℕ) : ℝ :=
  ∑ k ∈ W.dy, ∫ t in Low W.lo (2 ^ k), ‖Err S (2 ^ k) t‖ ^ 2

private theorem dy_spec {W : Win} {k : ℕ} (hk : k ∈ W.dy) : 4 * W.lo ≤ 2 ^ k ∧ 16 * (2 : ℝ) ^ k ≤ W.hi :=
  (mem_filter.mp hk).2

private theorem dy_card (W : Win) (hlo : 0 < W.lo) (hlen : 0 ≤ W.len) : (W.dy.card : ℝ) ≤ 2 * W.len := by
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

end E424
end

section
/-
# Erdős 424: helpers for tool T11 (Fourier transform of the triangle kernel).
Derivative and piecewise-integration facts for `tri`, used by `T11_fourier_tri`.
-/

open Complex MeasureTheory

namespace E424


/-- Antiderivative of `(p + q x) e^{cx}` for `c ≠ 0`. -/
private lemma hasDerivAt_linExp (p q c : ℂ) (hc : c ≠ 0) (x : ℝ) :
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

private lemma tri_eq_neg (Q x : ℝ) (hQ : 0 < Q) (hx : x ≤ 0) (hxa : -Q⁻¹ ≤ x) :
    tri Q x = Q + Q ^ 2 * x := by
  have hQx : -1 ≤ Q * x := by
    have := mul_le_mul_of_nonneg_left hxa hQ.le
    rwa [mul_neg, mul_inv_cancel₀ hQ.ne'] at this
  unfold tri
  rw [abs_of_nonpos hx, max_eq_right (by nlinarith)]
  ring

private lemma tri_eq_pos (Q x : ℝ) (hQ : 0 < Q) (hx : 0 ≤ x) (hxa : x ≤ Q⁻¹) :
    tri Q x = Q - Q ^ 2 * x := by
  have hQx : Q * x ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hxa hQ.le
    rwa [mul_inv_cancel₀ hQ.ne'] at this
  unfold tri
  rw [abs_of_nonneg hx, max_eq_right (by nlinarith)]
  ring

private lemma tri_eq_zero (Q x : ℝ) (hQ : 0 < Q) (hx : Q⁻¹ ≤ |x|) : tri Q x = 0 := by
  have : Q * |x| ≥ 1 := by
    have := mul_le_mul_of_nonneg_left hx hQ.le
    rwa [mul_inv_cancel₀ hQ.ne'] at this
  unfold tri
  rw [max_eq_left (by linarith), mul_zero]



/-- Integral over `ℝ` of a function vanishing off `[-Q⁻¹, Q⁻¹]`, split at `0`. -/
private lemma integral_split_tri {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Q : ℝ) (hQ : 0 < Q)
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

private lemma integral_poly (p q a b : ℝ) :
    ∫ x in a..b, (p + q * x) = (p * b + q * b ^ 2 / 2) - (p * a + q * a ^ 2 / 2) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => p * x + q * x ^ 2 / 2)
    (fun x _ => by
      have h := (((hasDerivAt_id x).const_mul p).add
        ((((hasDerivAt_pow 2 x)).const_mul q).div_const 2))
      refine HasDerivAt.congr_deriv h ?_
      ring)
    (by apply Continuous.intervalIntegrable; fun_prop)]

private lemma tri_continuous (Q : ℝ) : Continuous (tri Q) := by
  unfold tri
  fun_prop


/-- Algebra closing the `t ≠ 0` case of the triangle transform: the four exponential
terms collapse to `Q² (e^{ca} + e^{-ca} - 2) / c²`, which is the squared sinc. -/
private lemma tri_fourier_alg (Q t : ℝ) (hQ : 0 < Q) (ht : t ≠ 0) (c : ℂ) (hc : c = -(t : ℂ) * I) :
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
private lemma sinc_sq_le (y : ℝ) : Real.sinc y ^ 2 ≤ 2 * (1 + y ^ 2)⁻¹ := by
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
private lemma integrable_sinc_sq (Q : ℝ) (hQ : 0 < Q) :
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
private theorem T11_fourier_tri (Q t : ℝ) (hQ : 0 < Q) :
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
private theorem T11_fejer (T u : ℝ) (hT : 0 < T) :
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

private theorem T11_sinc (x : ℝ) : 0 ≤ 1 - Real.sinc (x / 2) ^ 2 ∧ 1 - Real.sinc (x / 2) ^ 2 ≤ min 1 |x| := by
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
private noncomputable def uhat (u : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ x, u x * Complex.exp (-(t * x : ℝ) * Complex.I)

private lemma norm_negexp (a : ℝ) : ‖Complex.exp (-(a : ℂ) * Complex.I)‖ = 1 := by
  rw [show -(a : ℂ) * Complex.I = ((-a : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

section
variable {u : ℝ → ℂ}

private lemma uhat_cont (hu : Continuous u) (hi : Integrable u) : Continuous (uhat u) := by
  unfold uhat
  refine continuous_of_dominated (bound := fun x => ‖u x‖) (fun t => ?_) (fun t => ?_) hi.norm ?_
  · exact (by fun_prop : Continuous fun x : ℝ =>
      u x * Complex.exp (-(t * x : ℝ) * Complex.I)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [norm_mul, norm_negexp, mul_one]
  · exact Filter.Eventually.of_forall fun x => by fun_prop

private lemma uhat_bound (t : ℝ) : ‖uhat u t‖ ≤ ∫ x, ‖u x‖ := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)))
  simp only [norm_mul, norm_negexp, mul_one]

private lemma conj_uhat (t : ℝ) :
    (starRingEnd ℂ) (uhat u t) = ∫ y, (starRingEnd ℂ) (u y) * Complex.exp ((t * y : ℝ) * Complex.I) := by
  unfold uhat
  rw [← integral_conj]
  congr 1; funext y
  rw [map_mul, ← Complex.exp_conj]
  simp


private lemma exp_mul_exp (t x y : ℝ) :
    Complex.exp (-(t * x : ℝ) * Complex.I) * Complex.exp ((t * y : ℝ) * Complex.I) =
      Complex.exp ((t * (y - x) : ℝ) * Complex.I) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma norm_posexp (a : ℝ) : ‖Complex.exp ((a : ℝ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- Inner transform of `uhat` against the Fejér weight, collapsed by `T11_fejer`. -/
private lemma inner_fejer (hu : Continuous u) (hi : Integrable u) (T y : ℝ) (hT : 0 < T) :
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
private lemma weighted_identity (hu : Continuous u) (hi : Integrable u) (T : ℝ) (hT : 0 < T) :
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

private lemma tri_nonneg (Q x : ℝ) (hQ : 0 ≤ Q) : 0 ≤ tri Q x := by
  unfold tri; positivity

private lemma tri_integral (Q : ℝ) (hQ : 0 < Q) : ∫ x, tri Q x = 1 := by
  have h := T11_fourier_tri Q 0 hQ
  simp only [zero_mul, Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one,
    zero_div, Real.sinc_zero, one_pow, Complex.ofReal_one] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

private lemma tri_support (Q x : ℝ) (hQ : 0 < Q) (hx : tri Q x ≠ 0) : |x| < Q⁻¹ := by
  by_contra h
  exact hx (tri_eq_zero Q x hQ (not_lt.mp h))

/-- Approximate identity: `∫ u x · tri_{n+1}(y - x) dx → u y`. -/
private lemma tri_conv_tendsto (hu : Continuous u) (y : ℝ) :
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

private lemma tri_integrable (Q : ℝ) (hQ : 0 < Q) : Integrable (tri Q) := by
  refine Continuous.integrable_of_hasCompactSupport (tri_continuous Q)
    (HasCompactSupport.intro (isCompact_Icc (a := -Q⁻¹) (b := Q⁻¹)) fun x hx => ?_)
  exact tri_eq_zero Q x hQ (by
    by_contra h
    exact hx (Set.mem_Icc.mpr ⟨(abs_lt.mp (not_le.mp h)).1.le, (abs_lt.mp (not_le.mp h)).2.le⟩))

/-- The autocorrelation side converges to `∫ ‖u‖²`. -/
private lemma rhs_tendsto (hu : Continuous u) (hs : HasCompactSupport u) :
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

private lemma sinc_weight_tendsto (t : ℝ) :
    Tendsto (fun n : ℕ => Real.sinc (t / (2 * ((n : ℝ) + 1))) ^ 2) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ => t / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    apply Filter.Tendsto.const_mul_atTop (by norm_num)
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have := ((Real.continuous_sinc.tendsto 0).comp h0).pow 2
  simpa using this

private lemma sinc_sq_le_one (y : ℝ) : Real.sinc y ^ 2 ≤ 1 := by
  have h1 := Real.sinc_le_one y
  have h2 := Real.neg_one_le_sinc y
  nlinarith

/-- **T11**, Plancherel for continuous compactly supported functions (via Fejér weights). -/
private theorem plancherel_core (u : ℝ → ℂ) (hu : Continuous u) (hs : HasCompactSupport u) :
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
private theorem T11_plancherel (u : ℝ → ℂ) (hu : Continuous u) (hs : HasCompactSupport u) :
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

private lemma tri_neg_arg (Q u : ℝ) : tri Q (-u) = tri Q u := by
  unfold tri; rw [abs_neg]

private lemma tri_nonneg' (Q u : ℝ) (hQ : 0 < Q) : 0 ≤ tri Q u := by
  unfold tri
  exact mul_nonneg hQ.le (le_max_left _ _)

private lemma tri_le_self (Q u : ℝ) (hQ : 0 < Q) : tri Q u ≤ Q := by
  unfold tri
  refine mul_le_of_le_one_right hQ.le (max_le zero_le_one ?_)
  nlinarith [abs_nonneg u]

/-- Outside the window `Q |u| < 1` the triangle vanishes. -/
private lemma tri_ne_zero_imp (Q u : ℝ) (hQ : 0 < Q) (h : tri Q u ≠ 0) : Q * |u| < 1 := by
  by_contra hc
  push_neg at hc
  apply h
  apply tri_eq_zero Q u hQ
  rw [inv_eq_one_div, div_le_iff₀ hQ]
  linarith

/-- Logarithm comparison: `(y - x) / y ≤ log y - log x` for `0 < x ≤ y`. -/
private lemma log_sub_ge' (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) : (y - x) / y ≤ Real.log y - Real.log x := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at *
  have e : (y - x) / y = 1 - (y / x)⁻¹ := by
    field_simp
  rw [e]
  linarith

/-- `|log m - log n| ≥ |m - n| / (16 N)` on `[N, 16 N]`. -/
private lemma abs_log_sub_ge (N m n : ℝ) (hN : 1 ≤ N) (hm : N ≤ m) (hn : N ≤ n)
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
private lemma row_sum_le (N Q : ℝ) (hN : 1 ≤ N) (hQ : 0 < Q) (s : Finset ℕ) (c : ℕ)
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
private lemma schur_bound (s : Finset ℕ) (b : ℕ → ℝ) (K : ℕ → ℕ → ℝ) (hK : ∀ m n, 0 ≤ K m n) (B : ℝ)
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


private lemma nit_mul_conj (m n : ℕ) (t : ℝ) :
    nit m t * (starRingEnd ℂ) (nit n t) =
      Complex.exp (((t * (Real.log n - Real.log m) : ℝ) : ℂ) * I) := by
  unfold nit
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- The Fejér-weighted exponential `sinc²(t/(2Q)) e^{i t u}` is integrable. -/
private lemma integrable_W_exp (Q u : ℝ) (hQ : 0 < Q) :
    Integrable (fun t : ℝ => ((Real.sinc (t / (2 * Q)) ^ 2 : ℝ) : ℂ) *
      Complex.exp (((t * u : ℝ) : ℂ) * I)) := by
  have h := Integrable.bdd_mul (f := fun t : ℝ => Complex.exp (((t * u : ℝ) : ℂ) * I))
    (g := fun t : ℝ => ((Real.sinc (t / (2 * Q)) ^ 2 : ℝ) : ℂ)) (c := 1)
    (integrable_sinc_sq Q hQ).ofReal
    (by fun_prop : Continuous fun t : ℝ => Complex.exp (((t * u : ℝ) : ℂ) * I)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => (Complex.norm_exp_ofReal_mul_I _).le)
  exact h.congr (Filter.Eventually.of_forall fun t => mul_comm _ _)

/-- **T4**, mean value of a Dirichlet polynomial supported in `[N, 16N]`. -/
private theorem T4_mean_value : ∃ C > 0, ∀ (N T : ℝ), 1 ≤ N → 0 ≤ T → ∀ (s : Finset ℕ) (a : ℕ → ℂ),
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
# Lemma 35, part 1: the triangle kernel, Riemann sums over `log n`, bounds for `F̄`
-/

open Finset MeasureTheory

namespace E424.Sm35

/- ## The triangle kernel -/

private theorem tri_nonneg {r : ℝ} (hr : 0 ≤ r) (u : ℝ) : 0 ≤ tri r u :=
  mul_nonneg hr (le_max_left _ _)

private theorem tri_le {r : ℝ} (hr : 0 ≤ r) (u : ℝ) : tri r u ≤ r := by
  unfold tri
  have : max 0 (1 - r * |u|) ≤ 1 := max_le zero_le_one (by nlinarith [abs_nonneg u])
  nlinarith

private theorem tri_eq_zero {r u : ℝ} (hr : 0 < r) (h : 1 / r ≤ |u|) : tri r u = 0 := by
  rw [div_le_iff₀ hr] at h
  unfold tri
  rw [max_eq_left (by linarith), mul_zero]

private theorem lt_of_tri_ne_zero {r u : ℝ} (hr : 0 < r) (h : tri r u ≠ 0) : |u| < 1 / r := by
  by_contra hc
  exact h (tri_eq_zero hr (not_lt.mp hc))

private theorem tri_lip {r : ℝ} (hr : 0 ≤ r) (u v : ℝ) : |tri r u - tri r v| ≤ r ^ 2 * |u - v| := by
  unfold tri
  rw [← mul_sub, abs_mul, abs_of_nonneg hr, pow_two, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hr
  have h1 : |max 0 (1 - r * |u|) - max 0 (1 - r * |v|)| ≤ |(1 - r * |u|) - (1 - r * |v|)| := by
    rw [max_comm 0, max_comm 0]; exact abs_max_sub_max_le_abs (1 - r * |u|) (1 - r * |v|) 0
  refine h1.trans ?_
  have : (1 - r * |u|) - (1 - r * |v|) = r * (|v| - |u|) := by ring
  rw [this, abs_mul, abs_of_nonneg hr, abs_sub_comm u v]
  exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le v u) hr

private theorem continuous_tri (r : ℝ) : Continuous (tri r) := by
  unfold tri; fun_prop

private theorem integral_tri {r : ℝ} (hr : 0 < r) : ∫ u, tri r u = 1 := by
  have h := T11_fourier_tri r 0 hr
  simp only [zero_mul, neg_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one, zero_div,
    Real.sinc_zero, one_pow, Complex.ofReal_one] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

/- ## Counting -/

private theorem card_le {M : ℕ} {a b : ℝ} (h : a ≤ b) :
    (((Icc 1 M).filter fun n : ℕ => a ≤ n ∧ (n : ℝ) ≤ b).card : ℝ) ≤ b - a + 1 := by
  by_cases hb : 0 ≤ b
  · have hsub : ((Icc 1 M).filter fun n : ℕ => a ≤ n ∧ (n : ℝ) ≤ b) ⊆ Icc ⌈a⌉₊ ⌊b⌋₊ := by
      intro n hn
      rw [mem_filter] at hn
      rw [mem_Icc]
      exact ⟨Nat.ceil_le.mpr hn.2.1, Nat.le_floor hn.2.2⟩
    have h1 := card_le_card hsub
    rw [Nat.card_Icc] at h1
    have h2 : ((⌊b⌋₊ + 1 - ⌈a⌉₊ : ℕ) : ℝ) ≤ b - a + 1 := by
      rcases le_total ⌈a⌉₊ (⌊b⌋₊ + 1) with h3 | h3
      · rw [Nat.cast_sub h3]
        push_cast
        have := Nat.floor_le hb
        have := Nat.le_ceil a
        linarith
      · rw [Nat.sub_eq_zero_of_le h3]; push_cast; linarith
    exact le_trans (by exact_mod_cast h1) h2
  · rw [filter_false_of_mem]
    · simp; linarith
    · rintro n _ ⟨_, h2⟩
      exact hb ((Nat.cast_nonneg n).trans h2)

/-- `e^δ ≤ 1 + δ + δ²`. -/
private theorem exp_le {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : Real.exp δ ≤ 1 + δ + δ ^ 2 := by
  have := Real.abs_exp_sub_one_sub_id_le (x := δ) (by rw [abs_of_nonneg h0]; exact h1)
  have := (abs_le.mp this).2
  linarith

/-- The `n` with `|x - log n| ≤ δ`. -/
private theorem near {x δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) {n : ℕ} (hn : 1 ≤ n) (h : |x - Real.log n| ≤ δ) :
    Real.exp x * (1 - δ) ≤ n ∧ (n : ℝ) ≤ Real.exp x * (1 + 2 * δ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [abs_le] at h
  have e : (n : ℝ) = Real.exp x * Real.exp (Real.log n - x) := by
    rw [← Real.exp_add, add_sub_cancel, Real.exp_log hn0]
  rw [e]
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos x).le
    have := Real.add_one_le_exp (Real.log n - x)
    linarith
  · refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos x).le
    calc Real.exp (Real.log n - x) ≤ Real.exp δ := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 + δ + δ ^ 2 := exp_le h0 h1
      _ ≤ 1 + 2 * δ := by nlinarith

/- ## Riemann sum -/

private theorem cell {r : ℝ} (hr : 1 ≤ r) (x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    |(∫ u in Real.log n..Real.log (n + 1 : ℕ), tri r (x - u)) - tri r (x - Real.log n) / n| ≤
      2 * r ^ 2 / (n : ℝ) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set d := Real.log (n + 1 : ℕ) - Real.log n with hd
  have hd' : d = Real.log (1 + 1 / n) := by
    rw [hd, ← Real.log_div (by positivity) hn0.ne']; push_cast; congr 1; field_simp
  have hd1 : d ≤ 1 / n := by
    rw [hd']; have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (n : ℝ) by positivity); linarith
  have hd0 : 1 / (n : ℝ) - 1 / (n : ℝ) ^ 2 ≤ d := by
    rw [hd']
    have := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + 1 / (n : ℝ) by positivity)
    refine le_trans ?_ this
    rw [← sub_nonneg]
    have : 1 - (1 + 1 / (n : ℝ))⁻¹ - (1 / n - 1 / (n : ℝ) ^ 2) = 1 / ((n : ℝ) ^ 2 * (n + 1)) := by
      field_simp; ring
    rw [this]; positivity
  have hdpos : 0 ≤ d := by
    rw [hd']; exact Real.log_nonneg (by linarith [show 0 < 1 / (n : ℝ) by positivity])
  have hle : Real.log n ≤ Real.log (n + 1 : ℕ) := by linarith
  have e1 : (∫ u in Real.log n..Real.log (n + 1 : ℕ), tri r (x - u)) - d * tri r (x - Real.log n) =
      ∫ u in Real.log n..Real.log (n + 1 : ℕ), (tri r (x - u) - tri r (x - Real.log n)) := by
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const, smul_eq_mul]
    · exact ((continuous_tri r).comp (by fun_prop)).intervalIntegrable _ _
    · exact continuous_const.intervalIntegrable _ _
  have h1 : |(∫ u in Real.log n..Real.log (n + 1 : ℕ), tri r (x - u)) - d * tri r (x - Real.log n)| ≤
      r ^ 2 * (1 / n) * (1 / n) := by
    rw [e1]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := Real.log n)
      (b := Real.log (n + 1 : ℕ)) (C := r ^ 2 * (1 / n))
      (f := fun u => tri r (x - u) - tri r (x - Real.log n)) (fun u hu => by
        rw [Set.uIoc_of_le hle] at hu
        rw [Real.norm_eq_abs]
        refine (tri_lip (by linarith) _ _).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [abs_le]
        constructor <;> linarith [hu.1, hu.2])
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_of_nonneg hdpos]; exact hd1
  have h2 : |d * tri r (x - Real.log n) - tri r (x - Real.log n) / n| ≤ r * (1 / (n : ℝ) ^ 2) := by
    have : d * tri r (x - Real.log n) - tri r (x - Real.log n) / n =
      tri r (x - Real.log n) * (d - 1 / n) := by ring
    rw [this, abs_mul, abs_of_nonneg (tri_nonneg (by linarith) _)]
    refine mul_le_mul (tri_le (by linarith) _) ?_ (abs_nonneg _) (by linarith)
    rw [abs_le]; constructor <;> [linarith; linarith [show 0 < 1 / (n : ℝ) ^ 2 by positivity]]
  have h3 := abs_sub_le (∫ u in Real.log n..Real.log (n + 1 : ℕ), tri r (x - u))
    (d * tri r (x - Real.log n)) (tri r (x - Real.log n) / n)
  refine h3.trans ((add_le_add h1 h2).trans ?_)
  have : r ^ 2 * (1 / n) * (1 / n) + r * (1 / (n : ℝ) ^ 2) = (r ^ 2 + r) / (n : ℝ) ^ 2 := by
    field_simp
  rw [this]
  gcongr
  nlinarith

/-- `∑ tri_r(x - log n) / n = 1 + O(r e^{-x})`. -/
private theorem riemann {r : ℝ} (hr : 10 ≤ r) {x : ℝ} (hx : r ≤ Real.exp x) {M : ℕ}
    (hM : Real.exp (x + 1) ≤ M) :
    |(∑ n ∈ Icc 1 M, tri r (x - Real.log n) / n) - 1| ≤ 40 * r / Real.exp x := by
  have hr0 : 0 < r := by linarith
  set X := Real.exp x with hX
  have hX0 : 0 < X := Real.exp_pos x
  have hδ : 1 / r ≤ 1 / 10 := by gcongr
  have hδ0 : 0 < 1 / r := by positivity
  have hxlog : Real.log r ≤ x := by
    rw [← Real.log_exp x]; exact Real.log_le_log hr0 hx
  have hx1 : 1 ≤ x := by
    refine le_trans ?_ hxlog
    rw [Real.le_log_iff_exp_le hr0]; linarith [Real.exp_one_lt_d9]
  have hM0 : 0 < (M : ℝ) := (Real.exp_pos _).trans_le hM
  have hMlog : x + 1 ≤ Real.log (M + 1 : ℕ) := by
    rw [Real.le_log_iff_exp_le (by positivity)]; push_cast; linarith
  -- the integral as a sum over cells
  have h1 : ∫ u in Real.log (1 : ℕ)..Real.log (M + 1 : ℕ), tri r (x - u) = 1 := by
    rw [intervalIntegral.integral_eq_integral_of_support_subset]
    · rw [integral_sub_left_eq_self (tri r) volume x, integral_tri hr0]
    · intro u hu
      have := abs_lt.mp (lt_of_tri_ne_zero hr0 hu)
      simp only [Nat.cast_one, Real.log_one, Set.mem_Ioc]
      constructor <;> linarith
  have h2 := intervalIntegral.sum_integral_adjacent_intervals_Ico (f := fun u => tri r (x - u))
    (a := fun k : ℕ => Real.log k) (μ := volume) (m := 1) (n := M + 1) (by omega)
    (fun k _ => ((continuous_tri r).comp (by fun_prop)).intervalIntegrable _ _)
  rw [h1] at h2
  have hIco : Ico 1 (M + 1) = Icc 1 M := by ext; simp
  rw [hIco] at h2
  rw [← h2, ← sum_sub_distrib]
  set S := (Icc 1 M).filter fun n : ℕ => X * (1 - 1 / r) - 1 ≤ n ∧ (n : ℝ) ≤ X * (1 + 2 * (1 / r))
    with hS
  have h3 : ∀ n ∈ Icc 1 M, |tri r (x - Real.log n) / n -
      ∫ u in Real.log n..Real.log (n + 1 : ℕ), tri r (x - u)| ≤
      if X * (1 - 1 / r) - 1 ≤ n ∧ (n : ℝ) ≤ X * (1 + 2 * (1 / r)) then 8 * r ^ 2 / X ^ 2 else 0 := by
    intro n hn
    have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    split_ifs with hc
    · rw [abs_sub_comm]
      refine (cell (by linarith) x hn1).trans ?_
      have : X / 2 ≤ n := by
        have : X * (1 / r) ≤ X * (1 / 10) := by gcongr
        nlinarith [hc.1]
      calc 2 * r ^ 2 / (n : ℝ) ^ 2 ≤ 2 * r ^ 2 / (X / 2) ^ 2 := by gcongr
        _ = 8 * r ^ 2 / X ^ 2 := by field_simp; ring
    · rw [not_and_or, not_le, not_le] at hc
      have hlog : Real.log n ≤ Real.log (n + 1 : ℕ) := Real.log_le_log hn0 (by push_cast; linarith)
      have hz : ∀ u ∈ Set.Icc (Real.log n) (Real.log (n + 1 : ℕ)), tri r (x - u) = 0 := by
        intro u hu
        by_contra hne
        have hlt := abs_lt.mp (lt_of_tri_ne_zero hr0 hne)
        rcases hc with hc | hc
        · have h4 : Real.exp u ≤ n + 1 := by
            have := Real.exp_le_exp.mpr hu.2
            rwa [Real.exp_log (by positivity), Nat.cast_add, Nat.cast_one] at this
          have h5 : X * (1 - 1 / r) ≤ Real.exp u := by
            have e : Real.exp u = X * Real.exp (u - x) := by rw [hX, ← Real.exp_add]; ring_nf
            rw [e]
            refine mul_le_mul_of_nonneg_left ?_ hX0.le
            have := Real.add_one_le_exp (u - x)
            linarith
          linarith
        · have h4 : (n : ℝ) ≤ Real.exp u := by
            have := Real.exp_le_exp.mpr hu.1
            rwa [Real.exp_log hn0] at this
          have h5 : Real.exp u ≤ X * (1 + 2 * (1 / r)) := by
            have e : Real.exp u = X * Real.exp (u - x) := by rw [hX, ← Real.exp_add]; ring_nf
            rw [e]
            refine mul_le_mul_of_nonneg_left ?_ hX0.le
            calc Real.exp (u - x) ≤ Real.exp (1 / r) := Real.exp_le_exp.mpr (by linarith)
              _ ≤ 1 + 1 / r + (1 / r) ^ 2 := exp_le hδ0.le (by linarith)
              _ ≤ _ := by nlinarith
          linarith
      rw [hz _ ⟨le_rfl, hlog⟩]
      rw [intervalIntegral.integral_congr (g := fun _ => 0) (fun u hu => by
        rw [Set.uIcc_of_le hlog] at hu; exact hz u hu)]
      simp
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h3).trans ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hcard := card_le (M := M) (a := X * (1 - 1 / r) - 1) (b := X * (1 + 2 * (1 / r))) (by
    have : 0 ≤ X * (1 / r) := by positivity
    nlinarith)
  have hXr : 1 ≤ X * (1 / r) := by rw [mul_one_div, le_div_iff₀ hr0]; linarith
  calc _ ≤ (X * (1 + 2 * (1 / r)) - (X * (1 - 1 / r) - 1) + 1) * (8 * r ^ 2 / X ^ 2) := by gcongr
    _ ≤ (5 * (X * (1 / r))) * (8 * r ^ 2 / X ^ 2) := by gcongr; nlinarith
    _ = 40 * r / X := by field_simp; ring

/- ## `F̄` -/

private theorem Fb_eq {Q x : ℝ} (hQ : 1 ≤ Q) {M : ℕ} (hM : Real.exp (x + 1) ≤ M) :
    Fb Q x = ∑ n ∈ Icc 1 M, F n / n * tri Q (x - Real.log n) := by
  unfold Fb
  refine sum_subset (Icc_subset_Icc_right (Nat.floor_le_of_le hM)) fun n hn hn' => ?_
  rw [mem_Icc] at hn hn'
  have h1 : ⌊Real.exp (x + 1)⌋₊ < n := by
    by_contra hc; exact hn' ⟨hn.1, not_lt.mp hc⟩
  have h2 := (Nat.floor_lt (Real.exp_pos _).le).mp h1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
  have h3 : x + 1 < Real.log n := (Real.lt_log_iff_exp_lt hn0).mpr h2
  rw [tri_eq_zero (by linarith), mul_zero]
  have : 1 / Q ≤ 1 := (div_le_one (by linarith)).mpr hQ
  rw [abs_sub_comm]
  exact this.trans ((by linarith : 1 ≤ Real.log n - x).trans (le_abs_self _))

private theorem Fb_nonneg {Q : ℝ} (hQ : 0 ≤ Q) (x : ℝ) : 0 ≤ Fb Q x :=
  sum_nonneg fun n _ => mul_nonneg (div_nonneg (F_nonneg n) n.cast_nonneg) (tri_nonneg hQ _)

private theorem Fb_le {Q x : ℝ} (hQ : 10 ≤ Q) (hx : Q ≤ Real.exp x) : Fb Q x ≤ 1 + 40 * Q / Real.exp x := by
  obtain ⟨M, hM⟩ := exists_nat_ge (Real.exp (x + 1))
  rw [Fb_eq (by linarith) hM]
  have h := (abs_le.mp (riemann hQ hx hM)).2
  have : ∑ n ∈ Icc 1 M, F n / n * tri Q (x - Real.log n) ≤
      ∑ n ∈ Icc 1 M, tri Q (x - Real.log n) / n := by
    refine sum_le_sum fun n _ => ?_
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ n.cast_nonneg
    have := tri_nonneg (r := Q) (by linarith) (x - Real.log n)
    nlinarith [F_le_one n]
  linarith

private theorem Fb_lip_near {Q x x' : ℝ} (hQ : 100 ≤ Q) (hx : 10 * Q ≤ Real.exp x) (hle : x ≤ x')
    (h : x' - x ≤ 1 / (2 * Q)) : |Fb Q x - Fb Q x'| ≤ 4 * Q * |x - x'| := by
  have hQ0 : 0 < Q := by linarith
  set X := Real.exp x with hX
  have hX0 : 0 < X := Real.exp_pos x
  obtain ⟨M, hM⟩ := exists_nat_ge (max (Real.exp (x + 1)) (Real.exp (x' + 1)))
  rw [Fb_eq (by linarith) ((le_max_left _ _).trans hM), Fb_eq (by linarith) ((le_max_right _ _).trans hM),
    ← sum_sub_distrib]
  set δ := 1 / Q with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 100 := by rw [hδ]; gcongr
  have hhalf : 1 / (2 * Q) = δ / 2 := by rw [hδ]; field_simp
  rw [hhalf] at h
  have h3 : ∀ n ∈ Icc 1 M, |F n / n * tri Q (x - Real.log n) - F n / n * tri Q (x' - Real.log n)| ≤
      if X * (1 - δ) ≤ n ∧ (n : ℝ) ≤ X * (1 + 3 / 2 * δ + 9 / 4 * δ ^ 2) then
        1 / (X * (1 - δ)) * (Q ^ 2 * |x - x'|) else 0 := by
    intro n hn
    have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have e : (n : ℝ) = X * Real.exp (Real.log n - x) := by
      rw [hX, ← Real.exp_add, add_sub_cancel, Real.exp_log hn0]
    split_ifs with hc
    · rw [← mul_sub, abs_mul]
      have hX1 : 0 < X * (1 - δ) := mul_pos hX0 (by linarith)
      refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
      · rw [abs_of_nonneg (div_nonneg (F_nonneg n) hn0.le)]
        calc F n / n ≤ 1 / n := by gcongr; exact F_le_one n
          _ ≤ _ := one_div_le_one_div_of_le hX1 hc.1
      · refine (tri_lip hQ0.le _ _).trans (le_of_eq ?_)
        rw [sub_sub_sub_cancel_right]
    · have hz : ∀ y, x ≤ y → y ≤ x' → tri Q (y - Real.log n) = 0 := by
        intro y hy1 hy2
        by_contra hne
        have hlt := abs_lt.mp (lt_of_tri_ne_zero hQ0 hne)
        refine hc ⟨?_, ?_⟩
        · rw [e]
          refine mul_le_mul_of_nonneg_left ?_ hX0.le
          have := Real.add_one_le_exp (Real.log n - x)
          linarith
        · rw [e]
          refine mul_le_mul_of_nonneg_left ?_ hX0.le
          calc Real.exp (Real.log n - x) ≤ Real.exp (3 / 2 * δ) := Real.exp_le_exp.mpr (by linarith)
            _ ≤ 1 + 3 / 2 * δ + (3 / 2 * δ) ^ 2 := exp_le (by positivity) (by linarith)
            _ ≤ _ := by nlinarith
      rw [hz x le_rfl hle, hz x' hle le_rfl]; simp
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h3).trans ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hcard := card_le (M := M) (a := X * (1 - δ)) (b := X * (1 + 3 / 2 * δ + 9 / 4 * δ ^ 2)) (by
    refine mul_le_mul_of_nonneg_left ?_ hX0.le
    nlinarith)
  have hX1 : 0 < 1 - δ := by linarith
  have hXr : 1 ≤ X * δ / 10 := by
    rw [hδ, mul_one_div, div_div, le_div_iff₀ (by positivity)]; linarith
  have hc2 : X * (1 + 3 / 2 * δ + 9 / 4 * δ ^ 2) - X * (1 - δ) + 1 ≤ 3 * (X * δ) := by
    have : X * δ * δ ≤ X * δ * (1 / 100) := by gcongr
    nlinarith
  calc _ ≤ 3 * (X * δ) * (1 / (X * (1 - δ)) * (Q ^ 2 * |x - x'|)) := by gcongr; linarith
    _ = 3 * δ / (1 - δ) * (Q ^ 2 * |x - x'|) := by field_simp
    _ ≤ 4 * δ * (Q ^ 2 * |x - x'|) := by
        gcongr
        rw [div_le_iff₀ hX1]; nlinarith
    _ = 4 * Q * |x - x'| := by rw [hδ]; field_simp

private theorem Fb_lip {Q x x' : ℝ} (hQ : 100 ≤ Q) (hx : 40 * Q ≤ Real.exp x) (hx' : 40 * Q ≤ Real.exp x') :
    |Fb Q x - Fb Q x'| ≤ 4 * Q * |x - x'| := by
  have hQ0 : 0 < Q := by linarith
  wlog hle : x ≤ x' generalizing x x'
  · rw [abs_sub_comm, abs_sub_comm x]; exact this hx' hx (le_of_not_ge hle)
  by_cases h : x' - x ≤ 1 / (2 * Q)
  · exact Fb_lip_near hQ (by linarith) hle h
  · have b : ∀ y, 40 * Q ≤ Real.exp y → 0 ≤ Fb Q y ∧ Fb Q y ≤ 2 := by
      intro y hy
      refine ⟨Fb_nonneg hQ0.le y, (Fb_le (by linarith) (by linarith)).trans ?_⟩
      have : 40 * Q / Real.exp y ≤ 1 := (div_le_one (Real.exp_pos y)).mpr hy
      linarith
    have h1 := b x hx
    have h2 := b x' hx'
    have h3 : |Fb Q x - Fb Q x'| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    refine h3.trans ?_
    rw [not_le] at h
    have h4 : 1 / (2 * Q) ≤ |x - x'| := by rw [abs_sub_comm]; exact h.le.trans (le_abs_self _)
    calc (2 : ℝ) = 4 * Q * (1 / (2 * Q)) := by field_simp; norm_num
      _ ≤ _ := by gcongr

/-- Bounds for `F̄` in the range of Lemma 35. -/
private theorem bounds : ∃ N0 : ℝ, ∀ lo ≥ N0, ∀ x, Real.log lo + 1 ≤ x →
    0 ≤ Fb (Qs lo) x ∧ Fb (Qs lo) x ≤ 1 + lo ^ (-(0.4 : ℝ)) ∧
    ∀ x', Real.log lo + 1 ≤ x' → |Fb (Qs lo) x - Fb (Qs lo) x'| ≤ 4 * Qs lo * |x - x'| := by
  have ev1 : ∀ᶠ lo : ℝ in Filter.atTop, 100 ≤ lo ^ (0.59 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have ev2 : ∀ᶠ lo : ℝ in Filter.atTop, 40 ≤ lo ^ (0.01 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  obtain ⟨N0, h⟩ := Filter.eventually_atTop.mp (ev1.and (ev2.and (Filter.eventually_ge_atTop 1)))
  refine ⟨N0, fun lo hlo x hx => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h lo hlo
  have hlo0 : 0 < lo := by linarith
  have hQ : 100 ≤ Qs lo := h1
  have key : 40 * Qs lo ≤ lo * lo ^ (-(0.4 : ℝ)) := by
    calc 40 * Qs lo ≤ lo ^ (0.01 : ℝ) * lo ^ (0.59 : ℝ) := by unfold Qs; gcongr
      _ = lo ^ (1 : ℝ) * lo ^ (-(0.4 : ℝ)) := by
          rw [← Real.rpow_add hlo0, ← Real.rpow_add hlo0]; norm_num
      _ = _ := by rw [Real.rpow_one]
  have hle1 : lo ^ (-(0.4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h3 (by norm_num)
  have hexp : ∀ y, Real.log lo + 1 ≤ y → lo ≤ Real.exp y := by
    intro y hy
    rw [← Real.log_le_iff_le_exp hlo0]; linarith
  have hQ' : ∀ y, Real.log lo + 1 ≤ y → 40 * Qs lo ≤ Real.exp y := by
    intro y hy
    refine key.trans (le_trans ?_ (hexp y hy))
    nlinarith
  refine ⟨Fb_nonneg (by linarith) x, ?_, fun x' hx' => Fb_lip hQ (hQ' x hx) (hQ' x' hx')⟩
  refine (Fb_le (by linarith) (by linarith [hQ' x hx])).trans ?_
  have : 40 * Qs lo / Real.exp x ≤ lo ^ (-(0.4 : ℝ)) := by
    rw [div_le_iff₀ (Real.exp_pos x)]
    refine key.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hexp x hx) (by positivity)
  linarith

end E424.Sm35
end

section
/-
# Lemma 35, part 2: the Fourier side
-/

open Finset MeasureTheory

namespace E424.Sm35

/-- Coefficients of `Fp N`. -/
private noncomputable def cf (N : ℝ) (n : ℕ) : ℝ := gw (n / N) * F n / n

/-- `∑ gw(n/N) F(n)/n ψ_r(x - log n)`. -/
private noncomputable def Sm (N r x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊4 * N⌋₊, cf N n * tri r (x - Real.log n)

private theorem cf_nonneg (N : ℝ) (n : ℕ) : 0 ≤ cf N n :=
  div_nonneg (mul_nonneg (gw_nonneg _) (F_nonneg n)) n.cast_nonneg

private theorem cf_le (N : ℝ) (n : ℕ) : cf N n ≤ 1 / n := by
  unfold cf
  refine div_le_div_of_nonneg_right ?_ n.cast_nonneg
  nlinarith [gw_nonneg (n / N), gw_le_one (n / N), F_nonneg n, F_le_one n]

private theorem cf_eq_zero {N : ℝ} (hN : 0 < N) {n : ℕ} (h : (n : ℝ) ≤ N ∨ 4 * N ≤ n) : cf N n = 0 := by
  unfold cf
  rw [gw_eq_zero, zero_mul, zero_div]
  rcases h with h | h
  · exact Or.inl ((div_le_one hN).mpr h)
  · exact Or.inr ((le_div_iff₀ hN).mpr h)

private theorem hasCompactSupport_tri {r : ℝ} (hr : 0 < r) (a : ℝ) :
    HasCompactSupport fun x => tri r (x - a) := by
  refine HasCompactSupport.intro (K := Set.Icc (a - 1 / r) (a + 1 / r)) isCompact_Icc fun x hx => ?_
  refine tri_eq_zero hr ?_
  by_contra hc
  rw [not_le, abs_lt] at hc
  exact hx ⟨by linarith, by linarith⟩

private theorem continuous_Sm (N r : ℝ) : Continuous (Sm N r) := by
  unfold Sm
  exact continuous_finsetSum _ fun n _ => continuous_const.mul ((continuous_tri r).comp (by fun_prop))

private theorem hasCompactSupport_Sm {r : ℝ} (N : ℝ) (hr : 0 < r) : HasCompactSupport (Sm N r) := by
  unfold Sm
  induction Icc 1 ⌊4 * N⌋₊ using Finset.induction_on with
  | empty => simp only [sum_empty]; exact HasCompactSupport.zero
  | insert a s ha ih =>
      simp only [sum_insert ha]
      exact ((hasCompactSupport_tri hr _).mul_left).add ih

private theorem ft_shift {r : ℝ} (hr : 0 < r) (a t : ℝ) :
    ∫ x, (tri r (x - a) : ℂ) * Complex.exp (-(t * x : ℝ) * Complex.I) =
      ((Real.sinc (t / (2 * r)) ^ 2 : ℝ) : ℂ) * Complex.exp (-(t * a : ℝ) * Complex.I) := by
  rw [← T11_fourier_tri r t hr, ← integral_mul_const]
  rw [← integral_sub_right_eq_self (fun x => (tri r x : ℂ) * Complex.exp (-(t * x : ℝ) * Complex.I) *
    Complex.exp (-(t * a : ℝ) * Complex.I)) a]
  congr 1
  funext x
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast; ring

private theorem ft_Sm {r : ℝ} (hr : 0 < r) (N t : ℝ) :
    ∫ x, (Sm N r x : ℂ) * Complex.exp (-(t * x : ℝ) * Complex.I) =
      ((Real.sinc (t / (2 * r)) ^ 2 : ℝ) : ℂ) * Fp N t := by
  have e : ∀ x, (Sm N r x : ℂ) * Complex.exp (-(t * x : ℝ) * Complex.I) =
      ∑ n ∈ Icc 1 ⌊4 * N⌋₊, (cf N n : ℂ) * ((tri r (x - Real.log n) : ℂ) *
        Complex.exp (-(t * x : ℝ) * Complex.I)) := by
    intro x
    unfold Sm
    push_cast
    rw [sum_mul]
    exact sum_congr rfl fun n _ => by ring
  simp_rw [e]
  rw [integral_finsetSum]
  · unfold Fp
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [integral_const_mul, ft_shift hr]
    unfold nit cf
    ring
  · intro n _
    refine Integrable.const_mul ?_ _
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · refine Continuous.mul ?_ (by fun_prop)
      exact Complex.continuous_ofReal.comp ((continuous_tri r).comp (by fun_prop))
    · exact ((hasCompactSupport_tri hr _).comp_left (g := fun y : ℝ => (y : ℂ)) (by simp)).mul_right

/-- Plancherel for the difference of two smoothings. -/
private theorem plancherel_Sm {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (N : ℝ) :
    ∫ t, (Real.sinc (t / (2 * r)) ^ 2 - Real.sinc (t / (2 * s)) ^ 2) ^ 2 * ‖Fp N t‖ ^ 2 =
      2 * Real.pi * ∫ x, (Sm N r x - Sm N s x) ^ 2 := by
  have hc : ∀ q, Continuous fun x => (Sm N q x : ℂ) := fun q =>
    Complex.continuous_ofReal.comp (continuous_Sm N q)
  have hcs : ∀ q, 0 < q → HasCompactSupport fun x => (Sm N q x : ℂ) := fun q hq =>
    (hasCompactSupport_Sm N hq).comp_left (g := fun y : ℝ => (y : ℂ)) (by simp)
  have h := T11_plancherel (fun x => (Sm N r x : ℂ) - (Sm N s x : ℂ)) ((hc r).sub (hc s))
    ((hcs r hr).sub (hcs s hs))
  have e1 : ∀ x, ‖(Sm N r x : ℂ) - (Sm N s x : ℂ)‖ ^ 2 = (Sm N r x - Sm N s x) ^ 2 := by
    intro x
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have e2 : ∀ t : ℝ, ∫ x, ((Sm N r x : ℂ) - (Sm N s x : ℂ)) * Complex.exp (-(t * x : ℝ) * Complex.I) =
      ((Real.sinc (t / (2 * r)) ^ 2 - Real.sinc (t / (2 * s)) ^ 2 : ℝ) : ℂ) * Fp N t := by
    intro t
    simp_rw [sub_mul]
    rw [integral_sub, ft_Sm hr, ft_Sm hs]
    · push_cast; ring
    · exact ((hc r).mul (by fun_prop)).integrable_of_hasCompactSupport (hcs r hr).mul_right
    · exact ((hc s).mul (by fun_prop)).integrable_of_hasCompactSupport (hcs s hs).mul_right
  simp_rw [e1, e2, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  exact h

/-- T4 for `Fp N`. -/
private theorem mean_Fp : ∃ K > 0, ∀ N T : ℝ, 1 ≤ N → 0 ≤ T →
    ∫ t in Set.Icc (-T) T, ‖Fp N t‖ ^ 2 ≤ K * ((T + N) / N) := by
  obtain ⟨C, hC, h⟩ := T4_mean_value
  refine ⟨4 * C, by positivity, fun N T hN hT => ?_⟩
  have hN0 : 0 < N := by linarith
  set s := (Icc 1 ⌊4 * N⌋₊).filter fun n : ℕ => N ≤ n ∧ (n : ℝ) ≤ 4 * N with hs
  have e : ∀ t, Fp N t = ∑ n ∈ s, (cf N n : ℂ) * nit n t := by
    intro t
    unfold Fp
    symm
    refine sum_subset (filter_subset _ _) fun n hn hn' => ?_
    have : cf N n = 0 := by
      refine cf_eq_zero hN0 ?_
      by_contra hc
      rw [not_or, not_le, not_le] at hc
      exact hn' (mem_filter.mpr ⟨hn, hc.1.le, hc.2.le⟩)
    rw [this]; simp
  have h1 := h N T hN hT s (fun n => (cf N n : ℂ)) (fun n hn => by
    have := (mem_filter.mp hn).2
    exact ⟨this.1, by linarith⟩)
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc] at h1
  simp_rw [e]
  refine h1.trans ?_
  have h2 : ∑ n ∈ s, ‖(cf N n : ℂ)‖ ^ 2 ≤ 4 * N * (1 / N ^ 2) := by
    have : ∀ n ∈ s, ‖(cf N n : ℂ)‖ ^ 2 ≤ 1 / N ^ 2 := by
      intro n hn
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, one_div, ← inv_pow]
      refine pow_le_pow_left₀ (cf_nonneg N n) ((cf_le N n).trans ?_) 2
      rw [← one_div]
      exact one_div_le_one_div_of_le hN0 (mem_filter.mp hn).2.1
    refine (sum_le_sum this).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := card_le (M := ⌊4 * N⌋₊) (a := N) (b := 4 * N) (by linarith)
    linarith
  calc _ ≤ C * (T + N) * (4 * N * (1 / N ^ 2)) := by gcongr
    _ = _ := by field_simp

/-- From bounds on `[-R, R]` to a bound on `ℝ`. -/
private theorem integral_le_of_forall {f : ℝ → ℝ} {T B : ℝ} (hT : 0 < T) (hB : 0 ≤ B)
    (h : ∀ J : ℕ, ∫ t in Set.Icc (-(2 ^ J * T)) (2 ^ J * T), f t ≤ B) : ∫ t, f t ≤ B := by
  by_cases hf : Integrable f
  · have ht : Filter.Tendsto (fun J : ℕ => 2 ^ J * T) Filter.atTop Filter.atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const hT
    have := intervalIntegral_tendsto_integral hf (Filter.tendsto_neg_atTop_atBot.comp ht) ht
    refine le_of_tendsto' this fun J => ?_
    have hJ : -(2 ^ J * T) ≤ 2 ^ J * T := by
      have : 0 < 2 ^ J * T := by positivity
      linarith
    change ∫ t in (-(2 ^ J * T))..(2 ^ J * T), f t ≤ B
    rw [intervalIntegral.integral_of_le hJ, ← integral_Icc_eq_integral_Ioc]
    exact h J
  · rw [integral_undef hf]; exact hB

private theorem sinc_sq_le {t r : ℝ} (ht : t ≠ 0) (hr : 0 < r) :
    Real.sinc (t / (2 * r)) ^ 2 ≤ 4 * (r / |t|) ^ 2 := by
  have h0 : t / (2 * r) ≠ 0 := div_ne_zero ht (by positivity)
  rw [Real.sinc_of_ne_zero h0, div_pow (Real.sin _), div_pow r]
  have h1 : 0 < |t| := abs_pos.mpr ht
  have h2 : (t / (2 * r)) ^ 2 = |t| ^ 2 / (4 * r ^ 2) := by rw [div_pow, sq_abs]; ring
  rw [h2]
  calc Real.sin (t / (2 * r)) ^ 2 / (|t| ^ 2 / (4 * r ^ 2)) ≤ 1 / (|t| ^ 2 / (4 * r ^ 2)) := by
        gcongr; exact Real.sin_sq_le_one _
    _ = _ := by field_simp

private theorem dyadic {T y : ℝ} (h : T < y) : ∀ J : ℕ, y ≤ 2 ^ J * T →
    ∃ j < J, 2 ^ j * T < y ∧ y ≤ 2 ^ (j + 1) * T := by
  intro J
  induction J with
  | zero => intro hy; simp at hy; linarith
  | succ J ih =>
      intro hy
      by_cases hc : y ≤ 2 ^ J * T
      · obtain ⟨j, hj, h1⟩ := ih hc; exact ⟨j, by omega, h1⟩
      · exact ⟨J, by omega, not_le.mp hc, hy⟩

/-- The three ranges of `t`. -/
private theorem weight_bound : ∃ K > 0, ∀ N T1 T0 q Q : ℝ, 1 ≤ N → 0 ≤ T1 → T1 ≤ N → 0 < T0 → T0 ≤ N →
    0 < Q → Q ≤ q →
    ∫ t, (Real.sinc (t / (2 * q)) ^ 2 - Real.sinc (t / (2 * Q)) ^ 2) ^ 2 * ‖Fp N t‖ ^ 2 ≤
      K * ((T1 / Q) ^ 2 + (q / T0) ^ 4) + ∫ t in {t : ℝ | T1 ≤ |t| ∧ |t| ≤ T0}, ‖Fp N t‖ ^ 2 := by
  obtain ⟨K, hK, hm⟩ := mean_Fp
  refine ⟨2 * K + 16 * K * 8, by positivity, fun N T1 T0 q Q hN hT1 hT1N hT0 hT0N hQ hQq => ?_⟩
  have hq : 0 < q := hQ.trans_le hQq
  have hN0 : 0 < N := by linarith
  set G : ℝ → ℝ := fun t => ‖Fp N t‖ ^ 2 with hG
  have hGc : Continuous G := ((continuous_Fp N).norm).pow 2
  have hG0 : ∀ t, 0 ≤ G t := fun t => by positivity
  set w : ℝ → ℝ := fun t => Real.sinc (t / (2 * q)) ^ 2 - Real.sinc (t / (2 * Q)) ^ 2 with hw
  have hsc : ∀ r t : ℝ, 0 ≤ 1 - Real.sinc (t / (2 * r)) ^ 2 ∧
      1 - Real.sinc (t / (2 * r)) ^ 2 ≤ min 1 |t / r| := by
    intro r t
    have := T11_sinc (t / r)
    rwa [div_div, mul_comm r 2] at this
  have hw1 : ∀ t, w t ^ 2 ≤ 1 := by
    intro t
    have a := hsc q t
    have b := hsc Q t
    have a' := sq_nonneg (Real.sinc (t / (2 * q)))
    have b' := sq_nonneg (Real.sinc (t / (2 * Q)))
    rw [sq_le_one_iff_abs_le_one, abs_le]
    constructor <;> simp only [hw] <;> linarith
  have hwlow : ∀ t, |t| ≤ T1 → w t ^ 2 ≤ (T1 / Q) ^ 2 := by
    intro t ht
    have a := hsc q t
    have b := hsc Q t
    have hd : ∀ r, Q ≤ r → min 1 |t / r| ≤ T1 / Q := by
      intro r hr
      refine (min_le_right _ _).trans ?_
      rw [abs_div, abs_of_pos (hQ.trans_le hr)]
      gcongr
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [abs_le]
    have := hd q hQq
    have := hd Q le_rfl
    constructor <;> simp only [hw] <;> linarith
  have hwhigh : ∀ t, t ≠ 0 → w t ^ 2 ≤ 16 * (q / |t|) ^ 4 := by
    intro t ht
    have a := sinc_sq_le ht hq
    have b := sinc_sq_le ht hQ
    have a' := sq_nonneg (Real.sinc (t / (2 * q)))
    have b' := sq_nonneg (Real.sinc (t / (2 * Q)))
    have c : 4 * (Q / |t|) ^ 2 ≤ 4 * (q / |t|) ^ 2 := by gcongr
    have e : 16 * (q / |t|) ^ 4 = (4 * (q / |t|) ^ 2) ^ 2 := by ring
    rw [e, ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [abs_le]
    constructor <;> simp only [hw] <;> linarith
  set Bd : Set ℝ := {t : ℝ | T1 ≤ |t| ∧ |t| ≤ T0} with hBd
  have hBdc : IsCompact Bd := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le continuous_const continuous_abs).inter
        (isClosed_le continuous_abs continuous_const)
    · exact (Metric.isBounded_Icc (-T0) T0).subset fun t ht => abs_le.mp ht.2
  have hind : ∀ S : Set ℝ, IsCompact S → Integrable (S.indicator G) := fun S hS =>
    (integrable_indicator_iff hS.measurableSet).mpr (hGc.continuousOn.integrableOn_compact hS)
  set Ij : ℕ → Set ℝ := fun j => Set.Icc (-(2 ^ (j + 1) * T0)) (2 ^ (j + 1) * T0) with hIj
  have hint0 : 0 ≤ ∫ t in Bd, G t := integral_nonneg fun t => hG0 t
  refine integral_le_of_forall (T := T0) hT0 (by positivity) fun J => ?_
  set H : ℝ → ℝ := fun t => (T1 / Q) ^ 2 * (Set.Icc (-T1) T1).indicator G t + Bd.indicator G t +
    ∑ j ∈ range J, 16 * (q / T0) ^ 4 * (1 / 16) ^ j * (Ij j).indicator G t with hH
  have hHi : Integrable H := by
    refine (((hind _ isCompact_Icc).const_mul _).add (hind _ hBdc)).add ?_
    exact integrable_finsetSum _ fun j _ => (hind _ isCompact_Icc).const_mul _
  have hi0 : ∀ (S : Set ℝ) t, 0 ≤ S.indicator G t := fun S t => Set.indicator_nonneg (fun t _ => hG0 t) t
  have hH0 : ∀ t, 0 ≤ H t := by
    intro t
    refine add_nonneg (add_nonneg (mul_nonneg (by positivity) (hi0 _ _)) (hi0 _ _)) ?_
    exact sum_nonneg fun j _ => mul_nonneg (by positivity) (hi0 _ _)
  have hpt : ∀ t ∈ Set.Icc (-(2 ^ J * T0)) (2 ^ J * T0), w t ^ 2 * G t ≤ H t := by
    intro t ht
    have ht' : |t| ≤ 2 ^ J * T0 := abs_le.mpr ht
    have p1 : 0 ≤ (T1 / Q) ^ 2 * (Set.Icc (-T1) T1).indicator G t := mul_nonneg (by positivity) (hi0 _ _)
    have p2 := hi0 Bd t
    have p3 : ∀ j ∈ range J, 0 ≤ 16 * (q / T0) ^ 4 * (1 / 16) ^ j * (Ij j).indicator G t :=
      fun j _ => mul_nonneg (by positivity) (hi0 _ _)
    by_cases c1 : |t| ≤ T1
    · have : (Set.Icc (-T1) T1).indicator G t = G t := Set.indicator_of_mem (show t ∈ Set.Icc (-T1) T1 from abs_le.mp c1) G
      have h1 : w t ^ 2 * G t ≤ (T1 / Q) ^ 2 * (Set.Icc (-T1) T1).indicator G t := by
        rw [this]; exact mul_le_mul_of_nonneg_right (hwlow t c1) (hG0 t)
      have := sum_nonneg p3
      simp only [hH]; linarith
    rw [not_le] at c1
    by_cases c2 : |t| ≤ T0
    · have : Bd.indicator G t = G t := Set.indicator_of_mem (show t ∈ Bd from ⟨c1.le, c2⟩) G
      have h1 : w t ^ 2 * G t ≤ Bd.indicator G t := by
        rw [this]; have := hG0 t; have := hw1 t; nlinarith
      have := sum_nonneg p3
      simp only [hH]; linarith
    rw [not_le] at c2
    obtain ⟨j, hj, h1, h2⟩ := dyadic c2 J ht'
    have h3 := single_le_sum p3 (mem_range.mpr hj)
    have : (Ij j).indicator G t = G t := Set.indicator_of_mem (show t ∈ Ij j from abs_le.mp h2) G
    rw [this] at h3
    have hne : t ≠ 0 := by
      rintro rfl; rw [abs_zero] at c2; linarith
    have h4 : w t ^ 2 ≤ 16 * (q / T0) ^ 4 * (1 / 16) ^ j := by
      refine (hwhigh t hne).trans ?_
      have : (q / |t|) ^ 4 ≤ (q / (2 ^ j * T0)) ^ 4 := by gcongr
      calc 16 * (q / |t|) ^ 4 ≤ 16 * (q / (2 ^ j * T0)) ^ 4 := by gcongr
        _ = 16 * (q / T0) ^ 4 * (1 / 16) ^ j := by
          have e16 : (16 : ℝ) ^ j = (2 ^ j) ^ 4 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [div_pow 1, one_pow, e16]; field_simp
    have h5 : w t ^ 2 * G t ≤ 16 * (q / T0) ^ 4 * (1 / 16) ^ j * G t :=
      mul_le_mul_of_nonneg_right h4 (hG0 t)
    simp only [hH]; linarith
  have hfin : ∫ t in Set.Icc (-(2 ^ J * T0)) (2 ^ J * T0), w t ^ 2 * G t ≤ ∫ t, H t := by
    have hwc : Continuous fun t => w t ^ 2 * G t := by
      have : Continuous Real.sinc := Real.continuous_sinc
      simp only [hw]; fun_prop
    refine (setIntegral_mono_on (hwc.continuousOn.integrableOn_compact isCompact_Icc) hHi.integrableOn
      measurableSet_Icc hpt).trans ?_
    exact setIntegral_le_integral hHi (Filter.Eventually.of_forall hH0)
  refine hfin.trans ?_
  have hH_int : ∫ t, H t = (T1 / Q) ^ 2 * (∫ t in Set.Icc (-T1) T1, G t) + (∫ t in Bd, G t) +
      ∑ j ∈ range J, 16 * (q / T0) ^ 4 * (1 / 16) ^ j * ∫ t in Ij j, G t := by
    simp only [hH]
    rw [integral_add, integral_add, integral_const_mul, integral_indicator measurableSet_Icc,
      integral_indicator hBdc.measurableSet, integral_finsetSum]
    · congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, integral_indicator measurableSet_Icc]
    · exact fun j _ => (hind _ isCompact_Icc).const_mul _
    · exact (hind _ isCompact_Icc).const_mul _
    · exact hind _ hBdc
    · exact ((hind _ isCompact_Icc).const_mul _).add (hind _ hBdc)
    · exact integrable_finsetSum _ fun j _ => (hind _ isCompact_Icc).const_mul _
  rw [hH_int]
  have b1 : ∫ t in Set.Icc (-T1) T1, G t ≤ 2 * K := by
    refine (hm N T1 hN hT1).trans ?_
    have : (T1 + N) / N ≤ 2 := by rw [div_le_iff₀ hN0]; linarith
    nlinarith
  have b2 : ∀ j, ∫ t in Ij j, G t ≤ K * (4 * 2 ^ j) := by
    intro j
    refine (hm N (2 ^ (j + 1) * T0) hN (by positivity)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    rw [div_le_iff₀ hN0, pow_succ]
    have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h1 : 2 ^ j * T0 ≤ 2 ^ j * N := by gcongr
    nlinarith
  have b3 : ∑ j ∈ range J, 16 * (q / T0) ^ 4 * (1 / 16) ^ j * (∫ t in Ij j, G t) ≤
      16 * K * 8 * (q / T0) ^ 4 := by
    have : ∀ j ∈ range J, 16 * (q / T0) ^ 4 * (1 / 16) ^ j * (∫ t in Ij j, G t) ≤
        64 * K * (q / T0) ^ 4 * (1 / 8) ^ j := by
      intro j _
      calc _ ≤ 16 * (q / T0) ^ 4 * (1 / 16) ^ j * (K * (4 * 2 ^ j)) := by gcongr; exact b2 j
        _ = 64 * K * (q / T0) ^ 4 * ((1 / 16) ^ j * 2 ^ j) := by ring
        _ = _ := by rw [← mul_pow]; norm_num
    refine (sum_le_sum this).trans ?_
    rw [← mul_sum]
    have hg : ∑ j ∈ range J, (1 / 8 : ℝ) ^ j ≤ 2 := by
      have := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)).sum_le_tsum
        (range J) (fun j _ => by positivity)
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at this
      refine this.trans (by norm_num)
    calc _ ≤ 64 * K * (q / T0) ^ 4 * 2 := by gcongr
      _ = _ := by ring
  have b4 : (T1 / Q) ^ 2 * (∫ t in Set.Icc (-T1) T1, G t) ≤ (T1 / Q) ^ 2 * (2 * K) := by gcongr
  have b5 : 0 ≤ 2 * K * (q / T0) ^ 4 := by positivity
  have b6 : 0 ≤ 16 * K * 8 * (T1 / Q) ^ 2 := by positivity
  nlinarith

end E424.Sm35
end

section
/-
# Lemma 35, part 3: pointwise comparison of the fine smoothing with `F`, and shift sums
-/

open Finset MeasureTheory

namespace E424.Sm35

private theorem gw_lip : ∃ C > 0, ∀ x y : ℝ, |gw x - gw y| ≤ C * |x - y| := by
  have hs : HasCompactSupport gw := by
    refine HasCompactSupport.intro (K := Set.Icc 1 4) isCompact_Icc fun x hx => gw_eq_zero ?_
    by_contra hc
    rw [not_or, not_le, not_le] at hc
    exact hx ⟨hc.1.le, hc.2.le⟩
  obtain ⟨C, hC⟩ := gw_contDiff.lipschitzWith_of_hasCompactSupport hs (by norm_num)
  refine ⟨C + 1, by positivity, fun x y => ?_⟩
  have := hC.dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq] at this
  nlinarith [abs_nonneg (x - y)]

/-- `∑_{1 ≤ h ≤ M} (|F(m+h) - F m| + |F(m-h) - F m|)`. -/
private noncomputable def Kf (M m : ℕ) : ℝ := ∑ h ∈ Icc 1 M, (|F (m + h) - F m| + |F (m - h) - F m|)

private theorem Kf_nonneg (M m : ℕ) : 0 ≤ Kf M m := sum_nonneg fun _ _ => by positivity

private theorem abs_F_sub_le (a b : ℕ) : |F a - F b| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [F_nonneg a, F_nonneg b, F_le_one a, F_le_one b]

private theorem Kf_le (M m : ℕ) : Kf M m ≤ 2 * M := by
  unfold Kf
  refine (sum_le_sum (g := fun _ => (2 : ℝ)) fun h _ => ?_).trans ?_
  · linarith [abs_F_sub_le (m + h) m, abs_F_sub_le (m - h) m]
  · rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp; linarith

private theorem sum_le_Kf (M m : ℕ) (s : Finset ℕ) (hs : ∀ n ∈ s, n ≤ m + M ∧ m ≤ n + M) :
    ∑ n ∈ s, |F n - F m| ≤ Kf M m := by
  have h1 : ∀ n ∈ s, |F n - F m| ≤ ∑ h ∈ Icc 1 M, ((if n = m + h then |F (m + h) - F m| else 0) +
      if n = m - h then |F (m - h) - F m| else 0) := by
    intro n hn
    obtain ⟨ha, hb⟩ := hs n hn
    have hnn : ∀ h ∈ Icc 1 M, 0 ≤ (if n = m + h then |F (m + h) - F m| else 0) +
        if n = m - h then |F (m - h) - F m| else 0 := by
      intro h _
      split_ifs <;> positivity
    rcases lt_trichotomy n m with hlt | heq | hgt
    · have h3 := single_le_sum hnn (mem_Icc.mpr ⟨(by omega : 1 ≤ m - n), (by omega : m - n ≤ M)⟩)
      refine le_trans ?_ h3
      rw [if_pos (by omega : n = m - (m - n)), ← (by omega : n = m - (m - n))]
      have : 0 ≤ if n = m + (m - n) then |F (m + (m - n)) - F m| else 0 := by
        split_ifs <;> positivity
      linarith
    · have e0 : |F n - F m| = 0 := by rw [heq, sub_self, abs_zero]
      rw [e0]
      exact sum_nonneg hnn
    · have h3 := single_le_sum hnn (mem_Icc.mpr ⟨(by omega : 1 ≤ n - m), (by omega : n - m ≤ M)⟩)
      refine le_trans ?_ h3
      rw [if_pos (by omega : n = m + (n - m)), ← (by omega : n = m + (n - m))]
      have : 0 ≤ if n = m - (n - m) then |F (m - (n - m)) - F m| else 0 := by
        split_ifs <;> positivity
      linarith
  refine (sum_le_sum h1).trans ?_
  rw [sum_comm]
  unfold Kf
  refine sum_le_sum fun h _ => ?_
  rw [sum_add_distrib]
  simp only [sum_ite_eq']
  refine add_le_add ?_ ?_ <;> split_ifs <;> first | exact le_rfl | positivity

/-- Outside `N/2 < e^x < 8N` the smoothing vanishes. -/
private theorem Sm_eq_zero {N r x : ℝ} (hN : 0 < N) (hr : 10 ≤ r) (h : Real.exp x ≤ N / 2 ∨ 8 * N ≤ Real.exp x) :
    Sm N r x = 0 := by
  unfold Sm
  refine sum_eq_zero fun n hn => ?_
  by_contra hne
  have hr0 : 0 < r := by linarith
  have hδ : 1 / r ≤ 1 / 10 := by gcongr
  have hX := Real.exp_pos x
  have h1 := lt_of_tri_ne_zero hr0 (right_ne_zero_of_mul hne)
  have h2 := near (by norm_num) (by norm_num) (mem_Icc.mp hn).1 (h1.le.trans hδ)
  have h3 : ¬((n : ℝ) ≤ N ∨ 4 * N ≤ n) := fun hc => left_ne_zero_of_mul hne (cf_eq_zero hN hc)
  rw [not_or, not_le, not_le] at h3
  rcases h with h | h <;> linarith [h2.1, h2.2, h3.1, h3.2]

private theorem gw_exp_eq_zero {N x : ℝ} (hN : 0 < N) (h : Real.exp x ≤ N / 2 ∨ 8 * N ≤ Real.exp x) :
    gw (Real.exp x / N) = 0 := by
  refine gw_eq_zero ?_
  rcases h with h | h
  · exact Or.inl ((div_le_one hN).mpr (by linarith))
  · exact Or.inr ((le_div_iff₀ hN).mpr (by linarith))

private theorem Sm_extend {N r x : ℝ} (hN : 0 < N) {M : ℕ} (hM : 4 * N ≤ M) :
    Sm N r x = ∑ n ∈ Icc 1 M, cf N n * tri r (x - Real.log n) := by
  unfold Sm
  refine sum_subset (Icc_subset_Icc_right (Nat.floor_le_of_le hM)) fun n hn hn' => ?_
  rw [mem_Icc] at hn hn'
  have h1 : ⌊4 * N⌋₊ < n := by
    by_contra hc; exact hn' ⟨hn.1, not_lt.mp hc⟩
  have h2 := (Nat.floor_lt (by positivity)).mp h1
  rw [cf_eq_zero hN (Or.inr h2.le), zero_mul]

/-- **Lemma 35, step (1)**, corrected, for one `N`. -/
private theorem step1 : ∃ C > 0, ∀ (N H x : ℝ) (M : ℕ), 2 ≤ H → 20 * H ^ 2 ≤ N → 20 * H ≤ M →
    |Sm N (N / H) x - gw (Real.exp x / N) * F ⌊Real.exp x⌋₊| ≤ C / H * (1 + Kf M ⌊Real.exp x⌋₊) := by
  obtain ⟨Lg, hLg, hlip⟩ := gw_lip
  refine ⟨16 * 81 * Lg + 83, by positivity, fun N H x M hH hN hM => ?_⟩
  have hH0 : 0 < H := by linarith
  have hN0 : 0 < N := by nlinarith
  have hNH : 20 * H ≤ N := by nlinarith
  set r := N / H with hr
  have hr10 : 10 ≤ r := by rw [hr, le_div_iff₀ hH0]; linarith
  have hr0 : 0 < r := by linarith
  set X := Real.exp x with hX
  have hX0 : 0 < X := Real.exp_pos x
  set m := ⌊X⌋₊ with hm
  have hK0 := Kf_nonneg M m
  have hC0 : 0 ≤ (16 * 81 * Lg + 83) / H := by positivity
  by_cases hout : X ≤ N / 2 ∨ 8 * N ≤ X
  · rw [Sm_eq_zero hN0 hr10 hout, gw_exp_eq_zero hN0 hout]
    simp only [zero_mul, sub_self, abs_zero]
    positivity
  rw [not_or, not_le, not_le] at hout
  obtain ⟨hx1, hx2⟩ := hout
  obtain ⟨M', hM'⟩ := exists_nat_ge (max (Real.exp (x + 1)) (4 * N))
  have hM1 := (le_max_left _ _).trans hM'
  have hM2 := (le_max_right _ _).trans hM'
  have hrX : r ≤ X := by
    rw [hr, div_le_iff₀ hH0]; nlinarith
  have hrie := riemann hr10 hrX hM1
  have hrXH : 40 * r / X ≤ 80 / H := by
    rw [div_le_div_iff₀ hX0 hH0, hr]
    have : N / H * H = N := div_mul_cancel₀ _ hH0.ne'
    nlinarith
  set T := ∑ n ∈ Icc 1 M', tri r (x - Real.log n) / n with hT
  have hT81 : T ≤ 41 := by
    have := (abs_le.mp hrie).2
    have : 80 / H ≤ 40 := by rw [div_le_iff₀ hH0]; linarith
    linarith
  have hδ0 : 0 < 1 / r := by positivity
  have hδ : 1 / r ≤ 1 / 10 := by gcongr
  -- the relevant `n`
  have hnear : ∀ n ∈ Icc 1 M', tri r (x - Real.log n) ≠ 0 →
      |(n : ℝ) - X| ≤ 16 * H ∧ X * (9 / 10) ≤ n := by
    intro n hn hne
    have h2 := near hδ0.le (by linarith) (mem_Icc.mp hn).1 (lt_of_tri_ne_zero hr0 hne).le
    have h3 : X * (1 / r) ≤ 8 * H := by
      rw [hr, one_div_div, mul_div_assoc', div_le_iff₀ hN0]; nlinarith
    have h4 : X * (1 / r) ≤ X * (1 / 10) := by gcongr
    rw [abs_le]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> nlinarith [h2.1, h2.2]
  -- the three parts
  have hdecomp : Sm N r x - gw (X / N) * F m =
      (∑ n ∈ Icc 1 M', gw (n / N) / n * tri r (x - Real.log n) * (F n - F m)) +
      F m * ((∑ n ∈ Icc 1 M', (gw (n / N) - gw (X / N)) * (tri r (x - Real.log n) / n)) +
        gw (X / N) * (T - 1)) := by
    rw [Sm_extend hN0 hM2, hT, mul_sub, mul_sum, ← add_sub_assoc, ← sum_add_distrib, mul_sub, mul_sum,
      ← add_sub_assoc, ← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun n _ => ?_
      unfold cf; ring
    · ring
  have p1 : |∑ n ∈ Icc 1 M', gw (n / N) / n * tri r (x - Real.log n) * (F n - F m)| ≤
      3 / H * Kf M m := by
    have hterm : ∀ n ∈ Icc 1 M', |gw (n / N) / n * tri r (x - Real.log n) * (F n - F m)| ≤
        if n ≤ m + M ∧ m ≤ n + M then 3 / H * |F n - F m| else 0 := by
      intro n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
      by_cases hz : tri r (x - Real.log n) = 0
      · rw [hz]
        simp only [mul_zero, zero_mul, abs_zero]
        split_ifs <;> positivity
      obtain ⟨h1, h2⟩ := hnear n hn hz
      rw [abs_le] at h1
      have hfl := Nat.floor_le hX0.le
      have hlt := Nat.lt_floor_add_one X
      have c : n ≤ m + M ∧ m ≤ n + M := by
        constructor
        · have : (n : ℝ) ≤ m + M := by rw [hm]; linarith
          exact_mod_cast this
        · have : (m : ℝ) ≤ n + M := by rw [hm]; linarith
          exact_mod_cast this
      rw [if_pos c, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_of_nonneg (mul_nonneg (div_nonneg (gw_nonneg _) hn0.le) (tri_nonneg hr0.le _))]
      calc gw (n / N) / n * tri r (x - Real.log n) ≤ 1 / n * r := by
            gcongr
            · exact tri_nonneg hr0.le _
            · exact gw_le_one _
            · exact tri_le hr0.le _
        _ ≤ 1 / (N * (9 / 20)) * r := by gcongr; linarith
        _ = 20 / 9 / H := by rw [hr]; field_simp
        _ ≤ 3 / H := by gcongr; norm_num
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans ?_)
    rw [← sum_filter, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact sum_le_Kf M m _ fun n hn => (mem_filter.mp hn).2
  have p2 : |∑ n ∈ Icc 1 M', (gw (n / N) - gw (X / N)) * (tri r (x - Real.log n) / n)| ≤
      16 * 81 * Lg / H := by
    have hterm : ∀ n ∈ Icc 1 M', |(gw (n / N) - gw (X / N)) * (tri r (x - Real.log n) / n)| ≤
        Lg * (16 * H / N) * (tri r (x - Real.log n) / n) := by
      intro n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
      by_cases hz : tri r (x - Real.log n) = 0
      · rw [hz]; simp
      obtain ⟨h1, _⟩ := hnear n hn hz
      rw [abs_mul, abs_of_nonneg (div_nonneg (tri_nonneg hr0.le _) hn0.le)]
      refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (tri_nonneg hr0.le _) hn0.le)
      refine (hlip _ _).trans ?_
      rw [← sub_div, abs_div, abs_of_pos hN0]
      gcongr
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans ?_)
    rw [← mul_sum, ← hT]
    have hT0 : 0 ≤ T := sum_nonneg fun n _ => div_nonneg (tri_nonneg hr0.le _) n.cast_nonneg
    calc Lg * (16 * H / N) * T ≤ Lg * (16 * H / (20 * H ^ 2)) * 81 := by
          gcongr; linarith
      _ ≤ _ := by
          have : Lg * (16 * H / (20 * H ^ 2)) * 81 = 16 * 81 * Lg / H / 20 := by field_simp
          rw [this]
          have : 0 ≤ 16 * 81 * Lg / H := by positivity
          linarith
  have p3 : |gw (X / N) * (T - 1)| ≤ 80 / H := by
    rw [abs_mul, abs_of_nonneg (gw_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (gw_le_one _)).trans (hrie.trans hrXH)
  rw [hdecomp]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (F_nonneg m)]
  have p5 : F m * |(∑ n ∈ Icc 1 M', (gw (n / N) - gw (X / N)) * (tri r (x - Real.log n) / n)) +
      gw (X / N) * (T - 1)| ≤ 16 * 81 * Lg / H + 80 / H :=
    (mul_le_of_le_one_left (abs_nonneg _) (F_le_one m)).trans
      ((abs_add_le _ _).trans (add_le_add p2 p3))
  have e : (16 * 81 * Lg + 83) / H * (1 + Kf M m) = 16 * 81 * Lg / H + 80 / H + 3 / H * Kf M m +
      3 / H + (16 * 81 * Lg + 80) / H * Kf M m := by field_simp; ring
  rw [e]
  have : 0 ≤ 3 / H := by positivity
  have : 0 ≤ (16 * 81 * Lg + 80) / H * Kf M m := by positivity
  linarith

end E424.Sm35
end

section
/-
# Lemma 35, part 4: shift sums, overlap, and assembly
-/

open Finset MeasureTheory

namespace E424.Sm35

private theorem measurable_floor_exp (g : ℕ → ℝ) : Measurable fun x : ℝ => g ⌊Real.exp x⌋₊ :=
  (measurable_from_nat (f := g)).comp (Nat.measurable_floor.comp Real.measurable_exp)

private theorem integrable_floor_exp {g : ℕ → ℝ} {B : ℝ} (hB : ∀ n, |g n| ≤ B) (a b : ℝ) :
    IntervalIntegrable (fun x => g ⌊Real.exp x⌋₊) volume a b := by
  refine (intervalIntegrable_const (c := B)).mono_fun (measurable_floor_exp g).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x => ?_
  change |g ⌊Real.exp x⌋₊| ≤ |B|
  exact (hB _).trans (le_abs_self B)

private theorem int_floor {g : ℕ → ℝ} {B : ℝ} (h0 : ∀ n, 0 ≤ g n) (hB : ∀ n, g n ≤ B) {a b : ℕ} (ha : 1 ≤ a)
    (hab : a ≤ b) :
    ∫ x in Real.log a..Real.log b, g ⌊Real.exp x⌋₊ ≤ ∑ n ∈ Ico a b, g n / n := by
  have hi := fun u v => integrable_floor_exp (g := g) (B := B)
    (fun n => by rw [abs_of_nonneg (h0 n)]; exact hB n) u v
  have h2 := intervalIntegral.sum_integral_adjacent_intervals_Ico (f := fun x => g ⌊Real.exp x⌋₊)
    (a := fun k : ℕ => Real.log k) (μ := volume) (m := a) (n := b) hab (fun k _ => hi _ _)
  rw [← h2]
  refine sum_le_sum fun n hn => ?_
  have hn0 : (0 : ℝ) < n := by
    have := (mem_Ico.mp hn).1
    exact_mod_cast (by omega : 0 < n)
  have hlog : Real.log n ≤ Real.log (n + 1 : ℕ) := Real.log_le_log hn0 (by push_cast; linarith)
  rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => g n) hlog]
  · rw [intervalIntegral.integral_const, smul_eq_mul, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ (h0 n)
    rw [← Real.log_div (by positivity) hn0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
    push_cast; field_simp; ring
  · intro x hx
    have h1 : (n : ℝ) ≤ Real.exp x := ((Real.log_lt_iff_lt_exp hn0).mp hx.1).le
    have h3 : Real.exp x < n + 1 := by
      have := (Real.lt_log_iff_exp_lt (by positivity)).mp hx.2
      push_cast at this; exact this
    have : ⌊Real.exp x⌋₊ = n := (Nat.floor_eq_iff (Real.exp_pos x).le).mpr ⟨h1, h3⟩
    simp only [this]

private theorem abs_F_eq (a b : ℕ) : |F a - F b| ≤ ind (F a ≠ F b) := by
  by_cases h : F a = F b
  · rw [h, sub_self, abs_zero]; exact ind_nonneg _
  · rw [ind_true h]; exact abs_F_sub_le a b

/-- `∫ Kf ≤ 2 M · max_h (shift sum)`. -/
private theorem int_Kf (W : Win) (hlo : 1 ≤ W.lo) (hlt : W.lo < W.hi) (hlen : 6 ≤ W.len) (M : ℕ) (hM : (M : ℝ) ≤ W.lo) (D : ℝ)
    (hD : ∀ h : ℕ, 1 ≤ h → h ≤ M → W.sum (fun n => ind (F (n + h) ≠ F n)) ≤ D) :
    ∫ x in (Real.log W.lo + 3)..(Real.log W.hi - 3), Kf M ⌊Real.exp x⌋₊ ≤ 2 * M * D := by
  have hlo0 : 0 < W.lo := by linarith
  have hhi0 : 0 < W.hi := by linarith
  have hlen' : W.len = Real.log W.hi - Real.log W.lo := Real.log_div hhi0.ne' hlo0.ne'
  set E := Real.exp 3 with hE
  have hE4 : 4 ≤ E := by have := Real.add_one_le_exp (3 : ℝ); linarith
  have hE0 : 0 < E := by linarith
  set a := ⌊E * W.lo⌋₊ with ha
  set b := ⌈W.hi / E⌉₊ with hb
  have ha1 : W.lo + M < a := by
    have := Nat.lt_floor_add_one (E * W.lo)
    rw [← ha] at this
    nlinarith
  have ha0 : 1 ≤ a := by
    have : (0 : ℝ) < a := by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    exact_mod_cast this
  have ha0' : (0 : ℝ) < a := by exact_mod_cast ha0
  have hla : Real.log a ≤ Real.log W.lo + 3 := by
    rw [Real.log_le_iff_le_exp ha0', Real.exp_add, Real.exp_log hlo0, mul_comm]
    exact Nat.floor_le (by positivity)
  have hb0 : (0 : ℝ) < b := lt_of_lt_of_le (by positivity) (Nat.le_ceil (W.hi / E))
  have hlb : Real.log W.hi - 3 ≤ Real.log b := by
    rw [Real.le_log_iff_exp_le hb0, Real.exp_sub, Real.exp_log hhi0]
    exact Nat.le_ceil _
  have hab : a ≤ b := by
    have : Real.log a ≤ Real.log b := by linarith
    exact_mod_cast (Real.log_le_log_iff ha0' hb0).mp this
  have hhiE : W.lo * E ≤ W.hi / E := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul hlo0.ne' hE0.ne',
      Real.log_div hhi0.ne' hE0.ne', hE, Real.log_exp]
    linarith
  have hpts : ∀ n : ℕ, W.lo < n → n < b → n ∈ W.pts := by
    intro n h1 h2
    rw [Win.mem_pts hlo0.le hhi0.le]
    refine ⟨h1, ?_⟩
    have h3 : (n : ℝ) < W.hi / E := Nat.lt_ceil.mp h2
    exact h3.le.trans (div_le_self hhi0.le (by linarith))
  have hKB : ∀ n, |Kf M n| ≤ 2 * M := fun n => by
    rw [abs_of_nonneg (Kf_nonneg M n)]; exact Kf_le M n
  have h1 : ∫ x in (Real.log W.lo + 3)..(Real.log W.hi - 3), Kf M ⌊Real.exp x⌋₊ ≤
      ∫ x in Real.log a..Real.log b, Kf M ⌊Real.exp x⌋₊ :=
    intervalIntegral.integral_mono_interval hla (by linarith) hlb
      (Filter.Eventually.of_forall fun x => Kf_nonneg _ _) (integrable_floor_exp hKB _ _)
  refine h1.trans ((int_floor (Kf_nonneg M) (Kf_le M) ha0 hab).trans ?_)
  unfold Kf
  simp_rw [sum_div, add_div]
  rw [sum_comm]
  have key : ∀ h ∈ Icc 1 M, ∑ n ∈ Ico a b, (|F (n + h) - F n| / n + |F (n - h) - F n| / n) ≤ 2 * D := by
    intro h hh
    obtain ⟨hh1, hhM⟩ := mem_Icc.mp hh
    have hhM' : (h : ℝ) ≤ M := by exact_mod_cast hhM
    have hDh := hD h hh1 hhM
    have hnn : ∀ n ∈ W.pts, 0 ≤ ind (F (n + h) ≠ F n) / (n : ℝ) :=
      fun n _ => div_nonneg (ind_nonneg _) n.cast_nonneg
    have hle : ∀ n ∈ Ico a b, W.lo + M < n := by
      intro n hn
      have : (a : ℝ) ≤ n := by exact_mod_cast (mem_Ico.mp hn).1
      linarith
    rw [sum_add_distrib]
    have s1 : ∑ n ∈ Ico a b, |F (n + h) - F n| / n ≤ D := by
      refine le_trans ?_ hDh
      refine (sum_le_sum (g := fun n : ℕ => ind (F (n + h) ≠ F n) / (n : ℝ)) fun n _ =>
        div_le_div_of_nonneg_right (abs_F_eq _ _) n.cast_nonneg).trans ?_
      refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun n hn _ => hnn n hn
      exact hpts n (by linarith [hle n hn, (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]) (mem_Ico.mp hn).2
    have s2 : ∑ n ∈ Ico a b, |F (n - h) - F n| / n ≤ D := by
      refine le_trans ?_ hDh
      have hhn : ∀ n ∈ Ico a b, h ≤ n ∧ W.lo < ((n - h : ℕ) : ℝ) := by
        intro n hn
        have h3 := hle n hn
        have h4 : h ≤ n := by
          have : (h : ℝ) ≤ n := by linarith
          exact_mod_cast this
        refine ⟨h4, ?_⟩
        rw [Nat.cast_sub h4]; linarith
      refine (sum_le_sum (g := fun n : ℕ => ind (F ((n - h) + h) ≠ F (n - h)) / ((n - h : ℕ) : ℝ))
        fun n hn => ?_).trans ?_
      · obtain ⟨h4, h5⟩ := hhn n hn
        rw [Nat.sub_add_cancel h4, abs_sub_comm]
        refine div_le_div₀ (ind_nonneg _) (abs_F_eq _ _) (by linarith) ?_
        exact_mod_cast Nat.sub_le n h
      · rw [← sum_image (f := fun m : ℕ => ind (F (m + h) ≠ F m) / (m : ℝ)) (g := fun n => n - h)
          (s := Ico a b)]
        · refine sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun n hn _ => hnn n hn
          obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
          exact hpts _ (hhn n hn).2 (lt_of_le_of_lt (Nat.sub_le n h) (mem_Ico.mp hn).2)
        · intro n hn n' hn' heq
          have := (hhn n hn).1
          have := (hhn n' hn').1
          simp only at heq
          omega
    linarith
  refine (sum_le_sum key).trans ?_
  rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
  simp; linarith

/- ## Overlap -/

private theorem card_overlap (s : Finset ℕ) (X : ℝ) :
    (s.filter fun k : ℕ => X / 8 < 2 ^ k ∧ (2 : ℝ) ^ k < 2 * X).card ≤ 4 := by
  set t := s.filter fun k : ℕ => X / 8 < 2 ^ k ∧ (2 : ℝ) ^ k < 2 * X with ht
  rcases t.eq_empty_or_nonempty with h | h
  · rw [h]; simp
  · set k0 := t.min' h with hk0
    have h0 := (mem_filter.mp (t.min'_mem h)).2
    have hsub : t ⊆ Icc k0 (k0 + 3) := by
      intro k hk
      rw [mem_Icc]
      refine ⟨t.min'_le k hk, ?_⟩
      have h1 := (mem_filter.mp hk).2
      have h2 : (2 : ℝ) ^ k < 2 ^ (k0 + 4) := by
        rw [pow_add]; have := h0.1; rw [← hk0] at this; linarith [h1.2]
      have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h2
      omega
    have := card_le_card hsub
    rw [Nat.card_Icc] at this
    omega

private theorem sq_sum_overlap (s : Finset ℕ) (X : ℝ) (y : ℕ → ℝ)
    (hy : ∀ k ∈ s, ¬(X / 8 < 2 ^ k ∧ (2 : ℝ) ^ k < 2 * X) → y k = 0) :
    (∑ k ∈ s, y k) ^ 2 ≤ 4 * ∑ k ∈ s, y k ^ 2 := by
  have h1 : ∑ k ∈ s, y k = ∑ k ∈ s.filter (fun k : ℕ => X / 8 < 2 ^ k ∧ (2 : ℝ) ^ k < 2 * X), y k :=
    (sum_filter_of_ne fun k hk hne => by_contra fun hc => hne (hy k hk hc)).symm
  rw [h1]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  have h2 : ((s.filter fun k : ℕ => X / 8 < 2 ^ k ∧ (2 : ℝ) ^ k < 2 * X).card : ℝ) ≤ 4 := by
    exact_mod_cast card_overlap s X
  refine mul_le_mul h2 ?_ (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _

/-- The partition of unity along `𝒩(W)`. -/
private theorem sum_gw (W : Win) (hlo : 0 < W.lo) {y : ℝ} (h1 : 16 * W.lo ≤ y) (h2 : 16 * y ≤ W.hi)
    (hy : 4 ≤ y) : ∑ k ∈ W.dy, gw (y / 2 ^ k) = 1 := by
  have hn : y ≤ 2 ^ (⌈W.hi⌉₊ + 1) := by
    have a1 : W.hi ≤ ⌈W.hi⌉₊ := Nat.le_ceil _
    have a2 : ((⌈W.hi⌉₊ + 1 : ℕ) : ℝ) ≤ 2 ^ (⌈W.hi⌉₊ + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self).le
    push_cast at a2
    linarith
  rw [← gw_sum y _ hy hn]
  unfold Win.dy
  refine sum_subset (filter_subset _ _) fun k hk hk' => gw_eq_zero ?_
  have h3 : ¬(4 * W.lo ≤ (2 : ℝ) ^ k ∧ 16 * (2 : ℝ) ^ k ≤ W.hi) := fun hc =>
    hk' (mem_filter.mpr ⟨hk, hc⟩)
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  rw [not_and_or, not_le, not_le] at h3
  rcases h3 with h3 | h3
  · right; rw [le_div_iff₀ hp]; linarith
  · left; rw [div_le_one hp]; linarith

private theorem card_dy (W : Win) (hlo : 1 ≤ W.lo) (hlo' : W.lo < W.hi) (hlen : 6 ≤ W.len) :
    (W.dy.card : ℝ) ≤ 2 * W.len := by
  have hlo0 : 0 < W.lo := by linarith
  have hhi0 : 0 < W.hi := by linarith
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hl20 : 0 < Real.log 2 := by linarith
  have hlen' : W.len = Real.log W.hi - Real.log W.lo := Real.log_div hhi0.ne' hlo0.ne'
  set a := Real.log (4 * W.lo) / Real.log 2
  set b := Real.log (W.hi / 16) / Real.log 2
  have e4 : Real.log 4 = 2 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]; norm_num
  have e16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hba : b - a = W.len / Real.log 2 - 6 := by
    simp only [a, b]
    rw [Real.log_mul (by norm_num) hlo0.ne', Real.log_div hhi0.ne' (by norm_num), e4, e16, hlen']
    field_simp; ring
  have hq : W.len / Real.log 2 ≤ 2 * W.len := by
    rw [div_le_iff₀ hl20]; nlinarith
  have hq' : 6 ≤ W.len / Real.log 2 := by
    rw [le_div_iff₀ hl20]; nlinarith
  have hsub : W.dy ⊆ (Icc 1 ⌈W.hi⌉₊).filter fun n : ℕ => a ≤ n ∧ (n : ℝ) ≤ b := by
    intro k hk
    obtain ⟨hk1, hk2, hk3⟩ := mem_filter.mp hk
    have hk0 : 1 ≤ k := by
      by_contra hc
      have : k = 0 := by omega
      rw [this] at hk2; norm_num at hk2; linarith
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hk0, by have := mem_range.mp hk1; omega⟩, ?_, ?_⟩
    · simp only [a]
      rw [div_le_iff₀ hl20, ← Real.log_pow]
      exact Real.log_le_log (by positivity) hk2
    · simp only [b]
      rw [le_div_iff₀ hl20, ← Real.log_pow]
      exact Real.log_le_log (by positivity) (by linarith)
  refine le_trans (Nat.cast_le.mpr (card_le_card hsub)) ((card_le (by linarith)).trans (by linarith))

end E424.Sm35
end

section
/-
# Lemma 35, part 5: the bound with all parameters explicit
-/

open Finset MeasureTheory

namespace E424.Sm35

/-- `∑_N` of the coarse smoothings is `F̄`. -/
private theorem sum_Sm_eq_Fb (W : Win) (hlo : 1 ≤ W.lo) {Q x : ℝ} (hQ : 10 ≤ Q)
    (hx1 : 20 * W.lo ≤ Real.exp x) (hx2 : 20 * Real.exp x ≤ W.hi) :
    ∑ k ∈ W.dy, Sm (2 ^ k) Q x = Fb Q x := by
  have hQ0 : 0 < Q := by linarith
  set X := Real.exp x with hX
  have hX0 : 0 < X := Real.exp_pos x
  have hM1 : Real.exp (x + 1) ≤ (⌈W.hi⌉₊ : ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    rw [Real.exp_add]
    have := Real.exp_one_lt_d9
    nlinarith
  rw [Fb_eq (by linarith) hM1]
  have h1 : ∀ k ∈ W.dy, Sm (2 ^ k) Q x = ∑ n ∈ Icc 1 ⌈W.hi⌉₊, cf (2 ^ k) n * tri Q (x - Real.log n) := by
    intro k hk
    refine Sm_extend (by positivity) ?_
    have := (mem_filter.mp hk).2.2
    have hp : (0 : ℝ) < 2 ^ k := by positivity
    exact le_trans (by linarith) (Nat.le_ceil W.hi)
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [← sum_mul]
  by_cases hz : tri Q (x - Real.log n) = 0
  · rw [hz, mul_zero, mul_zero]
  congr 1
  have hδ : 1 / Q ≤ 1 / 10 := by gcongr
  have h2 := near (by norm_num) (by norm_num) (mem_Icc.mp hn).1
    ((lt_of_tri_ne_zero hQ0 hz).le.trans hδ)
  have h3 := sum_gw W (by linarith) (y := n) (by nlinarith [h2.1]) (by nlinarith [h2.2])
    (by nlinarith [h2.1])
  unfold cf
  rw [← sum_div, ← sum_mul, h3, one_mul]

set_option maxHeartbeats 1600000 in
/-- The bound with explicit parameters. -/
private theorem explicit_bound : ∃ K > 0, ∀ (W : Win) (Q H T : ℝ) (M : ℕ) (d D : ℝ), 1 ≤ W.lo → W.lo < W.hi → 6 ≤ W.len →
    10 ≤ Q → 2 ≤ H → 20 * H ^ 2 ≤ W.lo → Q * H ≤ W.lo → 20 * H ≤ M → (M : ℝ) ≤ 21 * H → (M : ℝ) ≤ W.lo →
    0 < T → T ≤ H → 1 ≤ T → 0 ≤ d → 0 ≤ D →
    (∀ k ∈ W.dy, ((2 : ℝ) ^ k) ^ (0.58 : ℝ) ≤ d * Q) →
    (∀ h : ℕ, 1 ≤ h → h ≤ M → W.sum (fun n => ind (F (n + h) ≠ F n)) ≤ D * W.len) →
    (∫ x in (Real.log W.lo + 3)..(Real.log W.hi - 3), (F ⌊Real.exp x⌋₊ - Fb Q x) ^ 2) ≤
      2 * (∑ k ∈ W.dy, ∫ t in {t : ℝ | ((2 : ℝ) ^ k) ^ (0.58 : ℝ) ≤ |t| ∧ |t| ≤ 2 ^ k / T},
        ‖Fp (2 ^ k) t‖ ^ 2) + K * (1 / H ^ 2 + D + d ^ 2 + (T / H) ^ 4) * W.len := by
  obtain ⟨C, hC, hstep⟩ := step1
  obtain ⟨K, hK, hwt⟩ := weight_bound
  refine ⟨64 * C ^ 2 + 2688 * C ^ 2 * 42 + 4 * K, by positivity, ?_⟩
  intro W Q H T M d D hlo hlt hlen hQ hH hHlo hQH hM1 hM2 hM3 hT hTH hT1 hd hD hdk hDh
  have hlo0 : 0 < W.lo := by linarith
  have hhi0 : 0 < W.hi := by linarith
  have hH0 : 0 < H := by linarith
  have hQ0 : 0 < Q := by linarith
  have hlen' : W.len = Real.log W.hi - Real.log W.lo := Real.log_div hhi0.ne' hlo0.ne'
  have hE : 20 ≤ Real.exp 3 := by
    have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    have := Real.exp_one_gt_d9
    calc (20 : ℝ) ≤ 2.7182818283 ^ 3 := by norm_num
      _ ≤ _ := by gcongr
  have hdy : ∀ k ∈ W.dy, 4 * W.lo ≤ (2 : ℝ) ^ k ∧ 16 * (2 : ℝ) ^ k ≤ W.hi := fun k hk => (mem_filter.mp hk).2
  -- the two families of smoothings
  set S1 : ℕ → ℝ → ℝ := fun k x => Sm (2 ^ k) (2 ^ k / H) x with hS1
  set S2 : ℕ → ℝ → ℝ := fun k x => Sm (2 ^ k) Q x with hS2
  have hab : Real.log W.lo + 3 ≤ Real.log W.hi - 3 := by linarith
  -- pointwise bound
  have hpt : ∀ x ∈ Set.Icc (Real.log W.lo + 3) (Real.log W.hi - 3),
      (F ⌊Real.exp x⌋₊ - Fb Q x) ^ 2 ≤ 64 * C ^ 2 / H ^ 2 + 2688 * C ^ 2 / H * Kf M ⌊Real.exp x⌋₊ +
        8 * ∑ k ∈ W.dy, (S1 k x - S2 k x) ^ 2 := by
    intro x hx
    set X := Real.exp x with hX
    have hX0 : 0 < X := Real.exp_pos x
    have hX1 : 20 * W.lo ≤ X := by
      calc 20 * W.lo ≤ Real.exp 3 * W.lo := by gcongr
        _ = Real.exp (Real.log W.lo + 3) := by rw [Real.exp_add, Real.exp_log hlo0, mul_comm]
        _ ≤ X := Real.exp_le_exp.mpr hx.1
    have hX2 : 20 * X ≤ W.hi := by
      have h1 : X ≤ W.hi / Real.exp 3 := by
        calc X ≤ Real.exp (Real.log W.hi - 3) := Real.exp_le_exp.mpr hx.2
          _ = _ := by rw [Real.exp_sub, Real.exp_log hhi0]
      rw [le_div_iff₀ (Real.exp_pos 3)] at h1
      nlinarith
    set m := ⌊X⌋₊ with hm
    have hK0 := Kf_nonneg M m
    have hK1 : Kf M m ≤ 42 * H := (Kf_le M m).trans (by linarith)
    have hgw := sum_gw W hlo0 (y := X) (by linarith) (by linarith) (by linarith)
    have hFsum : F m = ∑ k ∈ W.dy, gw (X / 2 ^ k) * F m := by rw [← sum_mul, hgw, one_mul]
    have hFb := sum_Sm_eq_Fb W hlo hQ hX1 hX2
    have hout : ∀ k : ℕ, ¬(X / 8 < 2 ^ k ∧ (2 : ℝ) ^ k < 2 * X) → X ≤ 2 ^ k / 2 ∨ 8 * 2 ^ k ≤ X := by
      intro k hk
      rw [not_and_or, not_lt, not_lt] at hk
      rcases hk with hk | hk
      · right; linarith
      · left; linarith
    have hrk : ∀ k ∈ W.dy, (10 : ℝ) ≤ 2 ^ k / H := by
      intro k hk
      rw [le_div_iff₀ hH0]
      have := (hdy k hk).1
      nlinarith
    set u := ∑ k ∈ W.dy, (gw (X / 2 ^ k) * F m - S1 k x) with hu
    set v := ∑ k ∈ W.dy, (S1 k x - S2 k x) with hv
    have huv : F m - Fb Q x = u + v := by
      rw [hu, hv, ← sum_add_distrib, ← hFb]
      nth_rewrite 1 [hFsum]
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring
    have hu2 : u ^ 2 ≤ 16 * (C / H * (1 + Kf M m)) ^ 2 := by
      set B := C / H * (1 + Kf M m) with hB
      have hB0 : 0 ≤ B := by positivity
      have hk1 : ∀ k ∈ W.dy, (gw (X / 2 ^ k) * F m - S1 k x) ^ 2 ≤
          if X / 8 < 2 ^ k ∧ (2 : ℝ) ^ k < 2 * X then B ^ 2 else 0 := by
        intro k hk
        split_ifs with hc
        · rw [← sq_abs, abs_sub_comm]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          exact hstep (2 ^ k) H x M hH (by have := (hdy k hk).1; linarith) hM1
        · simp only [hS1]
          rw [gw_exp_eq_zero (by positivity) (hout k hc), Sm_eq_zero (by positivity) (hrk k hk) (hout k hc)]
          simp
      have h1 := sq_sum_overlap W.dy X (fun k => gw (X / 2 ^ k) * F m - S1 k x) (fun k hk hc => by
        simp only [hS1]
        rw [gw_exp_eq_zero (by positivity) (hout k hc), Sm_eq_zero (by positivity) (hrk k hk) (hout k hc)]
        simp)
      refine h1.trans ?_
      have h2 := sum_le_sum hk1
      rw [← sum_filter, sum_const, nsmul_eq_mul] at h2
      have h3 : ((W.dy.filter fun k : ℕ => X / 8 < 2 ^ k ∧ (2 : ℝ) ^ k < 2 * X).card : ℝ) ≤ 4 := by
        exact_mod_cast card_overlap W.dy X
      have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg B)
      linarith
    have hv2 : v ^ 2 ≤ 4 * ∑ k ∈ W.dy, (S1 k x - S2 k x) ^ 2 :=
      sq_sum_overlap W.dy X (fun k => S1 k x - S2 k x) (fun k hk hc => by
        simp only [hS1, hS2]
        rw [Sm_eq_zero (by positivity) (hrk k hk) (hout k hc),
          Sm_eq_zero (by positivity) hQ (hout k hc), sub_zero])
    have hB2 : (C / H * (1 + Kf M m)) ^ 2 ≤ 2 * C ^ 2 / H ^ 2 + 84 * C ^ 2 / H * Kf M m := by
      have e1 : (C / H * (1 + Kf M m)) ^ 2 = C ^ 2 / H ^ 2 * (1 + Kf M m) ^ 2 := by ring
      have e2 : 2 * C ^ 2 / H ^ 2 + 84 * C ^ 2 / H * Kf M m =
          C ^ 2 / H ^ 2 * (2 + 2 * (42 * H) * Kf M m) := by field_simp; ring
      rw [e1, e2]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith [sq_nonneg (1 - Kf M m)]
    rw [huv]
    have e3 : 64 * C ^ 2 / H ^ 2 + 2688 * C ^ 2 / H * Kf M m =
        32 * (2 * C ^ 2 / H ^ 2 + 84 * C ^ 2 / H * Kf M m) := by ring
    rw [e3]
    have e4 : (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by linarith [sq_nonneg (u - v), sub_sq u v, add_sq u v]
    linarith
  -- integrate
  have hcont : ∀ k, Continuous fun x => (S1 k x - S2 k x) ^ 2 := fun k =>
    ((continuous_Sm _ _).sub (continuous_Sm _ _)).pow 2
  have hKint : IntervalIntegrable (fun x => Kf M ⌊Real.exp x⌋₊) volume (Real.log W.lo + 3)
      (Real.log W.hi - 3) :=
    integrable_floor_exp (B := 2 * M) (fun n => by rw [abs_of_nonneg (Kf_nonneg M n)]; exact Kf_le M n) _ _
  have hSint : IntervalIntegrable (fun x => ∑ k ∈ W.dy, (S1 k x - S2 k x) ^ 2) volume
      (Real.log W.lo + 3) (Real.log W.hi - 3) :=
    (continuous_finsetSum _ fun k _ => hcont k).intervalIntegrable _ _
  have hmono : (∫ x in (Real.log W.lo + 3)..(Real.log W.hi - 3), (F ⌊Real.exp x⌋₊ - Fb Q x) ^ 2) ≤
      ∫ x in (Real.log W.lo + 3)..(Real.log W.hi - 3), (64 * C ^ 2 / H ^ 2 +
        2688 * C ^ 2 / H * Kf M ⌊Real.exp x⌋₊ + 8 * ∑ k ∈ W.dy, (S1 k x - S2 k x) ^ 2) := by
    have hR := ((intervalIntegrable_const (c := 64 * C ^ 2 / H ^ 2)).add
      (hKint.const_mul (2688 * C ^ 2 / H))).add (hSint.const_mul 8)
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _) hR.1 ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    exact hpt x ⟨hx.1.le, hx.2⟩
  refine hmono.trans ?_
  rw [intervalIntegral.integral_add ((intervalIntegrable_const).add (hKint.const_mul _))
    (hSint.const_mul _), intervalIntegral.integral_add intervalIntegrable_const (hKint.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, smul_eq_mul]
  -- part 1
  have q1 : (Real.log W.hi - 3 - (Real.log W.lo + 3)) * (64 * C ^ 2 / H ^ 2) ≤
      64 * C ^ 2 * (1 / H ^ 2) * W.len := by
    have : 64 * C ^ 2 * (1 / H ^ 2) * W.len = W.len * (64 * C ^ 2 / H ^ 2) := by ring
    rw [this]
    refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  -- part 2
  have q2 : 2688 * C ^ 2 / H * (∫ x in (Real.log W.lo + 3)..(Real.log W.hi - 3), Kf M ⌊Real.exp x⌋₊) ≤
      2688 * C ^ 2 * 42 * D * W.len := by
    have h1 := int_Kf W hlo hlt hlen M hM3 (D * W.len) hDh
    have h2 : 2 * (M : ℝ) * (D * W.len) ≤ 2 * (21 * H) * (D * W.len) := by gcongr
    calc _ ≤ 2688 * C ^ 2 / H * (2 * (21 * H) * (D * W.len)) := by gcongr; linarith
      _ = _ := by field_simp; ring
  -- part 3
  have q3 : ∀ k ∈ W.dy, ∫ x in (Real.log W.lo + 3)..(Real.log W.hi - 3), (S1 k x - S2 k x) ^ 2 ≤
      (1 / 4) * (K * (d ^ 2 + (T / H) ^ 4) + ∫ t in {t : ℝ | ((2 : ℝ) ^ k) ^ (0.58 : ℝ) ≤ |t| ∧
        |t| ≤ 2 ^ k / T}, ‖Fp (2 ^ k) t‖ ^ 2) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := hdy k hk
    set N : ℝ := 2 ^ k with hN
    have hN1 : 1 ≤ N := by linarith
    have hN0 : 0 < N := by linarith
    have hq : 0 < N / H := by positivity
    have hs1 : HasCompactSupport fun x => (S1 k x - S2 k x) ^ 2 :=
      ((hasCompactSupport_Sm N hq).sub (hasCompactSupport_Sm N hQ0)).comp_left (g := fun y : ℝ => y ^ 2)
        (by simp)
    have h1 : ∫ x in (Real.log W.lo + 3)..(Real.log W.hi - 3), (S1 k x - S2 k x) ^ 2 ≤
        ∫ x, (S1 k x - S2 k x) ^ 2 := by
      rw [intervalIntegral.integral_of_le hab]
      exact setIntegral_le_integral ((hcont k).integrable_of_hasCompactSupport hs1)
        (Filter.Eventually.of_forall fun x => sq_nonneg _)
    have h2 := plancherel_Sm hq hQ0 N
    have h3 := hwt N (N ^ (0.58 : ℝ)) (N / T) (N / H) Q hN1 (by positivity)
      (by
        calc N ^ (0.58 : ℝ) ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
          _ = N := Real.rpow_one N) (by positivity) (div_le_self hN0.le hT1) hQ0
      (by rw [le_div_iff₀ hH0]; linarith)
    have e1 : N / H / (N / T) = T / H := by field_simp
    rw [e1, h2] at h3
    have h4 : (N ^ (0.58 : ℝ) / Q) ^ 2 ≤ d ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [div_le_iff₀ hQ0]; exact hdk k hk
    have h5 : K * ((N ^ (0.58 : ℝ) / Q) ^ 2 + (T / H) ^ 4) ≤ K * (d ^ 2 + (T / H) ^ 4) := by gcongr
    have h6 : 0 ≤ ∫ x, (S1 k x - S2 k x) ^ 2 := integral_nonneg fun x => sq_nonneg _
    have h7 : 4 * ∫ x, (S1 k x - S2 k x) ^ 2 ≤ 2 * Real.pi * ∫ x, (S1 k x - S2 k x) ^ 2 := by
      have := Real.pi_gt_three
      nlinarith
    refine h1.trans ?_
    have h8 := h7.trans h3
    linarith
  have q4 : ∫ x in (Real.log W.lo + 3)..(Real.log W.hi - 3), ∑ k ∈ W.dy, (S1 k x - S2 k x) ^ 2 ≤
      ∑ k ∈ W.dy, (1 / 4) * (K * (d ^ 2 + (T / H) ^ 4) + ∫ t in {t : ℝ | ((2 : ℝ) ^ k) ^ (0.58 : ℝ) ≤ |t| ∧
        |t| ≤ 2 ^ k / T}, ‖Fp (2 ^ k) t‖ ^ 2) := by
    rw [intervalIntegral.integral_finsetSum fun k _ => (hcont k).intervalIntegrable _ _]
    exact sum_le_sum q3
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at q4
  set Z := ∑ k ∈ W.dy, ∫ t in {t : ℝ | ((2 : ℝ) ^ k) ^ (0.58 : ℝ) ≤ |t| ∧ |t| ≤ 2 ^ k / T},
    ‖Fp (2 ^ k) t‖ ^ 2 with hZ
  have q5 : (W.dy.card : ℝ) * (K * (d ^ 2 + (T / H) ^ 4)) ≤ 2 * W.len * (K * (d ^ 2 + (T / H) ^ 4)) :=
    mul_le_mul_of_nonneg_right (card_dy W hlo hlt hlen) (by positivity)
  set a1 := 1 / H ^ 2 with ha1
  set a4 := d ^ 2 + (T / H) ^ 4 with ha4
  have n1 : 0 ≤ a1 := by positivity
  have n4 : 0 ≤ a4 := by positivity
  have nL : 0 ≤ W.len := by linarith
  have e : (64 * C ^ 2 + 2688 * C ^ 2 * 42 + 4 * K) * (a1 + D + d ^ 2 + (T / H) ^ 4) * W.len =
      64 * C ^ 2 * a1 * W.len + 2688 * C ^ 2 * 42 * D * W.len + 4 * W.len * (K * a4) +
      (64 * C ^ 2 * (D + a4) * W.len + 2688 * C ^ 2 * 42 * (a1 + a4) * W.len +
        4 * K * (a1 + D) * W.len) := by rw [ha4]; ring
  rw [e]
  have r1 : 0 ≤ 64 * C ^ 2 * (D + a4) * W.len := by positivity
  have r2 : 0 ≤ 2688 * C ^ 2 * 42 * (a1 + a4) * W.len := by positivity
  have r3 : 0 ≤ 4 * K * (a1 + D) * W.len := by positivity
  linarith

end E424.Sm35
end

section
/-
# Section 8 of the outline: L35
-/

open Finset MeasureTheory

namespace E424

/-- **Lemma 35**, bounds for `F̄` on `[log lo + 1, ∞)`. -/
private theorem L35_bounds : ∃ N0 : ℝ, ∀ lo ≥ N0, ∀ x, Real.log lo + 1 ≤ x →
    0 ≤ Fb (Qs lo) x ∧ Fb (Qs lo) x ≤ 1 + lo ^ (-(0.4 : ℝ)) ∧
    ∀ x', Real.log lo + 1 ≤ x' → |Fb (Qs lo) x - Fb (Qs lo) x'| ≤ 4 * Qs lo * |x - x'| :=
  Sm35.bounds

set_option maxHeartbeats 1600000 in
/-- **Lemma 35**, main bound. Step (1) uses the *averaged* discrepancy `(1/H') ∑_h D_W(h)`. -/
private theorem L35 (hPropD_in : ∀ (η : ℝ), 0 < η → ∀ (C3 : ℕ) (e : ℝ), 0 < e → ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ Real.log W.lo ^ C3 → W.D h ≤ e) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 1000) : ∃ C > 0, ∀ e > 0, ∃ N0 : ℝ,
    ∀ W : Win, W.Adm η N0 →
      L2err W ≤ C * (∑ k ∈ W.dy, ∫ t in Band W.lo (2 ^ k), ‖Fp (2 ^ k) t‖ ^ 2) + e * W.len := by
  obtain ⟨K, hK, hex⟩ := Sm35.explicit_bound
  refine ⟨2, by norm_num, fun e he => ?_⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p = C2 * 200 := ⟨_, rfl⟩
  have hH1 : ∀ lo, H1 lo = Real.log lo ^ p := fun lo => by rw [H1, K2, ← pow_mul, ← hp]
  set e1 := e / (4 * K) with he1
  have he10 : 0 < e1 := by positivity
  obtain ⟨N1, hD⟩ := hPropD_in η hη (p + 2) e1 he10
  -- everything needed for large `lo`
  have hlog := Real.tendsto_log_atTop
  have ev1 : ∀ᶠ lo : ℝ in Filter.atTop, max (max 21 (6 / η)) (1 / e1) ≤ Real.log lo :=
    hlog.eventually_ge_atTop _
  have ev2 : ∀ᶠ lo : ℝ in Filter.atTop, Real.log lo ^ (p + 2) ≤ lo ^ (0.1 : ℝ) := by
    have := (isLittleO_log_rpow_rpow_atTop ((p + 2 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 0.1)).bound one_pos
    filter_upwards [this, Filter.eventually_ge_atTop 1] with lo h h1
    rw [Real.rpow_natCast, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (Real.log_nonneg h1) _), abs_of_nonneg (by positivity)] at h
    exact h
  have ev3 : ∀ᶠ lo : ℝ in Filter.atTop, 1 / e1 ≤ lo ^ (0.01 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have ev4 : ∀ᶠ lo : ℝ in Filter.atTop, 10 ≤ lo ^ (0.59 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp (ev1.and (ev2.and (ev3.and ev4)))
  refine ⟨max N1 N2, fun W hW => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hN2 W.lo ((le_max_right _ _).trans hW.le_lo)
  have hD := hD W (hW.mono (le_max_left _ _))
  have hLpos := hW.len_pos hη
  have hlo0 := hW.lo_pos
  have hlo1 : 1 ≤ W.lo := by linarith [hW.three_le]
  have hhi0 := hW.hi_pos
  set lo := W.lo with hlo
  set L := Real.log lo with hL
  have hL21 : 21 ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans h1)
  have hL6 : 6 / η ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans h1)
  have hLe : 1 / e1 ≤ L := (le_max_right _ _).trans h1
  have hL0 : 0 < L := by linarith
  have hlen6 : 6 ≤ W.len := by
    rw [div_le_iff₀ hη] at hL6
    linarith [hW.le_len]
  set T := H1 lo with hT
  have hTp : T = L ^ p := hH1 lo
  have hT1 : 1 ≤ T := by rw [hTp]; exact one_le_pow₀ (by linarith)
  have hT0 : 0 < T := by linarith
  set H := T * L with hH
  have hHL : L ≤ H := by rw [hH]; nlinarith
  have hH0 : 0 < H := by positivity
  have h21 : 21 * H ≤ L ^ (p + 2) := by
    have : L ^ (p + 2) = H * L := by rw [hH, hTp]; ring
    rw [this]; nlinarith
  have h21' : 21 * H ≤ lo ^ (0.1 : ℝ) := h21.trans h2
  have hpow : ∀ a : ℝ, a ≤ 1 → lo ^ a ≤ lo := fun a ha => by
    calc lo ^ a ≤ lo ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlo1 ha
      _ = lo := Real.rpow_one lo
  set M := ⌈20 * H⌉₊ with hM
  have hM1 : 20 * H ≤ M := Nat.le_ceil _
  have hM2 : (M : ℝ) ≤ 21 * H := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 20 * H)).le
    linarith
  have hlen' : W.len = Real.log W.hi - L := Real.log_div hhi0.ne' hlo0.ne'
  have key := hex W (Qs lo) H T M (lo ^ (-(0.005 : ℝ))) e1 hlo1 hW.lo_lt hlen6 h4 (by linarith)
    (by
      calc 20 * H ^ 2 ≤ (21 * H) * (21 * H) := by nlinarith
        _ ≤ lo ^ (0.1 : ℝ) * lo ^ (0.1 : ℝ) := by gcongr
        _ = lo ^ (0.2 : ℝ) := by rw [← Real.rpow_add hlo0]; norm_num
        _ ≤ lo := hpow _ (by norm_num))
    (by
      calc Qs lo * H ≤ lo ^ (0.59 : ℝ) * lo ^ (0.1 : ℝ) := by
            unfold Qs
            refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = lo ^ (0.69 : ℝ) := by rw [← Real.rpow_add hlo0]; norm_num
        _ ≤ lo := hpow _ (by norm_num))
    hM1 hM2 (hM2.trans (h21'.trans (hpow _ (by norm_num)))) hT0 (by rw [hH]; nlinarith) hT1
    (by positivity) he10.le
    (by
      intro k hk
      have hk2 := (mem_filter.mp hk).2.2
      have hp0 : (0 : ℝ) < 2 ^ k := by positivity
      have hhi : W.hi ≤ lo ^ (1.008 : ℝ) := by
        rw [← Real.log_le_log_iff hhi0 (by positivity), Real.log_rpow hlo0]
        have := hW.len_le
        have : 8 * η * L ≤ 0.008 * L := by
          refine mul_le_mul_of_nonneg_right (by linarith) hL0.le
        linarith
      calc ((2 : ℝ) ^ k) ^ (0.58 : ℝ) ≤ (lo ^ (1.008 : ℝ)) ^ (0.58 : ℝ) :=
            Real.rpow_le_rpow hp0.le (by linarith) (by norm_num)
        _ = lo ^ (0.58464 : ℝ) := by rw [← Real.rpow_mul hlo0.le]; norm_num
        _ ≤ lo ^ (0.585 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlo1 (by norm_num)
        _ = lo ^ (-(0.005 : ℝ)) * Qs lo := by
            unfold Qs; rw [← Real.rpow_add hlo0]; norm_num)
    (by
      intro h hh1 hhM
      rw [Win.sum_eq_E_mul hLpos]
      refine mul_le_mul_of_nonneg_right ?_ hLpos.le
      refine hD h hh1 (le_trans ?_ (hM2.trans h21))
      exact_mod_cast hhM)
  refine key.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hLpos.le))
  have hLe' : 1 / L ≤ e1 := by
    rw [div_le_iff₀ he10] at hLe
    rw [div_le_iff₀ hL0]; linarith
  have hL1 : 1 / L ≤ 1 := by rw [div_le_one hL0]; linarith
  have hL0' : 0 ≤ 1 / L := by positivity
  have t1 : 1 / H ^ 2 ≤ e1 := by
    refine le_trans ?_ hLe'
    have : L ≤ H ^ 2 := by nlinarith
    exact one_div_le_one_div_of_le hL0 this
  have t2 : (lo ^ (-(0.005 : ℝ))) ^ 2 ≤ e1 := by
    have : (lo ^ (-(0.005 : ℝ))) ^ 2 = 1 / lo ^ (0.01 : ℝ) := by
      rw [pow_two, ← Real.rpow_add hlo0, one_div, ← Real.rpow_neg hlo0.le]; norm_num
    rw [this, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ he10] at h3
    linarith
  have t3 : (T / H) ^ 4 ≤ e1 := by
    have : T / H = 1 / L := by rw [hH]; field_simp
    rw [this]
    refine le_trans ?_ hLe'
    calc (1 / L) ^ 4 ≤ (1 / L) ^ 1 := pow_le_pow_of_le_one hL0' hL1 (by norm_num)
      _ = 1 / L := pow_one _
  calc K * (1 / H ^ 2 + e1 + (lo ^ (-(0.005 : ℝ))) ^ 2 + (T / H) ^ 4) ≤ K * (e1 + e1 + e1 + e1) := by
        gcongr
    _ = e := by rw [he1]; field_simp; norm_num

end E424
end

section
/-
# Lemma 34, auxiliary: splitting over a family, and the high-band integral

`Fp_sq_le`: `F_N` is its `S`-average plus `Err`, and Cauchy-Schwarz with weights `1/s` bounds the average.
`highband_integral`: an integral over a set of `t` covered by intervals `[k, k+1)`, `k ∈ 𝒦`, is at most
twice the bound of L33 (the two parities of `k` are 1-separated classes; integrate over the shift `σ ∈ [0,1)`).
-/

open Finset MeasureTheory

namespace E424

/-- `‖a + b‖² ≤ 2‖a‖² + 2‖b‖²`. -/
private lemma sq_norm_add_le_two' (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_add_le a b
  nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg (a + b), sq_nonneg (‖a‖ - ‖b‖)]

/-- Pointwise splitting of `F_N` over a family `S` (all `s ≥ 1`, `m_S > 0`):
`‖F_N(t)‖² ≤ 2‖Err_N^S(t)‖² + 2 m_S⁻¹ ∑_{s ∈ S} s⁻¹ ‖F_{N/s}(t)‖²`. -/
private lemma Fp_sq_le (S : Finset ℕ) (hm : 0 < ms S) (hS : ∀ s ∈ S, 1 ≤ s) (N t : ℝ) :
    ‖Fp N t‖ ^ 2 ≤ 2 * ‖Err S N t‖ ^ 2 +
      2 * ((ms S)⁻¹ * ∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖ ^ 2) := by
  set X : ℂ := ((ms S)⁻¹ : ℝ) * ∑ s ∈ S, ((1 / s : ℝ) : ℂ) * nit s t * Fp (N / s) t with hX
  have hdec : Fp N t = Err S N t + X := by
    unfold Err; rw [hX]; ring
  have h1 : ‖X‖ ≤ (ms S)⁻¹ * ∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖ := by
    rw [hX, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (ms_nonneg S))]
    gcongr
    refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
    rw [norm_mul, norm_mul, norm_nit, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (s : ℝ))]
  -- Cauchy-Schwarz (Titu form) with weights `1/s`
  have hpos : ∀ s ∈ S, 0 < 1 / (s : ℝ) := fun s hs => by
    have : (1 : ℝ) ≤ s := by exact_mod_cast hS s hs
    positivity
  have hms : ∑ s ∈ S, (1 / (s : ℝ)) = ms S := rfl
  have hg : ∀ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖ ^ 2 =
      ((1 / (s : ℝ)) * ‖Fp (N / s) t‖) ^ 2 / (1 / (s : ℝ)) := by
    intro s hs
    have : (0 : ℝ) < 1 / (s : ℝ) := hpos s hs
    field_simp
  have titu : (∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖) ^ 2 / ms S ≤
      ∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖ ^ 2 := by
    have := Finset.sq_sum_div_le_sum_sq_div S (fun s : ℕ => (1 / (s : ℝ)) * ‖Fp (N / s) t‖)
      (g := fun s : ℕ => 1 / (s : ℝ)) hpos
    rw [hms] at this
    refine this.trans (le_of_eq (sum_congr rfl fun s hs => ?_))
    exact (hg s hs).symm
  have hq : (∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖) ^ 2 ≤
      ms S * ∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖ ^ 2 := by
    rw [div_le_iff₀ hm] at titu
    rw [mul_comm]; exact titu
  have hX2 : ‖X‖ ^ 2 ≤ (ms S)⁻¹ * ∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖ ^ 2 := by
    have hn : 0 ≤ ‖X‖ := norm_nonneg _
    have hsq : ‖X‖ ^ 2 ≤ ((ms S)⁻¹ * ∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖) ^ 2 :=
      pow_le_pow_left₀ hn h1 2
    have hmsinv : (ms S)⁻¹ ^ 2 * ms S = (ms S)⁻¹ := by field_simp
    calc ‖X‖ ^ 2 ≤ (ms S)⁻¹ ^ 2 * (∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖) ^ 2 := by
          refine hsq.trans (le_of_eq ?_); ring
      _ ≤ (ms S)⁻¹ ^ 2 * (ms S * ∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hq (sq_nonneg _)
      _ = (ms S)⁻¹ * ∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖ ^ 2 := by
          rw [show (ms S)⁻¹ ^ 2 * (ms S * ∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖ ^ 2) =
            ((ms S)⁻¹ ^ 2 * ms S) * ∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖ ^ 2 by ring, hmsinv]
  have hsplit := sq_norm_add_le_two' (Err S N t) X
  rw [hdec]
  linarith

/-- Continuity of `t ↦ ‖F_N(t)‖²` and of `t ↦ ‖Err_N^S(t)‖²`. -/
private lemma continuous_normsq_Fp (N : ℝ) : Continuous fun t => ‖Fp N t‖ ^ 2 :=
  (continuous_Fp N).norm.pow 2

private lemma continuous_normsq_Err (S : Finset ℕ) (N : ℝ) : Continuous fun t => ‖Err S N t‖ ^ 2 :=
  (continuous_Err S N).norm.pow 2

/-- An integral of a continuous function over a bounded set is integrable. -/
private lemma integrableOn_of_subset_Icc {f : ℝ → ℝ} (hf : Continuous f) {A : Set ℝ} {M : ℝ}
    (hA : A ⊆ Set.Icc (-M) M) : IntegrableOn f A :=
  (hf.integrableOn_Icc).mono_set hA

/-- Integrating `Fp_sq_le` over a bounded set. -/
private lemma Fp_sq_setIntegral_le (S : Finset ℕ) (hm : 0 < ms S) (hS : ∀ s ∈ S, 1 ≤ s) (N : ℝ)
    {A : Set ℝ} {M : ℝ} (hA : A ⊆ Set.Icc (-M) M) :
    (∫ t in A, ‖Fp N t‖ ^ 2) ≤
      2 * (∫ t in A, ‖Err S N t‖ ^ 2) +
        2 * ((ms S)⁻¹ * ∑ s ∈ S, (1 / (s : ℝ)) * ∫ t in A, ‖Fp (N / s) t‖ ^ 2) := by
  have hI : ∀ s ∈ S, IntegrableOn (fun t => ‖Fp (N / s) t‖ ^ 2) A := fun s _ =>
    integrableOn_of_subset_Icc (continuous_normsq_Fp _) hA
  have hE : IntegrableOn (fun t => ‖Err S N t‖ ^ 2) A :=
    integrableOn_of_subset_Icc (continuous_normsq_Err S N) hA
  have hF : IntegrableOn (fun t => ‖Fp N t‖ ^ 2) A :=
    integrableOn_of_subset_Icc (continuous_normsq_Fp N) hA
  have hSum : IntegrableOn (fun t => ∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖ ^ 2) A :=
    integrable_finsetSum _ fun s hs => Integrable.const_mul (hI s hs) _
  have hR : IntegrableOn (fun t => (ms S)⁻¹ * ∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖ ^ 2) A :=
    Integrable.const_mul hSum _
  have hRHS : IntegrableOn (fun t => 2 * ‖Err S N t‖ ^ 2 +
      2 * ((ms S)⁻¹ * ∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖ ^ 2)) A :=
    Integrable.add (Integrable.const_mul hE 2) (Integrable.const_mul hR 2)
  have hsumI : ∫ t in A, ∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖ ^ 2 =
      ∑ s ∈ S, (1 / (s : ℝ)) * ∫ t in A, ‖Fp (N / s) t‖ ^ 2 := by
    rw [integral_finsetSum _ fun s hs => Integrable.const_mul (hI s hs) _]
    exact sum_congr rfl fun s _ => integral_const_mul _ _
  calc (∫ t in A, ‖Fp N t‖ ^ 2)
      ≤ ∫ t in A, (2 * ‖Err S N t‖ ^ 2 +
          2 * ((ms S)⁻¹ * ∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖ ^ 2)) :=
        setIntegral_mono hF hRHS fun t => Fp_sq_le S hm hS N t
    _ = 2 * (∫ t in A, ‖Err S N t‖ ^ 2) +
          2 * ((ms S)⁻¹ * ∑ s ∈ S, (1 / (s : ℝ)) * ∫ t in A, ‖Fp (N / s) t‖ ^ 2) := by
        have hA2 : ∫ t in A, (2 * ‖Err S N t‖ ^ 2 +
            2 * ((ms S)⁻¹ * ∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖ ^ 2)) =
            2 * (∫ t in A, ‖Err S N t‖ ^ 2) + 2 * (∫ t in A, (ms S)⁻¹ * ∑ s ∈ S,
              (1 / (s : ℝ)) * ‖Fp (N / s) t‖ ^ 2) := by
          rw [integral_add (Integrable.const_mul hE 2) (Integrable.const_mul hR 2),
            integral_const_mul, integral_const_mul]
        have hA3 : ∫ t in A, (ms S)⁻¹ * ∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖ ^ 2 =
            (ms S)⁻¹ * ∫ t in A, ∑ s ∈ S, (1 / (s : ℝ)) * ‖Fp (N / s) t‖ ^ 2 :=
          integral_const_mul _ _
        rw [hA2, hA3, hsumI]

/-- Distinct integer shifts `k + x`, `k' + x` are 1-separated. -/
private lemma one_le_abs_int_shift {k k' : ℤ} (hne : k ≠ k') (x : ℝ) :
    1 ≤ |((k : ℝ) + x) - ((k' : ℝ) + x)| := by
  have hz : (k - k' : ℤ) ≠ 0 := sub_ne_zero.2 hne
  have h1 : (1 : ℝ) ≤ |((k - k' : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  have h2 : ((k : ℝ) + x) - ((k' : ℝ) + x) = ((k - k' : ℤ) : ℝ) := by push_cast; ring
  rw [h2]; exact h1

/-- An integral of `‖F_Y‖²` over a set `A` in `[-M, M]` that is covered by the unit intervals
`[k, k+1)`, `k ∈ 𝒦`, is at most `R`, provided `R` bounds `∑ ‖F_Y(t)‖²` over every 1-separated
set of frequencies in the L33 range with at most `Y^{0.012}` points. The unit cells are shifted by
`x ∈ [0,1)` (`k + x`), so each `x` gives one such set, and integrating over `x` costs nothing. -/
private lemma highband_integral {Y R M : ℝ} {A : Set ℝ} (hA : A ⊆ Set.Icc (-M) M) {𝒦 : Finset ℤ}
    (hcov : ∀ t ∈ A, ⌊t⌋ ∈ 𝒦) (hcard : (𝒦.card : ℝ) ≤ Y ^ (0.012 : ℝ))
    (hrange : ∀ t ∈ A, Y ^ (1.03 : ℝ) + 1 ≤ |t| ∧ |t| + 1 ≤ Y ^ (1.86 : ℝ))
    (hL : ∀ τ : Finset ℝ, (∀ t ∈ τ, Y ^ (1.03 : ℝ) ≤ |t| ∧ |t| ≤ Y ^ (1.86 : ℝ)) →
      (∀ t ∈ τ, ∀ t' ∈ τ, t ≠ t' → 1 ≤ |t - t'|) → (τ.card : ℝ) ≤ Y ^ (0.012 : ℝ) →
      ∑ t ∈ τ, ‖Fp Y t‖ ^ 2 ≤ R) :
    ∫ t in A, ‖Fp Y t‖ ^ 2 ≤ R := by
  classical
  set 𝒦' := 𝒦.filter (fun k => ∃ t ∈ A, ⌊t⌋ = k) with h𝒦'
  have hcov' : ∀ t ∈ A, ∃ k ∈ 𝒦', (k : ℝ) ≤ t ∧ t < (k : ℝ) + 1 := fun t ht =>
    ⟨⌊t⌋, mem_filter.2 ⟨hcov t ht, t, ht, rfl⟩, Int.floor_le t, Int.lt_floor_add_one t⟩
  have hsub1 : A ⊆ ⋃ k ∈ 𝒦', Set.Ico (k : ℝ) (k + 1) := fun t ht => by
    obtain ⟨k, hk, h1, h2⟩ := hcov' t ht
    exact Set.mem_iUnion₂.2 ⟨k, hk, h1, h2⟩
  have hbd : (⋃ k ∈ 𝒦', Set.Ico (k : ℝ) (k + 1)) ⊆ Set.Icc (-M - 1) (M + 1) := by
    intro t ht
    obtain ⟨k, hk, htk⟩ := Set.mem_iUnion₂.1 ht
    obtain ⟨t0, ht0, hk0⟩ := (mem_filter.1 hk).2
    obtain ⟨h0a, h0b⟩ := hA ht0
    have h1 : (k : ℝ) ≤ t0 := by rw [← hk0]; exact Int.floor_le t0
    have h2 : t0 < (k : ℝ) + 1 := by rw [← hk0]; exact Int.lt_floor_add_one t0
    constructor <;> linarith [htk.1, htk.2]
  have hInt : IntegrableOn (fun t => ‖Fp Y t‖ ^ 2) (⋃ k ∈ 𝒦', Set.Ico (k : ℝ) (k + 1)) :=
    (continuous_normsq_Fp Y).integrableOn_Icc.mono_set hbd
  have hmono : ∫ t in A, ‖Fp Y t‖ ^ 2 ≤ ∫ t in (⋃ k ∈ 𝒦', Set.Ico (k : ℝ) (k + 1)), ‖Fp Y t‖ ^ 2 :=
    setIntegral_mono_set hInt (ae_of_all _ fun t => (by positivity : (0 : ℝ) ≤ ‖Fp Y t‖ ^ 2))
      (ae_of_all _ fun t ht => hsub1 ht)
  have hsplit : ∫ t in (⋃ k ∈ 𝒦', Set.Ico (k : ℝ) (k + 1)), ‖Fp Y t‖ ^ 2 =
      ∑ k ∈ 𝒦', ∫ t in Set.Ico (k : ℝ) (k + 1), ‖Fp Y t‖ ^ 2 := by
    refine integral_biUnion_finset 𝒦' (fun k _ => measurableSet_Ico) (fun k _ k' _ hne => ?_)
      (fun k _ => ?_)
    · refine Set.disjoint_left.2 fun t h1 h2 => ?_
      have a1 : (k : ℝ) < (k' : ℝ) + 1 := by linarith [h1.1, h2.2]
      have a2 : (k' : ℝ) < (k : ℝ) + 1 := by linarith [h2.1, h1.2]
      have b1 : k < k' + 1 := by exact_mod_cast a1
      have b2 : k' < k + 1 := by exact_mod_cast a2
      exact hne (by omega)
    · exact (continuous_normsq_Fp Y).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hk1 : ∀ k : ℤ, ∫ t in Set.Ico (k : ℝ) (k + 1), ‖Fp Y t‖ ^ 2 =
      ∫ x in (0 : ℝ)..1, ‖Fp Y ((k : ℝ) + x)‖ ^ 2 := by
    intro k
    have h := intervalIntegral.integral_comp_add_left (a := 0) (b := 1)
      (fun t : ℝ => ‖Fp Y t‖ ^ 2) (k : ℝ)
    simp only [add_zero] at h
    rw [h, intervalIntegral.integral_of_le (by linarith), integral_Ico_eq_integral_Ioc]
  have hcont : ∀ k : ℤ, Continuous fun x : ℝ => ‖Fp Y ((k : ℝ) + x)‖ ^ 2 := fun k =>
    (continuous_normsq_Fp Y).comp (continuous_const.add continuous_id)
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∑ k ∈ 𝒦', ‖Fp Y ((k : ℝ) + x)‖ ^ 2 ≤ R := by
    intro x hx
    have hinj : Set.InjOn (fun k : ℤ => (k : ℝ) + x) ↑𝒦' := fun a _ b _ h => by
      have : (a : ℝ) = b := by simp only at h; linarith
      exact_mod_cast this
    have hτsum : ∑ t ∈ 𝒦'.image (fun k : ℤ => (k : ℝ) + x), ‖Fp Y t‖ ^ 2 =
        ∑ k ∈ 𝒦', ‖Fp Y ((k : ℝ) + x)‖ ^ 2 := Finset.sum_image hinj
    rw [← hτsum]
    refine hL _ ?_ ?_ ?_
    · intro t ht
      obtain ⟨k, hk, rfl⟩ := mem_image.1 ht
      obtain ⟨t0, ht0, hk0⟩ := (mem_filter.1 hk).2
      have hA0 := hrange t0 ht0
      have c1 : (k : ℝ) ≤ t0 := by rw [← hk0]; exact Int.floor_le t0
      have c2 : t0 < (k : ℝ) + 1 := by rw [← hk0]; exact Int.lt_floor_add_one t0
      have hd : |t0 - ((k : ℝ) + x)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
      have e1 := abs_sub_abs_le_abs_sub t0 ((k : ℝ) + x)
      have e2 := abs_sub_abs_le_abs_sub ((k : ℝ) + x) t0
      have hd' : |((k : ℝ) + x) - t0| ≤ 1 := by rw [abs_sub_comm]; exact hd
      exact ⟨by linarith [hA0.1], by linarith [hA0.2]⟩
    · intro t ht t' ht' hne
      obtain ⟨k, -, rfl⟩ := mem_image.1 ht
      obtain ⟨k', -, rfl⟩ := mem_image.1 ht'
      exact one_le_abs_int_shift (fun h => hne (by rw [h])) x
    · exact (Nat.cast_le.2 (card_image_le.trans (card_filter_le _ _))).trans hcard
  have hint : ∫ x in (0 : ℝ)..1, ∑ k ∈ 𝒦', ‖Fp Y ((k : ℝ) + x)‖ ^ 2 ≤ ∫ _ in (0 : ℝ)..1, R := by
    refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const
      (fun x hx => hpt x hx)
    exact (continuous_finsetSum 𝒦' fun k _ => hcont k).intervalIntegrable 0 1
  calc ∫ t in A, ‖Fp Y t‖ ^ 2 ≤ ∫ t in (⋃ k ∈ 𝒦', Set.Ico (k : ℝ) (k + 1)), ‖Fp Y t‖ ^ 2 := hmono
    _ = ∑ k ∈ 𝒦', ∫ t in Set.Ico (k : ℝ) (k + 1), ‖Fp Y t‖ ^ 2 := hsplit
    _ = ∫ x in (0 : ℝ)..1, ∑ k ∈ 𝒦', ‖Fp Y ((k : ℝ) + x)‖ ^ 2 := by
        rw [intervalIntegral.integral_finsetSum fun k _ => (hcont k).intervalIntegrable 0 1]
        exact sum_congr rfl fun k _ => hk1 k
    _ ≤ ∫ _ in (0 : ℝ)..1, R := hint
    _ = R := by simp

end E424
end

section
/-
# Lemma 34, auxiliary 2: the dyadic overlap, Jensen for the L33 average, and Proposition D on `W / s`

`dy_sum_bound`: summing `g(y)/N` over the dyadic scales `N = 2^k ∈ 𝒩(W)`, with `y ∈ sS(N/s)`, is at most
`(40/s)` times the `1/y`-weighted sum of `g` over the window `W / s`.
`jensen_centred`: `(b - H-average)²` is at most the average of `ind(b(y+j) ≠ b y)`, for 0/1 `b`.
`sum_pts_le`: that average summed over `W / s`, weighted by `1/y`, is `len * D_{W/s}` (Proposition D(ii)).
-/

open Finset MeasureTheory

namespace E424

/-- At most five dyadic `2^k` lie in `[P/8, P/2)`-type windows: `P ≤ 8·2^k` and `2^k < 2P` for at most 5 `k`. -/
private lemma dyadic_window_card (P : ℕ) (hP : 0 < P) (T : Finset ℕ) :
    (T.filter fun k => P ≤ 8 * 2 ^ k ∧ 2 ^ k < 2 * P).card ≤ 5 := by
  set L := Nat.log 2 P with hL
  have hsub : T.filter (fun k => P ≤ 8 * 2 ^ k ∧ 2 ^ k < 2 * P) ⊆ Finset.Ico (L - 3) (L + 2) := by
    intro k hk
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hk
    rw [mem_Ico]
    have a1 : 2 ^ L ≤ P := Nat.pow_log_le_self 2 hP.ne'
    have a2 : P < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) P
    have b1 : 2 ^ L ≤ 2 ^ (k + 3) := by
      refine a1.trans (h1.trans ?_)
      rw [pow_add]; omega
    have b2 : 2 ^ k < 2 ^ (L + 2) := by
      refine h2.trans ?_
      rw [pow_add]; omega
    have c1 : L ≤ k + 3 := (Nat.pow_le_pow_iff_right (by norm_num)).1 b1
    have c2 : k < L + 2 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 b2
    constructor <;> omega
  refine (card_le_card hsub).trans ?_
  rw [Nat.card_Ico]; omega

/-- For `y ∈ sS Y`: `y ≤ 8Y`, `Y < 2y`, and `y ≥ 1` once `Y > 0`. -/
private lemma mem_sS_bounds {Y : ℝ} {y : ℕ} (hY : 0 < Y) (hy : y ∈ sS Y) :
    (y : ℝ) ≤ 8 * Y ∧ Y < 2 * y ∧ 1 ≤ y := by
  unfold sS at hy
  obtain ⟨h1, h2⟩ := mem_Ioc.1 hy
  have hA : (y : ℝ) ≤ 8 * Y := by
    have : (⌊8 * Y⌋₊ : ℝ) ≤ 8 * Y := Nat.floor_le (by positivity)
    have hy' : (y : ℝ) ≤ (⌊8 * Y⌋₊ : ℝ) := by exact_mod_cast h2
    linarith
  have hB : Y / 2 < (y : ℝ) := by
    have : Y / 2 < (⌊Y / 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hy' : (⌊Y / 2⌋₊ : ℝ) + 1 ≤ (y : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h1
    linarith
  refine ⟨hA, by linarith, ?_⟩
  by_contra hc
  have h0 : y = 0 := by omega
  subst h0
  simp at hB
  linarith

/-- Natural-number form of `y ∈ sS(2^k/s)`: `s y ≤ 8·2^k < 16 s y`-type bounds, and `y ≥ 1`. -/
private lemma sS_nat_bounds (k s : ℕ) (hs : 1 ≤ s) {y : ℕ} (hy : y ∈ sS ((2 : ℝ) ^ k / s)) :
    s * y ≤ 8 * 2 ^ k ∧ 2 ^ k < 2 * (s * y) ∧ 1 ≤ y := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  obtain ⟨hA, hB, hy1⟩ := mem_sS_bounds (by positivity) hy
  have h1 : (s : ℝ) * y ≤ 8 * 2 ^ k :=
    calc (s : ℝ) * y ≤ s * (8 * ((2 : ℝ) ^ k / s)) := mul_le_mul_of_nonneg_left hA hs0.le
      _ = 8 * 2 ^ k := by field_simp
  have h2 : (2 : ℝ) ^ k < 2 * (s * y) :=
    calc (2 : ℝ) ^ k = s * ((2 : ℝ) ^ k / s) := by field_simp
      _ < s * (2 * y) := mul_lt_mul_of_pos_left hB hs0
      _ = 2 * (s * y) := by ring
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, hy1⟩

/-- The pieces `sS(2^k/s)` for `k ∈ 𝒩(W)` lie in the window `W / s`. -/
private lemma sS_sub_div_pts (W : Win) (hlo : 0 < W.lo) (s : ℕ) (hs : 1 ≤ s) (k : ℕ)
    (hk : 4 * W.lo ≤ 2 ^ k ∧ 16 * (2 : ℝ) ^ k ≤ W.hi) :
    sS ((2 : ℝ) ^ k / s) ⊆ (W.div s).pts := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  intro y hy
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k / s := by positivity
  obtain ⟨hA, hB, hy1⟩ := mem_sS_bounds hpos hy
  have hyR : (0 : ℝ) < y := by exact_mod_cast hy1
  have hB' : (2 : ℝ) ^ k < 2 * y * s := (div_lt_iff₀ hs0).1 hB
  have hA' : (y : ℝ) * s ≤ 8 * 2 ^ k :=
    calc (y : ℝ) * s ≤ 8 * ((2 : ℝ) ^ k / s) * s := mul_le_mul_of_nonneg_right hA hs0.le
      _ = 8 * 2 ^ k := by field_simp
  rw [Win.mem_pts (W := W.div s) (div_nonneg hlo.le hs0.le)
    (div_nonneg (hlo.trans_le (by linarith [hk.1, (by positivity : (0 : ℝ) ≤ 2 ^ k)])).le hs0.le)]
  constructor
  · show W.lo / s < y
    rw [div_lt_iff₀ hs0]
    nlinarith [hk.1, hB']
  · show (y : ℝ) ≤ W.hi / s
    rw [le_div_iff₀ hs0]
    nlinarith [hk.2, hA']

/-- The overlap of the dyadic pieces `sS(2^k/s)`: `1/2^k ≤ 8/(s y)` on each piece, and each `y`
lies in at most five of them. -/
private lemma dy_sum_bound (W : Win) (hlo : 0 < W.lo) (s : ℕ) (hs : 1 ≤ s) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) :
    ∑ k ∈ W.dy, (1 / (2 : ℝ) ^ k) * ∑ y ∈ sS ((2 : ℝ) ^ k / s), g y ≤
      (40 / (s : ℝ)) * ∑ y ∈ (W.div s).pts, g y / y := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  set h : ℕ → ℝ := fun y => 8 / (s : ℝ) * (g y / y) with hh
  have hh0 : ∀ y, 0 ≤ h y := fun y =>
    mul_nonneg (by positivity) (div_nonneg (hg y) (Nat.cast_nonneg y))
  have step1 : ∀ k ∈ W.dy, (1 / (2 : ℝ) ^ k) * ∑ y ∈ sS ((2 : ℝ) ^ k / s), g y ≤
      ∑ y ∈ sS ((2 : ℝ) ^ k / s), h y := by
    intro k _
    rw [Finset.mul_sum]
    refine sum_le_sum fun y hy => ?_
    obtain ⟨hle, -, hy1⟩ := sS_nat_bounds k s hs hy
    have hyR : (1 : ℝ) ≤ y := by exact_mod_cast hy1
    have hle' : (s : ℝ) * y ≤ 8 * 2 ^ k := by exact_mod_cast hle
    have key : 1 / (2 : ℝ) ^ k ≤ 8 / (s : ℝ) / y := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc 1 / (2 : ℝ) ^ k * g y ≤ 8 / (s : ℝ) / y * g y := mul_le_mul_of_nonneg_right key (hg y)
      _ = h y := by simp only [hh]; ring
  have hcount : ∀ y : ℕ, (W.dy.filter fun k => y ∈ sS ((2 : ℝ) ^ k / s)).card ≤ 5 := by
    intro y
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · have : W.dy.filter (fun k => 0 ∈ sS ((2 : ℝ) ^ k / s)) = ∅ := by
        ext k
        simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ h0
        have := (sS_nat_bounds k s hs h0).2.2
        omega
      rw [this]; simp
    · refine (card_le_card ?_).trans (dyadic_window_card (s * y) (by positivity) W.dy)
      intro k hk
      obtain ⟨hk1, hk2⟩ := mem_filter.1 hk
      obtain ⟨hb1, hb2, -⟩ := sS_nat_bounds k s hs hk2
      exact mem_filter.2 ⟨hk1, hb1, hb2⟩
  calc ∑ k ∈ W.dy, (1 / (2 : ℝ) ^ k) * ∑ y ∈ sS ((2 : ℝ) ^ k / s), g y
      ≤ ∑ k ∈ W.dy, ∑ y ∈ sS ((2 : ℝ) ^ k / s), h y := sum_le_sum step1
    _ = ∑ k ∈ W.dy, ∑ y ∈ (W.div s).pts, if y ∈ sS ((2 : ℝ) ^ k / s) then h y else 0 := by
        refine sum_congr rfl fun k hk => ?_
        rw [sum_ite_mem, inter_eq_right.2]
        intro y hy
        exact sS_sub_div_pts W hlo s hs k (dy_spec hk) hy
    _ = ∑ y ∈ (W.div s).pts, ∑ k ∈ W.dy, if y ∈ sS ((2 : ℝ) ^ k / s) then h y else 0 :=
        sum_comm
    _ = ∑ y ∈ (W.div s).pts, ((W.dy.filter fun k => y ∈ sS ((2 : ℝ) ^ k / s)).card : ℝ) * h y := by
        refine sum_congr rfl fun y _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ (W.div s).pts, 5 * h y :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hcount y) (hh0 y)
    _ = (40 / (s : ℝ)) * ∑ y ∈ (W.div s).pts, g y / y := by
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        simp only [hh]
        ring

/-- Jensen for the L33 centring: for a `0/1` sequence `b`, `(b y - H-average)²` is at most the average
of the indicators `ind (b (y + j) ≠ b y)` over `j < H`. -/
private lemma jensen_centred (b : ℕ → ℝ) (hb : ∀ n, b n = 0 ∨ b n = 1) {H : ℕ} (hH : 1 ≤ H) (y : ℕ) :
    (b y - (∑ j ∈ range H, b (y + j)) / H) ^ 2 ≤
      (1 / (H : ℝ)) * ∑ j ∈ range H, ind (b (y + j) ≠ b y) := by
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hsum : b y - (∑ j ∈ range H, b (y + j)) / H =
      (1 / (H : ℝ)) * ∑ j ∈ range H, (b y - b (y + j)) := by
    have h1 : ∑ j ∈ range H, (b y - b (y + j)) = H * b y - ∑ j ∈ range H, b (y + j) := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    rw [h1]
    field_simp
  have hCS := sq_sum_le_card_mul_sum_sq (s := range H) (f := fun j => b y - b (y + j))
  rw [card_range] at hCS
  have hsq : ∑ j ∈ range H, (b y - b (y + j)) ^ 2 = ∑ j ∈ range H, ind (b (y + j) ≠ b y) := by
    refine sum_congr rfl fun j _ => ?_
    rcases hb y with h1 | h1 <;> rcases hb (y + j) with h2 | h2 <;>
      simp [ind, h1, h2] <;> norm_num
  rw [hsum, ← hsq]
  calc ((1 / (H : ℝ)) * ∑ j ∈ range H, (b y - b (y + j))) ^ 2
      = (1 / (H : ℝ)) ^ 2 * (∑ j ∈ range H, (b y - b (y + j))) ^ 2 := by ring
    _ ≤ (1 / (H : ℝ)) ^ 2 * ((H : ℝ) * ∑ j ∈ range H, (b y - b (y + j)) ^ 2) :=
        mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
    _ = (1 / (H : ℝ)) * ∑ j ∈ range H, (b y - b (y + j)) ^ 2 := by
        field_simp

/-- The `1/y`-weighted sum of the Jensen bound over the window `W / s`, with the averages of `F`
controlled by Proposition D(ii) on `W / s` (`j < H`, `1 ≤ j`, `D_{W/s}(j) ≤ e'`). -/
private lemma sum_pts_le (W : Win) (hlen : 0 < W.len) (s : ℕ) (hs : 1 ≤ s) {H : ℕ} (hH : 1 ≤ H)
    {e' : ℝ} (he' : 0 ≤ e') (hD : ∀ j, 1 ≤ j → j < H → (W.div s).D j ≤ e')
    (g : ℕ → ℝ) (hg : ∀ y, 0 ≤ g y ∧ g y ≤ (1 / (H : ℝ)) * ∑ j ∈ range H, ind (F (y + j) ≠ F y)) :
    ∑ y ∈ (W.div s).pts, g y / y ≤ W.len * e' := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hlen' : (W.div s).len = W.len := Win.len_div hs0.ne'
  have hpos' : 0 < (W.div s).len := hlen' ▸ hlen
  have hsumD : ∀ j, ∑ y ∈ (W.div s).pts, ind (F (y + j) ≠ F y) / y = W.len * (W.div s).D j := by
    intro j
    have hD : (W.div s).D j = (W.div s).sum (fun n => ind (F (n + j) ≠ F n)) / (W.div s).len := rfl
    rw [hD, ← hlen']
    field_simp
    rfl
  calc ∑ y ∈ (W.div s).pts, g y / y
      ≤ ∑ y ∈ (W.div s).pts, (1 / (H : ℝ)) * ∑ j ∈ range H, ind (F (y + j) ≠ F y) / y := by
        refine sum_le_sum fun y _ => ?_
        rcases Nat.eq_zero_or_pos y with rfl | hy
        · simp
        · have hy' : (0 : ℝ) < y := by exact_mod_cast hy
          calc g y / y ≤ ((1 / (H : ℝ)) * ∑ j ∈ range H, ind (F (y + j) ≠ F y)) / y :=
                div_le_div_of_nonneg_right (hg y).2 hy'.le
            _ = (1 / (H : ℝ)) * ∑ j ∈ range H, ind (F (y + j) ≠ F y) / y := by
                rw [mul_div_assoc, sum_div]
    _ = (1 / (H : ℝ)) * ∑ j ∈ range H, W.len * (W.div s).D j := by
        rw [← mul_sum, sum_comm]
        congr 1
        refine sum_congr rfl fun j _ => ?_
        exact hsumD j
    _ ≤ (1 / (H : ℝ)) * ∑ j ∈ range H, W.len * e' := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => ?_) (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ hlen.le
        rcases Nat.eq_zero_or_pos j with rfl | hj1
        · have h0 : (W.div s).D 0 = 0 := by simp [Win.D, Win.E, Win.sum, ind]
          rw [h0]; exact he'
        · exact hD j hj1 (mem_range.1 hj)
    _ = W.len * e' := by
        rw [sum_const, card_range, nsmul_eq_mul]
        field_simp

end E424
end

section
/-
# Lemma 34, auxiliary: exponent bookkeeping for the high band

For `lo` large and a dyadic scale `N ∈ [4 lo, lo^1.01]` and a family element `s ∈ [lo^0.45, lo^0.4545]`,
the frequency level `Y = N / s` lies in `[lo^0.5455, lo^0.56]`, and every hypothesis of L33 and L31 used
in `L34` follows from these two bounds. Everything here is a fact about real powers of `lo`.
-/

open Filter

namespace E424

/-- The level `Y = N / s` of a dyadic scale `N` and an element `s` of the macroscopic family. -/
private lemma level_bounds {lo N s : ℝ} (hlo : 1 ≤ lo) (hN1 : 4 * lo ≤ N) (hN2 : N ≤ lo ^ (1.01 : ℝ))
    (hs1 : lo ^ (0.45 : ℝ) ≤ s) (hs2 : s ≤ lo ^ (0.4545 : ℝ)) :
    lo ^ (0.5455 : ℝ) ≤ N / s ∧ N / s ≤ lo ^ (0.56 : ℝ) := by
  have hlo0 : 0 < lo := by linarith
  have hs0 : 0 < s := lt_of_lt_of_le (Real.rpow_pos_of_pos hlo0 _) hs1
  have split1 : lo ^ (0.4545 : ℝ) * lo ^ (0.5455 : ℝ) = lo := by
    rw [← Real.rpow_add hlo0]; norm_num
  have split2 : lo ^ (0.45 : ℝ) * lo ^ (0.56 : ℝ) = lo ^ (1.01 : ℝ) := by
    rw [← Real.rpow_add hlo0]; norm_num
  constructor
  · rw [le_div_iff₀ hs0]
    calc lo ^ (0.5455 : ℝ) * s ≤ lo ^ (0.5455 : ℝ) * lo ^ (0.4545 : ℝ) :=
          mul_le_mul_of_nonneg_left hs2 (by positivity)
      _ = lo := by rw [mul_comm, split1]
      _ ≤ N := by linarith
  · rw [div_le_iff₀ hs0]
    calc N ≤ lo ^ (1.01 : ℝ) := hN2
      _ = lo ^ (0.45 : ℝ) * lo ^ (0.56 : ℝ) := split2.symm
      _ ≤ s * lo ^ (0.56 : ℝ) := mul_le_mul_of_nonneg_right hs1 (by positivity)
      _ = lo ^ (0.56 : ℝ) * s := by ring

/-- All the exponent inequalities used by L34 at a level `Y = N / s` in the range of `level_bounds`. -/
private lemma range_facts {lo N Y : ℝ} (hlo : 1 ≤ lo) (hN1 : 4 * lo ≤ N) (hN2 : N ≤ lo ^ (1.01 : ℝ))
    (hY1 : lo ^ (0.5455 : ℝ) ≤ Y) (hY2 : Y ≤ lo ^ (0.56 : ℝ))
    (e2 : 2 ≤ lo ^ (0.0032 : ℝ)) (e4 : 2 ≤ lo ^ (0.00463 : ℝ)) :
    Y ^ (1.03 : ℝ) + 1 ≤ N ^ (0.58 : ℝ) ∧ N + 1 ≤ Y ^ (1.86 : ℝ) ∧
      N ^ (0.006 : ℝ) ≤ Y ^ (0.012 : ℝ) ∧ Y ^ (-0.003 : ℝ) ≤ (lo ^ (0.0015 : ℝ))⁻¹ := by
  have hlo0 : 0 < lo := by linarith
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.rpow_pos_of_pos hlo0 _) hY1
  have hN0 : 0 < N := by linarith
  have one_le_lo : ∀ a : ℝ, 0 ≤ a → 1 ≤ lo ^ a := fun a ha => Real.one_le_rpow hlo ha
  have hlo_le_N : lo ≤ N := by linarith
  -- (a) `Y^1.03 + 1 ≤ N^0.58`
  have hA1 : Y ^ (1.03 : ℝ) ≤ lo ^ (0.5768 : ℝ) := by
    calc Y ^ (1.03 : ℝ) ≤ (lo ^ (0.56 : ℝ)) ^ (1.03 : ℝ) :=
          Real.rpow_le_rpow hY0.le hY2 (by norm_num)
      _ = lo ^ (0.5768 : ℝ) := by rw [← Real.rpow_mul hlo0.le]; norm_num
  have hA2 : lo ^ (0.58 : ℝ) ≤ N ^ (0.58 : ℝ) :=
    Real.rpow_le_rpow hlo0.le hlo_le_N (by norm_num)
  have hA3 : lo ^ (0.58 : ℝ) = lo ^ (0.5768 : ℝ) * lo ^ (0.0032 : ℝ) := by
    rw [← Real.rpow_add hlo0]; norm_num
  have hA4 : 1 ≤ lo ^ (0.5768 : ℝ) := one_le_lo _ (by norm_num)
  have hA : Y ^ (1.03 : ℝ) + 1 ≤ N ^ (0.58 : ℝ) := by
    have : lo ^ (0.5768 : ℝ) + 1 ≤ lo ^ (0.58 : ℝ) := by
      rw [hA3]; nlinarith
    linarith
  -- (b) `N + 1 ≤ Y^1.86`
  have hB1 : (lo ^ (0.5455 : ℝ)) ^ (1.86 : ℝ) ≤ Y ^ (1.86 : ℝ) :=
    Real.rpow_le_rpow (Real.rpow_nonneg hlo0.le _) hY1 (by norm_num)
  have hB2 : (lo ^ (0.5455 : ℝ)) ^ (1.86 : ℝ) = lo ^ (1.01463 : ℝ) := by
    rw [← Real.rpow_mul hlo0.le]; norm_num
  have hB3 : lo ^ (1.01 : ℝ) * lo ^ (0.00463 : ℝ) = lo ^ (1.01463 : ℝ) := by
    rw [← Real.rpow_add hlo0]; norm_num
  have hB : N + 1 ≤ Y ^ (1.86 : ℝ) := by
    have h1 : N + 1 ≤ 2 * lo ^ (1.01 : ℝ) := by linarith
    have h2 : 2 * lo ^ (1.01 : ℝ) ≤ lo ^ (1.01 : ℝ) * lo ^ (0.00463 : ℝ) := by
      nlinarith [Real.rpow_pos_of_pos hlo0 (1.01 : ℝ)]
    linarith
  -- (c) `N^0.006 ≤ Y^0.012`
  have hC1 : N ^ (0.006 : ℝ) ≤ (lo ^ (1.01 : ℝ)) ^ (0.006 : ℝ) :=
    Real.rpow_le_rpow hN0.le hN2 (by norm_num)
  have hC2 : (lo ^ (1.01 : ℝ)) ^ (0.006 : ℝ) = lo ^ (0.00606 : ℝ) := by
    rw [← Real.rpow_mul hlo0.le]; norm_num
  have hC3 : (lo ^ (0.5455 : ℝ)) ^ (0.012 : ℝ) = lo ^ (0.006546 : ℝ) := by
    rw [← Real.rpow_mul hlo0.le]; norm_num
  have hC4 : Y ^ (0.012 : ℝ) ≥ (lo ^ (0.5455 : ℝ)) ^ (0.012 : ℝ) :=
    Real.rpow_le_rpow (Real.rpow_nonneg hlo0.le _) hY1 (by norm_num)
  have hC5 : lo ^ (0.00606 : ℝ) ≤ lo ^ (0.006546 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hlo (by norm_num)
  have hC : N ^ (0.006 : ℝ) ≤ Y ^ (0.012 : ℝ) := by linarith
  -- (d) `Y^(-0.003) ≤ (lo^0.0015)⁻¹`
  have hD1 : Y ^ (-0.003 : ℝ) ≤ (lo ^ (0.5455 : ℝ)) ^ (-0.003 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hlo0 _) hY1 (by norm_num)
  have hD2 : (lo ^ (0.5455 : ℝ)) ^ (-0.003 : ℝ) = lo ^ (-0.0016365 : ℝ) := by
    rw [← Real.rpow_mul hlo0.le]; norm_num
  have hD3 : lo ^ (-0.0016365 : ℝ) ≤ lo ^ (-0.0015 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hlo (by norm_num)
  have hD4 : lo ^ (-0.0015 : ℝ) = (lo ^ (0.0015 : ℝ))⁻¹ := by
    rw [Real.rpow_neg hlo0.le]
  exact ⟨hA, hB, hC, by linarith⟩

/-- Eventually in `lo`: every largeness condition of L34 holds. -/
private lemma asym_eventually (C e Y0 ND N31 : ℝ) :
    ∀ᶠ lo : ℝ in atTop, N31 ≤ lo ∧ 3 ≤ lo ∧ max (max Y0 ND) 3 ≤ lo ^ (0.5455 : ℝ) ∧
      2 ≤ lo ^ (0.0032 : ℝ) ∧ 2 ≤ lo ^ (0.00463 : ℝ) ∧ 16 * C / e ≤ lo ^ (0.0015 : ℝ) ∧
      32 * C / e + 2 ≤ Real.log lo := by
  filter_upwards [eventually_ge_atTop N31, eventually_ge_atTop (3 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.5455)).eventually_ge_atTop (max (max Y0 ND) 3),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.0032)).eventually_ge_atTop (2 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.00463)).eventually_ge_atTop (2 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.0015)).eventually_ge_atTop (16 * C / e),
    Real.tendsto_log_atTop.eventually_ge_atTop (32 * C / e + 2)] with lo h1 h2 h3 h4 h5 h6 h7
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

end E424
end

section
/-
# Section 8 of the outline: L34

On `𝒰`, the high-band mass of `F_N` is controlled by the Err terms of the macroscopic family `S3`
(pointwise Cauchy-Schwarz over `S3`), and the rest is L33 on each unit cell `[k, k+1)` covering `𝒰`
(L31), integrated over the shift `σ ∈ [0, 1)`. The dyadic sum is `dy_sum_bound`, and the remaining
`1/y`-weighted sum is Proposition D(ii) on `W / s` (`sum_pts_le`).
-/

open Finset MeasureTheory

namespace E424

/-- The L33 bound at level `Y` with `b = F`. -/
private noncomputable def hbR (C : ℝ) (H : ℕ) (Y : ℝ) : ℝ :=
  C / H + C * Y ^ (-(0.003 : ℝ)) + C / Y * ∑ y ∈ sS Y, (F y - (∑ j ∈ range H, F (y + j)) / H) ^ 2

/-- `1 ≤ H1 lo` once `log lo ≥ 1`. -/
private lemma one_le_H1 {lo : ℝ} (hlog : 1 ≤ Real.log lo) : 1 ≤ H1 lo := by
  unfold H1 K2
  exact one_le_pow₀ (one_le_pow₀ hlog)

/-- A window whose logarithmic length is at most `4η log lo` has `hi ≤ lo^1.004`. -/
private lemma hi_le_of_len {lo hi η : ℝ} (hlo : 1 ≤ lo) (hlt : lo < hi) (hη : 0 ≤ η) (hη1 : η ≤ 1 / 1000)
    (hlen : Real.log (hi / lo) ≤ 4 * η * Real.log lo) : hi ≤ lo ^ (1.004 : ℝ) := by
  have hlo0 : 0 < lo := by linarith
  have hpos : 0 < hi / lo := div_pos (by linarith) hlo0
  have h1 : hi / lo ≤ lo ^ (4 * η) :=
    calc hi / lo = Real.exp (Real.log (hi / lo)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp (4 * η * Real.log lo) := Real.exp_le_exp.2 hlen
      _ = lo ^ (4 * η) := by rw [Real.rpow_def_of_pos hlo0]; ring_nf
  have h2 : hi ≤ lo * lo ^ (4 * η) := by rwa [div_le_iff₀ hlo0, mul_comm] at h1
  have h3 : lo * lo ^ (4 * η) = lo ^ (1 + 4 * η) := by
    rw [Real.rpow_add hlo0, Real.rpow_one]
  have h4 : lo ^ (1 + 4 * η) ≤ lo ^ (1.004 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hlo (by linarith)
  linarith

/-- `lo / s ≥ lo^0.5455` when `s ≤ lo^0.4545`. -/
private lemma lo_div_ge {lo s : ℝ} (hlo : 1 ≤ lo) (hs0 : 0 < s) (hs2 : s ≤ lo ^ (0.4545 : ℝ)) :
    lo ^ (0.5455 : ℝ) ≤ lo / s := by
  have hlo0 : 0 < lo := by linarith
  have split1 : lo ^ (0.4545 : ℝ) * lo ^ (0.5455 : ℝ) = lo := by
    rw [← Real.rpow_add hlo0]; norm_num
  rw [le_div_iff₀ hs0]
  calc lo ^ (0.5455 : ℝ) * s ≤ lo ^ (0.5455 : ℝ) * lo ^ (0.4545 : ℝ) :=
        mul_le_mul_of_nonneg_left hs2 (by positivity)
    _ = lo := by rw [mul_comm, split1]

/-- `log s ≤ a · log lo` for `s ≤ lo^a`. -/
private lemma log_le_of_le_rpow {lo s a : ℝ} (hlo : 0 < lo) (hs0 : 0 < s) (hs : s ≤ lo ^ a) :
    Real.log s ≤ a * Real.log lo := by
  have := Real.log_le_log hs0 hs
  rwa [Real.log_rpow hlo] at this

set_option maxHeartbeats 1000000 in
/-- **Lemma 34** (on `𝒰`). -/
private theorem L34 (hL31_in : ∃ N0 : ℝ, ∀ lo ≥ N0, ∀ (cS : ℝ) (ρ : ℕ) (S : Finset ℕ), BlockFam cS (K2 lo) ρ S → ∀ N : ℝ, lo ≤ N → N ≤ lo ^ (1.01 : ℝ) → ∃ 𝒦 : Finset ℤ, (𝒦.card : ℝ) ≤ N ^ (0.006 : ℝ) ∧ ∀ t ∈ Ubad lo S, |t| ≤ N → ⌊t⌋ ∈ 𝒦) (hL33_in : ∃ C > 0, ∃ Y0 : ℝ, ∀ Y ≥ Y0, ∀ τ : Finset ℝ, (∀ t ∈ τ, Y ^ (1.03 : ℝ) ≤ |t| ∧ |t| ≤ Y ^ (1.86 : ℝ)) → (∀ t ∈ τ, ∀ t' ∈ τ, t ≠ t' → 1 ≤ |t - t'|) → (τ.card : ℝ) ≤ Y ^ (0.012 : ℝ) → ∀ hh : ℕ, 1 ≤ hh → (hh : ℝ) ≤ Real.log Y → ∀ b : ℕ → ℝ, (∀ n, 0 ≤ b n ∧ b n ≤ 1) → ∑ t ∈ τ, ‖∑ y ∈ Icc 1 ⌊4 * Y⌋₊, ((gw (y / Y) * b y / y : ℝ) : ℂ) * nit y t‖ ^ 2 ≤ C / hh + C * Y ^ (-(0.003 : ℝ)) + C / Y * ∑ y ∈ Ioc ⌊Y / 2⌋₊ ⌊8 * Y⌋₊, (b y - (∑ j ∈ range hh, b (y + j)) / hh) ^ 2) (hPropD_in : ∀ (η : ℝ), 0 < η → ∀ (C3 : ℕ) (e : ℝ), 0 < e → ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ Real.log W.lo ^ C3 → W.D h ≤ e) (η cS e : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 1000) (hc : 0 < cS) (he : 0 < e) :
    ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → W.len ≤ 4 * η * Real.log W.lo →
    ∀ (ρ : ℕ) (S2 S3 : Finset ℕ), ρ = 53 ∨ ρ = 23 → BlockFam cS (K2 W.lo) ρ S2 →
      MacroFam cS (1 / 100) (W.lo ^ (0.45 : ℝ)) ρ S3 →
      ∑ k ∈ W.dy, ∫ t in Ubad W.lo S2 ∩ Band W.lo (2 ^ k), ‖Fp (2 ^ k) t‖ ^ 2 ≤
        e * W.len + 2 * errSum W S3 := by
  obtain ⟨C, hC, Y0, hL33⟩ := hL33_in
  obtain ⟨N31, hL31⟩ := hL31_in
  obtain ⟨ND, hPD⟩ := hPropD_in η hη 1 (e / (160 * C)) (by positivity)
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 (asym_eventually C e Y0 ND N31)
  refine ⟨N0, fun W hW hlen ρ S2 S3 hρ hS2 hS3 => ?_⟩
  have hlo0 : 0 < W.lo := hW.lo_pos
  have hlo1 : (1 : ℝ) ≤ W.lo := by linarith [hW.three_le]
  have hlen_pos : 0 < W.len := hW.len_pos hη
  have hlt : W.lo < W.hi := hW.lo_lt
  obtain ⟨hN31W, -, hYnd, e2, e4, hxC, hHC⟩ := hN0 W.lo hW.le_lo
  have hYnd' := le_max_left (max Y0 ND) 3 |>.trans hYnd
  have hY0W : Y0 ≤ W.lo ^ (0.5455 : ℝ) := (le_max_left Y0 ND).trans (le_max_left _ 3 |>.trans hYnd)
  have hNDW : ND ≤ W.lo ^ (0.5455 : ℝ) := (le_max_right Y0 ND).trans (le_max_left _ 3 |>.trans hYnd)
  have hC0 : 0 < C := hC
  have hCe : 0 < C / e := div_pos hC0 he
  have hlog2 : 2 ≤ Real.log W.lo := by
    have : 0 ≤ 32 * C / e := by positivity
    linarith
  have hlog1 : 1 ≤ Real.log W.lo := by linarith
  -- the cell count, the dyadic-scale count, and the constants
  set H : ℕ := ⌊Real.log W.lo / 2⌋₊ with hHdef
  have hH1 : 1 ≤ H := Nat.le_floor (by norm_num; linarith)
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH1
  have hHle : (H : ℝ) ≤ Real.log W.lo / 2 := Nat.floor_le (by linarith)
  have hHge : Real.log W.lo / 2 - 1 ≤ H := by
    have := Nat.lt_floor_add_one (Real.log W.lo / 2); linarith
  have hHC : 16 * C / e ≤ (H : ℝ) := by
    have h32 : 32 * C / e = 2 * (16 * C / e) := by ring
    linarith
  have hxpos : 0 < W.lo ^ (0.0015 : ℝ) := Real.rpow_pos_of_pos hlo0 _
  have hCH : C / H ≤ e / 16 := by
    have h16 : 16 * C ≤ H * e := by rwa [div_le_iff₀ he] at hHC
    rw [div_le_iff₀ hHpos]; linarith
  have hCx : C / W.lo ^ (0.0015 : ℝ) ≤ e / 16 := by
    have h16 : 16 * C ≤ W.lo ^ (0.0015 : ℝ) * e := by rwa [div_le_iff₀ he] at hxC
    rw [div_le_iff₀ hxpos]; linarith
  -- the macroscopic family
  have hms : 0 < ms S3 := by
    have := hS3.mass
    have : 0 < cS * (1 / 100) := by positivity
    linarith
  have hs_mem := hS3.mem
  have hs_lo : ∀ s ∈ S3, W.lo ^ (0.45 : ℝ) ≤ (s : ℝ) := fun s hs => (hs_mem s hs).2.2.1
  have hs_hi : ∀ s ∈ S3, (s : ℝ) ≤ W.lo ^ (0.4545 : ℝ) := fun s hs => by
    have h := (hs_mem s hs).2.2.2.1
    have e1 : (W.lo ^ (0.45 : ℝ)) ^ (1 + 1 / 100 : ℝ) = W.lo ^ (0.4545 : ℝ) := by
      rw [← Real.rpow_mul hlo0.le]; norm_num
    rwa [e1] at h
  have hs1r : ∀ s ∈ S3, (1 : ℝ) ≤ s := fun s hs =>
    (Real.one_le_rpow hlo1 (by norm_num : (0 : ℝ) ≤ 0.45)).trans (hs_lo s hs)
  have hs1 : ∀ s ∈ S3, 1 ≤ s := fun s hs => by exact_mod_cast hs1r s hs
  have hs0 : ∀ s ∈ S3, (0 : ℝ) < s := fun s hs => by linarith [hs1r s hs]
  -- the 0/1 values of F
  have hF01 : ∀ n, F n = 0 ∨ F n = 1 := fun n => f_eq_zero_or_one (3 * n)
  have hFb : ∀ n, 0 ≤ F n ∧ F n ≤ 1 := fun n => ⟨F_nonneg n, F_le_one n⟩
  -- the L33 level bound, for a level `Y ≥ Y0` with `log Y ≥ H`
  have hH1band : 1 ≤ H1 W.lo := one_le_H1 hlog1
  -- Proposition D on the window `W / s`
  have hDs : ∀ s ∈ S3, ∀ j, 1 ≤ j → j < H → (W.div (s : ℝ)).D j ≤ e / (160 * C) := by
    intro s hs j hj1 hjH
    have hsr := hs1r s hs
    have hslo : 0 < (s : ℝ) := by linarith
    have hloS : Real.log W.lo / 2 ≤ Real.log (W.lo / s) := by
      rw [Real.log_div hlo0.ne' hslo.ne']
      have := log_le_of_le_rpow hlo0 hslo (hs_hi s hs)
      linarith
    have hAdm : (W.div (s : ℝ)).Adm η ND :=
      hW.div hη.le hlen (c := (s : ℝ)) hsr (by
        have := lo_div_ge hlo1 hslo (hs_hi s hs)
        show 3 ≤ W.lo / s
        linarith [hYnd', hYnd, (le_max_right (max Y0 ND) 3)]) (by
        have := lo_div_ge hlo1 hslo (hs_hi s hs)
        show ND ≤ W.lo / s
        linarith) (by
        show 4 / 8 * Real.log W.lo ≤ Real.log (W.lo / s)
        linarith)
    refine hPD (W.div (s : ℝ)) hAdm j hj1 ?_
    rw [pow_one]
    have : (H : ℝ) ≤ Real.log (W.div (s : ℝ)).lo := by
      show (H : ℝ) ≤ Real.log (W.lo / s)
      linarith
    exact (show (j : ℝ) ≤ H by exact_mod_cast hjH.le).trans this
  -- the level facts for each pair (dyadic scale, family element)
  have hfacts : ∀ k ∈ W.dy, ∀ s ∈ S3,
      (W.lo ^ (0.5455 : ℝ) ≤ (2 : ℝ) ^ k / s ∧ (2 : ℝ) ^ k / s ≤ W.lo ^ (0.56 : ℝ)) ∧
      ((2 : ℝ) ^ k / s) ^ (-(0.003 : ℝ)) ≤ (W.lo ^ (0.0015 : ℝ))⁻¹ := by
    intro k hk s hs
    obtain ⟨hk4, hk16⟩ := dy_spec hk
    have hN2 : (2 : ℝ) ^ k ≤ W.lo ^ (1.01 : ℝ) := by
      have h1 : (2 : ℝ) ^ k ≤ W.hi := by
        have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k; linarith
      have h2 := Real.rpow_le_rpow_of_exponent_le hlo1 (by norm_num : (1.004 : ℝ) ≤ 1.01)
      have h3 := hi_le_of_len hlo1 hlt hη.le hη1 hlen
      linarith
    obtain ⟨hY1, hY2⟩ := level_bounds hlo1 hk4 hN2 (hs_lo s hs) (hs_hi s hs)
    obtain ⟨-, -, -, hr4⟩ := range_facts hlo1 hk4 hN2 hY1 hY2 e2 e4
    exact ⟨⟨hY1, hY2⟩, hr4⟩
  -- the high-band bound for one pair (dyadic scale, family element)
  have hAsub : ∀ k ∈ W.dy, Ubad W.lo S2 ∩ Band W.lo (2 ^ k) ⊆
      Set.Icc (-(2 : ℝ) ^ k) ((2 : ℝ) ^ k) := by
    intro k _ t ht
    have hb2 : |t| ≤ (2 : ℝ) ^ k / H1 W.lo := ht.2.2
    have hdiv : (2 : ℝ) ^ k / H1 W.lo ≤ (2 : ℝ) ^ k :=
      div_le_self (by positivity) hH1band
    exact abs_le.1 (hb2.trans hdiv)
  have hband : ∀ k ∈ W.dy, ∀ s ∈ S3,
      ∫ t in Ubad W.lo S2 ∩ Band W.lo (2 ^ k), ‖Fp ((2 : ℝ) ^ k / s) t‖ ^ 2 ≤
        hbR C H ((2 : ℝ) ^ k / s) := by
    intro k hk s hs
    obtain ⟨hk4, hk16⟩ := dy_spec hk
    have hN2 : (2 : ℝ) ^ k ≤ W.lo ^ (1.01 : ℝ) := by
      have h1 : (2 : ℝ) ^ k ≤ W.hi := by
        have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k; linarith
      have h2 := Real.rpow_le_rpow_of_exponent_le hlo1 (by norm_num : (1.004 : ℝ) ≤ 1.01)
      have h3 := hi_le_of_len hlo1 hlt hη.le hη1 hlen
      linarith
    have hN1 : W.lo ≤ (2 : ℝ) ^ k := by linarith
    obtain ⟨⟨hY1, hY2⟩, hr4⟩ := hfacts k hk s hs
    obtain ⟨hr1, hr2, hr3, -⟩ := range_facts hlo1 (by linarith) hN2 hY1 hY2 e2 e4
    obtain ⟨𝒦, hcardK, hcovK⟩ := hL31 W.lo hN31W cS ρ S2 hS2 ((2 : ℝ) ^ k) hN1 hN2
    have hYpos : 0 < (2 : ℝ) ^ k / s := by have := hs0 s hs; positivity
    have hYge : Y0 ≤ (2 : ℝ) ^ k / s := hY0W.trans hY1
    have hlogY : (H : ℝ) ≤ Real.log ((2 : ℝ) ^ k / s) := by
      have := Real.log_le_log (Real.rpow_pos_of_pos hlo0 _) hY1
      rw [Real.log_rpow hlo0] at this
      linarith
    have hL : ∀ τ : Finset ℝ,
        (∀ t ∈ τ, ((2 : ℝ) ^ k / s) ^ (1.03 : ℝ) ≤ |t| ∧ |t| ≤ ((2 : ℝ) ^ k / s) ^ (1.86 : ℝ)) →
        (∀ t ∈ τ, ∀ t' ∈ τ, t ≠ t' → 1 ≤ |t - t'|) →
        (τ.card : ℝ) ≤ ((2 : ℝ) ^ k / s) ^ (0.012 : ℝ) →
        ∑ t ∈ τ, ‖Fp ((2 : ℝ) ^ k / s) t‖ ^ 2 ≤ hbR C H ((2 : ℝ) ^ k / s) := by
      intro τ hτ hsep hτc
      have := hL33 _ hYge τ hτ hsep hτc H hH1 hlogY F hFb
      unfold hbR Fp sS
      exact this
    have hA := hAsub k hk
    refine highband_integral (hAsub k hk) (fun t ht => ?_) (hcardK.trans hr3) (fun t ht => ?_) hL
    · exact hcovK t ht.1 (abs_le.2 (hA ht))
    · have hb : |t| ≤ (2 : ℝ) ^ k := abs_le.2 (hA ht)
      have hbt : ((2 : ℝ) ^ k) ^ (0.58 : ℝ) ≤ |t| := ht.2.1
      exact ⟨by linarith, by linarith⟩
  -- Cauchy-Schwarz over `S3` and the high-band bound, for each dyadic scale
  have hsplit : ∀ k ∈ W.dy,
      ∫ t in Ubad W.lo S2 ∩ Band W.lo (2 ^ k), ‖Fp (2 ^ k) t‖ ^ 2 ≤
        2 * (∫ t in Ubad W.lo S2 ∩ Band W.lo (2 ^ k), ‖Err S3 (2 ^ k) t‖ ^ 2) +
        2 * ((ms S3)⁻¹ * ∑ s ∈ S3, (1 / (s : ℝ)) * hbR C H ((2 : ℝ) ^ k / s)) := by
    intro k hk
    have key := Fp_sq_setIntegral_le S3 hms hs1 ((2 : ℝ) ^ k) (hAsub k hk)
    have hsum : ∑ s ∈ S3, (1 / (s : ℝ)) *
        ∫ t in Ubad W.lo S2 ∩ Band W.lo (2 ^ k), ‖Fp ((2 : ℝ) ^ k / s) t‖ ^ 2 ≤
        ∑ s ∈ S3, (1 / (s : ℝ)) * hbR C H ((2 : ℝ) ^ k / s) :=
      sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hband k hk s hs) (by have := hs0 s hs; positivity)
    have := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hms.le)
    have h2 := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith
  -- the Err terms are at most the whole error sum
  have hA1 : ∀ k ∈ W.dy, ∫ t in Ubad W.lo S2 ∩ Band W.lo (2 ^ k), ‖Err S3 (2 ^ k) t‖ ^ 2 ≤
      ∫ t in Low W.lo (2 ^ k), ‖Err S3 (2 ^ k) t‖ ^ 2 := by
    intro k _
    refine setIntegral_mono_set ?_ (ae_of_all _ fun t => by positivity) (ae_of_all _ fun t ht => ?_)
    · unfold Low; exact (continuous_normsq_Err S3 _).integrableOn_Icc
    · have hb : |t| ≤ (2 : ℝ) ^ k / H1 W.lo := ht.2.2
      exact abs_le.1 hb
  have hK1 : ∑ k ∈ W.dy, ∫ t in Ubad W.lo S2 ∩ Band W.lo (2 ^ k), ‖Err S3 (2 ^ k) t‖ ^ 2 ≤
      errSum W S3 := sum_le_sum hA1
  -- the L33 bound summed over the dyadic scales, for each family element
  have hT : ∀ s ∈ S3, ∑ k ∈ W.dy, hbR C H ((2 : ℝ) ^ k / s) ≤
      (W.dy.card : ℝ) * (C / H + C / W.lo ^ (0.0015 : ℝ)) +
        40 * C * (W.len * (e / (160 * C))) := by
    intro s hs
    have hs1' : 1 ≤ s := hs1 s hs
    have hslo : (0 : ℝ) < s := hs0 s hs
    have hgnn : ∀ y : ℕ, 0 ≤ (F y - (∑ j ∈ range H, F (y + j)) / H) ^ 2 := fun y => sq_nonneg _
    have hpt : ∀ k ∈ W.dy, hbR C H ((2 : ℝ) ^ k / s) ≤
        C / H + C / W.lo ^ (0.0015 : ℝ) + C * s *
          ((1 / (2 : ℝ) ^ k) * ∑ y ∈ sS ((2 : ℝ) ^ k / s),
            (F y - (∑ j ∈ range H, F (y + j)) / H) ^ 2) := by
      intro k hk
      obtain ⟨-, hr4⟩ := hfacts k hk s hs
      have h1 : C * ((2 : ℝ) ^ k / s) ^ (-(0.003 : ℝ)) ≤ C / W.lo ^ (0.0015 : ℝ) := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hr4 hC0.le
      have hY : C / ((2 : ℝ) ^ k / s) = C * s * (1 / (2 : ℝ) ^ k) := by
        field_simp
      have h2 : C / ((2 : ℝ) ^ k / s) * ∑ y ∈ sS ((2 : ℝ) ^ k / s),
          (F y - (∑ j ∈ range H, F (y + j)) / H) ^ 2 =
          C * s * ((1 / (2 : ℝ) ^ k) * ∑ y ∈ sS ((2 : ℝ) ^ k / s),
            (F y - (∑ j ∈ range H, F (y + j)) / H) ^ 2) := by
        rw [hY]; ring
      unfold hbR
      linarith
    have hdy := dy_sum_bound W hlo0 s hs1' (fun y => (F y - (∑ j ∈ range H, F (y + j)) / H) ^ 2) hgnn
    have hpts := sum_pts_le W hlen_pos s hs1' hH1 (by positivity) (hDs s hs)
      (fun y => (F y - (∑ j ∈ range H, F (y + j)) / H) ^ 2)
      (fun y => ⟨hgnn y, jensen_centred F hF01 hH1 y⟩)
    beta_reduce at hdy hpts
    calc ∑ k ∈ W.dy, hbR C H ((2 : ℝ) ^ k / s)
        ≤ ∑ k ∈ W.dy, (C / H + C / W.lo ^ (0.0015 : ℝ) + C * s *
            ((1 / (2 : ℝ) ^ k) * ∑ y ∈ sS ((2 : ℝ) ^ k / s),
              (F y - (∑ j ∈ range H, F (y + j)) / H) ^ 2)) := sum_le_sum hpt
      _ = (W.dy.card : ℝ) * (C / H + C / W.lo ^ (0.0015 : ℝ)) +
            C * s * ∑ k ∈ W.dy, ((1 / (2 : ℝ) ^ k) * ∑ y ∈ sS ((2 : ℝ) ^ k / s),
              (F y - (∑ j ∈ range H, F (y + j)) / H) ^ 2) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
      _ ≤ (W.dy.card : ℝ) * (C / H + C / W.lo ^ (0.0015 : ℝ)) +
            C * s * ((40 / (s : ℝ)) * ∑ y ∈ (W.div s).pts,
              (F y - (∑ j ∈ range H, F (y + j)) / H) ^ 2 / y) := by
          gcongr
      _ = (W.dy.card : ℝ) * (C / H + C / W.lo ^ (0.0015 : ℝ)) +
            40 * C * ∑ y ∈ (W.div s).pts, (F y - (∑ j ∈ range H, F (y + j)) / H) ^ 2 / y := by
          field_simp
      _ ≤ (W.dy.card : ℝ) * (C / H + C / W.lo ^ (0.0015 : ℝ)) +
            40 * C * (W.len * (e / (160 * C))) := by
          gcongr
  -- sum over the family, using `∑ 1/s = ms S3`
  have hS2 : ∑ k ∈ W.dy, ∑ s ∈ S3, (1 / (s : ℝ)) * hbR C H ((2 : ℝ) ^ k / s) ≤
      ms S3 * ((W.dy.card : ℝ) * (C / H + C / W.lo ^ (0.0015 : ℝ)) +
        40 * C * (W.len * (e / (160 * C)))) := by
    rw [sum_comm]
    calc ∑ s ∈ S3, ∑ k ∈ W.dy, (1 / (s : ℝ)) * hbR C H ((2 : ℝ) ^ k / s)
        = ∑ s ∈ S3, (1 / (s : ℝ)) * ∑ k ∈ W.dy, hbR C H ((2 : ℝ) ^ k / s) :=
          sum_congr rfl fun s _ => by rw [mul_sum]
      _ ≤ ∑ s ∈ S3, (1 / (s : ℝ)) * ((W.dy.card : ℝ) * (C / H + C / W.lo ^ (0.0015 : ℝ)) +
            40 * C * (W.len * (e / (160 * C)))) :=
          sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hT s hs)
            (by have := hs0 s hs; positivity)
      _ = ms S3 * ((W.dy.card : ℝ) * (C / H + C / W.lo ^ (0.0015 : ℝ)) +
            40 * C * (W.len * (e / (160 * C)))) := by
          rw [← sum_mul]; rfl
  -- the numeric closing step
  have hBd : 2 * ((W.dy.card : ℝ) * (C / H + C / W.lo ^ (0.0015 : ℝ)) +
      40 * C * (W.len * (e / (160 * C)))) ≤ e * W.len := by
    have hQ : (W.dy.card : ℝ) ≤ 2 * W.len := dy_card W hlo0 hlen_pos.le
    have hnn : 0 ≤ C / H + C / W.lo ^ (0.0015 : ℝ) := by positivity
    have hq1 : (W.dy.card : ℝ) * (C / H + C / W.lo ^ (0.0015 : ℝ)) ≤
        2 * W.len * (e / 8) := by
      have : C / H + C / W.lo ^ (0.0015 : ℝ) ≤ e / 8 := by linarith
      exact mul_le_mul hQ this hnn (by positivity)
    have hE : 40 * C * (W.len * (e / (160 * C))) = W.len * e / 4 := by
      field_simp; ring
    linarith [hq1, hE]
  have hinv : (ms S3)⁻¹ * ∑ k ∈ W.dy, ∑ s ∈ S3, (1 / (s : ℝ)) * hbR C H ((2 : ℝ) ^ k / s) ≤
      (W.dy.card : ℝ) * (C / H + C / W.lo ^ (0.0015 : ℝ)) +
        40 * C * (W.len * (e / (160 * C))) := by
    have := mul_le_mul_of_nonneg_left hS2 (inv_nonneg.2 hms.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hms.ne', one_mul] at this
  -- assemble
  have hmain := sum_le_sum fun k hk => hsplit k hk
  have hexp : ∑ k ∈ W.dy, (2 * (∫ t in Ubad W.lo S2 ∩ Band W.lo (2 ^ k), ‖Err S3 (2 ^ k) t‖ ^ 2) +
      2 * ((ms S3)⁻¹ * ∑ s ∈ S3, (1 / (s : ℝ)) * hbR C H ((2 : ℝ) ^ k / s))) =
      2 * (∑ k ∈ W.dy, ∫ t in Ubad W.lo S2 ∩ Band W.lo (2 ^ k), ‖Err S3 (2 ^ k) t‖ ^ 2) +
      2 * ((ms S3)⁻¹ * ∑ k ∈ W.dy, ∑ s ∈ S3, (1 / (s : ℝ)) * hbR C H ((2 : ℝ) ^ k / s)) := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  linarith

end E424
end

section
/-
# Proposition G, proved from Lemmas 10, 11, 29, 30, 34, 35
-/

open Finset MeasureTheory Filter

namespace E424

private theorem isCompact_Band (lo N : ℝ) : IsCompact (Band lo N) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_const continuous_abs).inter
      (isClosed_le continuous_abs continuous_const)
  · refine (Metric.isBounded_Icc (-(N / H1 lo)) (N / H1 lo)).subset fun t ht => ?_
    exact abs_le.mp ht.2

private theorem Band_split (lo N : ℝ) (S : Finset ℕ) :
    ∫ t in Band lo N, ‖Fp N t‖ ^ 2 ≤
      (∫ t in Low lo N \ Ubad lo S, ‖Fp N t‖ ^ 2) + ∫ t in Ubad lo S ∩ Band lo N, ‖Fp N t‖ ^ 2 := by
  have hcont : Continuous fun t => ‖Fp N t‖ ^ 2 := ((continuous_Fp N).norm).pow 2
  have hU : MeasurableSet (Ubad lo S) := (isOpen_Ubad lo S).measurableSet
  have hB : MeasurableSet (Band lo N) := (isCompact_Band lo N).isClosed.measurableSet
  have hintB : IntegrableOn (fun t => ‖Fp N t‖ ^ 2) (Band lo N) :=
    hcont.continuousOn.integrableOn_compact (isCompact_Band lo N)
  have hintL : IntegrableOn (fun t => ‖Fp N t‖ ^ 2) (Low lo N) :=
    hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hsplit := integral_inter_add_sdiff (μ := volume) (f := fun t => ‖Fp N t‖ ^ 2) hU hintB
  rw [← hsplit, add_comm, Set.inter_comm (Ubad lo S)]
  refine add_le_add ?_ le_rfl
  refine setIntegral_mono_set (hintL.mono_set Set.sdiff_subset) ?_ ?_
  · exact ae_of_all _ fun t => by positivity
  · refine Filter.Eventually.of_forall fun t ht => ?_
    exact ⟨abs_le.mp ht.1.2, ht.2⟩

/-- **Proposition G.** -/
private theorem PropG (hL10_in : ∃ cS > 0, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∃ Y0 : ℝ, ∀ Y ≥ Y0, ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 → ∃ S : Finset ℕ, MacroFam cS τ Y ρ S) (hL11_in : ∃ cS > 0, ∃ z0 : ℝ, ∀ z ≥ z0, ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 → ∃ S : Finset ℕ, BlockFam cS z ρ S) (hPropD_in : ∀ (η : ℝ), 0 < η → ∀ (C3 : ℕ) (e : ℝ), 0 < e → ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ Real.log W.lo ^ C3 → W.D h ≤ e) (hL29a_in : ∀ (η cS e : ℝ), 0 < η → η ≤ 1 / 1000 → 0 < cS → 0 < e → ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → ∀ (ρ : ℕ) (S : Finset ℕ), ρ = 53 ∨ ρ = 23 → BlockFam cS (K2 W.lo) ρ S → errSum W S ≤ e * W.len) (hL29b_in : ∀ (η cS : ℝ), 0 < η → η ≤ 1 / 1000 → 0 < cS → ∃ C > 0, ∀ e > 0, ∃ N0 : ℝ, ∀ (β ε ε' Nε : ℝ), 0 ≤ ε → 0 ≤ ε' → Ext η β ε Nε → ∀ W : Win, W.Adm η N0 → W.len ≤ 4 * η * Real.log W.lo → β - ε' ≤ W.E F → Nε ≤ W.lo ^ (1 / 2 : ℝ) → ∀ (ρ : ℕ) (S : Finset ℕ), ρ = 53 ∨ ρ = 23 → MacroFam cS (1 / 100) (W.lo ^ (0.45 : ℝ)) ρ S → errSum W S ≤ (C * (ε + ε') + e) * W.len) (hL30_in : ∀ (η cS e : ℝ), 0 < η → η ≤ 1 / 1000 → 0 < cS → 0 < e → ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → ∀ (ρ : ℕ) (S : Finset ℕ), ρ = 53 ∨ ρ = 23 → BlockFam cS (K2 W.lo) ρ S → ∑ k ∈ W.dy, ∫ t in Low W.lo (2 ^ k) \ Ubad W.lo S, ‖Fp (2 ^ k) t‖ ^ 2 ≤ e * W.len + 3 * errSum W S) (hL31_in : ∃ N0 : ℝ, ∀ lo ≥ N0, ∀ (cS : ℝ) (ρ : ℕ) (S : Finset ℕ), BlockFam cS (K2 lo) ρ S → ∀ N : ℝ, lo ≤ N → N ≤ lo ^ (1.01 : ℝ) → ∃ 𝒦 : Finset ℤ, (𝒦.card : ℝ) ≤ N ^ (0.006 : ℝ) ∧ ∀ t ∈ Ubad lo S, |t| ≤ N → ⌊t⌋ ∈ 𝒦) (hL33_in : ∃ C > 0, ∃ Y0 : ℝ, ∀ Y ≥ Y0, ∀ τ : Finset ℝ, (∀ t ∈ τ, Y ^ (1.03 : ℝ) ≤ |t| ∧ |t| ≤ Y ^ (1.86 : ℝ)) → (∀ t ∈ τ, ∀ t' ∈ τ, t ≠ t' → 1 ≤ |t - t'|) → (τ.card : ℝ) ≤ Y ^ (0.012 : ℝ) → ∀ hh : ℕ, 1 ≤ hh → (hh : ℝ) ≤ Real.log Y → ∀ b : ℕ → ℝ, (∀ n, 0 ≤ b n ∧ b n ≤ 1) → ∑ t ∈ τ, ‖∑ y ∈ Icc 1 ⌊4 * Y⌋₊, ((gw (y / Y) * b y / y : ℝ) : ℂ) * nit y t‖ ^ 2 ≤ C / hh + C * Y ^ (-(0.003 : ℝ)) + C / Y * ∑ y ∈ Ioc ⌊Y / 2⌋₊ ⌊8 * Y⌋₊, (b y - (∑ j ∈ range hh, b (y + j)) / hh) ^ 2) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 1000) : ∃ C > 0, ∀ e > 0, ∃ N0 : ℝ,
    ∀ (β ε ε' Nε : ℝ), 0 ≤ ε → 0 ≤ ε' → Ext η β ε Nε →
    ∀ W : Win, W.Adm η N0 → W.len ≤ 4 * η * Real.log W.lo → β - ε' ≤ W.E F →
    Nε ≤ W.lo ^ (1 / 2 : ℝ) → L2err W ≤ (C * (ε + ε') + e) * W.len := by
  obtain ⟨c10, hc10, h10⟩ := hL10_in
  obtain ⟨Y0, h10⟩ := h10 (1 / 100) (by norm_num) (by norm_num)
  obtain ⟨c11, hc11, z0, h11⟩ := hL11_in
  set cS := min c10 c11 with hcS
  have hcS0 : 0 < cS := lt_min hc10 hc11
  obtain ⟨Cb, hCb, h29b⟩ := hL29b_in η cS hη hη1 hcS0
  obtain ⟨C35, hC35, h35⟩ := L35 hPropD_in η hη hη1
  refine ⟨2 * C35 * Cb, by positivity, fun e he => ?_⟩
  set e1 := e / (2 * (1 + 8 * C35)) with he1
  have he10 : 0 < e1 := by positivity
  obtain ⟨N1, h29a⟩ := hL29a_in η cS e1 hη hη1 hcS0 he10
  obtain ⟨N2, h29b⟩ := h29b e1 he10
  obtain ⟨N3, h30⟩ := hL30_in η cS e1 hη hη1 hcS0 he10
  obtain ⟨N4, h34⟩ := L34 hL31_in hL33_in hPropD_in η cS e1 hη hη1 hcS0 he10
  obtain ⟨N5, h35⟩ := h35 e1 he10
  -- existence of the two families for large `lo`
  have evS3 : ∀ᶠ lo : ℝ in atTop, Y0 ≤ lo ^ (0.45 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop Y0
  have evS2 : ∀ᶠ lo : ℝ in atTop, z0 ≤ K2 lo :=
    ((tendsto_pow_atTop (by unfold C2; norm_num)).comp Real.tendsto_log_atTop).eventually_ge_atTop z0
  obtain ⟨Nv, hNv⟩ := eventually_atTop.mp (evS3.and evS2)
  refine ⟨max Nv (max N1 (max N2 (max N3 (max N4 N5)))), ?_⟩
  intro β ε ε' Nε hε hε' hext W hW hlen hβ hNε
  obtain ⟨hY, hz⟩ := hNv W.lo ((le_max_left _ _).trans hW.le_lo)
  have hL := hW.len_pos hη
  obtain ⟨S3, hS3⟩ := h10 _ hY 53 (Or.inl rfl)
  obtain ⟨S2, hS2⟩ := h11 _ hz 53 (Or.inl rfl)
  have hS3' : MacroFam cS (1 / 100) (W.lo ^ (0.45 : ℝ)) 53 S3 :=
    ⟨hS3.mem, le_trans (by rw [hcS]; gcongr; exact min_le_left _ _) hS3.mass⟩
  have hS2' : BlockFam cS (K2 W.lo) 53 S2 :=
    ⟨hS2.fam, hS2.mem, (min_le_right _ _).trans hS2.mass⟩
  have b2 := h29a W (hW.mono (by simp)) 53 S2 (Or.inl rfl) hS2'
  have b3 := h29b β ε ε' Nε hε hε' hext W (hW.mono (by simp)) hlen hβ hNε 53 S3 (Or.inl rfl) hS3'
  have b30 := h30 W (hW.mono (by simp)) 53 S2 (Or.inl rfl) hS2'
  have b34 := h34 W (hW.mono (by simp)) hlen 53 S2 S3 (Or.inl rfl) hS2' hS3'
  have b35 := h35 W (hW.mono (by simp))
  have hsum : ∑ k ∈ W.dy, ∫ t in Band W.lo (2 ^ k), ‖Fp (2 ^ k) t‖ ^ 2 ≤
      (∑ k ∈ W.dy, ∫ t in Low W.lo (2 ^ k) \ Ubad W.lo S2, ‖Fp (2 ^ k) t‖ ^ 2) +
      ∑ k ∈ W.dy, ∫ t in Ubad W.lo S2 ∩ Band W.lo (2 ^ k), ‖Fp (2 ^ k) t‖ ^ 2 := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun k _ => Band_split W.lo (2 ^ k) S2
  have htot : ∑ k ∈ W.dy, ∫ t in Band W.lo (2 ^ k), ‖Fp (2 ^ k) t‖ ^ 2 ≤
      (2 * Cb * (ε + ε') + 7 * e1) * W.len := by nlinarith
  calc L2err W ≤ C35 * ((2 * Cb * (ε + ε') + 7 * e1) * W.len) + e1 * W.len := by
        refine b35.trans ?_
        gcongr
    _ = (2 * C35 * Cb * (ε + ε') + (1 + 7 * C35) * e1) * W.len := by ring
    _ ≤ (2 * C35 * Cb * (ε + ε') + e) * W.len := by
        gcongr
        rw [he1, mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

end E424
end

namespace OMA.R_Erdos424_erdos_424_variants_exact_density_R3_H1_R1_H3_R1

open Finset MeasureTheory
open Real (log logb smoothTransition sqrt exp)
open scoped Classical

def H1 : Prop :=
  let A := Erdos424.generatedSet
  let R := fun (z : ℝ) (n : ℕ) => ∀ p : ℕ, p.Prime → p ∣ n → z < p
  let m := fun S : Finset ℕ => ∑ s ∈ S, (1 : ℝ) / s
  (∃ c > (0 : ℝ), ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∃ Y0 : ℝ, ∀ Y ≥ Y0, ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 →
    ∃ S : Finset ℕ, (∀ s ∈ S, s ∈ A ∧ s % 54 = ρ ∧ Y ≤ s ∧ (s : ℝ) ≤ Y ^ (1 + τ) ∧ R (Y ^ (1 / 100 : ℝ)) s) ∧
      c * τ ≤ m S) ∧
  (∃ c > (0 : ℝ), ∃ z0 : ℝ, ∀ z ≥ z0, ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 →
    ∃ S : Finset ℕ, (∀ s ∈ S, z < s ∧ (s : ℝ) ≤ z ^ 200 ∧ R z s ∧ s ∈ A ∧ s % 54 = ρ ∧ z ^ 100 ≤ s) ∧
      c ≤ m S)

def H2 : Prop :=
  let A := Erdos424.generatedSet
  let F := fun n : ℕ => if 1 ≤ n ∧ 3 * n ∉ A then (1 : ℝ) else 0
  let Adm := fun (η N lo hi : ℝ) =>
    3 ≤ lo ∧ lo < hi ∧ N ≤ lo ∧ η * log lo ≤ log (hi / lo) ∧ log (hi / lo) ≤ 8 * η * log lo
  let R := fun (z : ℝ) (n : ℕ) => ∀ p : ℕ, p.Prime → p ∣ n → z < p
  let m := fun S : Finset ℕ => ∑ s ∈ S, (1 : ℝ) / s
  let gw := fun x : ℝ => if 0 < x then smoothTransition (logb 2 x) - smoothTransition (logb 2 x - 1) else 0
  let nit := fun (n : ℕ) (t : ℝ) => Complex.exp (-(t * log n : ℝ) * Complex.I)
  let Fp := fun N t : ℝ => ∑ n ∈ Icc 1 ⌊4 * N⌋₊, ((gw (n / N) * F n / n : ℝ) : ℂ) * nit n t
  let dy := fun lo hi : ℝ => (range (⌈hi⌉₊ + 1)).filter (fun k => 4 * lo ≤ 2 ^ k ∧ 16 * 2 ^ k ≤ hi)
  let K := fun lo : ℝ => log lo ^ 200000
  let Low := fun lo N : ℝ => Set.Icc (-(N / K lo ^ 200)) (N / K lo ^ 200)
  let Ub := fun (lo : ℝ) (S : Finset ℕ) =>
    {t : ℝ | ∃ v : ℕ, (log lo ^ 200)⁻¹ < ‖∑ s ∈ S with ⌊log lo ^ 100 * log (s : ℕ)⌋₊ = v, ((1 / s : ℝ) : ℂ) * nit s t‖}
  ∀ η c e : ℝ, 0 < η → η ≤ 1 / 1000 → 0 < c → 0 < e → ∃ N0 : ℝ, ∀ lo hi : ℝ, Adm η N0 lo hi →
    ∀ (ρ : ℕ) (S : Finset ℕ), ρ = 53 ∨ ρ = 23 →
    (∀ s ∈ S, K lo < s ∧ (s : ℝ) ≤ K lo ^ 200 ∧ R (K lo) s ∧ s ∈ A ∧ s % 54 = ρ ∧ K lo ^ 100 ≤ s) →
    c ≤ m S →
    ∑ k ∈ dy lo hi, ∫ t in Low lo (2 ^ k) \ Ub lo S, ‖Fp (2 ^ k) t‖ ^ 2 ≤
      e * log (hi / lo) + 3 * ∑ k ∈ dy lo hi, ∫ t in Low lo (2 ^ k),
        ‖Fp (2 ^ k) t - ((m S)⁻¹ : ℝ) * ∑ s ∈ S, ((1 / s : ℝ) : ℂ) * nit s t * Fp ((2 : ℝ) ^ k / s) t‖ ^ 2

def H3 : Prop :=
  let A := Erdos424.generatedSet
  let R := fun (z : ℝ) (n : ℕ) => ∀ p : ℕ, p.Prime → p ∣ n → z < p
  let nit := fun (n : ℕ) (t : ℝ) => Complex.exp (-(t * log n : ℝ) * Complex.I)
  let gw := fun x : ℝ => if 0 < x then smoothTransition (logb 2 x) - smoothTransition (logb 2 x - 1) else 0
  let K := fun lo : ℝ => log lo ^ 200000
  (∃ N0 : ℝ, ∀ lo ≥ N0, ∀ (c : ℝ) (ρ : ℕ) (S : Finset ℕ),
    (∀ s ∈ S, K lo < s ∧ (s : ℝ) ≤ K lo ^ 200 ∧ R (K lo) s ∧ s ∈ A ∧ s % 54 = ρ ∧ K lo ^ 100 ≤ s) →
    c ≤ ∑ s ∈ S, (1 : ℝ) / s →
    ∀ N : ℝ, lo ≤ N → N ≤ lo ^ (1.01 : ℝ) → ∃ Ck : Finset ℤ,
      (Ck.card : ℝ) ≤ N ^ (0.006 : ℝ) ∧
      ∀ t : ℝ, (∃ v : ℕ, (log lo ^ 200)⁻¹ < ‖∑ s ∈ S with ⌊log lo ^ 100 * log (s : ℕ)⌋₊ = v, ((1 / s : ℝ) : ℂ) * nit s t‖) →
        |t| ≤ N → ⌊t⌋ ∈ Ck) ∧
  (∃ C > (0 : ℝ), ∃ Y0 : ℝ, ∀ Y ≥ Y0, ∀ τ : Finset ℝ,
    (∀ t ∈ τ, Y ^ (1.03 : ℝ) ≤ |t| ∧ |t| ≤ Y ^ (1.86 : ℝ)) →
    (∀ t ∈ τ, ∀ t' ∈ τ, t ≠ t' → 1 ≤ |t - t'|) → (τ.card : ℝ) ≤ Y ^ (0.012 : ℝ) →
    ∀ hh : ℕ, 1 ≤ hh → (hh : ℝ) ≤ log Y → ∀ b : ℕ → ℝ, (∀ n, 0 ≤ b n ∧ b n ≤ 1) →
    ∑ t ∈ τ, ‖∑ y ∈ Icc 1 ⌊4 * Y⌋₊, ((gw (y / Y) * b y / y : ℝ) : ℂ) * nit y t‖ ^ 2 ≤
      C / hh + C * Y ^ (-(0.003 : ℝ)) +
      C / Y * ∑ y ∈ Ioc ⌊Y / 2⌋₊ ⌊8 * Y⌋₊, (b y - (∑ j ∈ range hh, b (y + j)) / hh) ^ 2)

def H4 : Prop :=
  let A := Erdos424.generatedSet
  let F := fun n : ℕ => if 1 ≤ n ∧ 3 * n ∉ A then (1 : ℝ) else 0
  let L := fun x y : ℝ => log (y / x)
  let E := fun (lo hi : ℝ) (g : ℕ → ℝ) => (∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, g n / n) / L lo hi
  let Adm := fun (η N lo hi : ℝ) => 3 ≤ lo ∧ lo < hi ∧ N ≤ lo ∧ η * log lo ≤ L lo hi ∧ L lo hi ≤ 8 * η * log lo
  let R := fun (z : ℝ) (n : ℕ) => ∀ p : ℕ, p.Prime → p ∣ n → z < p
  let m := fun S : Finset ℕ => ∑ s ∈ S, (1 : ℝ) / s
  let gw := fun x : ℝ => if 0 < x then smoothTransition (logb 2 x) - smoothTransition (logb 2 x - 1) else 0
  let nit := fun (n : ℕ) (t : ℝ) => Complex.exp (-(t * log n : ℝ) * Complex.I)
  let Fp := fun N t : ℝ => ∑ n ∈ Icc 1 ⌊4 * N⌋₊, ((gw (n / N) * F n / n : ℝ) : ℂ) * nit n t
  let K := fun lo : ℝ => log lo ^ 200000
  let Y := fun lo : ℝ => lo ^ (0.45 : ℝ)
  let eS := fun (lo hi : ℝ) (S : Finset ℕ) =>
    ∑ k ∈ (range (⌈hi⌉₊ + 1)).filter (fun k => 4 * lo ≤ 2 ^ k ∧ 16 * 2 ^ k ≤ hi),
      ∫ t in Set.Icc (-((2 : ℝ) ^ k / K lo ^ 200)) ((2 : ℝ) ^ k / K lo ^ 200),
        ‖Fp (2 ^ k) t - ((m S)⁻¹ : ℝ) * ∑ s ∈ S, ((1 / s : ℝ) : ℂ) * nit s t * Fp ((2 : ℝ) ^ k / s) t‖ ^ 2
  (∀ η > 0, ∀ C3 : ℕ, ∀ e > 0, ∃ N0, ∀ lo hi, Adm η N0 lo hi → ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ log lo ^ C3 → E lo hi (fun n => if F (n + h) ≠ F n then 1 else 0) ≤ e) ∧
  (∀ η c e, 0 < η → η ≤ 1 / 1000 → 0 < c → 0 < e → ∃ N0, ∀ lo hi, Adm η N0 lo hi → ∀ ρ (S : Finset ℕ), (ρ = 53 ∨ ρ = 23) → (∀ s ∈ S, K lo < s ∧ (s : ℝ) ≤ K lo ^ 200 ∧ R (K lo) s ∧ s ∈ A ∧ s % 54 = ρ ∧ K lo ^ 100 ≤ s) → c ≤ m S → eS lo hi S ≤ e * L lo hi) ∧
  (∀ η c, 0 < η → η ≤ 1 / 1000 → 0 < c → ∃ C > 0, ∀ e > 0, ∃ N0, ∀ β ε ε' Nε, 0 ≤ ε → 0 ≤ ε' → (∀ a b, Adm η Nε a b → E a b F ≤ β + ε) → ∀ lo hi, Adm η N0 lo hi → L lo hi ≤ 4 * η * log lo → β - ε' ≤ E lo hi F → Nε ≤ lo ^ (1 / 2 : ℝ) → ∀ ρ (S : Finset ℕ), (ρ = 53 ∨ ρ = 23) → (∀ s ∈ S, s ∈ A ∧ s % 54 = ρ ∧ Y lo ≤ s ∧ (s : ℝ) ≤ Y lo ^ (1.01 : ℝ) ∧ R (Y lo ^ (0.01 : ℝ)) s) → c / 100 ≤ m S → eS lo hi S ≤ (C * (ε + ε') + e) * L lo hi)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos424_erdos_424_variants_exact_density_R3_H1_R1.H3 := by
  intro h1 h2 h3 h4
  have hF : E424.F = fun n : ℕ => if 1 ≤ n ∧ 3 * n ∉ Erdos424.generatedSet then (1 : ℝ) else 0 :=
    funext E424.F_eq_clean
  obtain ⟨hL10_raw, hL11_raw⟩ := h1
  obtain ⟨hL31_raw, hL33_raw⟩ := h3
  obtain ⟨hPropD_raw, hL29a_raw, hL29b_raw⟩ := h4
  have hL10 : ∃ cS > 0, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∃ Y0 : ℝ, ∀ Y ≥ Y0, ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 →
      ∃ S : Finset ℕ, E424.MacroFam cS τ Y ρ S := by
    obtain ⟨c, hc, h⟩ := hL10_raw
    refine ⟨c, hc, fun τ hτ hτ1 => ?_⟩
    obtain ⟨Y0, hY⟩ := h τ hτ hτ1
    refine ⟨Y0, fun Y hYY ρ hρ => ?_⟩
    obtain ⟨S, hSm, hSmass⟩ := hY Y hYY ρ hρ
    exact ⟨S, ⟨hSm, hSmass⟩⟩
  have hL11 : ∃ cS > 0, ∃ z0 : ℝ, ∀ z ≥ z0, ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 →
      ∃ S : Finset ℕ, E424.BlockFam cS z ρ S := by
    obtain ⟨c, hc, z0, h⟩ := hL11_raw
    refine ⟨c, hc, z0, fun z hz ρ hρ => ?_⟩
    obtain ⟨S, hSm, hSmass⟩ := h z hz ρ hρ
    exact ⟨S, ⟨fun s hs => ⟨(hSm s hs).1, (hSm s hs).2.1, (hSm s hs).2.2.1⟩,
      fun s hs => ⟨(hSm s hs).2.2.2.1, (hSm s hs).2.2.2.2.1, (hSm s hs).2.2.2.2.2⟩, hSmass⟩⟩
  have hPropD : ∀ (η : ℝ), 0 < η → ∀ (C3 : ℕ) (e : ℝ), 0 < e → ∃ N0 : ℝ, ∀ W : E424.Win, W.Adm η N0 →
      ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ Real.log W.lo ^ C3 → W.D h ≤ e := by
    intro η hη C3 e he
    obtain ⟨N0, hN0⟩ := hPropD_raw η hη C3 e he
    refine ⟨N0, fun W hW h hh1 hle => ?_⟩
    have hr := hN0 W.lo W.hi ⟨hW.three_le, hW.lo_lt, hW.le_lo, hW.le_len, hW.len_le⟩ h hh1 hle
    simpa only [E424.Win.D, E424.Win.E, E424.Win.sum, E424.Win.pts, E424.Win.len, E424.ind, hF] using hr
  have hL29a : ∀ (η cS e : ℝ), 0 < η → η ≤ 1 / 1000 → 0 < cS → 0 < e → ∃ N0 : ℝ, ∀ W : E424.Win, W.Adm η N0 →
      ∀ (ρ : ℕ) (S : Finset ℕ), ρ = 53 ∨ ρ = 23 → E424.BlockFam cS (E424.K2 W.lo) ρ S → E424.errSum W S ≤ e * W.len := by
    intro η cS e hη hη1 hc he
    obtain ⟨N0, hN0⟩ := hL29a_raw η cS e hη hη1 hc he
    refine ⟨N0, fun W hW ρ S hρ hS => ?_⟩
    have hr := hN0 W.lo W.hi ⟨hW.three_le, hW.lo_lt, hW.le_lo, hW.le_len, hW.len_le⟩ ρ S hρ
      (fun s hs => ⟨(hS.fam s hs).1, (hS.fam s hs).2.1, (hS.fam s hs).2.2,
        (hS.mem s hs).1, (hS.mem s hs).2.1, (hS.mem s hs).2.2⟩) hS.mass
    simpa only [E424.errSum, E424.Win.dy, E424.Win.len, E424.Low, E424.H1, E424.K2, E424.C2,
      E424.Err, E424.Fp, E424.gw, E424.nit, E424.ms, hF] using hr
  have hL29b : ∀ (η cS : ℝ), 0 < η → η ≤ 1 / 1000 → 0 < cS → ∃ C > 0, ∀ e > 0, ∃ N0 : ℝ,
      ∀ (β ε ε' Nε : ℝ), 0 ≤ ε → 0 ≤ ε' → E424.Ext η β ε Nε →
      ∀ W : E424.Win, W.Adm η N0 → W.len ≤ 4 * η * Real.log W.lo → β - ε' ≤ W.E E424.F → Nε ≤ W.lo ^ (1 / 2 : ℝ) →
      ∀ (ρ : ℕ) (S : Finset ℕ), ρ = 53 ∨ ρ = 23 → E424.MacroFam cS (1 / 100) (W.lo ^ (0.45 : ℝ)) ρ S →
      E424.errSum W S ≤ (C * (ε + ε') + e) * W.len := by
    intro η cS hη hη1 hc
    obtain ⟨C, hC, h29b⟩ := hL29b_raw η cS hη hη1 hc
    refine ⟨C, hC, fun e he => ?_⟩
    obtain ⟨N0, hN0⟩ := h29b e he
    refine ⟨N0, fun β ε ε' Nε hε hε' hext W hW hlen hβ hNε ρ S hρ hS => ?_⟩
    have hext' : ∀ a b : ℝ,
        (3 ≤ a ∧ a < b ∧ Nε ≤ a ∧ η * Real.log a ≤ Real.log (b / a) ∧ Real.log (b / a) ≤ 8 * η * Real.log a) →
        (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (if 1 ≤ n ∧ 3 * n ∉ Erdos424.generatedSet then (1 : ℝ) else 0) / n) / Real.log (b / a) ≤ β + ε := by
      intro a b hab
      have h := hext ⟨a, b⟩ ⟨hab.1, hab.2.1, hab.2.2.1, hab.2.2.2.1, hab.2.2.2.2⟩
      simpa only [E424.Win.E, E424.Win.sum, E424.Win.pts, E424.Win.len, hF] using h
    have hβ' : β - ε' ≤ (∑ n ∈ Finset.Ioc ⌊W.lo⌋₊ ⌊W.hi⌋₊, (if 1 ≤ n ∧ 3 * n ∉ Erdos424.generatedSet then (1 : ℝ) else 0) / n) / Real.log (W.hi / W.lo) := by
      simpa only [E424.Win.E, E424.Win.sum, E424.Win.pts, E424.Win.len, hF] using hβ
    have hr := hN0 β ε ε' Nε hε hε' hext' W.lo W.hi ⟨hW.three_le, hW.lo_lt, hW.le_lo, hW.le_len, hW.len_le⟩
      hlen hβ' hNε ρ S hρ
      (fun s hs => by
        obtain ⟨a1, a2, a3, a4, a5⟩ := hS.mem s hs
        refine ⟨a1, a2, a3, ?_, ?_⟩
        · simpa only [show (1 : ℝ) + 1 / 100 = 1.01 by norm_num] using a4
        · simpa only [E424.Rough, show (1 : ℝ) / 100 = 0.01 by norm_num] using a5)
      (by have hm := hS.mass; unfold E424.ms at hm; dsimp only; linarith)
    simp only [E424.errSum, E424.Win.dy, E424.Win.len, E424.Low, E424.H1, E424.K2, E424.C2,
      E424.Err, E424.Fp, E424.gw, E424.nit, E424.ms, hF]
    convert hr
    all_goals congr!
  have hL30 : ∀ (η cS e : ℝ), 0 < η → η ≤ 1 / 1000 → 0 < cS → 0 < e → ∃ N0 : ℝ, ∀ W : E424.Win, W.Adm η N0 →
      ∀ (ρ : ℕ) (S : Finset ℕ), ρ = 53 ∨ ρ = 23 → E424.BlockFam cS (E424.K2 W.lo) ρ S →
      ∑ k ∈ W.dy, ∫ t in E424.Low W.lo (2 ^ k) \ E424.Ubad W.lo S, ‖E424.Fp (2 ^ k) t‖ ^ 2 ≤ e * W.len + 3 * E424.errSum W S := by
    intro η cS e hη hη1 hc he
    obtain ⟨N0, hN0⟩ := h2 η cS e hη hη1 hc he
    refine ⟨N0, fun W hW ρ S hρ hS => ?_⟩
    have hr := hN0 W.lo W.hi ⟨hW.three_le, hW.lo_lt, hW.le_lo, hW.le_len, hW.len_le⟩ ρ S hρ
      (fun s hs => ⟨(hS.fam s hs).1, (hS.fam s hs).2.1, (hS.fam s hs).2.2,
        (hS.mem s hs).1, (hS.mem s hs).2.1, (hS.mem s hs).2.2⟩) hS.mass
    simp only [E424.errSum, E424.Win.dy, E424.Win.len, E424.Low, E424.Ubad, E424.Pv, E424.xi,
      E424.H1, E424.K2, E424.C2, E424.Err, E424.Fp, E424.gw, E424.nit, E424.ms, hF]
    convert hr
    all_goals congr!
  have hL31 : ∃ N0 : ℝ, ∀ lo ≥ N0, ∀ (cS : ℝ) (ρ : ℕ) (S : Finset ℕ), E424.BlockFam cS (E424.K2 lo) ρ S →
      ∀ N : ℝ, lo ≤ N → N ≤ lo ^ (1.01 : ℝ) → ∃ 𝒦 : Finset ℤ,
        (𝒦.card : ℝ) ≤ N ^ (0.006 : ℝ) ∧ ∀ t ∈ E424.Ubad lo S, |t| ≤ N → ⌊t⌋ ∈ 𝒦 := by
    obtain ⟨N0, hN0⟩ := hL31_raw
    refine ⟨N0, fun lo hlo cS ρ S hS N hN1 hN2 => ?_⟩
    obtain ⟨Ck, hcard, hcov⟩ := hN0 lo hlo cS ρ S
      (fun s hs => ⟨(hS.fam s hs).1, (hS.fam s hs).2.1, (hS.fam s hs).2.2,
        (hS.mem s hs).1, (hS.mem s hs).2.1, (hS.mem s hs).2.2⟩) hS.mass N hN1 hN2
    refine ⟨Ck, hcard, fun t ht htn => hcov t ?_ htn⟩
    simp only [E424.Ubad, E424.Pv, E424.xi, E424.nit, Set.mem_ofPred_eq] at ht
    convert ht
    all_goals congr!
  have hL33 : ∃ C > 0, ∃ Y0 : ℝ, ∀ Y ≥ Y0, ∀ τ : Finset ℝ,
      (∀ t ∈ τ, Y ^ (1.03 : ℝ) ≤ |t| ∧ |t| ≤ Y ^ (1.86 : ℝ)) →
      (∀ t ∈ τ, ∀ t' ∈ τ, t ≠ t' → 1 ≤ |t - t'|) → (τ.card : ℝ) ≤ Y ^ (0.012 : ℝ) →
      ∀ hh : ℕ, 1 ≤ hh → (hh : ℝ) ≤ Real.log Y → ∀ b : ℕ → ℝ, (∀ n, 0 ≤ b n ∧ b n ≤ 1) →
      ∑ t ∈ τ, ‖∑ y ∈ Finset.Icc 1 ⌊4 * Y⌋₊, ((E424.gw (y / Y) * b y / y : ℝ) : ℂ) * E424.nit y t‖ ^ 2 ≤
        C / hh + C * Y ^ (-(0.003 : ℝ)) +
        C / Y * ∑ y ∈ Finset.Ioc ⌊Y / 2⌋₊ ⌊8 * Y⌋₊, (b y - (∑ j ∈ Finset.range hh, b (y + j)) / hh) ^ 2 := hL33_raw
  intro η hη hη1
  obtain ⟨C, hC, hG⟩ := E424.PropG hL10 hL11 hPropD hL29a hL29b hL30 hL31 hL33 η hη hη1
  refine ⟨C, hC, fun e he => ?_⟩
  obtain ⟨N0, hN0⟩ := hG e he
  refine ⟨N0, fun β ε ε' Nε hε hε' hext lo hi hAdm hlen hβ hNε => ?_⟩
  have hext' : E424.Ext η β ε Nε := fun W hW => by
    have h := hext W.lo W.hi ⟨hW.three_le, hW.lo_lt, hW.le_lo, hW.le_len, hW.len_le⟩
    simpa only [E424.Win.E, E424.Win.sum, E424.Win.pts, E424.Win.len, hF] using h
  have hβ' : β - ε' ≤ (E424.Win.mk lo hi).E E424.F := by
    simpa only [E424.Win.E, E424.Win.sum, E424.Win.pts, E424.Win.len, hF] using hβ
  have hr := hN0 β ε ε' Nε hε hε' hext' ⟨lo, hi⟩ ⟨hAdm.1, hAdm.2.1, hAdm.2.2.1, hAdm.2.2.2.1, hAdm.2.2.2.2⟩ hlen hβ' hNε
  simpa only [E424.L2err, E424.Fb, E424.Qs, E424.tri, E424.Win.len, hF] using hr

end OMA.R_Erdos424_erdos_424_variants_exact_density_R3_H1_R1_H3_R1
