import OMAReductions.R_Erdos424_erdos_424_variants_exact_density_R3
import Mathlib

/-
Adapted from Dominik Opwis, Hofstadter's set has natural density 2/3.
Source: https://github.com/Dominik-O22/erdos424-density/tree/d60a2da731ba52bc0f9f6a06926595bd75979c32/E424
Licensed under the Apache License, Version 2.0. See LICENSE and
https://www.apache.org/licenses/LICENSE-2.0

Reduction R1 of R3.H1 (Proposition L): reduces PropL to L3+L10+L11 (H1), L11 -> PropD_G1+L27 (H2), and PropG (H3) via the LowBand argument.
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
# Auxiliary lemmas for L13

Exact count of an arithmetic progression in a real interval, as a floor difference.
-/

open MeasureTheory

namespace E424
namespace L13Aux

section Count
open Finset

/-- The integers `m` in `(lo, x]` with `m ≡ r mod D` are counted by a floor difference. -/
private theorem count_eq_floor {lo x : ℝ} (hlo : 0 ≤ lo) (hx : lo ≤ x) {D : ℕ} (hD : 0 < D) (r : ℕ) :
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
private theorem count_sub_le {lo x : ℝ} (hlo : 0 ≤ lo) (hx : lo ≤ x) {D : ℕ} (hD : 0 < D) (r : ℕ) :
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
private theorem cont_inv_sq {lo hi : ℝ} (hlo : 0 < lo) :
    ContinuousOn (fun x : ℝ => x⁻¹ ^ 2) (Set.Icc lo hi) :=
  ((continuousOn_id.inv₀ fun _ hx => (lt_of_lt_of_le hlo hx.1).ne').pow 2)

private theorem integrable_inv_sq {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi) :
    IntervalIntegrable (fun x : ℝ => x⁻¹ ^ 2) volume lo hi :=
  (cont_inv_sq hlo).intervalIntegrable_of_Icc hhi

/-- `∫ x⁻¹ ^ 2 = a⁻¹ - b⁻¹` on `[a, b]`. -/
private theorem integral_inv_sq_eval {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, x⁻¹ ^ 2 = a⁻¹ - b⁻¹ := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hc : (fun x : ℝ => x⁻¹ ^ 2) = fun x : ℝ => x ^ (-2 : ℤ) := by
    funext x; simp [zpow_neg, inv_pow]
  have h0 : (0 : ℝ) ∉ Set.uIcc a b := Set.notMem_uIcc_of_lt ha hb
  rw [hc, integral_zpow (Or.inr ⟨by norm_num, h0⟩)]
  norm_num [zpow_neg]
  ring

/-- One step of the step-function integral: `∫_lo^hi 1[m ≤ x] x⁻² dx = m⁻¹ - hi⁻¹`. -/
private theorem term_integral {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi) {m : ℕ} (hm1 : lo < m)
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
private theorem integral_sum_identity {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi) (P : Finset ℕ)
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
private theorem cont_inv {lo hi : ℝ} (hlo : 0 < lo) : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc lo hi) :=
  continuousOn_id.inv₀ fun _ hx => (lt_of_lt_of_le hlo hx.1).ne'

/-- `P`-sums of the step function restricted to `[lo, x]` count `(lo, x]`. -/
private theorem sum_ite_eq_count {lo x hi : ℝ} (hlo : 0 ≤ lo) (hx : lo ≤ x) (hxhi : x ≤ hi) (k : ℕ → ℝ) :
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

private theorem sum_integrable {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi) (P : Finset ℕ) (k : ℕ → ℝ) :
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
private theorem integral_T {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi) (D : ℝ) :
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

private theorem integrable_T {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi) (D : ℝ) :
    IntervalIntegrable (fun x : ℝ => (x - lo) / D * x⁻¹ ^ 2) volume lo hi :=
  have hc1 : ContinuousOn (fun x : ℝ => (x - lo) / D) (Set.Icc lo hi) :=
    ((continuous_id.sub continuous_const).div_const D).continuousOn
  (hc1.mul (cont_inv_sq hlo)).intervalIntegrable_of_Icc hhi

/-- The sharp bound: the window sum of the residue indicator against `log (hi/lo) / D`. -/
private theorem main_bound {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi) {D : ℕ} (hD : 0 < D) (r : ℕ) :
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
private theorem L13 (W : Win) (hlo : 0 < W.lo) (hhi : W.lo ≤ W.hi) (D r : ℕ) (hD : 0 < D) :
    |W.sum (fun n => ind (n ≡ r [MOD D])) - W.len / D| ≤ 1 / W.lo :=
  L13Aux.main_bound hlo hhi hD r

private theorem sum_one_le (W : Win) (hlo : 0 < W.lo) (hhi : W.lo ≤ W.hi) :
    |W.sum (fun _ => 1) - W.len| ≤ 1 / W.lo := by
  have h := L13 W hlo hhi 1 0 one_pos
  have h1 : (fun n : ℕ => ind (n ≡ 0 [MOD 1])) = fun _ => 1 := by
    funext n; exact ind_true (Nat.modEq_one)
  rw [h1] at h
  simpa using h

/-- `W.sum g ≤ c (len + 1/lo)` when `g ≤ c`. -/
private theorem sum_le_const (W : Win) (hlo : 0 < W.lo) (hhi : W.lo ≤ W.hi) {g : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ n ∈ W.pts, g n ≤ c) : W.sum g ≤ c * (W.len + 1 / W.lo) := by
  have h1 := (abs_le.mp (sum_one_le W hlo hhi)).2
  calc W.sum g ≤ W.sum fun _ => c * 1 := Win.sum_mono fun n hn => by rw [mul_one]; exact h n hn
    _ = c * W.sum fun _ => 1 := Win.sum_const_mul c
    _ ≤ _ := by gcongr; linarith

private theorem E_le_const {η N : ℝ} (hη : 0 < η) {W : Win} (hW : W.Adm η N) {g : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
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

private theorem ind_mul4_dvd (a b c d n : ℕ) :
    ind (a ∣ n) * ind (b ∣ n) * ind (c ∣ n) * ind (d ∣ n) = ind (a.lcm (b.lcm (c.lcm d)) ∣ n) := by
  unfold ind
  by_cases ha : a ∣ n <;> by_cases hb : b ∣ n <;> by_cases hc : c ∣ n <;> by_cases hd : d ∣ n <;>
    simp [ha, hb, hc, hd, Nat.lcm_dvd_iff]

private theorem rc_eq_ind (S : Finset ℕ) (n : ℕ) : rc S n = ∑ s ∈ S, ind (s ∣ n) := by
  rw [rc_eq_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold ind
  split_ifs <;> rfl

private theorem rc_pow4 (S : Finset ℕ) (n : ℕ) :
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
private theorem rough_divisors_card (z : ℝ) (hz : 2 ≤ z) (k n : ℕ) (hn : 1 ≤ n) (hnk : (n : ℝ) ≤ z ^ k) :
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
private theorem ind_and_eq (p q : Prop) : ind p * ind q = ind (p ∧ q) := by
  unfold ind
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-- `(s - a % s) + a` is a multiple of `s`, so `n ≡ s - a % s` is the class where `s ∣ n + a`. -/
private theorem neg_mod_add_dvd (s a : ℕ) (hs : 0 < s) : (s - a % s + a) % s = 0 := by
  have h1 := Nat.mod_add_div a s
  have h2 := Nat.mod_lt a hs
  have h3 : s - a % s + a = s * (1 + a / s) := by
    rw [mul_add, mul_one]
    generalize s * (a / s) = t at *
    omega
  rw [h3, Nat.mul_mod_right]

/-- Two divisibility indicators with shifts `a`, `b`: the window sum is at most `len · gcd/(s s')` plus
`1/lo` when `a ≡ b` mod `gcd s s'` (Chinese remainder), and `0` otherwise. -/
private theorem pair_bound (W : Win) (hlo : 0 < W.lo) (hhi : W.lo ≤ W.hi) {s s' : ℕ} (hs : 0 < s) (hs' : 0 < s')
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
private theorem count_row (H g h1 i : ℕ) (hcop : Nat.Coprime g h1) :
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
private theorem pair_count (H : ℕ) (hH : 1 ≤ H) (h1 g : ℕ) (hg : 0 < g) (hcop : Nat.Coprime g h1) (s s' : ℝ)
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
private theorem chain_lt (J : ℕ) (z : ℕ → ℝ) (hz : ∀ j, j < J → 1 ≤ z j)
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
private theorem cross_gcd (J : ℕ) (z : ℕ → ℝ) (S : ℕ → Finset ℕ) (hblk : ∀ j, j < J → 3 ≤ z j ∧ IsFam (z j) (S j))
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
private theorem block_gcd_sum (J : ℕ) (T : Finset ℕ) (hT : IsBlocks J T) (CG : ℝ)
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
private theorem single_bound (W : Win) (hlo : 0 < W.lo) (hhi : W.lo ≤ W.hi) {s : ℕ} (hs : 0 < s) (a : ℕ) :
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
private theorem rough_coprime54 {z : ℝ} (hz : 3 ≤ z) {s : ℕ} (hs : Rough z s) : Nat.Coprime s 54 := by
  have h2 : ¬ 2 ∣ s := fun h => by have := hs 2 Nat.prime_two h; norm_num at this; linarith
  have h3 : ¬ 3 ∣ s := fun h => by have := hs 3 Nat.prime_three h; norm_num at this; linarith
  have c2 : Nat.Coprime s 2 := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2)
  have c3 : Nat.Coprime s 3 := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3)
  have : (54 : ℕ) = 2 * 3 ^ 3 := by norm_num
  rw [this]
  exact Nat.Coprime.mul_right c2 (Nat.Coprime.pow_right 3 c3)

/-- Members of a union of blocks are coprime to `54` and positive. -/
private theorem blocks_coprime {J : ℕ} {T : Finset ℕ} (hT : IsBlocks J T) :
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
private theorem sq_expand (T I : Finset ℕ) (H : ℕ) (hH : 1 ≤ H) (M : ℝ) (n h1 : ℕ) :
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
private theorem sum_swap4 (I T : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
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
private noncomputable def cw (k : ℕ) : ℝ := if k.Prime then Real.log k / k else 0

/-- `Pn n = ∑_{k ≤ n} cw k = ∑_{p ≤ n} log p / p`. -/
private noncomputable def Pn (n : ℕ) : ℝ := ∑ k ∈ Icc 0 n, cw k

/-- Sum of `8 k^{-7/4}`, which bounds `∑_p log p / (p (p-1))`. -/
private noncomputable def K0 : ℝ := ∑' k : ℕ, 8 * ((k : ℝ) ^ ((7 : ℝ) / 4))⁻¹

private lemma K0_nonneg : 0 ≤ K0 :=
  tsum_nonneg fun k => mul_nonneg (by norm_num) (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg k) _))

private lemma Pn_eq_filter (n : ℕ) : Pn n = ∑ p ∈ (Icc 0 n).filter Nat.Prime, Real.log p / p := by
  unfold Pn cw
  rw [Finset.sum_filter]

/- ## Factorials -/

private lemma log_factorial_ge (n : ℕ) : (n : ℝ) * Real.log n - n ≤ Real.log n.factorial := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  have hl := Real.log_le_log (div_pos (pow_pos hn' n) hf) h
  rw [Real.log_div (pow_pos hn' n).ne' hf.ne', Real.log_pow, Real.log_exp] at hl
  linarith

private lemma log_factorial_le (n : ℕ) : Real.log n.factorial ≤ n * Real.log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  have := Real.log_le_log hf h
  rwa [Real.log_pow] at this

private lemma log_factorial_eq (n : ℕ) : Real.log n.factorial =
    ∑ p ∈ n.factorial.primeFactors, (n.factorial.factorization p : ℝ) * Real.log p := by
  conv_lhs => rw [Real.log_nat_eq_sum_factorization]
  simp [Finsupp.sum, Nat.support_factorization]

/-- `p ≤ n` gives `⌊n/p⌋ ≤ v_p(n!)`. -/
private lemma nat_div_le_factorization {p n : ℕ} (hp : p.Prime) :
    n / p ≤ n.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (n := n) (b := Nat.log p n + 2) (by omega)]
  have h1 : 1 ∈ Ico 1 (Nat.log p n + 2) := by simp
  have := Finset.single_le_sum (f := fun i => n / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

private lemma primes_subset_primeFactors (n : ℕ) :
    (Icc 0 n).filter Nat.Prime ⊆ n.factorial.primeFactors := by
  intro p hp
  rw [Finset.mem_filter, Finset.mem_Icc] at hp
  rw [Nat.mem_primeFactors]
  exact ⟨hp.2, (hp.2.dvd_factorial).mpr hp.1.2, n.factorial_ne_zero⟩

private lemma primeFactors_subset_primes (n : ℕ) :
    n.factorial.primeFactors ⊆ (Icc 0 n).filter Nat.Prime := by
  intro p hp
  rw [Nat.mem_primeFactors] at hp
  obtain ⟨hp, hdvd, -⟩ := hp
  rw [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨Nat.zero_le _, (hp.dvd_factorial).mp hdvd⟩, hp⟩

/- ## Discrete Mertens bounds for `Pn` -/

/-- Lower bound on `log n!` from `v_p(n!) ≥ ⌊n/p⌋`. -/
private lemma weighted_le_log_factorial (n : ℕ) :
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
private lemma Pn_le (n : ℕ) : Pn n ≤ Real.log n + Real.log 4 := by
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

private lemma log_div_le_rpow (k : ℕ) (hk : 2 ≤ k) :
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
private lemma sum_log_div_le (n : ℕ) :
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
private lemma log_factorial_le_Pn (n : ℕ) : Real.log n.factorial ≤ n * Pn n + n * K0 := by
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
private lemma log_sub_le_Pn (n : ℕ) : Real.log n - 1 - K0 ≤ Pn n := by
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
private lemma Pn_abs_le (n : ℕ) : |Pn n - Real.log n| ≤ Real.log 4 + 1 + |K0| := by
  have h1 := Pn_le n
  have h2 := log_sub_le_Pn n
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]
  constructor <;> linarith [neg_abs_le K0, le_abs_self K0, abs_nonneg K0]

/- ## Pn bounded on the real line -/

/-- `|Pn ⌊t⌋ - log t| ≤ K` for all `t ≥ 1`. -/
private lemma Pn_floor_bound : ∃ K, 0 < K ∧ ∀ t : ℝ, 1 ≤ t → |Pn ⌊t⌋₊ - Real.log t| ≤ K := by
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

private lemma hasDerivAt_inv_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun s => (Real.log s)⁻¹) (-t⁻¹ / (Real.log t) ^ 2) t :=
  (Real.hasDerivAt_log (by linarith : (0 : ℝ) < t).ne').inv (Real.log_pos ht).ne'

private lemma continuousOn_inv_log_Ici {u : ℝ} (hu : 2 ≤ u) : ContinuousOn Real.log (Set.Ici u) := by
  intro t ht
  have ht' : u ≤ t := ht
  have h0 : t ≠ 0 := by intro h; linarith
  exact (Real.continuousAt_log h0).continuousWithinAt

/-- The derivative `-t⁻¹ / (log t)^2` of `(log t)⁻¹`, continuous on `[u, ∞)`. -/
private lemma continuousOn_g {u : ℝ} (hu : 2 ≤ u) :
    ContinuousOn (fun t : ℝ => -t⁻¹ / (Real.log t) ^ 2) (Set.Ici u) := by
  intro t ht
  have ht' : u ≤ t := ht
  have h0 : t ≠ 0 := by intro h; linarith
  have hl : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
  apply ContinuousAt.continuousWithinAt
  exact ((continuousAt_inv₀ h0).neg).div ((Real.continuousAt_log h0).pow 2) (pow_ne_zero 2 hl)

private lemma integral_g (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v) :
    ∫ t in Set.Ioc u v, -t⁻¹ / (Real.log t) ^ 2 = (Real.log v)⁻¹ - (Real.log u)⁻¹ := by
  have hint : IntervalIntegrable (fun t : ℝ => -t⁻¹ / (Real.log t) ^ 2) MeasureTheory.volume u v :=
    ((continuousOn_g hu).mono (by rw [Set.uIcc_of_le huv]; exact Set.Icc_subset_Ici_self)).intervalIntegrable
  rw [← intervalIntegral.integral_of_le huv,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => (Real.log s)⁻¹)
      (f' := fun t => -t⁻¹ / (Real.log t) ^ 2)
      (fun x hx => hasDerivAt_inv_log (by rw [Set.uIcc_of_le huv] at hx; linarith [hx.1])) hint]

private lemma integral_log_part (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v) :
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
private lemma integral_err_le {K : ℝ} (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v)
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
private lemma sum_Ioc_inv_eq (u v : ℝ) :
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
private lemma abel_sum_eq (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v) :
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

private lemma mertens_bound : ∃ C > 0, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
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

private lemma two_le_of_mem_primesIoc {u v : ℝ} {p : ℕ} (hp : p ∈ primesIoc u v) : (2 : ℝ) ≤ p := by
  have := (Finset.mem_filter.mp hp).2.two_le
  exact_mod_cast this

private lemma sum_inv_sq_primes_le (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v) :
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

private lemma one_div_sub_le {p : ℝ} (hp : 2 ≤ p) : 1 / (p - 1) ≤ 1 / p + 2 * (p ^ 2)⁻¹ := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have e : 2 * (p ^ 2)⁻¹ = 2 / p ^ 2 := by ring
  rw [e, div_add_div _ _ hp0.ne' (pow_pos hp0 2).ne',
    div_le_div_iff₀ hp1 (mul_pos hp0 (pow_pos hp0 2))]
  nlinarith [mul_nonneg hp0.le (sub_nonneg.mpr hp)]

private lemma sum_inv_sub_le (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v) :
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

private lemma one_sub_inv_nonneg {p : ℝ} (hp : 2 ≤ p) : 0 ≤ 1 - 1 / p := by
  have : 1 / p ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  linarith

private lemma prod_upper (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v) :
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

private lemma prod_lower (u v : ℝ) :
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

private lemma mertens_prod_bound : ∃ C > 0, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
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
private theorem T10_mertens : ∃ C > 0, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
    |∑ p ∈ primesIoc u v, 1 / (p : ℝ) - Real.log (Real.log v / Real.log u)| ≤ C / Real.log u :=
  T10Aux.mertens_bound

/-- **T10**, product form. Follows from `T10_mertens`. -/
private theorem T10_mertens_prod : ∃ C > 0, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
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
private noncomputable def tr (b : ℕ) (B : Finset ℕ) : ℝ := if #B ≤ b then (-1) ^ #B else 0

/-- `∑_{E ⊆ D ⊆ S} f(D) ∏_{p ∈ D} x_p`. -/
private noncomputable def cs (x : ℕ → ℝ) (S : Finset ℕ) (f : Finset ℕ → ℝ) (E : Finset ℕ) : ℝ :=
  ∑ D ∈ S.powerset with E ⊆ D, f D * ∏ p ∈ D, x p

private lemma cs_empty (x : ℕ → ℝ) (S : Finset ℕ) (f : Finset ℕ → ℝ) :
    cs x S f ∅ = ∑ D ∈ S.powerset, f D * ∏ p ∈ D, x p := by simp [cs]

/-- Bonferroni with weights. -/
private lemma bonf (x : ℕ → ℝ) (T : Finset ℕ) (hx : ∀ p ∈ T, 0 ≤ x p ∧ x p ≤ 1) : ∀ b : ℕ,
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
private lemma esymm_le (x : ℕ → ℝ) (T : Finset ℕ) (hx : ∀ p ∈ T, 0 ≤ x p) : ∀ k : ℕ,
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
private lemma sum_split {S T R : Finset ℕ} (hd : Disjoint S T) (hR : R ⊆ S ∪ T) (f g : Finset ℕ → ℝ) :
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

private lemma prod_split {S T D : Finset ℕ} (hd : Disjoint S T) (hD : D ⊆ S ∪ T) (x : ℕ → ℝ) :
    ∏ p ∈ D, x p = (∏ p ∈ D ∩ S, x p) * ∏ p ∈ D ∩ T, x p := by
  rw [← prod_union (hd.mono inter_subset_right inter_subset_right), ← inter_union_distrib_left,
    inter_eq_left.2 hD]

private lemma cs_split {S T E : Finset ℕ} (hd : Disjoint S T) (hE : E ⊆ S ∪ T) (x : ℕ → ℝ)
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

private lemma cs_sub (x : ℕ → ℝ) (S : Finset ℕ) (f g : Finset ℕ → ℝ) (E : Finset ℕ) :
    cs x S (fun D => f D - g D) E = cs x S f E - cs x S g E := by
  unfold cs
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun D _ => by ring

/-- `∑_{F ⊆ B ⊆ T} |f(B)| x(B) ≤ x(F) ∏ (1 + x)` for `|f| ≤ 1`. -/
private lemma abs_cs_le (x : ℕ → ℝ) {T F : Finset ℕ} (hx : ∀ p ∈ T, 0 ≤ x p) (hF : F ⊆ T)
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
private structure Sys (x : ℕ → ℝ) (S : Finset ℕ) (t Qp Qm : ℝ) (lp lm : Finset ℕ → ℝ) : Prop where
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
private lemma sys_empty (x : ℕ → ℝ) {t Qp Qm : ℝ} (ht : 0 ≤ t) (hp : 1 ≤ Qp) (hm : 1 ≤ Qm) :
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
private structure Layer (x : ℕ → ℝ) (T : Finset ℕ) (ε w : ℝ) (b : ℕ) (yp ym : Finset ℕ → ℝ) : Prop where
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

private lemma sys_step {x : ℕ → ℝ} {S T : Finset ℕ} {t ε Qp Qm w : ℝ} {b : ℕ}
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

private lemma one_sub_sum_le (x : ℕ → ℝ) (T : Finset ℕ) (hx : ∀ p ∈ T, 0 ≤ x p ∧ x p ≤ 1) :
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
private lemma layer_tr (x : ℕ → ℝ) (T : Finset ℕ) (hx : ∀ p ∈ T, 0 ≤ x p ∧ x p ≤ 1)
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

private lemma mem_primesIoc {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) {p : ℕ} :
    p ∈ primesIoc u v ↔ u < p ∧ (p : ℝ) ≤ v ∧ p.Prime := by
  simp [primesIoc, Nat.floor_lt hu, Nat.le_floor_iff hv, and_assoc]

private lemma fact_bound (l : ℕ) :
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

private lemma exists_sys {K0 : ℕ} (hK : 2 ≤ K0)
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

private lemma primeFactors_P (hS : ∀ p ∈ S, p.Prime) : (∏ p ∈ S, p).primeFactors = S :=
  Nat.primeFactors_prod hS

private lemma squarefree_P (hS : ∀ p ∈ S, p.Prime) : Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
    have hpa := hS a (mem_insert_self a s)
    rw [prod_insert ha, Nat.squarefree_mul_iff]
    refine ⟨Nat.Coprime.prod_right fun p hp => ?_, hpa.prime.squarefree, ih hs⟩
    exact (Nat.coprime_primes hpa (hs p hp)).2 fun h => ha (h ▸ hp)

private lemma sum_div (hS : ∀ p ∈ S, p.Prime) (G : ℕ → ℝ) :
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
private noncomputable def wt (S : Finset ℕ) (f : Finset ℕ → ℝ) (d : ℕ) : ℝ :=
  if d ∣ ∏ p ∈ S, p then f d.primeFactors else 0

private lemma wt_prod (hS : ∀ p ∈ S, p.Prime) (f : Finset ℕ → ℝ) {D : Finset ℕ} (hD : D ⊆ S) :
    wt S f (∏ p ∈ D, p) = f D := by
  rw [wt, if_pos (prod_dvd_prod_of_subset _ _ _ hD), primeFactors_P fun p hp => hS p (hD hp)]

private lemma sum_wt_dvd (hS : ∀ p ∈ S, p.Prime) (f : Finset ℕ → ℝ) (n : ℕ) :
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

private lemma sum_wt_div (hS : ∀ p ∈ S, p.Prime) (f : Finset ℕ → ℝ) {e : ℕ} (he : e ∣ ∏ p ∈ S, p) :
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

private lemma sum_wt_div_all (hS : ∀ p ∈ S, p.Prime) (f : Finset ℕ → ℝ) :
    ∑ d ∈ (∏ p ∈ S, p).divisors, wt S f d / d = cs (fun p => 1 / (p : ℝ)) S f ∅ := by
  have := sum_wt_div hS f (one_dvd _)
  simpa using this

private lemma wt_supp {f : Finset ℕ → ℝ} (hS : ∀ p ∈ S, p.Prime) {Q : ℝ}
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
private theorem T2_brun_hooley : ∃ c C : ℝ, ∃ K : ℕ, 0 < c ∧ 1 ≤ C ∧ 2 ≤ K ∧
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
private lemma abs_card_multiples_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {d : ℕ} (hd : 0 < d) :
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
private theorem T3_rough_interval : ∃ C > 0, ∀ z y x : ℝ, 2 ≤ z → z ≤ y → 0 ≤ x →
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
private theorem rough_mass : ∃ A > 0, ∀ z : ℝ, 2 ≤ z → ∀ K : ℕ, 1 ≤ K → ∀ D : Finset ℕ,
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
private theorem card_divisors_rough {z : ℝ} (hz : 2 ≤ z) {K : ℕ} {n : ℕ} (hn : n ≠ 0)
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
private theorem sum_inv_le_of_fiber {ι : Type*} (s : Finset ι) (g : ι → ℕ) {B : ℝ}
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

private theorem lcm_le_mul_nat {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : a.lcm b ≤ a * b :=
  Nat.le_of_dvd (Nat.mul_pos ha hb) (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))

private theorem rough_lcm {z : ℝ} {a b : ℕ} (ha : Rough z a) (hb : Rough z b) : Rough z (a.lcm b) := by
  intro p hp hpd
  rcases (Nat.Prime.dvd_mul hp).1 (hpd.trans (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))) with h | h
  · exact ha p hp h
  · exact hb p hp h

/-- The pairs of `S` with a fixed lcm `j` are pairs of divisors of `j`. -/
private theorem card_fiber_lcm2 (S : Finset ℕ) {j : ℕ} (hj : j ≠ 0) :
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
private theorem card_fiber_lcm4 (S : Finset ℕ) {j : ℕ} (hj : j ≠ 0) :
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
private theorem isFam_mem {z : ℝ} {S : Finset ℕ} (hz : 2 ≤ z) (hS : IsFam z S) {s : ℕ} (hs : s ∈ S) :
    0 < s ∧ (s : ℝ) ≤ z ^ 200 ∧ Rough z s := by
  obtain ⟨h1, h2, h3⟩ := hS s hs
  refine ⟨?_, h2, h3⟩
  have : (0 : ℝ) < s := by linarith
  exact_mod_cast this

/-- **Lemma 12(b)**, four-fold lcm sum over a θ-family. -/
private theorem L12_lcm4 : ∃ C > 0, ∀ z : ℝ, 2 ≤ z → ∀ S : Finset ℕ, IsFam z S →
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
private theorem L12_mass : ∃ C > 0, ∀ z : ℝ, 2 ≤ z → ∀ S : Finset ℕ, IsFam z S → ms S ≤ C := by
  obtain ⟨A, hA, hmass⟩ := rough_mass
  refine ⟨A * ((200 : ℕ) : ℝ), mul_pos hA (by norm_num), fun z hz S hS => ?_⟩
  exact hmass z hz 200 (by norm_num) S fun s hs => isFam_mem hz hS hs

/-- **Lemma 12(b)**, gcd sum (`gcd/(s s') = 1/lcm`). -/
private theorem L12_gcd : ∃ C > 0, ∀ z : ℝ, 2 ≤ z → ∀ S : Finset ℕ, IsFam z S →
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
private theorem L12_short : ∃ C > 0, ∀ z : ℝ, 2 ≤ z → ∀ S : Finset ℕ, IsFam z S → ∀ x l : ℝ, 0 < x →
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
private theorem prod_ind_dvd (I : Finset (Fin 4)) (s : Fin 4 → ℕ) (n : ℕ) :
    ∏ i ∈ I, ind (s i ∣ n) = ind (I.lcm s ∣ n) := by
  classical
  unfold ind
  have := Finset.prod_boole (M₀ := ℝ) (p := fun i => s i ∣ n) (s := I)
  convert this using 2
  · congr!
  · exact Finset.lcm_dvd_iff (α := ℕ)

/-- The coefficient of `ind (I.lcm s ∣ n)` in the expansion of `∏ i, (ind (s i ∣ n) - 1/s i)`. -/
private noncomputable def coefG (s : Fin 4 → ℕ) (I : Finset (Fin 4)) : ℝ :=
  (1 / ((I.lcm s : ℕ) : ℝ)) * ∏ k ∈ univ \ I, (-(1 / (s k : ℝ)))

/-- The window average of `∏ i, (1_{s i ∣ n} - 1/s i)` per unit of log-length (up to `16/lo`). -/
private noncomputable def Gt (s : Fin 4 → ℕ) : ℝ := ∑ I ∈ (univ : Finset (Fin 4)).powerset, coefG s I

private theorem prod_expand (s : Fin 4 → ℕ) (n : ℕ) :
    ∏ i, (ind (s i ∣ n) - 1 / (s i : ℝ)) =
      ∑ I ∈ (univ : Finset (Fin 4)).powerset, (∏ k ∈ univ \ I, (-(1 / (s k : ℝ)))) *
        ind (I.lcm s ∣ n) := by
  have := Finset.prod_add (fun i => ind (s i ∣ n)) (fun i => -(1 / (s i : ℝ))) univ
  simp only [← sub_eq_add_neg, prod_ind_dvd] at this
  rw [this]
  exact Finset.sum_congr rfl fun I _ => mul_comm _ _

private theorem coefG_abs_le (s : Fin 4 → ℕ) (hs : ∀ i, 0 < s i) (I : Finset (Fin 4)) :
    |∏ k ∈ univ \ I, (-(1 / (s k : ℝ)))| ≤ 1 := by
  rw [Finset.abs_prod]
  refine Finset.prod_le_one (fun _ _ => abs_nonneg _) fun k _ => ?_
  rw [abs_neg, abs_of_nonneg (by positivity)]
  have : (1 : ℝ) ≤ s k := by exact_mod_cast hs k
  rw [div_le_one (by linarith)]
  exact this

private theorem lcm_pos' (s : Fin 4 → ℕ) (hs : ∀ i, 0 < s i) (I : Finset (Fin 4)) : 0 < I.lcm s := by
  rw [Nat.pos_iff_ne_zero, Ne, Finset.lcm_eq_zero_iff]
  rintro ⟨x, -, hx⟩
  exact (hs x).ne' hx

/-- Window sum of the centred product: `len * Gt s` up to `16/lo`. -/
private theorem tuple_bound (W : Win) (hlo : 0 < W.lo) (hhi : W.lo ≤ W.hi) (s : Fin 4 → ℕ) (hs : ∀ i, 0 < s i) :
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
private theorem Gt_eq_zero (s : Fin 4 → ℕ) (hs : ∀ i, 0 < s i) (i : Fin 4)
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
private theorem lcm_univ_dvd (s : Fin 4 → ℕ) (I : Finset (Fin 4)) :
    (univ : Finset (Fin 4)).lcm s ∣ I.lcm s * ∏ k ∈ univ \ I, s k := by
  refine Finset.lcm_dvd fun k _ => ?_
  by_cases hk : k ∈ I
  · exact (Finset.dvd_lcm hk).trans (dvd_mul_right _ _)
  · exact (Finset.dvd_prod_of_mem s (by simp [hk] : k ∈ univ \ I)).trans (dvd_mul_left _ _)

/-- `|Gt s| ≤ 16 / lcm(s)`. -/
private theorem Gt_abs_le (s : Fin 4 → ℕ) (hs : ∀ i, 0 < s i) :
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

private theorem lcm_univ_eq (a b c d : ℕ) :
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
private def Pset (J : ℕ) (S : ℕ → Finset ℕ) : Finset (ℕ × ℕ) := (range J).biUnion fun j => S j ×ˢ S j

private theorem mem_Pset {J : ℕ} {S : ℕ → Finset ℕ} {a b : ℕ} :
    (a, b) ∈ Pset J S ↔ ∃ j < J, a ∈ S j ∧ b ∈ S j := by
  simp [Pset, Finset.mem_biUnion, Finset.mem_product]

/-- Elements of distinct blocks are coprime. -/
private theorem cross_cop {J : ℕ} {z : ℕ → ℝ} {S : ℕ → Finset ℕ}
    (hblk : ∀ j, j < J → 3 ≤ z j ∧ IsFam (z j) (S j)) (hc : ∀ j, j + 1 < J → z j ^ 200 ≤ z (j + 1))
    {j k : ℕ} (hj : j < J) (hk : k < J) (hjk : j ≠ k) {s s' : ℕ} (hs : s ∈ S j) (hs' : s' ∈ S k) :
    Nat.Coprime s s' := by
  rcases lt_or_gt_of_ne hjk with h | h
  · exact cross_gcd J z S hblk hc j k h hk hs hs'
  · exact (Nat.coprime_comm).1 (cross_gcd J z S hblk hc k j h hj hs' hs)

/-- A function `Fin 4 → ℕ` without an isolated index pairs up its indices. -/
private theorem pairing_of_noiso (j : Fin 4 → ℕ) (h : ∀ i, ∃ k, k ≠ i ∧ j i = j k) :
    (j 0 = j 1 ∧ j 2 = j 3) ∨ (j 0 = j 2 ∧ j 1 = j 3) ∨ (j 0 = j 3 ∧ j 1 = j 2) := by
  obtain ⟨k0, hk0, e0⟩ := h 0
  obtain ⟨k1, hk1, e1⟩ := h 1
  obtain ⟨k2, hk2, e2⟩ := h 2
  obtain ⟨k3, hk3, e3⟩ := h 3
  fin_cases k0 <;> fin_cases k1 <;> fin_cases k2 <;> fin_cases k3 <;> simp at hk0 hk1 hk2 hk3 e0 e1 e2 e3 <;> omega

/-- A nonzero `Gt` forces the four entries (in `T`) to pair up inside blocks. -/
private theorem Gt_pair {J : ℕ} {z : ℕ → ℝ} {S : ℕ → Finset ℕ}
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

private theorem Pset_disj {J : ℕ} {z : ℕ → ℝ} {S : ℕ → Finset ℕ}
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
private theorem inv_lcm_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    1 / ((Nat.lcm a b : ℕ) : ℝ) = (Nat.gcd a b : ℝ) / ((a : ℝ) * b) := by
  have hL : (Nat.lcm a b : ℝ) * (Nat.gcd a b : ℝ) = (a : ℝ) * b := by
    exact_mod_cast (by rw [mul_comm]; exact Nat.gcd_mul_lcm a b)
  have hL0 : (Nat.lcm a b : ℝ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos ha hb).ne'
  have hs0 : (a : ℝ) * b ≠ 0 := by positivity
  rw [← hL]
  field_simp

private theorem block_pair_le {J : ℕ} {z : ℕ → ℝ} {S : ℕ → Finset ℕ}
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
private theorem Pset_sum_le {J : ℕ} {z : ℕ → ℝ} {S : ℕ → Finset ℕ}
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
private theorem S4_eq_Pset (T : Finset ℕ) (P : Finset (ℕ × ℕ)) (hP : P ⊆ T ×ˢ T) (g : ℕ → ℕ → ℕ → ℕ → ℝ) :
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

private theorem S4_swap23 (T : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, f a c b d = ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, f a b c d :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem S4_rot (T : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, f a d b c = ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, f a b c d := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm]
  exact Finset.sum_comm

/-- **Lemma 16**, fourth moment over blocks. -/
private theorem L16_dev : ∃ C > 0, ∀ (J : ℕ) (T : Finset ℕ), IsBlocks J T → ∀ W : Win, 1 ≤ W.lo → W.lo ≤ W.hi →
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
private theorem L14 : ∃ C > 0, ∀ z : ℝ, 2 ≤ z → ∀ S : Finset ℕ, IsFam z S → ∀ W : Win, 1 ≤ W.lo → W.lo ≤ W.hi →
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
private theorem L14_pointwise (z : ℝ) (hz : 2 ≤ z) (S : Finset ℕ) (hS : ∀ s ∈ S, Rough z s) (k n : ℕ)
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
private theorem L15 : ∃ C > 0, ∀ (J : ℕ) (T : Finset ℕ), IsBlocks J T → ∀ W : Win, 1 ≤ W.lo → W.lo ≤ W.hi →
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
private theorem L16 : ∃ C > 0, ∀ (J : ℕ) (T : Finset ℕ), IsBlocks J T → ∀ W : Win, 1 ≤ W.lo → W.lo ≤ W.hi →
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
private theorem harm_Ioc (a b : ℕ) (hab : a + 1 ≤ b) :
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
private theorem piece_bound {lo c : ℝ} (hlo : 0 < lo) (hc : 1 ≤ c) (A b : ℕ)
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
private theorem div_bound {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi) {c : ℝ} (hc : 1 ≤ c) (G : ℕ → ℝ)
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
private theorem shift_step (a b : ℕ) (G : ℕ → ℝ) {M : ℝ} (hG : ∀ n, |G n| ≤ M) :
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
private theorem shift_bound {lo hi : ℝ} (hlo : 1 ≤ lo) (h : ℕ) (G : ℕ → ℝ) {M : ℝ}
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
private theorem mul_bound {lo hi : ℝ} (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (c : ℕ) (hc : 1 ≤ c) (G : ℕ → ℝ)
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
private theorem L17_dilate (W : Win) (hlo : 0 ≤ W.lo) (hhi : W.lo ≤ W.hi) {s : ℕ} (hs : 1 ≤ s) (G : ℕ → ℝ) :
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
private theorem L17_family (W : Win) (hlo : 0 ≤ W.lo) (hhi : W.lo ≤ W.hi) (S : Finset ℕ) (hS : ∀ s ∈ S, 1 ≤ s)
    (G : ℕ → ℕ → ℝ) :
    W.sum (fun n => ∑ s ∈ S with s ∣ n, G s (n / s)) = ∑ s ∈ S, (W.div s).sum (G s) / s := by
  have : (fun n => ∑ s ∈ S with s ∣ n, G s (n / s)) =
      fun n => ∑ s ∈ S, if s ∣ n then G s (n / s) else 0 := by
    funext n; rw [sum_filter]
  rw [this, Win.sum_finset_sum]
  exact sum_congr rfl fun s hs => L17_dilate W hlo hhi (hS s hs) (G s)

/-- **Lemma 17**, change of window under dilation. -/
private theorem L17_div (W : Win) (hlo : 0 < W.lo) (hhi : W.lo ≤ W.hi) (c : ℝ) (hc : 1 ≤ c) (G : ℕ → ℝ)
    (h0 : ∀ n, 0 ≤ G n) (h1 : ∀ n, G n ≤ 1) :
    |(W.div c).sum G - W.sum G| ≤ Real.log c + c / W.lo := by
  exact L17Aux.div_bound hlo hhi hc G h0 h1

/-- **Lemma 17**, shifts. -/
private theorem L17_shift (W : Win) (hlo : 1 ≤ W.lo) (hhi : W.lo ≤ W.hi) (h : ℕ) (G : ℕ → ℝ) (M : ℝ)
    (hG : ∀ n, |G n| ≤ M) : |W.sum (fun n => G (n + h)) - W.sum G| ≤ 4 * h * M / W.lo := by
  exact L17Aux.shift_bound (hi := W.hi) hlo h G hG

/-- **Lemma 17**, preimage under multiplication. -/
private theorem L17_mul (W : Win) (hlo : 1 ≤ W.lo) (hhi : W.lo ≤ W.hi) (c : ℕ) (hc : 1 ≤ c) (G : ℕ → ℝ)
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

private theorem edge_pos {η N0 : ℝ} {W : Win} (h : W.Adm η N0) : 0 < W.edge :=
  Real.rpow_pos_of_pos (by linarith [h.one_lt_log]) _

private theorem mu_nonneg {η N0 : ℝ} (hη : 0 < η) {W : Win} (h : W.Adm η N0) (S : Set ℕ) : 0 ≤ W.mu S :=
  Win.E_nonneg (h.len_pos hη).le fun _ _ => ind_nonneg _

private theorem D_nonneg {η N0 : ℝ} (hη : 0 < η) {W : Win} (h : W.Adm η N0) (k : ℕ) : 0 ≤ W.D k :=
  Win.E_nonneg (h.len_pos hη).le fun _ _ => ind_nonneg _

/-- A dilation by `c ≤ exp √(log lo)` costs at most `edge`. -/
private theorem dilate_le_edge (η : ℝ) (hη : 0 < η) : ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → ∀ c : ℝ, 1 ≤ c →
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
private theorem E_div_le (η : ℝ) (hη : 0 < η) : ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → ∀ c : ℝ, 1 ≤ c →
    c ≤ Real.exp (Real.sqrt (Real.log W.lo)) → ∀ G : ℕ → ℝ, (∀ n, 0 ≤ G n) → (∀ n, G n ≤ 1) →
    |(W.div c).E G - W.E G| ≤ W.edge := by
  obtain ⟨N0, h⟩ := dilate_le_edge η hη
  refine ⟨N0, fun W hW c hc hce G h0 h1 => le_trans ?_ (h W hW c hc hce)⟩
  have hL := hW.len_pos hη
  unfold Win.E
  rw [Win.len_div (by linarith), ← sub_div, abs_div, abs_of_pos hL]
  exact div_le_div_of_nonneg_right (L17_div W hW.lo_pos hW.lo_lt.le c hc G h0 h1) hL.le

/-- `E_W[G(c n)] ≤ c (E_W G + edge)`. -/
private theorem E_mul_le (η : ℝ) (hη : 0 < η) : ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → ∀ c : ℕ, 1 ≤ c →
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

private theorem mu_mul_le (η : ℝ) (hη : 0 < η) : ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → ∀ c : ℕ, 1 ≤ c →
    (c : ℝ) ≤ Real.exp (Real.sqrt (Real.log W.lo)) → ∀ S : Set ℕ,
    W.E (fun n => ind (c * n ∈ S)) ≤ c * (W.mu S + W.edge) := by
  obtain ⟨N0, h⟩ := E_mul_le η hη
  exact ⟨N0, fun W hW c hc hce S => h W hW c hc hce (fun n => ind (n ∈ S))
    (fun _ => ind_nonneg _) fun _ => ind_le_one _⟩

/-- `E_W[∑_{s ∣ n} G(n/s)] ≤ m_S (E_W G + edge)`, and the reverse. -/
private theorem E_family_le (η : ℝ) (hη : 0 < η) : ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → ∀ S : Finset ℕ,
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
private theorem const_le_exp (c : ℝ) : ∃ N0 : ℝ, ∀ lo ≥ N0, c ≤ Real.exp (Real.sqrt (Real.log lo)) := by
  have : Tendsto (fun lo : ℝ => Real.exp (Real.sqrt (Real.log lo))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  exact eventually_atTop.mp (this.eventually_ge_atTop c)

private theorem small_le_edge {η N0 : ℝ} (hη : 0 < η) {W : Win} (h : W.Adm η N0) (hN : 4 / η ≤ N0) :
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

private theorem E_shift_le {η N0 : ℝ} (hη : 0 < η) {W : Win} (h : W.Adm η N0) (k : ℕ) (G : ℕ → ℝ) (M : ℝ)
    (hG : ∀ n, |G n| ≤ M) : |W.E (fun n => G (n + k)) - W.E G| ≤ k * M * (4 / (W.lo * W.len)) := by
  have hL := h.len_pos hη
  have := L17_shift W (by linarith [h.three_le]) h.lo_lt.le k G M hG
  unfold Win.E
  rw [← sub_div, abs_div, abs_of_pos hL, div_le_iff₀ hL]
  refine this.trans (le_of_eq ?_)
  have := h.lo_pos
  field_simp

private theorem one_le_of_mem_pts {η N0 : ℝ} {W : Win} (h : W.Adm η N0) {n : ℕ} (hn : n ∈ W.pts) : 1 ≤ n := by
  have := Win.lo_lt_of_mem_pts h.lo_pos.le hn
  have : (0 : ℝ) < n := by linarith [h.lo_pos]
  exact_mod_cast this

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
private theorem cut_windows {η t c N : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 1000) (ht : 21 / 10 ≤ t) (g : ℕ → ℝ)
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
private theorem exists_adm {η : ℝ} (hη : 0 < η) (N : ℝ) : ∃ W : Win, W.Adm η N := by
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
private theorem exists_beta (η : ℝ) (hη : 0 < η) : ∃ β : ℝ, 0 ≤ β ∧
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
private theorem L26 (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 1000) (β : ℝ)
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
private def Ext (η β ε Nε : ℝ) : Prop := ∀ W : Win, W.Adm η Nε → W.E F ≤ β + ε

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
open Finset MeasureTheory

namespace E424.Sm35

private theorem abs_F_sub_le (a b : ℕ) : |F a - F b| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [F_nonneg a, F_nonneg b, F_le_one a, F_le_one b]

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

end E424.Sm35

namespace E424
private theorem L35_bounds : ∃ N0 : ℝ, ∀ lo ≥ N0, ∀ x, Real.log lo + 1 ≤ x →
    0 ≤ Fb (Qs lo) x ∧ Fb (Qs lo) x ≤ 1 + lo ^ (-0.4 : ℝ) ∧
    ∀ x', Real.log lo + 1 ≤ x' → |Fb (Qs lo) x - Fb (Qs lo) x'| ≤ 4 * Qs lo * |x - x'| :=
  Sm35.bounds
end E424
end

section
/-
# Section 9: definitions
`Y5 = lo^0.4`, `ell = log Y5`, `Lt = τ ell`, `Wy = W / Y5`,
`X_y = [0.6 log lo + 3, log (hi/Y5) - 3 - 2 Lt]`, `X = X_y + ell`, both of length `Xlen`.
-/

open Finset MeasureTheory

namespace E424

private noncomputable def ell (W : Win) : ℝ := 0.4 * Real.log W.lo

private noncomputable def Lt (W : Win) (τ : ℝ) : ℝ := τ * ell W

private noncomputable def Y5 (W : Win) : ℝ := W.lo ^ (0.4 : ℝ)

private noncomputable def Wy (W : Win) : Win := W.div (Y5 W)

private noncomputable def Xlen (W : Win) (τ : ℝ) : ℝ := W.len - 6 - 2 * Lt W τ

/-- `d(u) = |X_y|⁻¹ ∫_{X_y} |F̄_n(x+u) - F̄_y(x)| dx`. -/
private noncomputable def dq (W : Win) (τ u : ℝ) : ℝ :=
  (∫ x in (Real.log W.lo - ell W + 3)..(Real.log W.hi - ell W - 3 - 2 * Lt W τ),
    |Fb (Qs W.lo) (x + u) - Fb (Qs (Wy W).lo) x|) / Xlen W τ

/-- `ρ(x, x') = |X|⁻¹ ∫_X |F̄_n(z+x) - F̄_n(z+x')| dz`. -/
private noncomputable def rhoq (W : Win) (τ x x' : ℝ) : ℝ :=
  (∫ z in (Real.log W.lo + 3)..(Real.log W.hi - 3 - 2 * Lt W τ),
    |Fb (Qs W.lo) (z + x) - Fb (Qs W.lo) (z + x')|) / Xlen W τ

/-- The thick set `U` of Lemma 38. -/
private def Uset (W : Win) (τ v : ℝ) : Set ℝ :=
  {u | u ∈ Set.Icc (ell W - 1) (ell W + Lt W τ + 1) ∧ dq W τ u ≤ 2 * Real.sqrt v}

end E424
end

section
/-
# Lemma 37: generic integral helpers

`continuousOn_of_lip`: a Lipschitz-type bound on a set gives `ContinuousOn`.
`shift_bound`: comparing `∫_{a+w}^{b+w} K` with `∫_a^b J` when `K ≈ J` on the overlap and both are
bounded on the two boundary strips of length `w`.
-/


namespace E424

private lemma continuousOn_of_lip {s : Set ℝ} {f : ℝ → ℝ} {C : ℝ}
    (h : ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ C * |x - y|) : ContinuousOn f s := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hpos : (0 : ℝ) < |C| + 1 := by positivity
  refine ⟨ε / (|C| + 1), div_pos hε hpos, fun y hy hyx => ?_⟩
  rw [Real.dist_eq] at hyx ⊢
  have hd : |y - x| * (|C| + 1) < ε := (lt_div_iff₀ hpos).1 hyx
  have h1 := h y hy x hx
  have h2 : C * |y - x| ≤ |C| * |y - x| := mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg _)
  have h3 : 0 ≤ |y - x| := abs_nonneg _
  nlinarith [abs_nonneg C]

private lemma shift_bound {K J : ℝ → ℝ} {a b w ε M : ℝ} (hw : 0 ≤ w) (hwb : a + w ≤ b) (hε : 0 ≤ ε)
    (hKc : ContinuousOn K (Set.Icc (a + w) (b + w))) (hJc : ContinuousOn J (Set.Icc a b))
    (hKJ : ∀ z ∈ Set.Icc (a + w) b, |K z - J z| ≤ ε)
    (hK : ∀ z ∈ Set.Icc b (b + w), |K z| ≤ M) (hJ : ∀ z ∈ Set.Icc a (a + w), |J z| ≤ M) :
    |(∫ z in (a + w)..(b + w), K z) - ∫ z in a..b, J z| ≤ ε * (b - a) + 2 * M * w := by
  have i1 : IntervalIntegrable K MeasureTheory.volume (a + w) b :=
    (hKc.mono (Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc hwb
  have i2 : IntervalIntegrable K MeasureTheory.volume b (b + w) :=
    (hKc.mono (Set.Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (by linarith)
  have i3 : IntervalIntegrable J MeasureTheory.volume a (a + w) :=
    (hJc.mono (Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have i4 : IntervalIntegrable J MeasureTheory.volume (a + w) b :=
    (hJc.mono (Set.Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc hwb
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    ← intervalIntegral.integral_add_adjacent_intervals i3 i4]
  have e1 := intervalIntegral.integral_sub i1 i4
  have habw : |b - (a + w)| = b - (a + w) := abs_of_nonneg (by linarith)
  have habw2 : |b + w - b| = w := by rw [show b + w - b = w by ring]; exact abs_of_nonneg hw
  have habw3 : |b + w - b| = w := by rw [show b + w - b = w by ring]; exact abs_of_nonneg hw
  have habw4 : |a + w - a| = w := by rw [show a + w - a = w by ring]; exact abs_of_nonneg hw
  have b1 : |∫ z in (a + w)..b, (K z - J z)| ≤ ε * (b - (a + w)) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a + w) (b := b) (C := ε)
      (f := fun z => K z - J z) (fun z hz => by
        rw [Set.uIoc_of_le hwb] at hz
        rw [Real.norm_eq_abs]
        exact hKJ z ⟨hz.1.le, hz.2⟩)
    rw [Real.norm_eq_abs, habw] at this
    exact this
  have b2 : |∫ z in b..(b + w), K z| ≤ M * w := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := b) (b := b + w) (C := M)
      (f := K) (fun z hz => by
        rw [Set.uIoc_of_le (by linarith)] at hz
        rw [Real.norm_eq_abs]
        exact hK z ⟨hz.1.le, hz.2⟩)
    rw [Real.norm_eq_abs, habw2] at this
    exact this
  have b3 : |∫ z in a..(a + w), J z| ≤ M * w := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + w) (C := M)
      (f := J) (fun z hz => by
        rw [Set.uIoc_of_le (by linarith)] at hz
        rw [Real.norm_eq_abs]
        exact hJ z ⟨hz.1.le, hz.2⟩)
    rw [Real.norm_eq_abs, habw4] at this
    exact this
  have hsplit : (∫ z in (a + w)..b, K z) + (∫ z in b..(b + w), K z)
      - ((∫ z in a..(a + w), J z) + ∫ z in (a + w)..b, J z)
      = (∫ z in (a + w)..b, (K z - J z)) + (∫ z in b..(b + w), K z) - ∫ z in a..(a + w), J z := by
    rw [e1]; ring
  rw [hsplit]
  have hεw : ε * (b - (a + w)) ≤ ε * (b - a) := mul_le_mul_of_nonneg_left (by linarith) hε
  rw [abs_le] at b1 b2 b3 ⊢
  constructor <;> nlinarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

/-- Two differences of absolute values: `||A - B| - |A' - B'|| ≤ p + q` from `|A - A'| ≤ p`, `|B - B'| ≤ q`. -/
private lemma abs_abs_sub_le {A A' B B' p q : ℝ} (h1 : |A - A'| ≤ p) (h2 : |B - B'| ≤ q) :
    |(|A - B| - |A' - B'|)| ≤ p + q := by
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [show A - B - (A' - B') = (A - A') - (B - B') by ring, abs_le]
  have h1' := abs_le.1 h1
  have h2' := abs_le.1 h2
  constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2]

/-- `||A - B| - |A - C|| ≤ |B - C|`. -/
private lemma abs_abs_sub_le_self {A B C : ℝ} : |(|A - B| - |A - C|)| ≤ |B - C| := by
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans (le_of_eq ?_)
  rw [show A - B - (A - C) = C - B by ring, abs_sub_comm]

end E424
end

section
/-
# Section 9: helpers for Lemma 36

`cs_avg`: Cauchy-Schwarz on an interval. `sum_div_le_int`: a log-weighted sum is at most twice an integral.
`dilate_sum_le`: the substitution `n = s z`, summed over a family.
-/

open Finset MeasureTheory

namespace E424

private theorem cs_avg {h : ℝ → ℝ} {a b ς Λ : ℝ} (hab : a ≤ b) (hi : IntervalIntegrable h volume a b)
    (hi2 : IntervalIntegrable (fun x => h x ^ 2) volume a b) (hς : 0 ≤ ς) (hL : b - a ≤ Λ)
    (hV : ∫ x in a..b, h x ^ 2 ≤ ς * Λ) : ∫ x in a..b, |h x| ≤ Real.sqrt ς * Λ := by
  rcases hab.eq_or_lt with rfl | hlt
  · rw [intervalIntegral.integral_same]
    exact mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  set I := ∫ x in a..b, |h x| with hI
  set V := ∫ x in a..b, h x ^ 2 with hVd
  have hl : 0 < b - a := sub_pos.mpr hlt
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hab fun x _ => abs_nonneg _
  set m := I / (b - a) with hm
  have hkey : 0 ≤ V - 2 * m * I + m ^ 2 * (b - a) := by
    have h0 : 0 ≤ ∫ x in a..b, (h x ^ 2 - 2 * m * |h x| + m ^ 2) := by
      refine intervalIntegral.integral_nonneg hab fun x _ => ?_
      have : h x ^ 2 - 2 * m * |h x| + m ^ 2 = (|h x| - m) ^ 2 := by rw [sub_sq, sq_abs]; ring
      rw [this]; positivity
    rw [intervalIntegral.integral_add (hi2.sub (hi.abs.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hi2 (hi.abs.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at h0
    linarith
  have hmI : m * (b - a) = I := by rw [hm]; field_simp
  have hsq : I ^ 2 ≤ V * (b - a) := by
    have : m ^ 2 * (b - a) = m * I := by rw [← hmI]; ring
    rw [this] at hkey
    have : 0 ≤ (V - m * I) * (b - a) := mul_nonneg (by linarith) hl.le
    nlinarith
  have hΛ : 0 ≤ Λ := by linarith
  have h2 : I ^ 2 ≤ (Real.sqrt ς * Λ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hς]
    have : V * (b - a) ≤ (ς * Λ) * Λ :=
      mul_le_mul hV hL hl.le (mul_nonneg hς hΛ)
    nlinarith
  exact le_of_sq_le_sq h2 (mul_nonneg (Real.sqrt_nonneg _) hΛ)

/-- The cell `[log n, log (n+1)]` has length between `1/(2n)` and `1/n`. -/
private theorem log_cell {n : ℕ} (hn : 1 ≤ n) : 1 / (2 * (n : ℝ)) ≤ Real.log (n + 1 : ℕ) - Real.log n ∧
    Real.log (n + 1 : ℕ) - Real.log n ≤ 1 / n := by
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (0 : ℝ) < n := by linarith
  rw [← Real.log_div (by positivity) h1.ne']
  have e : ((n + 1 : ℕ) : ℝ) / n = 1 + 1 / n := by push_cast; field_simp
  constructor
  · have := Real.one_sub_inv_le_log_of_pos (x := ((n + 1 : ℕ) : ℝ) / n) (by positivity)
    refine le_trans ?_ this
    push_cast
    rw [inv_div, one_sub_div (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · rw [e]
    have := Real.log_le_sub_one_of_pos (x := 1 + 1 / (n : ℝ)) (by positivity)
    linarith

private theorem sum_div_le_int {g : ℕ → ℝ} {ψ : ℝ → ℝ} {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) (h0 : ∀ n, 0 ≤ g n)
    (hψ : IntervalIntegrable ψ volume (Real.log A) (Real.log B))
    (hg : ∀ n ∈ Ico A B, ∀ x, Real.log n < x → x < Real.log (n + 1 : ℕ) → g n ≤ ψ x) :
    ∑ n ∈ Ico A B, g n / n ≤ 2 * ∫ x in Real.log A..Real.log B, ψ x := by
  have hmono : ∀ k l : ℕ, 1 ≤ k → k ≤ l → Real.log k ≤ Real.log l := fun k l hk hkl =>
    Real.log_le_log (by exact_mod_cast hk) (by exact_mod_cast hkl)
  have hii : ∀ k ∈ Set.Ico A B, IntervalIntegrable ψ volume (Real.log k) (Real.log (k + 1 : ℕ)) := by
    intro k hk
    refine hψ.mono_set ?_
    rw [Set.uIcc_of_le (hmono _ _ (hA.trans hk.1) (by omega)), Set.uIcc_of_le (hmono _ _ hA hAB)]
    exact Set.Icc_subset_Icc (hmono _ _ hA hk.1) (hmono _ _ (by have := hk.1; omega) hk.2)
  have h2 := intervalIntegral.sum_integral_adjacent_intervals_Ico (f := ψ)
    (a := fun k : ℕ => Real.log k) (μ := volume) (m := A) (n := B) hAB hii
  rw [← h2, mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hn' := mem_Ico.mp hn
  have hn1 : 1 ≤ n := hA.trans hn'.1
  have hc := (log_cell hn1).1
  have hle := hmono n (n + 1) hn1 (by omega)
  have h3 : ∫ x in Real.log n..Real.log (n + 1 : ℕ), g n ≤ ∫ x in Real.log n..Real.log (n + 1 : ℕ), ψ x :=
    intervalIntegral.integral_mono_on_of_le_Ioo hle intervalIntegrable_const (hii n ⟨hn'.1, hn'.2⟩)
      fun x hx => hg n hn x hx.1 hx.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h3
  have h4 : 1 / (2 * (n : ℝ)) * g n ≤ (Real.log (n + 1 : ℕ) - Real.log n) * g n :=
    mul_le_mul_of_nonneg_right hc (h0 n)
  have h5 : g n / n = 2 * (1 / (2 * (n : ℝ)) * g n) := by
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  linarith

/-- `∑_s s⁻¹ ∑_z G(s, s z)/z ≤ ∑_{n ∈ P} n⁻¹ ∑_{s ∣ n} G(s, n)`. -/
private theorem dilate_sum_le {S Z P : Finset ℕ} {G : ℕ → ℕ → ℝ} (hG : ∀ s n, 0 ≤ G s n) (hS : ∀ s ∈ S, 1 ≤ s)
    (hP : ∀ s ∈ S, ∀ z ∈ Z, s * z ∈ P) :
    ∑ s ∈ S, 1 / (s : ℝ) * ∑ z ∈ Z, G s (s * z) / z ≤ ∑ n ∈ P, (∑ s ∈ S with s ∣ n, G s n) / n := by
  have hR : ∑ n ∈ P, (∑ s ∈ S with s ∣ n, G s n) / n = ∑ s ∈ S, ∑ n ∈ P with s ∣ n, G s n / n := by
    simp_rw [sum_div, sum_filter]
    exact sum_comm
  rw [hR]
  refine sum_le_sum fun s hs => ?_
  rw [mul_sum]
  have h1 : ∑ z ∈ Z, 1 / (s : ℝ) * (G s (s * z) / z) = ∑ n ∈ Z.image (s * ·), G s n / n := by
    rw [sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left (hS s hs) h)]
    refine sum_congr rfl fun z _ => ?_
    push_cast
    rw [one_div, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  rw [h1]
  refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun n _ _ => div_nonneg (hG s n) n.cast_nonneg
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hn
  exact mem_filter.mpr ⟨hP s hs z hz, dvd_mul_right s z⟩

/-- `F ∘ ⌊exp⌋ - φ` and its square are integrable when `φ` is continuous on the interval. -/
private theorem ii_F_sub {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hφ : ContinuousOn φ (Set.Icc a b)) :
    IntervalIntegrable (fun x => F ⌊Real.exp x⌋₊ - φ x) volume a b ∧
    IntervalIntegrable (fun x => (F ⌊Real.exp x⌋₊ - φ x) ^ 2) volume a b := by
  have hF := Sm35.integrable_floor_exp (g := F) (B := 1)
    (fun n => by rw [abs_of_nonneg (F_nonneg n)]; exact F_le_one n) a b
  have hF2 := Sm35.integrable_floor_exp (g := fun n => F n ^ 2) (B := 1)
    (fun n => by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (F_nonneg n) (F_le_one n)) a b
  have hφi : IntervalIntegrable φ volume a b := hφ.intervalIntegrable_of_Icc hab
  have hφ2 : IntervalIntegrable (fun x => φ x ^ 2) volume a b :=
    (hφ.pow 2).intervalIntegrable_of_Icc hab
  refine ⟨hF.sub hφi, ?_⟩
  have hp : IntervalIntegrable (fun x => F ⌊Real.exp x⌋₊ * φ x) volume a b :=
    hF.mul_continuousOn (by rwa [Set.uIcc_of_le hab])
  refine ((hF2.sub (hp.const_mul 2)).add hφ2).congr fun x _ => ?_
  ring

end E424
end

section
/-
# Section 9: the estimate of Lemma 36 for abstract `φn`, `φy`
-/

open Finset MeasureTheory

namespace E424

/-- First term of Lemma 36: `∑ |φ(log n) - F n| / n` against the integral. -/
private theorem L36_first {φ : ℝ → ℝ} {α β δ ς Λ K : ℝ} (hαβ : α ≤ β) (hK : 0 ≤ K)
    (hlip : ∀ x x', α ≤ x → α ≤ x' → |φ x - φ x'| ≤ K * |x - x'|)
    (hδ : K * Real.exp (-α) ≤ δ) (hδ0 : 0 ≤ δ) (hς : 0 ≤ ς) (hL : β - α ≤ Λ)
    (hV : ∫ x in α..β, (F ⌊Real.exp x⌋₊ - φ x) ^ 2 ≤ ς * Λ) {g : ℕ → ℝ} (hg0 : ∀ n, 0 ≤ g n)
    (hg : ∀ n : ℕ, Real.exp α ≤ n → g n = |φ (Real.log n) - F n|) :
    ∑ n ∈ Ico ⌈Real.exp α⌉₊ ⌊Real.exp β⌋₊, g n / n ≤ 2 * (Real.sqrt ς * Λ + δ * Λ) := by
  have hΛ : 0 ≤ Λ := by linarith
  set A := ⌈Real.exp α⌉₊ with hA
  set B := ⌊Real.exp β⌋₊ with hB
  have hAe : Real.exp α ≤ A := Nat.le_ceil _
  have hA1 : 1 ≤ A := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.exp_pos α)).ne'
  rcases le_total B A with hBA | hAB
  · rw [Ico_eq_empty_of_le hBA, sum_empty]
    have := Real.sqrt_nonneg ς
    positivity
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA1
  have hB0 : (0 : ℝ) < B := lt_of_lt_of_le hA0 (by exact_mod_cast hAB)
  have hαA : α ≤ Real.log A := (Real.le_log_iff_exp_le hA0).mpr hAe
  have hBβ : Real.log B ≤ β := (Real.log_le_iff_le_exp hB0).mpr (Nat.floor_le (Real.exp_pos β).le)
  have hlAB : Real.log A ≤ Real.log B := Real.log_le_log hA0 (by exact_mod_cast hAB)
  have hc : ContinuousOn φ (Set.Icc α β) :=
    continuousOn_of_lip (C := K) fun x hx y hy => hlip x y hx.1 hy.1
  obtain ⟨i1, i2⟩ := ii_F_sub hαβ hc
  have hψ : IntervalIntegrable (fun x => |F ⌊Real.exp x⌋₊ - φ x| + δ) volume α β :=
    i1.abs.add intervalIntegrable_const
  have hψ' : IntervalIntegrable (fun x => |F ⌊Real.exp x⌋₊ - φ x| + δ) volume (Real.log A) (Real.log B) := by
    refine hψ.mono_set ?_
    rw [Set.uIcc_of_le hlAB, Set.uIcc_of_le hαβ]
    exact Set.Icc_subset_Icc hαA hBβ
  refine (sum_div_le_int hA1 hAB hg0 hψ' ?_).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  · intro n hn x hx1 hx2
    have hn1 := (mem_Ico.mp hn).1
    have hnA : (A : ℝ) ≤ n := by exact_mod_cast hn1
    have hn0 : (0 : ℝ) < n := by linarith
    have hne : Real.exp α ≤ n := by linarith
    have hfl : ⌊Real.exp x⌋₊ = n := by
      refine (Nat.floor_eq_iff (Real.exp_pos x).le).mpr ⟨((Real.log_lt_iff_lt_exp hn0).mp hx1).le, ?_⟩
      have := (Real.lt_log_iff_exp_lt (by positivity)).mp hx2
      push_cast at this; exact this
    have hαn : α ≤ Real.log n := (Real.le_log_iff_exp_le hn0).mpr hne
    have h1 := hlip (Real.log n) x hαn (by linarith)
    have h2 : |Real.log n - x| ≤ Real.exp (-α) := by
      have hc := (log_cell (n := n) (hA1.trans hn1)).2
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      have : 1 / (n : ℝ) ≤ Real.exp (-α) := by
        rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (Real.exp_pos α) hne
      linarith
    have h3 : |φ (Real.log n) - φ x| ≤ δ := h1.trans ((mul_le_mul_of_nonneg_left h2 hK).trans hδ)
    rw [hfl, hg n hne]
    have h4 := abs_sub_le (φ (Real.log n)) (φ x) (F n)
    rw [abs_sub_comm (φ x)] at h4
    linarith
  · calc ∫ x in Real.log A..Real.log B, (|F ⌊Real.exp x⌋₊ - φ x| + δ)
        ≤ ∫ x in α..β, (|F ⌊Real.exp x⌋₊ - φ x| + δ) :=
          intervalIntegral.integral_mono_interval hαA hlAB hBβ
            (Filter.Eventually.of_forall fun x => by positivity) hψ
      _ = (∫ x in α..β, |F ⌊Real.exp x⌋₊ - φ x|) + (β - α) * δ := by
          rw [intervalIntegral.integral_add i1.abs intervalIntegrable_const,
            intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ Real.sqrt ς * Λ + δ * Λ := by
          have := cs_avg hαβ i1 i2 hς hL hV
          nlinarith

private theorem L36_core {S : Finset ℕ} {φn φy : ℝ → ℝ} {a b α β ℓ t δ ςn ςy Λ Kn Ky R : ℝ} (ha0 : 0 ≤ a) (hℓ : 0 ≤ ℓ)
    (hα : α = a + ℓ) (hβ : β = b + ℓ + 2 * t) (ht : 0 ≤ t) (hab : a + 1 ≤ b)
    (hS : ∀ s ∈ S, 1 ≤ s ∧ ℓ ≤ Real.log s ∧ Real.log s ≤ ℓ + t)
    (hβt : Real.exp (β - t) + 1 ≤ Real.exp β) (hKn : 0 ≤ Kn)
    (hn : ∀ x, α ≤ x → 0 ≤ φn x ∧ φn x ≤ 2)
    (hnl : ∀ x x', α ≤ x → α ≤ x' → |φn x - φn x'| ≤ Kn * |x - x'|)
    (hy : ∀ x, a ≤ x → 0 ≤ φy x ∧ φy x ≤ 2)
    (hyl : ∀ x x', a ≤ x → a ≤ x' → |φy x - φy x'| ≤ Ky * |x - x'|)
    (hδ : Kn * Real.exp (-a) ≤ δ) (hδ' : Real.exp (-a) ≤ δ) (hςn : 0 ≤ ςn) (hςy : 0 ≤ ςy)
    (hΛ1 : 1 ≤ Λ) (hΛ : β - α ≤ Λ)
    (hVn : ∫ x in α..β, (F ⌊Real.exp x⌋₊ - φn x) ^ 2 ≤ ςn * Λ)
    (hVy : ∫ x in a..b, (F ⌊Real.exp x⌋₊ - φy x) ^ 2 ≤ ςy * Λ)
    (hR0 : 0 ≤ R) (hR : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ Real.exp β → rc S n ≤ R) :
    ∑ s ∈ S, 1 / (s : ℝ) * ∫ x in a..b, |φn (x + Real.log s) - φy x| ≤
      ms S * (Real.sqrt ςy * Λ + 3 * (δ * Λ)) + R * (2 * (Real.sqrt ςn * Λ + δ * Λ)) +
        ∑ n ∈ Ico ⌈Real.exp α⌉₊ ⌊Real.exp β⌋₊, badCount S n / n := by
  have hδ0 : 0 ≤ δ := (Real.exp_pos _).le.trans hδ'
  have hablt : a ≤ b := by linarith
  have hbaΛ : b - a ≤ Λ := by linarith
  set A := ⌈Real.exp a⌉₊ with hA
  set B := ⌊Real.exp b⌋₊ + 1 with hB
  have hea1 : 1 ≤ Real.exp a := Real.one_le_exp ha0
  have hAe : Real.exp a ≤ A := Nat.le_ceil _
  have hA0 : (0 : ℝ) < A := by linarith
  have hA1 : 1 ≤ A := by exact_mod_cast (by linarith : (1 : ℝ) ≤ A)
  have haA : a ≤ Real.log A := (Real.le_log_iff_exp_le hA0).mpr hAe
  have hAa : Real.log A ≤ a + Real.exp (-a) := by
    have h1 : (A : ℝ) ≤ Real.exp a * (1 + Real.exp (-a)) := by
      rw [mul_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      exact (Nat.ceil_lt_add_one (Real.exp_pos a).le).le
    have h2 := Real.log_le_log hA0 h1
    rw [Real.log_mul (Real.exp_pos a).ne' (by positivity), Real.log_exp] at h2
    have := Real.log_le_sub_one_of_pos (x := 1 + Real.exp (-a)) (by positivity)
    linarith
  have hAb : Real.log A ≤ b := by
    have : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hBb : Real.exp b < B := by rw [hB]; push_cast; exact Nat.lt_floor_add_one _
  have hB0 : (0 : ℝ) < B := (Real.exp_pos b).trans hBb
  have hbB : b ≤ Real.log B := (Real.le_log_iff_exp_le hB0).mpr hBb.le
  have hAB : A ≤ B := by
    exact_mod_cast (Real.log_le_log_iff hA0 hB0).mp (hAb.trans hbB)
  -- the truncated error
  set g : ℕ → ℝ := fun n => if Real.exp α ≤ n then |φn (Real.log n) - F n| else 0 with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n => by
    simp only [hg]; split_ifs
    · positivity
    · exact le_rfl
  have hgB : ∀ n, g n ≤ 2 := fun n => by
    simp only [hg]; split_ifs with h
    · have h0 : (0 : ℝ) < n := (Real.exp_pos α).trans_le h
      have h1 := hn _ ((Real.le_log_iff_exp_le h0).mpr h)
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, F_nonneg n, F_le_one n]
    · norm_num
  set G : ℕ → ℕ → ℝ := fun s n => g n + |F n - F (n / s)| with hG
  have hG0 : ∀ s n, 0 ≤ G s n := fun s n => add_nonneg (hg0 n) (abs_nonneg _)
  have hGB : ∀ s n, G s n ≤ 3 := fun s n => by
    have := Sm35.abs_F_sub_le n (n / s)
    have := hgB n
    simp only [hG]; linarith
  -- integrability of the third term
  have hcy : ContinuousOn φy (Set.Icc a b) :=
    continuousOn_of_lip (C := Ky) fun x hx y hy => hyl x y hx.1 hy.1
  obtain ⟨i1, i2⟩ := ii_F_sub hablt hcy
  have i1' : IntervalIntegrable (fun x => F ⌊Real.exp x⌋₊ - φy x) volume (Real.log A) b := by
    refine i1.mono_set ?_
    rw [Set.uIcc_of_le hAb, Set.uIcc_of_le hablt]
    exact Set.Icc_subset_Icc haA le_rfl
  have third : ∫ x in Real.log A..b, |F ⌊Real.exp x⌋₊ - φy x| ≤ Real.sqrt ςy * Λ :=
    (intervalIntegral.integral_mono_interval haA hAb le_rfl
      (Filter.Eventually.of_forall fun x => abs_nonneg _) i1.abs).trans
      (cs_avg hablt i1 i2 hςy hbaΛ hVy)
  -- one `s`
  have one : ∀ s ∈ S, ∫ x in a..b, |φn (x + Real.log s) - φy x| ≤
      Real.sqrt ςy * Λ + 3 * (δ * Λ) + ∑ z ∈ Ico A B, G s (s * z) / z := by
    intro s hs
    obtain ⟨hs1, hsl, hsu⟩ := hS s hs
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
    have hcn : ContinuousOn (fun x => |φn (x + Real.log s) - φy x|) (Set.Icc a b) := by
      refine ContinuousOn.abs (ContinuousOn.sub ?_ hcy)
      refine continuousOn_of_lip (C := Kn) fun x hx y hy => ?_
      have := hnl (x + Real.log s) (y + Real.log s) (by linarith [hx.1]) (by linarith [hy.1])
      rwa [add_sub_add_right_eq_sub] at this
    have j1 : IntervalIntegrable (fun x => |φn (x + Real.log s) - φy x|) volume a (Real.log A) :=
      (hcn.mono (Set.Icc_subset_Icc le_rfl hAb)).intervalIntegrable_of_Icc haA
    have j2 : IntervalIntegrable (fun x => |φn (x + Real.log s) - φy x|) volume (Real.log A) b :=
      (hcn.mono (Set.Icc_subset_Icc haA le_rfl)).intervalIntegrable_of_Icc hAb
    rw [← intervalIntegral.integral_add_adjacent_intervals j1 j2]
    have p1 : ∫ x in a..Real.log A, |φn (x + Real.log s) - φy x| ≤ 2 * (δ * Λ) := by
      have := intervalIntegral.integral_mono_on haA j1 (intervalIntegrable_const (c := 2)) fun x hx => by
        have h1 := hn (x + Real.log s) (by linarith [hx.1])
        have h2 := hy x hx.1
        rw [abs_le]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      nlinarith
    have k1 := Sm35.integrable_floor_exp (g := fun z => G s (s * z)) (B := 3)
      (fun n => by rw [abs_of_nonneg (hG0 _ _)]; exact hGB _ _)
    have p2 : ∫ x in Real.log A..b, |φn (x + Real.log s) - φy x| ≤
        ∫ x in Real.log A..b, ((|F ⌊Real.exp x⌋₊ - φy x| + δ) + G s (s * ⌊Real.exp x⌋₊)) := by
      refine intervalIntegral.integral_mono_on hAb j2
        ((i1'.abs.add intervalIntegrable_const).add (k1 _ _)) fun x hx => ?_
      set z := ⌊Real.exp x⌋₊ with hz
      have hAx : (A : ℝ) ≤ Real.exp x := (Real.log_le_iff_le_exp hA0).mp hx.1
      have hAz : A ≤ z := Nat.le_floor hAx
      have hAz' : (A : ℝ) ≤ z := by exact_mod_cast hAz
      have hz0 : (0 : ℝ) < z := by linarith
      have hzx : Real.log z ≤ x := (Real.log_le_iff_le_exp hz0).mpr (Nat.floor_le (Real.exp_pos x).le)
      have hxz : x ≤ Real.log (z + 1 : ℕ) :=
        (Real.le_log_iff_exp_le (by positivity)).mpr (by push_cast; exact (Nat.lt_floor_add_one _).le)
      have hd : |x + Real.log s - Real.log ((s * z : ℕ) : ℝ)| ≤ Real.exp (-a) := by
        have hc := (log_cell (n := z) (hA1.trans hAz)).2
        push_cast
        rw [Real.log_mul hs0.ne' hz0.ne', show x + Real.log s - (Real.log s + Real.log z) = x - Real.log z by ring,
          abs_of_nonneg (by linarith)]
        have : 1 / (z : ℝ) ≤ Real.exp (-a) := by
          rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (Real.exp_pos a) (by linarith)
        linarith
      have haz : a ≤ Real.log z := (Real.le_log_iff_exp_le hz0).mpr (by linarith)
      have hαsz : α ≤ Real.log ((s * z : ℕ) : ℝ) := by
        push_cast; rw [Real.log_mul hs0.ne' hz0.ne']; linarith
      have hsz : Real.exp α ≤ ((s * z : ℕ) : ℝ) :=
        (Real.le_log_iff_exp_le (by push_cast; positivity)).mp hαsz
      have q1 : |φn (x + Real.log s) - φn (Real.log ((s * z : ℕ) : ℝ))| ≤ δ :=
        (hnl _ _ (by linarith) hαsz).trans ((mul_le_mul_of_nonneg_left hd hKn).trans hδ)
      have q2 : G s (s * z) = |φn (Real.log ((s * z : ℕ) : ℝ)) - F (s * z)| + |F (s * z) - F z| := by
        simp only [hG, hg]
        rw [if_pos hsz, Nat.mul_div_cancel_left _ (by omega)]
      rw [q2]
      have r1 := abs_sub_le (φn (x + Real.log s)) (φn (Real.log ((s * z : ℕ) : ℝ))) (φy x)
      have r2 := abs_sub_le (φn (Real.log ((s * z : ℕ) : ℝ))) (F (s * z)) (φy x)
      have r3 := abs_sub_le (F (s * z)) (F z) (φy x)
      linarith
    have p3 : ∫ x in Real.log A..b, G s (s * ⌊Real.exp x⌋₊) ≤ ∑ z ∈ Ico A B, G s (s * z) / z :=
      (intervalIntegral.integral_mono_interval le_rfl hAb hbB
        (Filter.Eventually.of_forall fun x => hG0 _ _) (k1 _ _)).trans
        (Sm35.int_floor (g := fun z => G s (s * z)) (B := 3) (fun _ => hG0 _ _) (fun _ => hGB _ _) hA1 hAB)
    rw [intervalIntegral.integral_add (i1'.abs.add intervalIntegrable_const) (k1 _ _),
      intervalIntegral.integral_add i1'.abs intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at p2
    have p4 : (b - Real.log A) * δ ≤ δ * Λ := by nlinarith
    linarith
  -- sum over `s`
  set P := Ico ⌈Real.exp α⌉₊ ⌊Real.exp β⌋₊ with hP
  have hmem : ∀ s ∈ S, ∀ z ∈ Ico A B, s * z ∈ P := by
    intro s hs z hz
    obtain ⟨hs1, hsl, hsu⟩ := hS s hs
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
    obtain ⟨hz1, hz2⟩ := mem_Ico.mp hz
    have hAz' : (A : ℝ) ≤ z := by exact_mod_cast hz1
    have hzb : (z : ℝ) ≤ Real.exp b := (Nat.le_floor_iff (Real.exp_pos b).le).mp (by omega)
    have hsE : Real.exp ℓ ≤ s := (Real.le_log_iff_exp_le hs0).mp hsl
    have hsE' : (s : ℝ) ≤ Real.exp (ℓ + t) := (Real.log_le_iff_le_exp hs0).mp hsu
    rw [hP, mem_Ico]
    constructor
    · refine Nat.ceil_le.mpr ?_
      rw [hα, add_comm, Real.exp_add]; push_cast
      exact mul_le_mul hsE (by linarith) (Real.exp_pos a).le hs0.le
    · refine Nat.le_floor ?_
      refine le_trans ?_ hβt
      push_cast
      have : (s : ℝ) * z ≤ Real.exp (ℓ + t) * Real.exp b :=
        mul_le_mul hsE' hzb z.cast_nonneg (Real.exp_pos _).le
      rw [← Real.exp_add, show ℓ + t + b = β - t by rw [hβ]; ring] at this
      linarith
  have hdil := dilate_sum_le (S := S) (Z := Ico A B) (P := P) hG0 (fun s hs => (hS s hs).1) hmem
  have hfirst : ∑ n ∈ P, g n / n ≤ 2 * (Real.sqrt ςn * Λ + δ * Λ) := by
    refine L36_first (φ := φn) (by linarith) hKn hnl ?_ hδ0 hςn hΛ hVn hg0 fun n hn => if_pos hn
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hKn).trans hδ
    linarith
  have hsplit : ∑ n ∈ P, (∑ s ∈ S with s ∣ n, G s n) / n ≤
      R * ∑ n ∈ P, g n / n + ∑ n ∈ P, badCount S n / n := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun n hn => ?_
    have hn' := mem_Ico.mp hn
    have hn1 : 1 ≤ n := by
      have := Nat.ceil_pos.mpr (Real.exp_pos α)
      omega
    have hnβ : (n : ℝ) ≤ Real.exp β := (Nat.le_floor_iff (Real.exp_pos β).le).mp hn'.2.le
    have e : ∑ s ∈ S with s ∣ n, G s n = rc S n * g n + badCount S n := by
      simp only [hG]
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, badCount_eq]; rfl
    rw [e, add_div, mul_div_assoc]
    refine add_le_add (mul_le_mul_of_nonneg_right (hR n hn1 hnβ) ?_) le_rfl
    exact div_nonneg (hg0 n) n.cast_nonneg
  calc ∑ s ∈ S, 1 / (s : ℝ) * ∫ x in a..b, |φn (x + Real.log s) - φy x|
      ≤ ∑ s ∈ S, 1 / (s : ℝ) * (Real.sqrt ςy * Λ + 3 * (δ * Λ) + ∑ z ∈ Ico A B, G s (s * z) / z) :=
        sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (one s hs) (by positivity)
    _ = ms S * (Real.sqrt ςy * Λ + 3 * (δ * Λ)) + ∑ s ∈ S, 1 / (s : ℝ) * ∑ z ∈ Ico A B, G s (s * z) / z := by
        simp_rw [mul_add (1 / ((_ : ℕ) : ℝ)) (Real.sqrt ςy * Λ + 3 * (δ * Λ))]
        rw [sum_add_distrib, ← sum_mul]; rfl
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hfirst hR0
        linarith

end E424
end

section
/-
# Section 9 of the outline: L36
-/

open Finset MeasureTheory

namespace E424

set_option maxHeartbeats 1600000 in
/-- **Lemma 36**, `S`-average of `d`. The factor `1/τ` on `√ςn` is missing in v2. `C` must not depend
on `τ`. -/
private theorem L36 (η cS : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 1000) (hc : 0 < cS) : ∃ C > 0, ∀ τ e : ℝ,
    0 < τ → τ ≤ 1 / 100 → τ ≤ η / 4 → 0 < e → ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 →
    W.len ≤ 21 / 10 * η * Real.log W.lo →
    ∀ (ρ : ℕ) (S : Finset ℕ), ρ = 53 ∨ ρ = 23 → MacroFam cS τ (Y5 W) ρ S → ∀ ςn ςy q : ℝ,
    0 ≤ ςn → 0 ≤ ςy → L2err W ≤ ςn * W.len → L2err (Wy W) ≤ ςy * W.len →
    W.E (badCount S) / ms S ≤ q →
      (∑ s ∈ S, 1 / (s : ℝ) * dq W τ (Real.log s)) / ms S ≤
        C * (q + Real.sqrt ςn / τ + Real.sqrt ςy) + e := by
  obtain ⟨N1, hN1⟩ := L35_bounds
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = 2 ^ 252 := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hRdef]; positivity
  refine ⟨2 + 4 * R / cS, by positivity, fun τ e hτ hτ1 hτη he => ?_⟩
  -- everything needed for large `lo`
  set M := 6 + 4 * R / (cS * τ) with hM
  have hM0 : 0 < M := by positivity
  have ev1 : ∀ᶠ lo : ℝ in Filter.atTop, max (20 / η) (5 / 2 / τ) ≤ Real.log lo :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have ev2 : ∀ᶠ lo : ℝ in Filter.atTop, 4 * M / e ≤ lo ^ (0.01 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have ev3 : ∀ᶠ lo : ℝ in Filter.atTop, 2 ≤ lo ^ (0.004 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have ev4 : ∀ᶠ lo : ℝ in Filter.atTop, N1 ≤ lo ^ (0.6 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp (ev1.and (ev2.and (ev3.and ev4)))
  refine ⟨max N1 N2, fun W hW _ ρ S _ hS ςn ςy q hςn hςy hVn hVy hq => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hN2 W.lo ((le_max_right _ _).trans hW.le_lo)
  have hlo0 := hW.lo_pos
  have hhi0 := hW.hi_pos
  have hlo1 : 1 ≤ W.lo := by linarith [hW.three_le]
  set lo := W.lo with hlo
  set Lo := Real.log lo with hLo
  have hLη : 20 ≤ η * Lo := by
    have := (le_max_left _ _).trans h1
    rwa [div_le_iff₀ hη, mul_comm] at this
  have hLτ : 5 / 2 ≤ τ * Lo := by
    have := (le_max_right _ _).trans h1
    rwa [div_le_iff₀ hτ, mul_comm] at this
  have hLo0 : 0 < Lo := by linarith [hW.one_lt_log]
  have hLo20 : 20000 ≤ Lo := by nlinarith
  have hlen1 := hW.le_len
  have hlen2 := hW.len_le
  have hlen : W.len = Real.log W.hi - Lo := Real.log_div hhi0.ne' hlo0.ne'
  set Λ := W.len with hΛ
  have hΛ20 : 20 ≤ Λ := by linarith
  have hell : ell W = 0.4 * Lo := rfl
  have hLt : Lt W τ = τ * (0.4 * Lo) := rfl
  have hLt1 : 1 ≤ Lt W τ := by rw [hLt]; linarith
  have hLt2 : Lt W τ ≤ 0.1 * Λ := by rw [hLt]; nlinarith
  have hX : Xlen W τ = Λ - 6 - 2 * Lt W τ := rfl
  have hX2 : Λ ≤ 2 * Xlen W τ := by rw [hX]; linarith
  have hY0 : 0 < Y5 W := Real.rpow_pos_of_pos hlo0 _
  have hYlog : Real.log (Y5 W) = ell W := Real.log_rpow hlo0 _
  have hY1 : 1 ≤ Y5 W := Real.one_le_rpow hlo1 (by norm_num)
  have hWlo : (Wy W).lo = lo ^ (0.6 : ℝ) := by
    change lo / lo ^ (0.4 : ℝ) = _
    rw [div_eq_iff (by positivity), ← Real.rpow_add hlo0]; norm_num
  have hWlog : Real.log (Wy W).lo = Lo - ell W := by
    rw [hWlo, Real.log_rpow hlo0, hell]; ring
  have hWhi : Real.log (Wy W).hi = Real.log W.hi - ell W := by
    rw [← hYlog]; exact Real.log_div hhi0.ne' hY0.ne'
  have hFn := hN1 lo ((le_max_left _ _).trans hW.le_lo)
  have hFy := hN1 (Wy W).lo (by rw [hWlo]; exact h4)
  have hWlo1 : 1 ≤ (Wy W).lo := by rw [hWlo]; exact Real.one_le_rpow hlo1 (by norm_num)
  have hup : ∀ l : ℝ, 1 ≤ l → l ^ (-(0.4 : ℝ)) ≤ 1 := fun l h =>
    Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num)
  have hm0 : 0 < ms S := lt_of_lt_of_le (by positivity) hS.mass
  have hQ0 : 0 ≤ Qs lo := Real.rpow_nonneg hlo0.le _
  set δ := 4 * lo ^ (-(0.01 : ℝ)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hexp : Real.exp (-(Lo - ell W + 3)) ≤ lo ^ (-(0.6 : ℝ)) := by
    rw [Real.rpow_def_of_pos hlo0]
    refine Real.exp_le_exp.mpr ?_
    rw [← hLo, hell]; linarith
  have hab : Lo - ell W + 3 ≤ Real.log W.hi - ell W - 3 - 2 * Lt W τ := by linarith
  -- the core estimate
  have key := L36_core (S := S) (φn := Fb (Qs lo)) (φy := Fb (Qs (Wy W).lo)) (a := Lo - ell W + 3)
    (b := Real.log W.hi - ell W - 3 - 2 * Lt W τ) (α := Lo + 3) (β := Real.log W.hi - 3) (ℓ := ell W)
    (t := Lt W τ) (δ := δ) (ςn := ςn) (ςy := ςy) (Λ := Λ) (Kn := 4 * Qs lo) (Ky := 4 * Qs (Wy W).lo)
    (R := R) (by rw [hell]; linarith) (by rw [hell]; positivity) (by ring) (by ring) (by linarith)
    (by linarith)
    (by
      intro s hs
      obtain ⟨-, -, hs1, hs2, -⟩ := hS.mem s hs
      have hs0 : (0 : ℝ) < s := by linarith
      refine ⟨by exact_mod_cast hY1.trans hs1, ?_, ?_⟩
      · rw [← hYlog]; exact Real.log_le_log hY0 hs1
      · have := Real.log_le_log hs0 hs2
        rw [Real.log_rpow hY0, hYlog] at this
        have : Lt W τ = τ * ell W := rfl
        linarith)
    (by
      set β := Real.log W.hi - 3
      have hβ : 1 ≤ β := by simp only [β]; linarith
      have e1 : Real.exp (β - Lt W τ) ≤ Real.exp (β - 1) := Real.exp_le_exp.mpr (by linarith)
      have e2 : Real.exp β = Real.exp (β - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
      have e3 : 1 ≤ Real.exp (β - 1) := Real.one_le_exp (by linarith)
      have e4 : 2 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      nlinarith)
    (by positivity)
    (fun x hx => ⟨(hFn x (by linarith)).1, by linarith [(hFn x (by linarith)).2.1, hup lo hlo1]⟩)
    (fun x x' hx hx' => (hFn x (by linarith)).2.2 x' (by linarith))
    (fun x hx => ⟨(hFy x (by linarith)).1, by
      linarith [(hFy x (by linarith)).2.1, hup _ hWlo1]⟩)
    (fun x x' hx hx' => (hFy x (by linarith)).2.2 x' (by linarith))
    (by
      calc 4 * Qs lo * Real.exp (-(Lo - ell W + 3)) ≤ 4 * Qs lo * lo ^ (-(0.6 : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = 4 * (lo ^ (0.59 : ℝ) * lo ^ (-(0.6 : ℝ))) := by unfold Qs; ring
        _ = δ := by rw [← Real.rpow_add hlo0, hδ]; norm_num)
    (by
      have : lo ^ (-(0.6 : ℝ)) ≤ lo ^ (-(0.01 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hlo1 (by norm_num)
      rw [hδ]; linarith [Real.rpow_nonneg hlo0.le (-(0.01 : ℝ))])
    hςn hςy (by linarith) (by linarith) hVn
    (by
      refine le_trans ?_ hVy
      unfold L2err
      rw [hWlog, hWhi]
      have hcd : Lo - ell W + 3 ≤ Real.log W.hi - ell W - 3 := by linarith
      refine intervalIntegral.integral_mono_interval le_rfl hab (by linarith)
        (Filter.Eventually.of_forall fun x => by positivity) (ii_F_sub hcd ?_).2
      exact continuousOn_of_lip (C := 4 * Qs (Wy W).lo) fun x hx y hy =>
        (hFy x (by linarith [hx.1])).2.2 y (by linarith [hy.1]))
    hR0.le
    (by
      intro n hn1 hn
      rw [hRdef]
      refine L14_pointwise (Y5 W ^ (1 / 100 : ℝ)) ?_ S (fun s hs => (hS.mem s hs).2.2.2.2) 252 n hn1 ?_
      · unfold Y5; rw [← Real.rpow_mul hlo0.le]; norm_num at h3 ⊢; exact h3
      · refine hn.trans ?_
        unfold Y5
        rw [← Real.rpow_mul hlo0.le, ← Real.rpow_natCast, ← Real.rpow_mul hlo0.le, Real.rpow_def_of_pos hlo0]
        refine Real.exp_le_exp.mpr ?_
        rw [← hLo]
        have : 8 * η * Lo ≤ 0.008 * Lo := mul_le_mul_of_nonneg_right (by linarith) hLo0.le
        push_cast
        linarith)
  -- the middle term
  have hΛ0 : 0 < Λ := by linarith
  have hbc0 : ∀ n, 0 ≤ badCount S n := fun n => sum_nonneg fun _ _ => ind_nonneg _
  have hBS : ∑ n ∈ Ico ⌈Real.exp (Lo + 3)⌉₊ ⌊Real.exp (Real.log W.hi - 3)⌋₊, badCount S n / n ≤
      q * ms S * Λ := by
    have hE : W.E (badCount S) ≤ q * ms S := (div_le_iff₀ hm0).mp hq
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hE hΛ0.le)
    rw [← Win.sum_eq_E_mul hΛ0]
    refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun n _ _ => div_nonneg (hbc0 n) n.cast_nonneg
    obtain ⟨ha, hb⟩ := mem_Ico.mp hn
    rw [Win.mem_pts hlo0.le hhi0.le]
    constructor
    · refine lt_of_lt_of_le ?_ (Nat.ceil_le.mp ha)
      rw [← hlo, ← Real.log_lt_iff_lt_exp hlo0]; linarith
    · refine ((Nat.le_floor_iff (Real.exp_pos _).le).mp hb.le).trans ?_
      rw [← Real.le_log_iff_exp_le hhi0]; linarith
  have hq0 : 0 ≤ q := le_trans (div_nonneg (Win.E_nonneg hΛ0.le fun n _ => hbc0 n) hm0.le) hq
  -- conclusion
  have hdq : ∑ s ∈ S, 1 / (s : ℝ) * dq W τ (Real.log s) =
      (∑ s ∈ S, 1 / (s : ℝ) * ∫ x in (Lo - ell W + 3)..(Real.log W.hi - ell W - 3 - 2 * Lt W τ),
        |Fb (Qs lo) (x + Real.log s) - Fb (Qs (Wy W).lo) x|) / Xlen W τ := by
    rw [sum_div]
    refine sum_congr rfl fun s _ => ?_
    unfold dq
    rw [mul_div_assoc]
  rw [hdq]
  set T := ∑ s ∈ S, 1 / (s : ℝ) * ∫ x in (Lo - ell W + 3)..(Real.log W.hi - ell W - 3 - 2 * Lt W τ),
        |Fb (Qs lo) (x + Real.log s) - Fb (Qs (Wy W).lo) x| with hT
  have hX0 : 0 < Xlen W τ := by linarith
  set u := Real.sqrt ςn with hu
  set v := Real.sqrt ςy with hv
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hmass : 1 ≤ ms S / (cS * τ) := (one_le_div (by positivity)).mpr hS.mass
  have hT1 : T ≤ ms S * Λ * (v + 3 * δ + q + 2 * R * (u + δ) / (cS * τ)) := by
    have : R * (2 * (u * Λ + δ * Λ)) ≤ R * (2 * (u * Λ + δ * Λ)) * (ms S / (cS * τ)) :=
      le_mul_of_one_le_right (by positivity) hmass
    have e1 : R * (2 * (u * Λ + δ * Λ)) * (ms S / (cS * τ)) =
      ms S * Λ * (2 * R * (u + δ) / (cS * τ)) := by ring
    linarith [key.trans (add_le_add_right hBS _)]
  have hδe : M * δ ≤ e := by
    have : lo ^ (-(0.01 : ℝ)) = 1 / lo ^ (0.01 : ℝ) := by rw [Real.rpow_neg hlo0.le, one_div]
    rw [hδ, this]
    rw [div_le_iff₀ he] at h2
    have hp : 0 < lo ^ (0.01 : ℝ) := by positivity
    rw [show M * (4 * (1 / lo ^ (0.01 : ℝ))) = 4 * M / lo ^ (0.01 : ℝ) by ring, div_le_iff₀ hp]
    linarith
  set V := v + 3 * δ + q + 2 * R * (u + δ) / (cS * τ) with hV
  have hV0 : 0 ≤ V := by positivity
  have hfin : T / Xlen W τ / ms S ≤ 2 * V := by
    rw [div_div, div_le_iff₀ (by positivity)]
    refine hT1.trans ?_
    have : ms S * V * Λ ≤ ms S * V * (2 * Xlen W τ) := mul_le_mul_of_nonneg_left hX2 (by positivity)
    linarith
  refine hfin.trans ?_
  have e1 : 2 * V = 2 * v + 2 * q + 4 * R / cS * (u / τ) + M * δ := by
    rw [hV, hM]; field_simp; ring
  have hk : 0 ≤ 4 * R / cS := by positivity
  have hut : 0 ≤ u / τ := by positivity
  rw [e1]
  linarith [mul_nonneg hk hq0, mul_nonneg hk hv0]

end E424
end

section
/-
# Section 9 of the outline: L37

`dq` is Lipschitz in `u` with constant `8 Q_y`. Substituting `x ↦ z - w`, `w = u' - u`, moves the
shift onto `F̄_y`, which is `4 Q_y`-Lipschitz (`L35_bounds`). The two boundary strips of length `w`
cost `2 · 2 · w` (both integrands are bounded by `2`), which `X ≥ 1` and `Q_y ≥ 1` absorb.
-/

open Finset MeasureTheory

namespace E424

set_option maxHeartbeats 800000 in
/-- **Lemma 37**, `d` is Lipschitz with the small constant `8 Q_y`. -/
private theorem L37 (η τ : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 1000) (hτ : 0 < τ) (hτ1 : τ ≤ η / 4) :
    ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 →
    ∀ u ∈ Set.Icc (ell W - 1) (ell W + Lt W τ + 1), ∀ u' ∈ Set.Icc (ell W - 1) (ell W + Lt W τ + 1),
      |dq W τ u - dq W τ u'| ≤ 8 * Qs (Wy W).lo * |u - u'| := by
  obtain ⟨N1, hN1⟩ := L35_bounds
  refine ⟨Real.exp (max (12 / η) (2 * |Real.log (max N1 1)| + 1)), fun W hW => ?_⟩
  intro u hu u' hu'
  wlog huu : u ≤ u' generalizing u u'
  · have h := this u' hu' u hu (le_of_not_ge huu)
    rw [abs_sub_comm (dq W τ u), abs_sub_comm u]
    exact h
  set T := max (12 / η) (2 * |Real.log (max N1 1)| + 1) with hT
  have hTa : 12 / η ≤ T := le_max_left _ _
  have hTb : 2 * |Real.log (max N1 1)| + 1 ≤ T := le_max_right _ _
  have hlo0 : 0 < W.lo := by linarith [hW.three_le]
  have hlo1 : 1 ≤ W.lo := by linarith [hW.three_le]
  have hLT : T ≤ Real.log W.lo := by
    rw [← Real.log_exp T]
    exact Real.log_le_log (Real.exp_pos T) hW.le_lo
  have hL0 : 0 < Real.log W.lo := lt_of_lt_of_le (div_pos (by norm_num) hη) (hTa.trans hLT)
  have hηL : 12 ≤ η * Real.log W.lo := by
    have h := hTa.trans hLT
    rwa [div_le_iff₀ hη, mul_comm] at h
  have hlen : η * Real.log W.lo ≤ W.len := hW.le_len
  have hLt : Lt W τ = τ * (0.4 * Real.log W.lo) := rfl
  have hLt0 : 0 ≤ Lt W τ := by rw [hLt]; positivity
  have hLt1 : Lt W τ ≤ 0.1 * (η * Real.log W.lo) := by rw [hLt]; nlinarith
  have hXdef : Xlen W τ = W.len - 6 - 2 * Lt W τ := rfl
  have hX1 : 1 ≤ Xlen W τ := by rw [hXdef]; linarith
  have hXw : Lt W τ + 2 ≤ Xlen W τ := by rw [hXdef]; linarith
  have hXpos : 0 < Xlen W τ := by linarith
  -- the scale `lo' = lo / Y5 = lo^0.6`, the lower limit of `dq` is `log lo' + 3`
  have hY5pos : 0 < Y5 W := Real.rpow_pos_of_pos hlo0 _
  have hY5log : Real.log (Y5 W) = 0.4 * Real.log W.lo := by
    unfold Y5; rw [Real.log_rpow hlo0]
  have hlo'eq : (Wy W).lo = W.lo / Y5 W := rfl
  have hlo'pos : 0 < (Wy W).lo := div_pos hlo0 hY5pos
  have hlo'log : Real.log (Wy W).lo = 0.6 * Real.log W.lo := by
    rw [hlo'eq, Real.log_div hlo0.ne' hY5pos.ne', hY5log]; ring
  have hM1 : 1 ≤ max N1 1 := le_max_right _ _
  have hMpos : 0 < max N1 1 := lt_of_lt_of_le one_pos hM1
  have hlogM : Real.log (max N1 1) ≤ 0.6 * Real.log W.lo := by
    have h1 := le_abs_self (Real.log (max N1 1))
    have h2 : 2 * |Real.log (max N1 1)| + 1 ≤ Real.log W.lo := hTb.trans hLT
    linarith
  have hMlo' : max N1 1 ≤ (Wy W).lo :=
    (Real.log_le_log_iff hMpos hlo'pos).1 (by rw [hlo'log]; exact hlogM)
  have hMlo : max N1 1 ≤ W.lo :=
    (Real.log_le_log_iff hMpos hlo0).1 (by linarith)
  have hFn := hN1 W.lo ((le_max_left _ _).trans hMlo)
  have hFy := hN1 (Wy W).lo ((le_max_left _ _).trans hMlo')
  have hlo'1 : 1 ≤ (Wy W).lo := hM1.trans hMlo'
  have hQ' : 1 ≤ Qs (Wy W).lo := Real.one_le_rpow hlo'1 (by norm_num)
  have hQ'0 : 0 ≤ Qs (Wy W).lo := by linarith
  have hup : ∀ lo : ℝ, 1 ≤ lo → lo ^ (-(0.4 : ℝ)) ≤ 1 := fun lo h =>
    Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num)
  have hupn := hup W.lo hlo1
  have hupy := hup (Wy W).lo hlo'1
  have hFnB : ∀ x, Real.log W.lo + 1 ≤ x → 0 ≤ Fb (Qs W.lo) x ∧ Fb (Qs W.lo) x ≤ 2 := fun x hx =>
    ⟨(hFn x hx).1, by linarith [(hFn x hx).2.1]⟩
  have hFyB : ∀ x, Real.log (Wy W).lo + 1 ≤ x → 0 ≤ Fb (Qs (Wy W).lo) x ∧ Fb (Qs (Wy W).lo) x ≤ 2 :=
    fun x hx => ⟨(hFy x hx).1, by linarith [(hFy x hx).2.1]⟩
  have hFnL : ∀ x x', Real.log W.lo + 1 ≤ x → Real.log W.lo + 1 ≤ x' →
      |Fb (Qs W.lo) x - Fb (Qs W.lo) x'| ≤ 4 * Qs W.lo * |x - x'| :=
    fun x x' hx hx' => (hFn x hx).2.2 x' hx'
  have hFyL : ∀ x x', Real.log (Wy W).lo + 1 ≤ x → Real.log (Wy W).lo + 1 ≤ x' →
      |Fb (Qs (Wy W).lo) x - Fb (Qs (Wy W).lo) x'| ≤ 4 * Qs (Wy W).lo * |x - x'| :=
    fun x x' hx hx' => (hFy x hx).2.2 x' hx'
  -- the window limits of `dq`
  unfold dq
  set a := Real.log W.lo - ell W + 3 with ha
  set b := Real.log W.hi - ell W - 3 - 2 * Lt W τ with hb
  have hell : ell W = 0.4 * Real.log W.lo := rfl
  have hab : b - a = Xlen W τ := by
    rw [ha, hb, hXdef, Win.len, Real.log_div (lt_trans hlo0 hW.lo_lt).ne' hlo0.ne', hell]
    ring
  have hw0 : 0 ≤ u' - u := sub_nonneg.2 huu
  have hwb : a + (u' - u) ≤ b := by
    have := hu.1
    have := hu'.2
    linarith
  -- arguments stay in the regions where `F̄_n` and `F̄_y` are bounded and Lipschitz
  have hAr : ∀ z, a ≤ z → Real.log W.lo + 1 ≤ z + u := fun z hz => by
    have := hu.1
    linarith [hell, ha]
  have hBr : ∀ z, a ≤ z → Real.log (Wy W).lo + 1 ≤ z := fun z hz => by
    linarith [hlo'log, hell, ha]
  -- the integral over `[a, b]` with `u' = u + w`, after `x ↦ z - w`: `F̄_y` is evaluated on `[a, b]`
  set K : ℝ → ℝ := fun z => |Fb (Qs W.lo) (z + u) - Fb (Qs (Wy W).lo) (z - (u' - u))| with hK_def
  set J : ℝ → ℝ := fun z => |Fb (Qs W.lo) (z + u) - Fb (Qs (Wy W).lo) z| with hJ_def
  have hIu' : (∫ x in a..b, |Fb (Qs W.lo) (x + u') - Fb (Qs (Wy W).lo) x|)
      = ∫ z in (a + (u' - u))..(b + (u' - u)), K z := by
    rw [← intervalIntegral.integral_comp_add_right K (u' - u)]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [hK_def]
    rw [show x + (u' - u) + u = x + u' by ring, show x + (u' - u) - (u' - u) = x by ring]
  have hKc : ContinuousOn K (Set.Icc (a + (u' - u)) (b + (u' - u))) := by
    refine continuousOn_of_lip (C := 4 * Qs W.lo + 4 * Qs (Wy W).lo) ?_
    intro z hz z' hz'
    simp only [hK_def]
    have hA := hFnL (z + u) (z' + u) (hAr z (by linarith [hz.1])) (hAr z' (by linarith [hz'.1]))
    have hB := hFyL (z - (u' - u)) (z' - (u' - u))
      (hBr _ (by linarith [hz.1])) (hBr _ (by linarith [hz'.1]))
    rw [show z + u - (z' + u) = z - z' by ring] at hA
    rw [show z - (u' - u) - (z' - (u' - u)) = z - z' by ring] at hB
    refine (abs_abs_sub_le hA hB).trans (le_of_eq ?_)
    ring
  have hJc : ContinuousOn J (Set.Icc a b) := by
    refine continuousOn_of_lip (C := 4 * Qs W.lo + 4 * Qs (Wy W).lo) ?_
    intro z hz z' hz'
    simp only [hJ_def]
    have hA := hFnL (z + u) (z' + u) (hAr z hz.1) (hAr z' hz'.1)
    have hB := hFyL z z' (hBr z hz.1) (hBr z' hz'.1)
    rw [show z + u - (z' + u) = z - z' by ring] at hA
    refine (abs_abs_sub_le hA hB).trans (le_of_eq ?_)
    ring
  have hKJ : ∀ z ∈ Set.Icc (a + (u' - u)) b, |K z - J z| ≤ 4 * Qs (Wy W).lo * (u' - u) := by
    intro z hz
    simp only [hK_def, hJ_def]
    have h1 := abs_abs_sub_le_self (A := Fb (Qs W.lo) (z + u))
      (B := Fb (Qs (Wy W).lo) (z - (u' - u))) (C := Fb (Qs (Wy W).lo) z)
    have h2 := hFyL (z - (u' - u)) z (hBr _ (by linarith [hz.1])) (hBr z (by linarith [hz.1]))
    rw [show z - (u' - u) - z = -(u' - u) by ring, abs_neg, abs_of_nonneg hw0] at h2
    exact h1.trans h2
  have hKb : ∀ z ∈ Set.Icc b (b + (u' - u)), |K z| ≤ 2 := by
    intro z hz
    simp only [hK_def]
    have hA := hFnB (z + u) (hAr z (by linarith [hz.1]))
    have hB := hFyB (z - (u' - u)) (hBr _ (by linarith [hz.1]))
    rw [abs_of_nonneg (abs_nonneg _), abs_le]
    constructor <;> linarith [hA.1, hA.2, hB.1, hB.2]
  have hJb : ∀ z ∈ Set.Icc a (a + (u' - u)), |J z| ≤ 2 := by
    intro z hz
    simp only [hJ_def]
    have hA := hFnB (z + u) (hAr z hz.1)
    have hB := hFyB z (hBr z hz.1)
    rw [abs_of_nonneg (abs_nonneg _), abs_le]
    constructor <;> linarith [hA.1, hA.2, hB.1, hB.2]
  have hbound := shift_bound hw0 hwb (mul_nonneg (by linarith) hw0) hKc hJc hKJ hKb hJb
  have key : |(∫ x in a..b, |Fb (Qs W.lo) (x + u) - Fb (Qs (Wy W).lo) x|) -
      (∫ x in a..b, |Fb (Qs W.lo) (x + u') - Fb (Qs (Wy W).lo) x|)| ≤
      4 * Qs (Wy W).lo * (u' - u) * (b - a) + 2 * 2 * (u' - u) := by
    rw [hIu', abs_sub_comm]
    exact hbound
  rw [hab] at key
  have habs : |u - u'| = u' - u := by rw [abs_sub_comm]; exact abs_of_nonneg hw0
  have hQX : 1 ≤ Qs (Wy W).lo * Xlen W τ := by nlinarith
  have hw_le : u' - u ≤ (u' - u) * (Qs (Wy W).lo * Xlen W τ) := le_mul_of_one_le_right hw0 hQX
  rw [← sub_div, abs_div, abs_of_pos hXpos, div_le_iff₀ hXpos, habs]
  nlinarith [key, hw_le]

end E424
end

section
/-
# Lemma 38: helpers

`exp_facts`: elementary exponential bounds for small `lam`.
`card_mul_le_volume`: `#H` disjoint cells of length `lam` inside a compact `U` give `#H * lam ≤ volume U`.
`Xlen_nonneg`, `dq_nonneg`: `Xlen ≥ 0` makes `dq` nonnegative.
`Y5_eq_rpow`, `Qs_Wy`: `W.lo = Y5^(5/2)` and `Qs (Wy W).lo = Y5^0.885`, with `Y5 = lo^0.4`.
-/

open Finset MeasureTheory

namespace E424

private lemma exp_facts {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1 / 2) :
    2 * lam ≤ Real.exp (2 * lam) - 1 ∧ Real.exp (2 * lam) - 1 ≤ 4 * lam ∧
      1 / 2 ≤ Real.exp (-lam) := by
  have hlo := Real.add_one_le_exp (2 * lam)
  have hup := Real.abs_exp_sub_one_sub_id_le (x := 2 * lam)
    (by rw [abs_of_nonneg (by linarith)]; linarith)
  have hneg := Real.add_one_le_exp (-lam)
  refine ⟨by linarith, ?_, by linarith⟩
  have := (abs_le.1 hup).2
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]

/-- `#H` cells `[ell + k lam, ell + (k+1) lam)` (`k ∈ H`) inside a compact `U` have total length
`#H * lam ≤ volume U`. -/
private lemma card_mul_le_volume {U : Set ℝ} (hU : IsCompact U) {ell lam : ℝ} (hlam : 0 < lam)
    {H : Finset ℕ} (hsub : ∀ k ∈ H, Set.Ico (ell + k * lam) (ell + (k + 1) * lam) ⊆ U) :
    (H.card : ℝ) * lam ≤ (volume U).toReal := by
  have key : ∀ a b : ℕ, a < b →
      Disjoint (Set.Ico (ell + a * lam) (ell + (a + 1) * lam))
        (Set.Ico (ell + b * lam) (ell + (b + 1) * lam)) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro u hu hu'
    have h1 : ((a : ℝ) + 1) ≤ b := by exact_mod_cast hab
    have h2 : ((a : ℝ) + 1) * lam ≤ b * lam := mul_le_mul_of_nonneg_right h1 hlam.le
    have := hu.2
    have := hu'.1
    linarith
  have hdisj : (H : Set ℕ).PairwiseDisjoint
      (fun k : ℕ => Set.Ico (ell + k * lam) (ell + (k + 1) * lam)) := by
    intro a _ b _ hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key a b h
    · exact (key b a h).symm
  have hcell : ∀ k : ℕ, (volume (Set.Ico (ell + k * lam) (ell + (k + 1) * lam))).toReal = lam := by
    intro k
    have e : (ell + ((k : ℝ) + 1) * lam) - (ell + k * lam) = lam := by ring
    rw [Real.volume_Ico, e, ENNReal.toReal_ofReal hlam.le]
  have hunion : (volume (⋃ k ∈ H, Set.Ico (ell + k * lam) (ell + (k + 1) * lam))).toReal
      = (H.card : ℝ) * lam := by
    rw [measure_biUnion_finset hdisj (fun k _ => measurableSet_Ico),
      ENNReal.toReal_sum (fun k _ => by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top),
      Finset.sum_congr rfl (fun k _ => hcell k), Finset.sum_const, nsmul_eq_mul]
  have hle : volume (⋃ k ∈ H, Set.Ico (ell + k * lam) (ell + (k + 1) * lam)) ≤ volume U :=
    measure_mono (Set.iUnion₂_subset fun k hk => hsub k hk)
  rw [← hunion]
  exact ENNReal.toReal_mono hU.measure_lt_top.ne hle

/-- `Xlen ≥ 0` when `log lo ≥ 8/η`, since `Lt ≤ η log lo / 10`. -/
private lemma Xlen_nonneg {W : Win} {η τ N : ℝ} (hW : W.Adm η N) (hη : 0 < η)
    (hτη : τ ≤ η / 4) (hlog : 8 / η ≤ Real.log W.lo) : 0 ≤ Xlen W τ := by
  have hL : 0 ≤ Real.log W.lo := le_trans (by positivity) hlog
  have h8 : 8 ≤ η * Real.log W.lo := by
    rw [div_le_iff₀ hη] at hlog
    linarith
  have hm : τ * (0.4 * Real.log W.lo) ≤ η / 4 * (0.4 * Real.log W.lo) :=
    mul_le_mul_of_nonneg_right hτη (by positivity)
  have hle := hW.le_len
  unfold Xlen Lt ell
  nlinarith

/-- `dq` is nonnegative when `Xlen ≥ 0`. -/
private lemma dq_nonneg {W : Win} {τ : ℝ} (hX : 0 ≤ Xlen W τ) (hlo : 0 < W.lo) (hhi : 0 < W.hi)
    (u : ℝ) : 0 ≤ dq W τ u := by
  unfold dq
  refine div_nonneg (intervalIntegral.integral_nonneg ?_ (fun x _ => abs_nonneg _)) hX
  have hlen : W.len = Real.log W.hi - Real.log W.lo := Real.log_div hhi.ne' hlo.ne'
  unfold Xlen at hX
  linarith

/-- `W.lo = Y5^(5/2)`, since `Y5 = lo^(2/5)`. -/
private lemma lo_eq_Y5_rpow {W : Win} (hlo : 0 < W.lo) : W.lo = Y5 W ^ (5 / 2 : ℝ) := by
  unfold Y5
  rw [← Real.rpow_mul hlo.le]
  norm_num

/-- `Qs (Wy W).lo = Y5^0.885`: `W.lo / Y5 = Y5^(3/2)` and `Qs` raises it to `0.59`. -/
private lemma Qs_Wy {W : Win} (hlo : 0 < W.lo) : Qs (Wy W).lo = Y5 W ^ (0.885 : ℝ) := by
  have hY : 0 < Y5 W := by unfold Y5; positivity
  have h1 : (Wy W).lo = Y5 W ^ (3 / 2 : ℝ) := by
    show W.lo / Y5 W = _
    have e : Y5 W ^ (5 / 2 : ℝ) = Y5 W ^ (3 / 2 : ℝ) * Y5 W := by
      rw [← Real.rpow_add_one hY.ne']
      norm_num
    rw [div_eq_iff hY.ne', lo_eq_Y5_rpow hlo, e]
  unfold Qs
  rw [h1, ← Real.rpow_mul hY.le]
  norm_num

end E424
end

section
/-
# Section 9 of the outline: L38

`U = Uset W τ v` is compact and has volume at least `c1 · Lt`.

Proof. Split `S` by `dq(log s) ≤ √v` (good) or not (bad). Markov gives `ms(good) ≥ ms/2`.
Let `λ = √v / (8 Q)` with `Q = Qs (Wy W).lo`. Cut the log-range `[ell, ell + Lt]` into cells
`[ell + kλ, ell + (k+1)λ)`. For good `s` in cell `k`, the cell lies in `U` (Lipschitz bound of L37).
Each cell carries `s`-mass `≤ 400 C λ / log Y` by `L12_short`, so `#cells · λ` is large.
-/

open Finset MeasureTheory

namespace E424

set_option maxHeartbeats 1600000 in
/-- **Lemma 38**, `U` is compact and thick. `c1` depends on `cS` only. -/
private theorem L38 (cS : ℝ) (hc : 0 < cS) : ∃ c1 > 0, ∀ η τ v : ℝ, 0 < η → η ≤ 1 / 1000 → 0 < τ →
    τ ≤ 1 / 100 → τ ≤ η / 4 → 0 < v → v ≤ 1 / 4 → ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 →
    ∀ (ρ : ℕ) (S : Finset ℕ), ρ = 53 ∨ ρ = 23 → MacroFam cS τ (Y5 W) ρ S →
    (∑ s ∈ S, 1 / (s : ℝ) * dq W τ (Real.log s)) / ms S ≤ v →
      IsCompact (Uset W τ v) ∧ c1 * Lt W τ ≤ (volume (Uset W τ v)).toReal := by
  obtain ⟨C, hC, hS12⟩ := L12_short
  refine ⟨cS / (800 * C), by positivity, fun η τ v hη hη1 hτ hτ1 hτη hv0 hv1 => ?_⟩
  obtain ⟨N1, hN1⟩ := L37 η τ hη hη1 hτ hτη
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.2 hv0
  have hsv2 : Real.sqrt v ≤ 1 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  -- `Y = lo^(2/5)` is large: `Y ≥ 2^100` and `Y^0.105 ≥ 16/√v`
  have hev : ∀ᶠ Y in Filter.atTop, (2 : ℝ) ^ 100 ≤ Y ∧ 16 / Real.sqrt v ≤ Y ^ (0.105 : ℝ) :=
    (Filter.eventually_ge_atTop _).and
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.105)).eventually_ge_atTop _)
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.4)).eventually hev)
  refine ⟨max (max N1 N2) (Real.exp (8 / η)), fun W hW ρ S hρ hM hmean => ?_⟩
  have hle := hW.le_lo
  have h1 : N1 ≤ W.lo := le_trans ((le_max_left N1 N2).trans (le_max_left _ _)) hle
  have h2 : N2 ≤ W.lo := le_trans ((le_max_right N1 N2).trans (le_max_left _ _)) hle
  have h3 : Real.exp (8 / η) ≤ W.lo := le_trans (le_max_right _ _) hle
  have hlo0 : 0 < W.lo := by linarith [hW.three_le]
  have hhi0 : 0 < W.hi := by linarith [hW.lo_lt]
  have hlog : 8 / η ≤ Real.log W.lo := (Real.le_log_iff_exp_le hlo0).2 h3
  obtain ⟨hY1, hY2⟩ := hN2 W.lo h2
  -- `Y = Y5 W` and its basic facts
  set Y := Y5 W with hYdef
  replace hY1 : (2 : ℝ) ^ 100 ≤ Y := hY1
  replace hY2 : 16 / Real.sqrt v ≤ Y ^ (0.105 : ℝ) := hY2
  have hYpos : 0 < Y := by linarith [show (0 : ℝ) < 2 ^ 100 by norm_num]
  have hY1' : 1 < Y := by linarith [show (1 : ℝ) < 2 ^ 100 by norm_num]
  have hlogY : Real.log Y = ell W := by
    rw [hYdef]; unfold Y5 ell; exact Real.log_rpow hlo0 _
  have hlogY0 : 0 < Real.log Y := Real.log_pos hY1'
  set Q := Qs (Wy W).lo with hQdef
  have hQ' : Q = Y ^ (0.885 : ℝ) := Qs_Wy hlo0
  have hQ1 : 1 ≤ Q := by
    rw [hQ']; exact Real.one_le_rpow hY1'.le (by norm_num)
  set lam := Real.sqrt v / (8 * Q) with hlamdef
  have hlam0 : 0 < lam := div_pos hsv (by linarith)
  have hlam16 : lam ≤ 1 / 16 := by
    rw [hlamdef, div_le_iff₀ (by linarith)]
    linarith
  -- `Y^(1/100) · 8Q ≤ Y √v`, which is `8 ≤ Y^0.105 √v`
  have hkey : Y ^ (1 / 100 : ℝ) * (8 * Q) ≤ Y * Real.sqrt v := by
    have e1 : Y ^ (1 / 100 : ℝ) * Y ^ (0.885 : ℝ) = Y ^ (0.895 : ℝ) := by
      rw [← Real.rpow_add hYpos]; norm_num
    have e2 : Y = Y ^ (0.895 : ℝ) * Y ^ (0.105 : ℝ) := by
      rw [← Real.rpow_add hYpos]; norm_num
    have hpos : 0 < Y ^ (0.895 : ℝ) := Real.rpow_pos_of_pos hYpos _
    have h16 : 16 ≤ Y ^ (0.105 : ℝ) * Real.sqrt v := by
      rw [div_le_iff₀ hsv] at hY2
      linarith
    have hmul := mul_le_mul_of_nonneg_left h16 hpos.le
    have hexp : Y ^ (1 / 100 : ℝ) * (8 * Q) = 8 * (Y ^ (1 / 100 : ℝ) * Y ^ (0.885 : ℝ)) := by
      rw [hQ']; ring
    rw [hexp, e1]
    nth_rewrite 2 [e2]
    linarith
  have hzlam : Y ^ (1 / 100 : ℝ) ≤ Y * lam := by
    have : Y * lam = Y * Real.sqrt v / (8 * Q) := by rw [hlamdef]; ring
    rw [this, le_div_iff₀ (by linarith)]
    linarith
  have hz_lt : Y ^ (1 / 100 : ℝ) < Y := by
    have := mul_le_mul_of_nonneg_left hlam16 hYpos.le
    linarith
  have hz2 : 2 ≤ Y ^ (1 / 100 : ℝ) := by
    calc (2 : ℝ) = ((2 : ℝ) ^ (100 : ℕ)) ^ (1 / 100 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ Y ^ (1 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) hY1 (by norm_num)
  have hlogz : Real.log (Y ^ (1 / 100 : ℝ)) = 1 / 100 * Real.log Y :=
    Real.log_rpow hYpos _
  -- `S` is a family at `z = Y^(1/100)`
  have hfam : ∀ S : Finset ℕ, MacroFam cS τ Y ρ S → IsFam (Y ^ (1 / 100 : ℝ)) S := by
    intro S hS s hs
    obtain ⟨-, -, hYs, hsY, hR⟩ := hS.mem s hs
    refine ⟨lt_of_lt_of_le hz_lt hYs, ?_, hR⟩
    have hz200 : (Y ^ (1 / 100 : ℝ)) ^ (200 : ℕ) = Y ^ (2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]; norm_num
    rw [hz200]
    exact le_trans hsY (Real.rpow_le_rpow_of_exponent_le hY1'.le (by linarith))
  have hX := Xlen_nonneg hW hη hτη hlog
  have hdq0 := dq_nonneg hX hlo0 hhi0
  have hmpos : 0 < ms S := lt_of_lt_of_le (mul_pos hc hτ) hM.mass
  have hsum : ∑ s ∈ S, 1 / (s : ℝ) * dq W τ (Real.log (s : ℝ)) ≤ v * ms S :=
    (div_le_iff₀ hmpos).1 hmean
  have hYe : Y = Real.exp (ell W) := by rw [← hlogY, Real.exp_log hYpos]
  -- Markov: the good `s` carry at least half of the mass
  set G := S.filter (fun s : ℕ => dq W τ (Real.log (s : ℝ)) ≤ Real.sqrt v) with hG
  have hbad : Real.sqrt v * ∑ s ∈ S.filter (fun s : ℕ => ¬ dq W τ (Real.log (s : ℝ)) ≤ Real.sqrt v),
      1 / (s : ℝ) ≤ v * ms S := by
    calc Real.sqrt v * ∑ s ∈ S.filter (fun s : ℕ => ¬ dq W τ (Real.log (s : ℝ)) ≤ Real.sqrt v), 1 / (s : ℝ)
        = ∑ s ∈ S.filter (fun s : ℕ => ¬ dq W τ (Real.log (s : ℝ)) ≤ Real.sqrt v),
            Real.sqrt v * (1 / (s : ℝ)) := by rw [Finset.mul_sum]
      _ ≤ ∑ s ∈ S.filter (fun s : ℕ => ¬ dq W τ (Real.log (s : ℝ)) ≤ Real.sqrt v),
            1 / (s : ℝ) * dq W τ (Real.log (s : ℝ)) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have h := (Finset.mem_filter.1 hs).2
          push_neg at h
          have h1 : 0 ≤ 1 / (s : ℝ) := by positivity
          linarith [mul_le_mul_of_nonneg_left h.le h1]
      _ ≤ ∑ s ∈ S, 1 / (s : ℝ) * dq W τ (Real.log (s : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun s _ _ => mul_nonneg (by positivity) (hdq0 _))
      _ ≤ v * ms S := hsum
  have hsplit : ms S = ms G +
      ∑ s ∈ S.filter (fun s : ℕ => ¬ dq W τ (Real.log (s : ℝ)) ≤ Real.sqrt v), 1 / (s : ℝ) := by
    unfold ms
    rw [hG, Finset.sum_filter_add_sum_filter_not]
  have hvv : v = Real.sqrt v * Real.sqrt v := (Real.mul_self_sqrt hv0.le).symm
  have hbad' : ∑ s ∈ S.filter (fun s : ℕ => ¬ dq W τ (Real.log (s : ℝ)) ≤ Real.sqrt v), 1 / (s : ℝ)
      ≤ Real.sqrt v * ms S := by
    refine le_of_mul_le_mul_left ?_ hsv
    calc _ ≤ v * ms S := hbad
      _ = Real.sqrt v * (Real.sqrt v * ms S) := by linear_combination (ms S) * hvv
  have hGhalf : ms S / 2 ≤ ms G := by
    linarith [mul_nonneg (sub_nonneg.2 hsv2) hmpos.le]
  -- the cells
  have hu : ∀ s ∈ S, ell W ≤ Real.log (s : ℝ) ∧ Real.log (s : ℝ) ≤ ell W + Lt W τ := by
    intro s hs
    obtain ⟨-, -, hYs, hsY, -⟩ := hM.mem s hs
    have hs0 : 0 < (s : ℝ) := lt_of_lt_of_le hYpos hYs
    refine ⟨?_, ?_⟩
    · rw [← hlogY]; exact Real.log_le_log hYpos hYs
    · have := Real.log_le_log hs0 hsY
      rw [Real.log_rpow hYpos, hlogY] at this
      unfold Lt
      exact this.trans_eq (by ring)
  have hκ : ∀ s ∈ S, ∀ k : ℕ, ⌊(Real.log (s : ℝ) - ell W) / lam⌋₊ = k →
      (k : ℝ) * lam ≤ Real.log (s : ℝ) - ell W ∧ Real.log (s : ℝ) - ell W < (k + 1) * lam := by
    intro s hs k hk
    have h0 : 0 ≤ (Real.log (s : ℝ) - ell W) / lam :=
      div_nonneg (by linarith [(hu s hs).1]) hlam0.le
    obtain ⟨h1, h2⟩ := (Nat.floor_eq_iff h0).1 hk
    rw [le_div_iff₀ hlam0] at h1
    rw [div_lt_iff₀ hlam0] at h2
    exact ⟨h1, h2⟩
  have hcellmass : ∀ k : ℕ, ∑ s ∈ G.filter (fun s : ℕ => ⌊(Real.log (s : ℝ) - ell W) / lam⌋₊ = k), 1 / (s : ℝ)
      ≤ 400 * C * lam / Real.log Y := by
    intro k
    obtain ⟨e1, e2, e3⟩ := exp_facts hlam0.le (by linarith)
    obtain ⟨l, hl⟩ : ∃ l, l = Real.exp (2 * lam) - 1 := ⟨_, rfl⟩
    rw [← hl] at e1 e2
    obtain ⟨x, hx⟩ : ∃ x, x = Real.exp (ell W + k * lam - lam) := ⟨_, rfl⟩
    have hx0 : 0 < x := hx ▸ Real.exp_pos _
    have hxY : Y / 2 ≤ x := by
      have h1 : x = Y * Real.exp (k * lam - lam) := by
        rw [hx, hYe, ← Real.exp_add]; congr 1; ring
      have h2 : (1 / 2 : ℝ) ≤ Real.exp (k * lam - lam) := by
        refine le_trans e3 (Real.exp_le_exp.2 ?_)
        have : 0 ≤ (k : ℝ) * lam := by positivity
        linarith
      rw [h1]; nlinarith
    have hzl : Y ^ (1 / 100 : ℝ) ≤ x * l := by
      have : Y / 2 * (2 * lam) ≤ x * l :=
        mul_le_mul hxY (by linarith) (by positivity) hx0.le
      linarith
    have hmain := hS12 (Y ^ (1 / 100 : ℝ)) hz2 S (hfam S hM) x l hx0 hzl
    have hsub : (G.filter fun s : ℕ => ⌊(Real.log (s : ℝ) - ell W) / lam⌋₊ = k) ⊆
        S.filter fun s : ℕ => x < (s : ℕ) ∧ (s : ℝ) ≤ x * (1 + l) := by
      intro s hs
      obtain ⟨hsG, hsk⟩ := Finset.mem_filter.1 hs
      have hsS := (Finset.mem_filter.1 hsG).1
      obtain ⟨h1, h2⟩ := hκ s hsS k hsk
      have hs0 : 0 < (s : ℝ) := by
        obtain ⟨-, -, hYs, -⟩ := hM.mem s hsS
        exact lt_of_lt_of_le hYpos hYs
      refine Finset.mem_filter.2 ⟨hsS, ?_, ?_⟩
      · rw [hx, ← Real.exp_log hs0]
        exact Real.exp_lt_exp.2 (by linarith)
      · have : x * (1 + l) = Real.exp (ell W + (k + 1) * lam) := by
          rw [hx, hl, add_sub_cancel, ← Real.exp_add]; congr 1; ring
        rw [this, ← Real.exp_log hs0]
        exact Real.exp_le_exp.2 (by linarith)
    calc ∑ s ∈ G.filter (fun s : ℕ => ⌊(Real.log (s : ℝ) - ell W) / lam⌋₊ = k), 1 / (s : ℝ)
        ≤ ∑ s ∈ S with x < (s : ℕ) ∧ (s : ℝ) ≤ x * (1 + l), 1 / (s : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => by positivity)
      _ ≤ C * l / Real.log (Y ^ (1 / 100 : ℝ)) := hmain
      _ ≤ 400 * C * lam / Real.log Y := by
          rw [hlogz, div_le_div_iff₀ (by positivity) hlogY0]
          linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 hC.le) hlogY0.le]
  -- Lipschitz bound on `U`'s ambient interval
  have hL37 : ∀ u ∈ Set.Icc (ell W - 1) (ell W + Lt W τ + 1),
      ∀ u' ∈ Set.Icc (ell W - 1) (ell W + Lt W τ + 1),
      |dq W τ u - dq W τ u'| ≤ 8 * Q * |u - u'| := hN1 W (hW.mono ((le_max_left _ _).trans (le_max_left _ _)))
  have hUeq : Uset W τ v = Set.Icc (ell W - 1) (ell W + Lt W τ + 1) ∩
      dq W τ ⁻¹' Set.Iic (2 * Real.sqrt v) := rfl
  have hcont : ContinuousOn (dq W τ) (Set.Icc (ell W - 1) (ell W + Lt W τ + 1)) := by
    have hlip : LipschitzOnWith (8 * Q).toNNReal (dq W τ)
        (Set.Icc (ell W - 1) (ell W + Lt W τ + 1)) := by
      refine LipschitzOnWith.of_dist_le_mul fun u hu' u' hu'' => ?_
      rw [Real.coe_toNNReal _ (by linarith), Real.dist_eq, Real.dist_eq]
      exact hL37 u hu' u' hu''
    exact hlip.continuousOn
  have hclosed : IsClosed (Uset W τ v) := by
    rw [hUeq]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hcompact : IsCompact (Uset W τ v) :=
    isCompact_Icc.of_isClosed_subset hclosed (fun u hu => hu.1)
  refine ⟨hcompact, ?_⟩
  -- the occupied cells
  set H := G.image (fun s : ℕ => ⌊(Real.log (s : ℝ) - ell W) / lam⌋₊) with hH
  have hsubU : ∀ k ∈ H, Set.Ico (ell W + k * lam) (ell W + (k + 1) * lam) ⊆ Uset W τ v := by
    intro k hk u' hu'
    obtain ⟨s, hsG, hsk⟩ := Finset.mem_image.1 hk
    have hsS := (Finset.mem_filter.1 hsG).1
    have hgood := (Finset.mem_filter.1 hsG).2
    obtain ⟨h1, h2⟩ := hκ s hsS k hsk
    obtain ⟨hu1, hu2⟩ := hu s hsS
    have hk0 : 0 ≤ (k : ℝ) * lam := by positivity
    have hmem : Real.log (s : ℝ) ∈ Set.Icc (ell W - 1) (ell W + Lt W τ + 1) :=
      ⟨by linarith, by linarith [hlam16]⟩
    have hmem' : u' ∈ Set.Icc (ell W - 1) (ell W + Lt W τ + 1) :=
      ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
    refine ⟨hmem', ?_⟩
    have hdist : |Real.log (s : ℝ) - u'| ≤ lam := by
      rw [abs_le]; constructor <;> linarith [hu'.1, hu'.2]
    have hlip := hL37 _ hmem' _ hmem
    have hQlam : 8 * Q * lam = Real.sqrt v := by rw [hlamdef]; field_simp
    have h8 : 8 * Q * |u' - Real.log (s : ℝ)| ≤ Real.sqrt v := by
      rw [abs_sub_comm, ← hQlam]
      exact mul_le_mul_of_nonneg_left hdist (by linarith)
    have := (abs_le.1 hlip).2
    show dq W τ u' ≤ 2 * Real.sqrt v
    linarith
  have hvol := card_mul_le_volume hcompact hlam0 hsubU
  -- counting
  have hfib : ∑ k ∈ H, ∑ s ∈ G.filter (fun s : ℕ => ⌊(Real.log (s : ℝ) - ell W) / lam⌋₊ = k), 1 / (s : ℝ) = ms G := by
    unfold ms
    exact Finset.sum_fiberwise_of_maps_to (fun s hs => Finset.mem_image_of_mem _ hs) _
  have hGle : ms G ≤ H.card * (400 * C * lam / Real.log Y) := by
    rw [← hfib]
    calc _ ≤ ∑ k ∈ H, 400 * C * lam / Real.log Y := Finset.sum_le_sum fun k _ => hcellmass k
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hmass := hM.mass
  have hkey2 : cS * τ * Real.log Y ≤ 800 * C * (H.card * lam) := by
    have h := le_trans (by linarith : cS * τ / 2 ≤ ms G) hGle
    rw [mul_div_assoc', le_div_iff₀ hlogY0] at h
    linarith
  have hLt : Lt W τ = τ * Real.log Y := by rw [hlogY]; rfl
  calc cS / (800 * C) * Lt W τ ≤ H.card * lam := by
        rw [hLt, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        linarith
    _ ≤ _ := hvol

end E424
end

section
/-
# Chain: packing helpers for `chain_core`

`Packed U S`: the translates `p + U`, `p ∈ S`, are pairwise disjoint. Such a set in `[0, L]` has at
most `3 / c1` elements (`packed_card_le`). `exists_maximal_packing` takes one of maximal size: every
`x ∈ [0, L]` lies in some cell `packCell L U p = {y ∈ [0, L] | y - p ∈ U - U}`, `p ∈ S`.
-/

open Finset MeasureTheory
open scoped Pointwise

namespace E424

/-- The translates `p + U`, `p ∈ S`, are pairwise disjoint. -/
private def Packed (U : Set ℝ) (S : Finset ℝ) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∀ u ∈ U, ∀ u' ∈ U, p + u ≠ q + u'

/-- The cell of `p`: points of `[0, L]` within `U - U` of `p`. Closed when `U` is compact. -/
private def packCell (L : ℝ) (U : Set ℝ) (p : ℝ) : Set ℝ :=
  {y | y ∈ Set.Icc 0 L ∧ y - p ∈ U - U}

private lemma mem_packCell {L : ℝ} {U : Set ℝ} {p y : ℝ} :
    y ∈ packCell L U p ↔ y ∈ Set.Icc 0 L ∧ y - p ∈ U - U := Iff.rfl

/-- `U - U` is compact: the image of `U ×ˢ U` under subtraction. -/
private lemma isCompact_sub_self {U : Set ℝ} (hU : IsCompact U) : IsCompact (U - U) := by
  have h := (hU.prod hU).image (continuous_fst.sub continuous_snd)
  convert h using 1
  ext z
  simp only [Set.mem_sub, Set.mem_image, Prod.exists]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

private lemma isClosed_packCell {L : ℝ} {U : Set ℝ} (hU : IsCompact U) (p : ℝ) :
    IsClosed (packCell L U p) :=
  isClosed_Icc.inter ((isCompact_sub_self hU).isClosed.preimage (continuous_id.sub continuous_const))

private lemma volume_translate (p : ℝ) (U : Set ℝ) :
    volume ((fun u => p + u) '' U) = volume U := by
  rw [Set.image_add_left]
  exact measure_preimage_add _ _ _

/-- A packing of `[0, L]` has at most `3 / c1` translates, since they all lie in `[a, a + 3L]`. -/
private lemma packed_card_le {a L c1 : ℝ} (hL : 0 < L) {U : Set ℝ} (hU : IsCompact U)
    (hUa : U ⊆ Set.Icc a (a + 2 * L)) (hvol : c1 * L ≤ (volume U).toReal)
    {S : Finset ℝ} (hS : (S : Set ℝ) ⊆ Set.Icc 0 L) (hP : Packed U S) :
    (S.card : ℝ) * c1 ≤ 3 := by
  have hfin : volume U ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono hUa)
  have hmeas : ∀ p ∈ S, MeasurableSet ((fun u => p + u) '' U) := fun p _ =>
    (hU.image (continuous_const.add continuous_id)).isClosed.measurableSet
  have hdisj : (S : Set ℝ).PairwiseDisjoint (fun p => (fun u => p + u) '' U) := by
    intro p hp q hq hpq
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨u', hu', h⟩
    exact hP p hp q hq hpq u hu u' hu' h.symm
  have hsub : (⋃ p ∈ S, (fun u => p + u) '' U) ⊆ Set.Icc a (a + 3 * L) := by
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_image] at hx
    obtain ⟨p, hp, u, hu, rfl⟩ := hx
    have hp' := hS hp
    have hu' := hUa hu
    constructor <;> linarith [hp'.1, hp'.2, hu'.1, hu'.2]
  have hsum : (volume (⋃ p ∈ S, (fun u => p + u) '' U)).toReal
      = S.card * (volume U).toReal := by
    rw [measure_biUnion_finset hdisj hmeas, ENNReal.toReal_sum]
    · simp only [volume_translate, Finset.sum_const, nsmul_eq_mul]
    · intro p _
      rw [volume_translate]
      exact hfin
  have hle : (volume (⋃ p ∈ S, (fun u => p + u) '' U)).toReal ≤ 3 * L := by
    have h := ENNReal.toReal_mono (measure_Icc_lt_top (μ := volume) (a := a) (b := a + 3 * L)).ne
      (measure_mono (μ := volume) hsub)
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at h
    linarith
  have hcard : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have h1 : (S.card : ℝ) * (c1 * L) ≤ S.card * (volume U).toReal :=
    mul_le_mul_of_nonneg_left hvol hcard
  have h2 : (S.card : ℝ) * c1 * L ≤ 3 * L := by nlinarith
  exact le_of_mul_le_mul_right h2 hL

/-- A maximal packing of `[0, L]`: a set of centres `S ⊆ [0, L]` with `Packed U S` of largest size.
Maximality gives: every `x ∈ [0, L]` lies in the cell of some `p ∈ S`. -/
private lemma exists_maximal_packing {a L c1 : ℝ} (hL : 0 < L) (hc1 : 0 < c1) {U : Set ℝ}
    (hU : IsCompact U) (hUne : U.Nonempty)
    (hUa : U ⊆ Set.Icc a (a + 2 * L)) (hvol : c1 * L ≤ (volume U).toReal) :
    ∃ S : Finset ℝ, (S : Set ℝ) ⊆ Set.Icc 0 L ∧ Packed U S ∧
      ∀ x ∈ Set.Icc 0 L, ∃ p ∈ S, x - p ∈ U - U := by
  classical
  obtain ⟨u0, hu0⟩ := hUne
  let N : Set ℕ := {n | ∃ S : Finset ℝ, (S : Set ℝ) ⊆ Set.Icc 0 L ∧ Packed U S ∧ S.card = n}
  have hbdd : BddAbove N := by
    refine ⟨⌊3 / c1⌋₊, ?_⟩
    rintro n ⟨S, hS, hP, rfl⟩
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hc1]
    exact packed_card_le hL hU hUa hvol hS hP
  have hne : N.Nonempty := ⟨0, ∅, by simp, fun p hp => by simp at hp, rfl⟩
  obtain ⟨S, hS, hP, hcard⟩ := Nat.sSup_mem hne hbdd
  refine ⟨S, hS, hP, ?_⟩
  intro x hx
  by_contra hno
  push_neg at hno
  by_cases hxS : x ∈ S
  · exact hno x hxS (Set.mem_sub.2 ⟨u0, hu0, u0, hu0, by ring⟩)
  · have hins : ((insert x S : Finset ℝ) : Set ℝ) ⊆ Set.Icc 0 L := by
      rw [Finset.coe_insert]
      exact Set.insert_subset_iff.2 ⟨hx, hS⟩
    have hPins : Packed U (insert x S) := by
      intro p hp q hq hpq u hu u' hu' hEq
      rcases Finset.mem_insert.1 hp with hp' | hp' <;>
        rcases Finset.mem_insert.1 hq with hq' | hq'
      · exact hpq (hp'.trans hq'.symm)
      · rw [hp'] at hEq
        exact hno q hq' (Set.mem_sub.2 ⟨u', hu', u, hu, by linarith⟩)
      · rw [hq'] at hEq
        exact hno p hp' (Set.mem_sub.2 ⟨u, hu, u', hu', by linarith⟩)
      · exact hP p hp' q hq' hpq u hu u' hu' hEq
    have hmem : S.card + 1 ∈ N :=
      ⟨insert x S, hins, hPins, Finset.card_insert_of_notMem hxS⟩
    have hle := le_csSup hbdd hmem
    rw [← hcard] at hle
    omega

end E424
end

section
/-
# Section 9 of the outline: Chain

`chain_core` is the abstract core of Lemma 39. Take a maximal packing `S ⊆ [0, L]` of translates of
`U`. Its cells cover `[0, L]`, and two cells that meet give `ρ`-values within `2D` of each other.
`[0, L]` is connected, so the `ρ(0, ·)`-values of the centres form a chain with steps `≤ 2D`.
The gap argument (`hsplit`) and the count of centres (`packed_card_le`) then bound `ρ(0, x)`.
-/

open Finset MeasureTheory
open scoped Pointwise

namespace E424

/-- Packing and connectedness, abstract core of Lemma 39. -/
private theorem chain_core (L c1 D a : ℝ) (hL : 0 < L) (hc : 0 < c1) (U : Set ℝ) (hU : IsCompact U)
    (hUa : U ⊆ Set.Icc a (a + 2 * L)) (hvol : c1 * L ≤ (volume U).toReal) (ρ : ℝ → ℝ → ℝ)
    (hsymm : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, ρ x y = ρ y x)
    (htri : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, ∀ z ∈ Set.Icc 0 L, ρ x z ≤ ρ x y + ρ y z)
    (hD : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, ∀ u ∈ U, ∀ u' ∈ U, x - y = u - u' → ρ x y ≤ D) :
    ∀ x ∈ Set.Icc 0 L, ρ 0 x ≤ (12 / c1 + 4) * D := by
  classical
  have h0mem : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_rfl, hL.le⟩
  have hUne : U.Nonempty := by
    rcases U.eq_empty_or_nonempty with h | h
    · have := mul_pos hc hL
      rw [h, measure_empty, ENNReal.toReal_zero] at hvol
      linarith
    · exact h
  obtain ⟨u0, hu0⟩ := hUne
  have hD0 : 0 ≤ D := by
    have h := hD 0 h0mem 0 h0mem u0 hu0 u0 hu0 (by ring)
    have h2 := htri 0 h0mem 0 h0mem 0 h0mem
    linarith
  have hself : ∀ y : ℝ, y - y ∈ U - U := fun y => Set.mem_sub.2 ⟨u0, hu0, u0, hu0, by ring⟩
  obtain ⟨S, hS, hP, hcov⟩ := exists_maximal_packing hL hc hU ⟨u0, hu0⟩ hUa hvol
  have hcard : (S.card : ℝ) * c1 ≤ 3 := packed_card_le hL hU hUa hvol hS hP
  have hSI : ∀ p ∈ S, p ∈ Set.Icc 0 L := fun p hp => hS (Finset.mem_coe.2 hp)
  -- `ρ x p ≤ D` whenever `x - p ∈ U - U`
  have hnear : ∀ x ∈ Set.Icc 0 L, ∀ p ∈ Set.Icc 0 L, x - p ∈ U - U → ρ x p ≤ D := by
    intro x hx p hp hm
    obtain ⟨u, hu, u', hu', h⟩ := Set.mem_sub.1 hm
    exact hD x hx p hp u hu u' hu' h.symm
  -- two cells that meet force `ρ(0, ·)` to change by at most `2D`
  have hedge : ∀ p ∈ S, ∀ q ∈ S, ∀ y, y ∈ packCell L U p → y ∈ packCell L U q →
      ρ 0 q ≤ ρ 0 p + 2 * D := by
    intro p hp q hq y hyp hyq
    have hy := (mem_packCell.1 hyp).1
    have h1 := hnear y hy p (hSI p hp) (mem_packCell.1 hyp).2
    have h2 := hnear y hy q (hSI q hq) (mem_packCell.1 hyq).2
    have t1 := htri 0 h0mem p (hSI p hp) q (hSI q hq)
    have t2 := htri p (hSI p hp) y hy q (hSI q hq)
    have s1 := hsymm p (hSI p hp) y hy
    linarith
  -- if the low centres are nonempty and no centre has `ρ(0, ·)` in the gap `(T, T + 2D]`,
  -- then all centres lie at or below `T`
  have hsplit : ∀ T : ℝ, (∃ p ∈ S, ρ 0 p ≤ T) → (∀ q ∈ S, T < ρ 0 q → T + 2 * D < ρ 0 q) →
      ∀ q ∈ S, ρ 0 q ≤ T := by
    rintro T ⟨p0, hp0, hp0T⟩ hgap
    by_contra hbad
    push_neg at hbad
    obtain ⟨q0, hq0, hq0T⟩ := hbad
    have hcl : ∀ F : Finset ℝ, IsClosed (⋃ p ∈ F, packCell L U p) := fun F =>
      isClosed_biUnion_finset fun p _ => isClosed_packCell hU p
    have hdisj : Set.Icc 0 L ∩ ((⋃ p ∈ S.filter (fun p => ρ 0 p ≤ T), packCell L U p) ∩
        (⋃ p ∈ S.filter (fun p => ¬ ρ 0 p ≤ T), packCell L U p)) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro y ⟨-, hyu, hyv⟩
      obtain ⟨p, hp, hyp⟩ := Set.mem_iUnion₂.1 hyu
      obtain ⟨q, hq, hyq⟩ := Set.mem_iUnion₂.1 hyv
      have hpS := (Finset.mem_filter.1 hp).1
      have hpT := (Finset.mem_filter.1 hp).2
      have hqS := (Finset.mem_filter.1 hq).1
      have hqT := not_le.1 (Finset.mem_filter.1 hq).2
      have e := hedge p hpS q hqS y hyp hyq
      have g := hgap q hqS hqT
      linarith
    have hcover : Set.Icc 0 L ⊆ (⋃ p ∈ S.filter (fun p => ρ 0 p ≤ T), packCell L U p) ∪
        (⋃ p ∈ S.filter (fun p => ¬ ρ 0 p ≤ T), packCell L U p) := by
      intro y hy
      obtain ⟨p, hp, hyp⟩ := hcov y hy
      by_cases h : ρ 0 p ≤ T
      · exact Or.inl (Set.mem_iUnion₂.2 ⟨p, Finset.mem_filter.2 ⟨hp, h⟩, mem_packCell.2 ⟨hy, hyp⟩⟩)
      · exact Or.inr (Set.mem_iUnion₂.2 ⟨p, Finset.mem_filter.2 ⟨hp, h⟩, mem_packCell.2 ⟨hy, hyp⟩⟩)
    have hpre := isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_Icc (a := (0 : ℝ)) (b := L))
    rcases hpre _ _ (hcl _) (hcl _) hcover hdisj with hlow | hhigh
    · have hq0I : q0 ∈ Set.Icc 0 L := hSI q0 hq0
      have hq0v : q0 ∈ ⋃ p ∈ S.filter (fun p => ¬ ρ 0 p ≤ T), packCell L U p :=
        Set.mem_iUnion₂.2 ⟨q0, Finset.mem_filter.2 ⟨hq0, not_le.2 hq0T⟩, mem_packCell.2 ⟨hq0I, hself q0⟩⟩
      have hq0u := hlow hq0I
      exact (Set.eq_empty_iff_forall_notMem.1 hdisj) q0 ⟨hq0I, hq0u, hq0v⟩
    · have hp0I : p0 ∈ Set.Icc 0 L := hSI p0 hp0
      have hp0u : p0 ∈ ⋃ p ∈ S.filter (fun p => ρ 0 p ≤ T), packCell L U p :=
        Set.mem_iUnion₂.2 ⟨p0, Finset.mem_filter.2 ⟨hp0, hp0T⟩, mem_packCell.2 ⟨hp0I, hself p0⟩⟩
      have hp0v := hhigh hp0I
      exact (Set.eq_empty_iff_forall_notMem.1 hdisj) p0 ⟨hp0I, hp0u, hp0v⟩
  -- after `k` steps of size `2D` the centres are all reached, or at least `k + 1` are
  have hnd : ∀ k : ℕ, (∀ q ∈ S, ρ 0 q ≤ D + 2 * (k : ℝ) * D) ∨
      k + 1 ≤ (S.filter (fun p => ρ 0 p ≤ D + 2 * (k : ℝ) * D)).card := by
    intro k
    induction k with
    | zero =>
      right
      obtain ⟨p0, hp0, hp0m⟩ := hcov 0 h0mem
      have hle : ρ 0 p0 ≤ D + 2 * ((0 : ℕ) : ℝ) * D := by
        simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
        exact hnear 0 h0mem p0 (hSI p0 hp0) hp0m
      exact Finset.card_pos.2 ⟨p0, Finset.mem_filter.2 ⟨hp0, hle⟩⟩
    | succ k ih =>
      have hmono : D + 2 * (k : ℝ) * D ≤ D + 2 * ((k + 1 : ℕ) : ℝ) * D := by
        push_cast
        nlinarith
      rcases ih with hall | hcardk
      · exact Or.inl fun q hq => (hall q hq).trans hmono
      · by_cases hall' : ∀ q ∈ S, ρ 0 q ≤ D + 2 * (k : ℝ) * D
        · exact Or.inl fun q hq => (hall' q hq).trans hmono
        · right
          have hp0 : ∃ p ∈ S, ρ 0 p ≤ D + 2 * (k : ℝ) * D := by
            obtain ⟨p0, hp0⟩ := Finset.card_pos.1 (by omega : 0 < (S.filter
              (fun p => ρ 0 p ≤ D + 2 * (k : ℝ) * D)).card)
            exact ⟨p0, (Finset.mem_filter.1 hp0).1, (Finset.mem_filter.1 hp0).2⟩
          have hgap' : ∃ q ∈ S, D + 2 * (k : ℝ) * D < ρ 0 q ∧
              ρ 0 q ≤ D + 2 * ((k + 1 : ℕ) : ℝ) * D := by
            by_contra hno
            push_neg at hno
            exact hall' (hsplit _ hp0 fun q hq h => by
              have := hno q hq h
              push_cast at this
              linarith)
          obtain ⟨q, hq, hlo, hhi⟩ := hgap'
          have hss : S.filter (fun p => ρ 0 p ≤ D + 2 * (k : ℝ) * D) ⊂
              S.filter (fun p => ρ 0 p ≤ D + 2 * ((k + 1 : ℕ) : ℝ) * D) := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨q, Finset.mem_filter.2 ⟨hq, hhi⟩, fun h => not_le.2 hlo (Finset.mem_filter.1 h).2⟩
            · intro p hp
              exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hp).1, (Finset.mem_filter.1 hp).2.trans hmono⟩
          have := Finset.card_lt_card hss
          omega
  -- all centres lie at or below `D + 2 r D`, `r = |S|`
  have hall : ∀ q ∈ S, ρ 0 q ≤ D + 2 * (S.card : ℝ) * D := by
    rcases hnd S.card with h | h
    · exact h
    · exfalso
      have := Finset.card_le_card (Finset.filter_subset (fun p => ρ 0 p ≤ D + 2 * (S.card : ℝ) * D) S)
      omega
  have hr : (S.card : ℝ) ≤ 3 / c1 := by
    rw [le_div_iff₀ hc]
    exact hcard
  have h12 : 12 / c1 = 4 * (3 / c1) := by ring
  have hpos : (0 : ℝ) ≤ 3 / c1 := div_nonneg (by norm_num) hc.le
  have hr2 : 2 * (S.card : ℝ) + 2 ≤ 12 / c1 + 4 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hr2 hD0
  intro x hx
  obtain ⟨p, hp, hxp⟩ := hcov x hx
  have h1 := hall p hp
  have h2 := hnear x hx p (hSI p hp) hxp
  have h3 := htri 0 h0mem p (hSI p hp) x hx
  have h4 := hsymm p (hSI p hp) x hx
  nlinarith

end E424
end

section
/-
# Section 9: helpers for Lemma 39

`Fb` is continuous and bounded on the ranges where `rhoq` and `dq` evaluate it. `rhoq` is a
pseudo-metric on `[0, L]`, and `rhoq_le_dq` compares it with `dq` at two points of `U`, up to an
edge term `164 (L + 1) / Xlen`.
-/

open Finset MeasureTheory

namespace E424

/-- `0 ≤ F̄ ≤ 41` where `Q ≤ e^x`, from the triangle-kernel bounds of Lemma 35. -/
private theorem fb_bounds {Q x : ℝ} (hQ : 100 ≤ Q) (hx : 40 * Q ≤ Real.exp x) :
    0 ≤ Fb Q x ∧ Fb Q x ≤ 41 := by
  have h := Sm35.Fb_le (by linarith : (10 : ℝ) ≤ Q) (by linarith : Q ≤ Real.exp x)
  have hle : 40 * Q / Real.exp x ≤ 40 := by
    rw [div_le_iff₀ (Real.exp_pos x)]; linarith
  exact ⟨Sm35.Fb_nonneg (by linarith) x, by linarith⟩

/-- `F̄` is continuous on the set where `40 Q ≤ e^t`, by the Lipschitz bound of Lemma 35. -/
private theorem fb_contOn {Q : ℝ} (hQ : 100 ≤ Q) : ContinuousOn (Fb Q) {t | 40 * Q ≤ Real.exp t} := by
  have hL : LipschitzOnWith (Real.toNNReal (4 * Q)) (Fb Q) {t | 40 * Q ≤ Real.exp t} := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by linarith)]
    exact Sm35.Fb_lip hQ hx hy
  exact hL.continuousOn

/-- `z ↦ F̄ (g z)` is continuous on `s` when every `g z` lies in the Lipschitz range. -/
private theorem fb_comp_contOn {Q : ℝ} (hQ : 100 ≤ Q) {s : Set ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g s)
    (hdom : ∀ z ∈ s, 40 * Q ≤ Real.exp (g z)) : ContinuousOn (fun z => Fb Q (g z)) s :=
  (fb_contOn hQ).comp hg fun z hz => hdom z hz

/-- Shifting the integration variable by `s` moves the endpoints by `s`. The integrand is bounded
by `M` on `[a - |s|, b + |s|]`, so the two integrals differ by at most `2 M |s|`. -/
private theorem sliver {f : ℝ → ℝ} {a b s M : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Set.Icc (a - |s|) (b + |s|)))
    (hM : ∀ t ∈ Set.Icc (a - |s|) (b + |s|), |f t| ≤ M) :
    |(∫ t in (a + s)..(b + s), f t) - ∫ t in a..b, f t| ≤ 2 * M * |s| := by
  set I := Set.Icc (a - |s|) (b + |s|) with hI
  have hs1 : -|s| ≤ s := neg_abs_le s
  have hs2 : s ≤ |s| := le_abs_self s
  have hmem : ∀ p ∈ ({a, b, a + s, b + s} : Set ℝ), p ∈ I := by
    intro p hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp only [hI, Set.mem_Icc] <;> constructor <;> linarith [abs_nonneg s]
  have hint : ∀ p ∈ ({a, b, a + s, b + s} : Set ℝ), ∀ q ∈ ({a, b, a + s, b + s} : Set ℝ),
      IntervalIntegrable f volume p q := fun p hp q hq =>
    (hc.mono (Set.uIcc_subset_Icc (hmem p hp) (hmem q hq))).intervalIntegrable (μ := volume)
  have ia : IntervalIntegrable f volume a (b + s) := hint a (by simp) (b + s) (by simp)
  have iaa : IntervalIntegrable f volume a (a + s) := hint a (by simp) (a + s) (by simp)
  have iab : IntervalIntegrable f volume a b := hint a (by simp) b (by simp)
  have e1 : (∫ t in a..(b + s), f t) - ∫ t in a..(a + s), f t = ∫ t in (a + s)..(b + s), f t :=
    intervalIntegral.integral_interval_sub_left ia iaa
  have e2 : (∫ t in a..(b + s), f t) - ∫ t in a..b, f t = ∫ t in b..(b + s), f t :=
    intervalIntegral.integral_interval_sub_left ia iab
  have hb : ‖∫ t in b..(b + s), f t‖ ≤ M * |s| := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := b) (b := b + s) (C := M)
      fun x hx => by
        rw [Real.norm_eq_abs]
        exact hM x (Set.uIcc_subset_Icc (hmem b (by simp)) (hmem (b + s) (by simp))
          (Set.uIoc_subset_uIcc hx))
    rwa [show b + s - b = s by ring] at this
  have ha : ‖∫ t in a..(a + s), f t‖ ≤ M * |s| := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + s) (C := M)
      fun x hx => by
        rw [Real.norm_eq_abs]
        exact hM x (Set.uIcc_subset_Icc (hmem a (by simp)) (hmem (a + s) (by simp))
          (Set.uIoc_subset_uIcc hx))
    rwa [show a + s - a = s by ring] at this
  rw [Real.norm_eq_abs] at hb ha
  have hM0 : 0 ≤ M := by
    have := hM a (by simp only [hI, Set.mem_Icc]; constructor <;> linarith [abs_nonneg s])
    exact (abs_nonneg _).trans this
  have hb' := abs_le.1 hb
  have ha' := abs_le.1 ha
  have key : (∫ t in (a + s)..(b + s), f t) - ∫ t in a..b, f t
      = (∫ t in b..(b + s), f t) - ∫ t in a..(a + s), f t := by linarith
  rw [key, abs_le]
  constructor <;> linarith

/-- `Xlen` as the difference of the two integration endpoints of `rhoq`. -/
private theorem Xlen_eq (W : Win) (τ : ℝ) (hlo : 0 < W.lo) (hhi : 0 < W.hi) :
    Xlen W τ = (Real.log W.hi - 3 - 2 * Lt W τ) - (Real.log W.lo + 3) := by
  simp only [Xlen, Win.len]
  rw [Real.log_div hhi.ne' hlo.ne']
  ring

/-- `rhoq` is symmetric. -/
private theorem rhoq_symm (W : Win) (τ x y : ℝ) : rhoq W τ x y = rhoq W τ y x := by
  unfold rhoq
  congr 1
  exact intervalIntegral.integral_congr fun z _ => abs_sub_comm _ _

/-- Continuous on `[[a, b]]` gives interval integrability for the volume. -/
private theorem ii_of_contOn {u : ℝ → ℝ} {a b : ℝ} (h : ContinuousOn u (Set.uIcc a b)) :
    IntervalIntegrable u volume a b :=
  h.intervalIntegrable

/-- Continuity of the `z`-integrands of `rhoq` on its integration range. -/
private theorem rhoq_cont (W : Win) (τ : ℝ) (hlo : 3 ≤ W.lo) (hhi : W.lo < W.hi) (hL : 0 ≤ Lt W τ)
    (hQ : 100 ≤ Qs W.lo) (hX : 0 < Xlen W τ)
    (hG : 40 * Qs W.lo ≤ Real.exp (Real.log W.lo + 1 - Lt W τ)) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ContinuousOn (fun z => |Fb (Qs W.lo) (z + x) - Fb (Qs W.lo) (z + y)|)
      (Set.uIcc (Real.log W.lo + 3) (Real.log W.hi - 3 - 2 * Lt W τ)) := by
  have hlo0 : 0 < W.lo := by linarith
  have hhi0 : 0 < W.hi := by linarith
  have hzab : Real.log W.lo + 3 ≤ Real.log W.hi - 3 - 2 * Lt W τ := by
    have := Xlen_eq W τ hlo0 hhi0
    linarith
  have hGd : ∀ t, Real.log W.lo + 1 - Lt W τ ≤ t → 40 * Qs W.lo ≤ Real.exp t :=
    fun t ht => hG.trans (Real.exp_le_exp.2 ht)
  have hcont : ∀ w : ℝ, 0 ≤ w → ContinuousOn (fun z => Fb (Qs W.lo) (z + w))
      (Set.uIcc (Real.log W.lo + 3) (Real.log W.hi - 3 - 2 * Lt W τ)) := by
    intro w hw
    refine fb_comp_contOn hQ (continuous_add_const w).continuousOn fun t ht => ?_
    rw [Set.uIcc_of_le hzab] at ht
    exact hGd (t + w) (by linarith [ht.1])
  exact continuous_abs.comp_continuousOn ((hcont x hx).sub (hcont y hy))

/-- Triangle inequality for `rhoq` at `x, y, z ≥ 0`: pointwise, then integrate. -/
private theorem rhoq_tri (W : Win) (τ x y z : ℝ) (hlo : 3 ≤ W.lo) (hhi : W.lo < W.hi) (hL : 0 ≤ Lt W τ)
    (hQ : 100 ≤ Qs W.lo) (hX : 0 < Xlen W τ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hG : 40 * Qs W.lo ≤ Real.exp (Real.log W.lo + 1 - Lt W τ)) :
    rhoq W τ x z ≤ rhoq W τ x y + rhoq W τ y z := by
  have hlo0 : 0 < W.lo := by linarith
  have hhi0 : 0 < W.hi := by linarith
  have hzab : Real.log W.lo + 3 ≤ Real.log W.hi - 3 - 2 * Lt W τ := by
    have := Xlen_eq W τ hlo0 hhi0; linarith
  unfold rhoq
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hX.le
  have hpt : ∀ t ∈ Set.Icc (Real.log W.lo + 3) (Real.log W.hi - 3 - 2 * Lt W τ),
      |Fb (Qs W.lo) (t + x) - Fb (Qs W.lo) (t + z)| ≤
        |Fb (Qs W.lo) (t + x) - Fb (Qs W.lo) (t + y)| + |Fb (Qs W.lo) (t + y) - Fb (Qs W.lo) (t + z)| :=
    fun t _ => abs_sub_le _ _ _
  have i1 : IntervalIntegrable (fun t => |Fb (Qs W.lo) (t + x) - Fb (Qs W.lo) (t + z)|) volume
      (Real.log W.lo + 3) (Real.log W.hi - 3 - 2 * Lt W τ) :=
    ii_of_contOn (rhoq_cont W τ hlo hhi hL hQ hX hG x z hx hz)
  have i2 : IntervalIntegrable (fun t => |Fb (Qs W.lo) (t + x) - Fb (Qs W.lo) (t + y)|) volume
      (Real.log W.lo + 3) (Real.log W.hi - 3 - 2 * Lt W τ) :=
    ii_of_contOn (rhoq_cont W τ hlo hhi hL hQ hX hG x y hx hy)
  have i3 : IntervalIntegrable (fun t => |Fb (Qs W.lo) (t + y) - Fb (Qs W.lo) (t + z)|) volume
      (Real.log W.lo + 3) (Real.log W.hi - 3 - 2 * Lt W τ) :=
    ii_of_contOn (rhoq_cont W τ hlo hhi hL hQ hX hG y z hy hz)
  have hI := intervalIntegral.integral_mono_on hzab i1 (i2.add i3) (fun t ht => hpt t ht)
  rw [intervalIntegral.integral_add i2 i3] at hI
  exact hI

/-- Comparison of `rhoq` with `dq`: for `x - y = u - u'` with `u, u' ∈ U`, the `z`-window of
`rhoq` is the `d`-window shifted by `s = ell + (y - u')`, so the two differ by the sliver `164 |s|`. -/
private theorem rhoq_le_dq (W : Win) (τ x y u u' : ℝ) (hlo : 3 ≤ W.lo) (hhi : W.lo < W.hi) (hL : 0 ≤ Lt W τ)
    (hQ : 100 ≤ Qs W.lo) (hQ' : 100 ≤ Qs (Wy W).lo)
    (hG : 40 * Qs W.lo ≤ Real.exp (Real.log W.lo + 1 - Lt W τ))
    (hH : 40 * Qs (Wy W).lo ≤ Real.exp (Real.log W.lo - ell W + 2 - Lt W τ))
    (hX : 0 < Xlen W τ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hyL : y ≤ Lt W τ) (hxy : x - y = u - u')
    (hu : ell W - 1 ≤ u ∧ u ≤ ell W + Lt W τ + 1) (hu' : ell W - 1 ≤ u' ∧ u' ≤ ell W + Lt W τ + 1) :
    rhoq W τ x y ≤ dq W τ u + dq W τ u' + 164 * (Lt W τ + 1) / Xlen W τ := by
  have hlo0 : 0 < W.lo := by linarith
  have hhi0 : 0 < W.hi := by linarith
  have hXe := Xlen_eq W τ hlo0 hhi0
  have hzab : Real.log W.lo + 3 ≤ Real.log W.hi - 3 - 2 * Lt W τ := by linarith
  have hdab : Real.log W.lo - ell W + 3 ≤ Real.log W.hi - ell W - 3 - 2 * Lt W τ := by linarith
  have hsL : |ell W + (y - u')| ≤ Lt W τ + 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hGd : ∀ t, Real.log W.lo + 1 - Lt W τ ≤ t → 40 * Qs W.lo ≤ Real.exp t :=
    fun t ht => hG.trans (Real.exp_le_exp.2 ht)
  have hHd : ∀ t, Real.log W.lo - ell W + 2 - Lt W τ ≤ t → 40 * Qs (Wy W).lo ≤ Real.exp t :=
    fun t ht => hH.trans (Real.exp_le_exp.2 ht)
  -- the sliver interval `I` and the domains of `F̄` on it
  have hIG : ∀ u₀ : ℝ, ell W - 1 ≤ u₀ → ∀ t ∈ Set.Icc (Real.log W.lo - ell W + 3 - |ell W + (y - u')|)
      (Real.log W.hi - ell W - 3 - 2 * Lt W τ + |ell W + (y - u')|), 40 * Qs W.lo ≤ Real.exp (t + u₀) :=
    fun u₀ hu₀ t ht => hGd _ (by linarith [ht.1, hsL, hu₀])
  have hIH : ∀ t ∈ Set.Icc (Real.log W.lo - ell W + 3 - |ell W + (y - u')|)
      (Real.log W.hi - ell W - 3 - 2 * Lt W τ + |ell W + (y - u')|), 40 * Qs (Wy W).lo ≤ Real.exp t :=
    fun t ht => hHd _ (by linarith [ht.1, hsL])
  -- `F̄` differences on the sliver interval, with the domain facts above
  have hA : ∀ u₀ : ℝ, ell W - 1 ≤ u₀ → ContinuousOn (fun t => |Fb (Qs W.lo) (t + u₀) - Fb (Qs (Wy W).lo) t|)
      (Set.Icc (Real.log W.lo - ell W + 3 - |ell W + (y - u')|)
        (Real.log W.hi - ell W - 3 - 2 * Lt W τ + |ell W + (y - u')|)) := fun u₀ hu₀ =>
    continuous_abs.comp_continuousOn
      ((fb_comp_contOn hQ (continuous_add_const u₀).continuousOn (hIG u₀ hu₀)).sub
        ((fb_contOn hQ').mono fun t ht => hIH t ht))
  have hbd : ∀ u₀ : ℝ, ell W - 1 ≤ u₀ → ∀ t ∈ Set.Icc (Real.log W.lo - ell W + 3 - |ell W + (y - u')|)
      (Real.log W.hi - ell W - 3 - 2 * Lt W τ + |ell W + (y - u')|),
      |Fb (Qs W.lo) (t + u₀) - Fb (Qs (Wy W).lo) t| ≤ 41 := by
    intro u₀ hu₀ t ht
    obtain ⟨g0, g1⟩ := fb_bounds hQ (hIG u₀ hu₀ t ht)
    obtain ⟨h0, h1⟩ := fb_bounds hQ' (hIH t ht)
    rw [abs_le]; constructor <;> linarith
  -- the two slivers
  have hS1 := sliver (a := Real.log W.lo - ell W + 3) (b := Real.log W.hi - ell W - 3 - 2 * Lt W τ)
    (s := ell W + (y - u')) (M := 41) (f := fun t => |Fb (Qs W.lo) (t + u) - Fb (Qs (Wy W).lo) t|)
    hdab (hA u hu.1) (fun t ht => (abs_abs _).le.trans (hbd u hu.1 t ht))
  have hS2 := sliver (a := Real.log W.lo - ell W + 3) (b := Real.log W.hi - ell W - 3 - 2 * Lt W τ)
    (s := ell W + (y - u')) (M := 41) (f := fun t => |Fb (Qs W.lo) (t + u') - Fb (Qs (Wy W).lo) t|)
    hdab (hA u' hu'.1) (fun t ht => (abs_abs _).le.trans (hbd u' hu'.1 t ht))
  beta_reduce at hS1 hS2
  have ea : Real.log W.lo - ell W + 3 + (ell W + (y - u')) = Real.log W.lo + 3 + (y - u') := by ring
  have eb : Real.log W.hi - ell W - 3 - 2 * Lt W τ + (ell W + (y - u'))
      = Real.log W.hi - 3 - 2 * Lt W τ + (y - u') := by ring
  rw [ea, eb] at hS1 hS2
  have hab1 := abs_le.1 hS1
  have hab2 := abs_le.1 hS2
  -- the `z`-window maps into the sliver interval under `z ↦ z + (y - u')`
  have hzI : Set.uIcc (Real.log W.lo + 3) (Real.log W.hi - 3 - 2 * Lt W τ)
      = Set.Icc (Real.log W.lo + 3) (Real.log W.hi - 3 - 2 * Lt W τ) := Set.uIcc_of_le hzab
  have hmapsto : Set.MapsTo (fun z => z + (y - u'))
      (Set.uIcc (Real.log W.lo + 3) (Real.log W.hi - 3 - 2 * Lt W τ))
      (Set.Icc (Real.log W.lo - ell W + 3 - |ell W + (y - u')|)
        (Real.log W.hi - ell W - 3 - 2 * Lt W τ + |ell W + (y - u')|)) := by
    intro z hz
    rw [hzI] at hz
    constructor
    · linarith [hz.1, neg_abs_le (ell W + (y - u'))]
    · linarith [hz.2, le_abs_self (ell W + (y - u'))]
  have hF1z : ContinuousOn (fun z => |Fb (Qs W.lo) (z + (y - u') + u) - Fb (Qs (Wy W).lo) (z + (y - u'))|)
      (Set.uIcc (Real.log W.lo + 3) (Real.log W.hi - 3 - 2 * Lt W τ)) :=
    (hA u hu.1).comp (continuous_add_const (y - u')).continuousOn hmapsto
  have hF2z : ContinuousOn (fun z => |Fb (Qs W.lo) (z + (y - u') + u') - Fb (Qs (Wy W).lo) (z + (y - u'))|)
      (Set.uIcc (Real.log W.lo + 3) (Real.log W.hi - 3 - 2 * Lt W τ)) :=
    (hA u' hu'.1).comp (continuous_add_const (y - u')).continuousOn hmapsto
  -- pointwise: `|G(z+x) - G(z+y)| ≤ |G(p+u) - H p| + |G(p+u') - H p|` with `p = z + (y - u')`
  have hpt : ∀ z ∈ Set.Icc (Real.log W.lo + 3) (Real.log W.hi - 3 - 2 * Lt W τ),
      |Fb (Qs W.lo) (z + x) - Fb (Qs W.lo) (z + y)| ≤
        |Fb (Qs W.lo) (z + (y - u') + u) - Fb (Qs (Wy W).lo) (z + (y - u'))| +
        |Fb (Qs W.lo) (z + (y - u') + u') - Fb (Qs (Wy W).lo) (z + (y - u'))| := by
    intro z _
    have e1 : z + (y - u') + u = z + x := by linarith
    have e2 : z + (y - u') + u' = z + y := by ring
    rw [e1, e2]
    have h1 := abs_sub_le (Fb (Qs W.lo) (z + x)) (Fb (Qs (Wy W).lo) (z + (y - u'))) (Fb (Qs W.lo) (z + y))
    rw [abs_sub_comm (Fb (Qs (Wy W).lo) (z + (y - u'))) (Fb (Qs W.lo) (z + y))] at h1
    exact h1
  have hmono := intervalIntegral.integral_mono_on hzab
    (ii_of_contOn (rhoq_cont W τ hlo hhi hL hQ hX hG x y hx hy))
    (g := fun z => |Fb (Qs W.lo) (z + (y - u') + u) - Fb (Qs (Wy W).lo) (z + (y - u'))| +
        |Fb (Qs W.lo) (z + (y - u') + u') - Fb (Qs (Wy W).lo) (z + (y - u'))|)
    (ii_of_contOn (hF1z.add hF2z)) (fun z hz => hpt z hz)
  rw [intervalIntegral.integral_add (ii_of_contOn hF1z) (ii_of_contOn hF2z)] at hmono
  -- change variables `z ↦ z + (y - u')` in both pieces
  have cv1 := intervalIntegral.integral_comp_add_right
    (fun t => |Fb (Qs W.lo) (t + u) - Fb (Qs (Wy W).lo) t|) (y - u')
    (a := Real.log W.lo + 3) (b := Real.log W.hi - 3 - 2 * Lt W τ)
  have cv2 := intervalIntegral.integral_comp_add_right
    (fun t => |Fb (Qs W.lo) (t + u') - Fb (Qs (Wy W).lo) t|) (y - u')
    (a := Real.log W.lo + 3) (b := Real.log W.hi - 3 - 2 * Lt W τ)
  beta_reduce at cv1 cv2
  rw [cv1, cv2] at hmono
  have hdq1 : (∫ t in (Real.log W.lo - ell W + 3)..(Real.log W.hi - ell W - 3 - 2 * Lt W τ),
      |Fb (Qs W.lo) (t + u) - Fb (Qs (Wy W).lo) t|) = Xlen W τ * dq W τ u := by
    unfold dq; field_simp
  have hdq2 : (∫ t in (Real.log W.lo - ell W + 3)..(Real.log W.hi - ell W - 3 - 2 * Lt W τ),
      |Fb (Qs W.lo) (t + u') - Fb (Qs (Wy W).lo) t|) = Xlen W τ * dq W τ u' := by
    unfold dq; field_simp
  have hN : (∫ z in (Real.log W.lo + 3)..(Real.log W.hi - 3 - 2 * Lt W τ),
      |Fb (Qs W.lo) (z + x) - Fb (Qs W.lo) (z + y)|)
      ≤ Xlen W τ * dq W τ u + Xlen W τ * dq W τ u' + 164 * (Lt W τ + 1) := by
    linarith [hab1.2, hab2.2, hsL, hdq1, hdq2]
  unfold rhoq
  calc _ ≤ (Xlen W τ * dq W τ u + Xlen W τ * dq W τ u' + 164 * (Lt W τ + 1)) / Xlen W τ :=
        div_le_div_of_nonneg_right hN hX.le
    _ = dq W τ u + dq W τ u' + 164 * (Lt W τ + 1) / Xlen W τ := by field_simp

end E424
end

section
/-
# Section 9 of the outline: L39

On `[0, L]`, `ρ(0, ·)` is at most `C √v`. `chain_core` gives the bound from a packing of translates
of `U`, and `rhoq_le_dq` gives the step bound `ρ ≤ 4√v + 164 (L + 1) / |X|` between translates.
`N0` depends on `τ` and `v`; `L ≥ 2` makes `U ⊆ [a, a + 2L]` hold for `a = ell - 1`.
-/

open Finset MeasureTheory

namespace E424

set_option maxHeartbeats 800000 in
/-- **Lemma 39.** The edge `L/|X| ≤ C τ/η` is controlled by the explicit hypothesis `τ ≤ η √v`. -/
private theorem L39 (c1 : ℝ) (hc : 0 < c1) : ∃ C > 0, ∀ η τ v : ℝ, 0 < η → η ≤ 1 / 1000 → 0 < τ →
    τ ≤ η / 4 → 0 < v → v ≤ 1 / 4 → τ ≤ η * Real.sqrt v → ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 →
    IsCompact (Uset W τ v) → c1 * Lt W τ ≤ (volume (Uset W τ v)).toReal →
      ∀ x ∈ Set.Icc 0 (Lt W τ), rhoq W τ 0 x ≤ C * Real.sqrt v := by
  refine ⟨140 * (12 / c1 + 4), by positivity, fun η τ v hη hη1 hτ hτη hv hv1 hτv => ?_⟩
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.2 hv
  refine ⟨Real.exp (300 + 5 / τ + 20 / η + 328 / (η * Real.sqrt v)), fun W hW hU hvol x hx => ?_⟩
  have hlo3 : 3 ≤ W.lo := hW.three_le
  have hlo0 : 0 < W.lo := by linarith
  have hhi : W.lo < W.hi := hW.lo_lt
  -- `T = log lo` is large: every constant the proof needs is absorbed here
  have hT : 300 + 5 / τ + 20 / η + 328 / (η * Real.sqrt v) ≤ Real.log W.lo := by
    have := Real.log_le_log (Real.exp_pos _) hW.le_lo
    rwa [Real.log_exp] at this
  have h5 : 0 ≤ 20 / η := by positivity
  have h6 : 0 ≤ 328 / (η * Real.sqrt v) := by positivity
  have h7 : 0 ≤ 5 / τ := by positivity
  have hT0 : 0 ≤ Real.log W.lo := by linarith
  have hτT : 5 ≤ Real.log W.lo * τ := (div_le_iff₀ hτ).1 (by linarith)
  have hηT : 20 ≤ Real.log W.lo * η := (div_le_iff₀ hη).1 (by linarith)
  have hAT : 328 ≤ Real.log W.lo * (η * Real.sqrt v) := (div_le_iff₀ (mul_pos hη hsv)).1 (by linarith)
  have hηsmall : η * Real.log W.lo ≤ Real.log W.lo / 1000 := by
    have := mul_le_mul_of_nonneg_right hη1 hT0; linarith
  -- `L = τ ell`, `ell = 0.4 log lo`
  have hell : ell W = 0.4 * Real.log W.lo := rfl
  have hL : Lt W τ = 0.4 * (τ * Real.log W.lo) := by unfold Lt; rw [hell]; ring
  have hL2 : 2 ≤ Lt W τ := by rw [hL]; nlinarith
  have hL0 : 0 ≤ Lt W τ := by linarith
  have hLpos : 0 < Lt W τ := by linarith
  have hLsmall : Lt W τ ≤ 0.1 * (η * Real.log W.lo) := by
    have := mul_le_mul_of_nonneg_right hτη hT0
    rw [hL]; nlinarith
  have hXl : Xlen W τ = W.len - 6 - 2 * Lt W τ := rfl
  have hXlb : 0.5 * (η * Real.log W.lo) ≤ Xlen W τ := by
    have := hW.le_len
    rw [hXl]; linarith
  have hXpos : 0 < Xlen W τ := by nlinarith
  -- domains of `F̄` at the two scales
  have hQ : 100 ≤ Qs W.lo := by
    unfold Qs
    rw [Real.rpow_def_of_pos hlo0]
    refine (Real.log_le_iff_le_exp (by norm_num)).1 ?_
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100)
    nlinarith
  have hlogWy : Real.log (Wy W).lo = 0.6 * Real.log W.lo := by
    show Real.log (W.lo / Y5 W) = _
    unfold Y5
    rw [Real.log_div hlo0.ne' (Real.rpow_pos_of_pos hlo0 _).ne', Real.log_rpow hlo0]
    ring
  have hWypos : 0 < (Wy W).lo := by
    show 0 < W.lo / Y5 W
    exact div_pos hlo0 (Real.rpow_pos_of_pos hlo0 _)
  have hQ' : 100 ≤ Qs (Wy W).lo := by
    unfold Qs
    rw [Real.rpow_def_of_pos hWypos]
    refine (Real.log_le_iff_le_exp (by norm_num)).1 ?_
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100)
    rw [hlogWy]; nlinarith
  have hG : 40 * Qs W.lo ≤ Real.exp (Real.log W.lo + 1 - Lt W τ) := by
    unfold Qs
    rw [Real.rpow_def_of_pos hlo0]
    have h40 : 40 * Real.exp (Real.log W.lo * 0.59) = Real.exp (Real.log 40 + Real.log W.lo * 0.59) := by
      rw [Real.exp_add, Real.exp_log (by norm_num)]
    rw [h40]
    apply Real.exp_le_exp.2
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 40)
    linarith
  have hH : 40 * Qs (Wy W).lo ≤ Real.exp (Real.log W.lo - ell W + 2 - Lt W τ) := by
    unfold Qs
    rw [Real.rpow_def_of_pos hWypos, hlogWy]
    have h40 : 40 * Real.exp (0.6 * Real.log W.lo * 0.59)
        = Real.exp (Real.log 40 + 0.6 * Real.log W.lo * 0.59) := by
      rw [Real.exp_add, Real.exp_log (by norm_num)]
    rw [h40, hell]
    apply Real.exp_le_exp.2
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 40)
    linarith
  -- the estimate of the edge term
  have hE : 164 * (Lt W τ + 1) / Xlen W τ ≤ 133 * Real.sqrt v := by
    rw [div_le_iff₀ hXpos]
    have hm1 : Lt W τ ≤ 0.4 * (η * Real.sqrt v * Real.log W.lo) := by
      have := mul_le_mul_of_nonneg_right hτv hT0
      rw [hL]; nlinarith
    have hm2 : Real.sqrt v * (0.5 * (η * Real.log W.lo)) ≤ Real.sqrt v * Xlen W τ :=
      mul_le_mul_of_nonneg_left hXlb hsv.le
    nlinarith
  have hD : ∀ a ∈ Set.Icc (0 : ℝ) (Lt W τ), ∀ b ∈ Set.Icc (0 : ℝ) (Lt W τ), ∀ u ∈ Uset W τ v,
      ∀ u' ∈ Uset W τ v, a - b = u - u' →
        rhoq W τ a b ≤ 4 * Real.sqrt v + 164 * (Lt W τ + 1) / Xlen W τ := by
    intro a ha b hb u hu u' hu' hab
    have := rhoq_le_dq W τ a b u u' hlo3 hhi hL0 hQ hQ' hG hH hXpos ha.1 hb.1 hb.2 hab
      ⟨hu.1.1, hu.1.2⟩ ⟨hu'.1.1, hu'.1.2⟩
    linarith [hu.2, hu'.2]
  have hUa : Uset W τ v ⊆ Set.Icc (ell W - 1) (ell W - 1 + 2 * Lt W τ) :=
    fun u hu => ⟨hu.1.1, by linarith [hu.1.2]⟩
  have chain := chain_core (Lt W τ) c1 (4 * Real.sqrt v + 164 * (Lt W τ + 1) / Xlen W τ)
    (ell W - 1) hLpos hc (Uset W τ v) hU hUa hvol (rhoq W τ)
    (fun a _ b _ => rhoq_symm W τ a b)
    (fun a ha b hb c hc' => rhoq_tri W τ a b c hlo3 hhi hL0 hQ hXpos ha.1 hb.1 hc'.1 hG) hD
  have hD' : 4 * Real.sqrt v + 164 * (Lt W τ + 1) / Xlen W τ ≤ 137 * Real.sqrt v := by linarith
  have hpos : 0 < 12 / c1 + 4 := by positivity
  calc rhoq W τ 0 x ≤ (12 / c1 + 4) * (4 * Real.sqrt v + 164 * (Lt W τ + 1) / Xlen W τ) := chain x hx
    _ ≤ (12 / c1 + 4) * (137 * Real.sqrt v) := mul_le_mul_of_nonneg_left hD' hpos.le
    _ ≤ 140 * (12 / c1 + 4) * Real.sqrt v := by nlinarith

end E424
end

section
/-
# Lemma 3, logarithmic form: discrete partial summation

For `c : ℕ → ℝ`, `cum c N = ∑_{k ∈ (0, N]} c k`.
* `abel`: partial summation of `∑_{n ∈ (m, K+1]} c n / n` against the counting function.
* `log_le_sum_inv`: `∑_{n ∈ (m, K]} 1/(n+1) ≥ log ((K+2)/(m+2))`, by telescoping `1/k ≥ log (1 + 1/k)`.
-/


namespace E424

/-- Cumulative sum `∑_{k ∈ (0, N]} c k`. -/
private noncomputable def cum (c : ℕ → ℝ) (N : ℕ) : ℝ := ∑ k ∈ Finset.Ioc 0 N, c k

private lemma cum_succ (c : ℕ → ℝ) (N : ℕ) : cum c (N + 1) = cum c N + c (N + 1) := by
  unfold cum
  rw [Finset.sum_Ioc_succ_top (Nat.zero_le N)]

/-- Partial summation for `∑_{n ∈ (m, K+1]} c n / n`, for `m ≤ K`. -/
private lemma abel (c : ℕ → ℝ) (m : ℕ) (K : ℕ) (hK : m ≤ K) :
    ∑ n ∈ Finset.Ioc m (K + 1), c n / n
      = cum c (K + 1) / ((K : ℝ) + 1) - cum c m / ((m : ℝ) + 1)
        + ∑ n ∈ Finset.Ioc m K, cum c n * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) := by
  induction K, hK using Nat.le_induction with
  | base =>
    rw [Finset.sum_Ioc_succ_top le_rfl, Finset.Ioc_self, Finset.sum_empty, cum_succ]
    push_cast
    ring
  | succ K hK ih =>
    rw [Finset.sum_Ioc_succ_top (hK.trans (Nat.le_succ K)), ih,
      Finset.sum_Ioc_succ_top hK, cum_succ c (K + 1)]
    push_cast
    field_simp
    ring

/-- Telescoping: `∑_{n ∈ (m, K]} 1/(n+1) ≥ log ((K+2)/(m+2))`, for `m ≤ K`. -/
private lemma log_le_sum_inv (m : ℕ) (K : ℕ) (hK : m ≤ K) :
    Real.log (((K : ℝ) + 2) / ((m : ℝ) + 2)) ≤ ∑ n ∈ Finset.Ioc m K, 1 / ((n : ℝ) + 1) := by
  induction K, hK using Nat.le_induction with
  | base =>
    rw [Finset.Ioc_self, Finset.sum_empty, div_self (by positivity), Real.log_one]
  | succ K hK ih =>
    rw [Finset.sum_Ioc_succ_top hK]
    have hK0 : (0 : ℝ) < (K : ℝ) + 2 := by positivity
    have hK1 : (0 : ℝ) < (K : ℝ) + 3 := by positivity
    have hm0 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hstep : Real.log ((((K + 1 : ℕ) : ℝ) + 2) / ((m : ℝ) + 2))
        = Real.log (((K : ℝ) + 2) / ((m : ℝ) + 2)) + Real.log (((K : ℝ) + 3) / ((K : ℝ) + 2)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      push_cast
      field_simp
      ring
    have hle : Real.log (((K : ℝ) + 3) / ((K : ℝ) + 2)) ≤ 1 / ((K : ℝ) + 2) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hK1 hK0)
      have e : ((K : ℝ) + 3) / ((K : ℝ) + 2) - 1 = 1 / ((K : ℝ) + 2) := by
        field_simp
        ring
      linarith
    have hterm : (1 : ℝ) / (((K + 1 : ℕ) : ℝ) + 1) = 1 / ((K : ℝ) + 2) := by
      congr 1
      push_cast
      ring
    rw [hstep, hterm]
    linarith

end E424
end

section
/-
# Lemma 3, logarithmic form

Partial summation from `L3`. With `c n = ind (n ∈ A)` and `cum c N = ∑_{k ∈ (0, N]} c k`, `L3` gives
`cum c N ≥ α N` for `N ≥ x0`. Abel summation then bounds `∑_{n ∈ (⌊u⌋, ⌊v⌋]} c n / n` below by
`α (1 + log ((⌊v⌋+1)/(⌊u⌋+2))) - 1`, and `log (v/u) ≤ log 2 + log ((⌊v⌋+1)/(⌊u⌋+2))` for `u ≥ 2`.
-/

open Finset

namespace E424

/-- **Lemma 3**, logarithmic form. Partial summation from `L3`. -/
private theorem L3_log (hL3_in : ∃ α > (0 : ℝ), α ≤ 1 ∧ ∃ x0 ≥ (1 : ℝ), ∀ x ≥ x0, α * x ≤ (AIoc 0 x).card) : ∃ α > (0 : ℝ), α ≤ 1 ∧ ∃ x0 ≥ (1 : ℝ), ∀ u v : ℝ, x0 ≤ u → u ≤ v →
    α * Real.log (v / u) - 1 ≤ (Win.mk u v).sum fun n => ind (n ∈ A) := by
  obtain ⟨α, hα, hα1, x0, hx0, hL3⟩ := hL3_in
  refine ⟨α, hα, hα1, max x0 2, le_trans (by norm_num) (le_max_right _ _), ?_⟩
  intro u v hu huv
  have hu2 : (2 : ℝ) ≤ u := (le_max_right _ _).trans hu
  have hux0 : x0 ≤ u := (le_max_left _ _).trans hu
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  set c : ℕ → ℝ := fun n => ind (n ∈ A) with hc
  have hsum : (Win.mk u v).sum c = ∑ n ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, c n / n := rfl
  have hcum : ∀ N : ℕ, cum c N = ((AIoc 0 (N : ℝ)).card : ℝ) := by
    intro N
    simp only [cum, AIoc, Nat.floor_natCast, Nat.floor_zero, hc, ind]
    rw [Finset.card_filter]
    push_cast
    rfl
  have hcle : ∀ N : ℕ, cum c N ≤ N := by
    intro N
    unfold cum
    have h1 : ∀ k ∈ Ioc 0 N, c k ≤ 1 := fun k _ => by
      rw [hc]; dsimp only; unfold ind; split_ifs <;> norm_num
    calc ∑ k ∈ Ioc 0 N, c k ≤ ∑ _k ∈ Ioc 0 N, (1 : ℝ) := Finset.sum_le_sum h1
      _ = N := by simp
  have hcum_lb : ∀ N : ℕ, x0 ≤ (N : ℝ) → α * N ≤ cum c N := by
    intro N hN
    rw [hcum N]
    exact hL3 (N : ℝ) hN
  have hcpos : ∀ n : ℕ, 0 ≤ c n := fun n => by
    rw [hc]; dsimp only; unfold ind; split_ifs <;> norm_num
  generalize hm : ⌊u⌋₊ = m
  generalize hN : ⌊v⌋₊ = Nv
  have hmu : (m : ℝ) ≤ u := by rw [← hm]; exact Nat.floor_le hu0.le
  have hum : u < (m : ℝ) + 1 := by rw [← hm]; exact Nat.lt_floor_add_one u
  have hvN : v < (Nv : ℝ) + 1 := by rw [← hN]; exact Nat.lt_floor_add_one v
  rw [hsum, hm, hN]
  have hlog_nonneg : 0 ≤ Real.log (v / u) :=
    Real.log_nonneg ((one_le_div hu0).2 huv)
  rcases Nat.lt_or_ge m Nv with hlt | hle
  · obtain ⟨K, rfl⟩ : ∃ K, Nv = K + 1 := ⟨Nv - 1, by omega⟩
    have hmK : m ≤ K := by omega
    have habel := abel c m K hmK
    have hKpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hm1 : (m : ℝ) + 1 ≤ (K : ℝ) + 1 := by exact_mod_cast (by omega : m + 1 ≤ K + 1)
    -- the top term: `α ≤ cum c (K+1) / (K+1)`
    have hA : α ≤ cum c (K + 1) / ((K : ℝ) + 1) := by
      rw [le_div_iff₀ hKpos]
      have := hcum_lb (K + 1) (by push_cast; linarith)
      push_cast at this
      linarith
    -- the bottom term: `cum c m / (m+1) ≤ 1`
    have hB : cum c m / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [hcle m]
    -- the middle sum, termwise: `cum c n ≥ α n` and `1/n - 1/(n+1) ≥ 0`
    have hC : α * ∑ n ∈ Ioc m K, 1 / ((n : ℝ) + 1)
        ≤ ∑ n ∈ Ioc m K, cum c n * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro n hn
      rw [Finset.mem_Ioc] at hn
      have hn1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ n)
      have hnx : x0 ≤ (n : ℝ) := by linarith
      have h1 := hcum_lb n hnx
      have hn0 : (0 : ℝ) < n := by linarith
      have h2 : 0 ≤ 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
        rw [sub_nonneg]
        exact one_div_le_one_div_of_le hn0 (by linarith)
      have e : α * (1 / ((n : ℝ) + 1)) = α * n * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) := by
        field_simp
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_right h1 h2
    -- the telescoped log bound
    have hD := log_le_sum_inv m K hmK
    have hD' := mul_le_mul_of_nonneg_left hD hα.le
    -- `log (v/u) ≤ log 2 + log ((K+2)/(m+2))`
    have hm2 : (m : ℝ) + 2 ≤ 2 * u := by linarith
    have hv2 : v ≤ (K : ℝ) + 2 := by push_cast at hvN; linarith
    have hvu : v / u ≤ 2 * (((K : ℝ) + 2) / ((m : ℝ) + 2)) := by
      rw [div_le_iff₀ hu0]
      have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      calc v ≤ (K : ℝ) + 2 := hv2
        _ = ((K : ℝ) + 2) / ((m : ℝ) + 2) * ((m : ℝ) + 2) := by field_simp
        _ ≤ ((K : ℝ) + 2) / ((m : ℝ) + 2) * (2 * u) :=
          mul_le_mul_of_nonneg_left hm2 (by positivity)
        _ = 2 * (((K : ℝ) + 2) / ((m : ℝ) + 2)) * u := by ring
    have hX : (0 : ℝ) < ((K : ℝ) + 2) / ((m : ℝ) + 2) := by positivity
    have hlog2 : Real.log (v / u) ≤ Real.log 2 + Real.log (((K : ℝ) + 2) / ((m : ℝ) + 2)) := by
      rw [← Real.log_mul (by norm_num) hX.ne']
      exact Real.log_le_log (div_pos hv0 hu0) (by linarith [hvu])
    have hl2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hα2 : α * Real.log 2 ≤ α := by nlinarith
    have hlog' := mul_le_mul_of_nonneg_left hlog2 hα.le
    have hS := habel
    linarith [hA, hB, hC, hD', hS, hlog', hα2]
  · have hsum0 : ∑ n ∈ Ioc m Nv, c n / n = 0 := by
      rw [Finset.Ioc_eq_empty (by omega)]
      simp
    rw [hsum0]
    have hNm : (Nv : ℝ) ≤ m := by exact_mod_cast hle
    have hlog1 : Real.log (v / u) ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (div_pos hv0 hu0)
      have e : v / u - 1 < 1 := by
        rw [div_sub_one hu0.ne', div_lt_one hu0]
        linarith
      linarith
    nlinarith

end E424
end

section
/-
# Section 9: helpers for Lemma 40

Generic real analysis: measurability of `F̄`, Fubini for interval integrals, and the average of a
function over a sliding window.
-/

open Finset MeasureTheory

namespace E424

/-- `F̄` is measurable: a countable family of continuous functions selected by `⌊e^{x+1}⌋`. -/
private theorem measurable_Fb (Q : ℝ) : Measurable (Fb Q) := by
  have hΦ : Measurable fun p : ℝ × ℕ => ∑ n ∈ Icc 1 p.2, F n / n * tri Q (p.1 - Real.log n) := by
    refine measurable_from_prod_countable_left fun N => ?_
    show Measurable fun x : ℝ => ∑ n ∈ Icc 1 N, F n / n * tri Q (x - Real.log n)
    refine Finset.measurable_sum _ fun n _ => ?_
    have : Continuous fun x : ℝ => F n / n * tri Q (x - Real.log n) :=
      continuous_const.mul ((Sm35.continuous_tri Q).comp (continuous_id.sub continuous_const))
    exact this.measurable
  have hp : Measurable fun x : ℝ => (x, ⌊Real.exp (x + 1)⌋₊) :=
    measurable_id.prodMk (Nat.measurable_floor.comp (Real.measurable_exp.comp (measurable_id.add_const 1)))
  have h2 := hΦ.comp hp
  have h3 : Fb Q = (fun p : ℝ × ℕ => ∑ n ∈ Icc 1 p.2, F n / n * tri Q (p.1 - Real.log n)) ∘ fun x : ℝ => (x, ⌊Real.exp (x + 1)⌋₊) := by
    funext x; rfl
  rw [h3]; exact h2

/-- A measurable function bounded on `[a, b]` is interval integrable there. -/
private theorem ii_of_bdd {ψ : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b) (hψ : Measurable ψ)
    (hM : ∀ x ∈ Set.Icc a b, |ψ x| ≤ M) : IntervalIntegrable ψ volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine Measure.integrableOn_of_bounded (M := M) (by simp) hψ.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine Filter.Eventually.of_forall fun x hx => ?_
  rw [Real.norm_eq_abs]
  exact hM x (Set.Ioc_subset_Icc_self hx)

/-- Fubini for iterated interval integrals of a measurable function bounded on the rectangle; the
two inner integrals are interval integrable. -/
private theorem swap_ii {a b L M : ℝ} (hab : a ≤ b) (hL : 0 ≤ L) {G : ℝ → ℝ → ℝ}
    (hG : Measurable (Function.uncurry G))
    (hM : ∀ z ∈ Set.Icc a b, ∀ x ∈ Set.Icc 0 L, |G z x| ≤ M) :
    (∫ z in a..b, ∫ x in (0 : ℝ)..L, G z x) = (∫ x in (0 : ℝ)..L, ∫ z in a..b, G z x) ∧
    IntervalIntegrable (fun z => ∫ x in (0 : ℝ)..L, G z x) volume a b ∧
    IntervalIntegrable (fun x => ∫ z in a..b, G z x) volume 0 L := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hL]
  have hint : Integrable (Function.uncurry G)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc 0 L))) := by
    have hfin : IsFiniteMeasure ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc 0 L))) :=
      inferInstance
    refine Integrable.of_bound (C := M) hG.aestronglyMeasurable ?_
    rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
    refine Filter.Eventually.of_forall fun p hp => ?_
    rw [Real.norm_eq_abs]
    exact hM p.1 (Set.Ioc_subset_Icc_self hp.1) p.2 (Set.Ioc_subset_Icc_self hp.2)
  refine ⟨integral_integral_swap hint, ?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hint.integral_prod_left
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL]
    exact hint.integral_prod_right

/-- A nonnegative bounded measurable `ψ`, averaged over the window `[z, z + L]` and then integrated over
`z ∈ [a, b]`, is at most `L ∫_a^{b+L} ψ`. -/
private theorem avg_le {ψ : ℝ → ℝ} (hψ : Measurable ψ) (h0 : ∀ x, 0 ≤ ψ x) {a b L M : ℝ} (hab : a ≤ b)
    (hL : 0 < L) (hM : ∀ x ∈ Set.Icc a (b + L), |ψ x| ≤ M) :
    ∫ z in a..b, ∫ x in (0 : ℝ)..L, ψ (z + x) ≤ L * ∫ x in a..(b + L), ψ x := by
  obtain ⟨he, -, hi2⟩ := swap_ii (M := M) hab hL.le (G := fun z x => ψ (z + x))
    (hψ.comp measurable_add) fun z hz x hx => hM _ ⟨by linarith [hz.1, hx.1], by linarith [hz.2, hx.2]⟩
  rw [he]
  have hii : IntervalIntegrable ψ volume a (b + L) := ii_of_bdd (by linarith) hψ hM
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) L, ∫ z in a..b, ψ (z + x) ≤ ∫ z in a..(b + L), ψ z := by
    intro x hx
    rw [intervalIntegral.integral_comp_add_right]
    exact intervalIntegral.integral_mono_interval (by linarith [hx.1]) (by linarith) (by linarith [hx.2])
      (Filter.Eventually.of_forall h0) hii
  calc ∫ x in (0 : ℝ)..L, ∫ z in a..b, ψ (z + x) ≤ ∫ x in (0 : ℝ)..L, ∫ z in a..(b + L), ψ z :=
        intervalIntegral.integral_mono_on hL.le hi2 intervalIntegrable_const hpt
    _ = L * ∫ x in a..(b + L), ψ x := by simp

/-- Deviation from the window average, integrated: if `∫_a^b |h z - h (z + x)| dz ≤ R` for every
`x ∈ [0, L]`, then `∫_a^b |h z - L⁻¹ ∫_0^L h (z + x) dx| dz ≤ R`. -/
private theorem avg_dev {h : ℝ → ℝ} (hh : Measurable h) {a b L M R : ℝ} (hab : a ≤ b) (hL : 0 < L)
    (hM : ∀ x ∈ Set.Icc a (b + L), |h x| ≤ M)
    (hR : ∀ x ∈ Set.Icc (0 : ℝ) L, ∫ z in a..b, |h z - h (z + x)| ≤ R) :
    ∫ z in a..b, |h z - L⁻¹ * ∫ x in (0 : ℝ)..L, h (z + x)| ≤ R := by
  obtain ⟨he, hi1, hi2⟩ := swap_ii (M := 2 * M) hab hL.le (G := fun z x => |h z - h (z + x)|)
    ((hh.comp measurable_fst).sub (hh.comp measurable_add)).abs fun z hz x hx => by
      have h1 := hM z ⟨hz.1, by linarith [hz.2]⟩
      have h2 := hM (z + x) ⟨by linarith [hz.1, hx.1], by linarith [hz.2, hx.2]⟩
      rw [abs_abs]
      calc |h z - h (z + x)| ≤ |h z| + |h (z + x)| := abs_sub _ _
        _ ≤ 2 * M := by linarith
  have hpt : ∀ z ∈ Set.Icc a b, |h z - L⁻¹ * ∫ x in (0 : ℝ)..L, h (z + x)| ≤
      L⁻¹ * ∫ x in (0 : ℝ)..L, |h z - h (z + x)| := by
    intro z hz
    have hiz : IntervalIntegrable (fun x => h (z + x)) volume 0 L :=
      ii_of_bdd (M := M) hL.le (hh.comp (measurable_const.add measurable_id)) fun x hx =>
        hM _ ⟨by linarith [hz.1, hx.1], by linarith [hz.2, hx.2]⟩
    have e1 : h z - L⁻¹ * ∫ x in (0 : ℝ)..L, h (z + x) =
        L⁻¹ * ∫ x in (0 : ℝ)..L, (h z - h (z + x)) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hiz]
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      field_simp
    rw [e1, abs_mul, abs_of_pos (inv_pos.2 hL)]
    exact mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hL.le) (inv_nonneg.2 hL.le)
  have hS : ∫ z in a..b, |h z - L⁻¹ * ∫ x in (0 : ℝ)..L, h (z + x)| ≤
      ∫ z in a..b, L⁻¹ * ∫ x in (0 : ℝ)..L, |h z - h (z + x)| := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => abs_nonneg _)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 (hi1.const_mul L⁻¹)) ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun z hz => hpt z (Set.Ioc_subset_Icc_self hz)
  refine hS.trans ?_
  rw [intervalIntegral.integral_const_mul, he]
  have : ∫ x in (0 : ℝ)..L, ∫ z in a..b, |h z - h (z + x)| ≤ ∫ x in (0 : ℝ)..L, R :=
    intervalIntegral.integral_mono_on hL.le hi2 intervalIntegrable_const hR
  calc L⁻¹ * ∫ x in (0 : ℝ)..L, ∫ z in a..b, |h z - h (z + x)| ≤ L⁻¹ * ∫ x in (0 : ℝ)..L, R :=
        mul_le_mul_of_nonneg_left this (inv_nonneg.2 hL.le)
    _ = R := by simp; field_simp

end E424
end

section
/-
# Section 9: helpers for Lemma 40, part 2

Sums over integers against integrals of `g (⌊e^x⌋)`, the integral form of `L3_log`, and the
Cauchy-Schwarz step.
-/

open Finset MeasureTheory

namespace E424

/-- On the cell `[log n, log (n+1)]` the function `g ⌊e^x⌋` is the constant `g n`. -/
private theorem cell_int (g : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in Real.log n..Real.log (n + 1 : ℕ), g ⌊Real.exp x⌋₊ = g n * Real.log ((n + 1) / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : Real.log n ≤ Real.log (n + 1 : ℕ) := Real.log_le_log hn0 (by push_cast; linarith)
  rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => g n) hlog]
  · rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    congr 1
    push_cast
    rw [Real.log_div (by positivity) hn0.ne']
  · intro x hx
    have h1 : (n : ℝ) ≤ Real.exp x := ((Real.log_lt_iff_lt_exp hn0).mp hx.1).le
    have h3 : Real.exp x < n + 1 := by
      have := (Real.lt_log_iff_exp_lt (by positivity)).mp hx.2
      push_cast at this; exact this
    have : ⌊Real.exp x⌋₊ = n := (Nat.floor_eq_iff (Real.exp_pos x).le).mpr ⟨h1, h3⟩
    simp only [this]

/-- A sum over integers is at most the integral of the step function, plus `B / m - B / M`. -/
private theorem sum_le_int {g : ℕ → ℝ} {B : ℝ} (h0 : ∀ n, 0 ≤ g n) (hB : ∀ n, g n ≤ B) {m M : ℕ}
    (hm : 1 ≤ m) (hmM : m ≤ M) :
    ∑ n ∈ Ico m M, g n / n ≤ (∫ x in Real.log m..Real.log M, g ⌊Real.exp x⌋₊) + (B / m - B / M) := by
  have hB0 : 0 ≤ B := (h0 0).trans (hB 0)
  have hi := fun u v => Sm35.integrable_floor_exp (g := g) (B := B)
    (fun n => by rw [abs_of_nonneg (h0 n)]; exact hB n) u v
  induction M, hmM using Nat.le_induction with
  | base => simp
  | succ M hmM ih =>
    have hM1 : 1 ≤ M := hm.trans hmM
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
    rw [Finset.sum_Ico_succ_top hmM, ← intervalIntegral.integral_add_adjacent_intervals (hi _ _)
      (hi (Real.log M) (Real.log (M + 1 : ℕ))), cell_int g hM1]
    have hlog : 1 / ((M : ℝ) + 1) ≤ Real.log (((M : ℝ) + 1) / M) := by
      have := Real.one_sub_inv_le_log_of_pos (x := ((M : ℝ) + 1) / M) (by positivity)
      have e : 1 - (((M : ℝ) + 1) / M)⁻¹ = 1 / ((M : ℝ) + 1) := by field_simp; ring
      linarith
    have h1 : g M * (1 / ((M : ℝ) + 1)) ≤ g M * Real.log (((M : ℝ) + 1) / M) :=
      mul_le_mul_of_nonneg_left hlog (h0 M)
    have h2 : g M / M ≤ g M * (1 / ((M : ℝ) + 1)) + B / ((M : ℝ) * (M + 1)) := by
      have : g M / M = g M * (1 / ((M : ℝ) + 1)) + g M / ((M : ℝ) * (M + 1)) := by field_simp
      rw [this]
      gcongr
      exact hB M
    have h3 : B / ((M : ℝ) * (M + 1)) = B / M - B / ((M + 1 : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    linarith

/-- On `A`, `F` vanishes off `G1`: `ind (n ∈ A) ≤ (1 - F n) + ind (n ∈ G1)`. -/
private theorem ind_A_le (n : ℕ) : ind (n ∈ A) ≤ (1 - F n) + ind (n ∈ G1) := by
  have h1 := F_le_one n
  have h2 := ind_nonneg (n ∈ G1)
  by_cases hA : n ∈ A
  · rw [ind_true hA]
    by_cases hG : n ∈ G1
    · rw [ind_true hG]; linarith
    · have hU : n ∈ U := A_subset_U hA
      have hf : f n = 0 := ind_false fun hB => hB.2 hA
      have : F n = f n := by
        by_contra hne; exact hG ⟨hU, hne⟩
      rw [this, hf]; linarith
  · rw [ind_false hA]; linarith

/-- **`L3_log` in integral form**, with the exceptional set `G1`. -/
private theorem L3_int (hL3_in : ∃ α > (0 : ℝ), α ≤ 1 ∧ ∃ x0 ≥ (1 : ℝ), ∀ x ≥ x0, α * x ≤ (AIoc 0 x).card) : ∃ α > (0 : ℝ), α ≤ 1 ∧ ∃ x0 ≥ (1 : ℝ), ∀ u v : ℝ, x0 ≤ u → u ≤ v →
    α * Real.log (v / u) - 3 ≤
      ∫ x in Real.log u..Real.log v, ((1 - F ⌊Real.exp x⌋₊) + ind (⌊Real.exp x⌋₊ ∈ G1)) := by
  obtain ⟨α, hα, hα1, x0, hx0, h3⟩ := L3_log hL3_in
  refine ⟨α, hα, hα1, max x0 2, le_trans (by norm_num) (le_max_right _ _), fun u v hu huv => ?_⟩
  have hu2 : (2 : ℝ) ≤ u := (le_max_right _ _).trans hu
  have hux : x0 ≤ u := (le_max_left _ _).trans hu
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hlb := h3 u v hux huv
  set φ : ℕ → ℝ := fun n => (1 - F n) + ind (n ∈ G1) with hφ
  have hφ0 : ∀ n, 0 ≤ φ n := fun n => by
    have := F_le_one n; have := ind_nonneg (n ∈ G1); simp only [hφ]; linarith
  have hφ2 : ∀ n, φ n ≤ 2 := fun n => by
    have := F_nonneg n; have := ind_le_one (n ∈ G1); simp only [hφ]; linarith
  set m := ⌊u⌋₊ + 1 with hm
  set M := ⌊v⌋₊ + 1 with hM
  have hum : u < m := by rw [hm]; push_cast; exact Nat.lt_floor_add_one u
  have hvM : v < M := by rw [hM]; push_cast; exact Nat.lt_floor_add_one v
  have hMv : (M : ℝ) ≤ v + 1 := by
    rw [hM]; push_cast; linarith [Nat.floor_le hv0.le]
  have hm3 : (3 : ℝ) ≤ m := by
    have : (2 : ℝ) ≤ ⌊u⌋₊ := by
      have := Nat.le_floor hu2; exact_mod_cast this
    rw [hm]; push_cast; linarith
  have hm1 : 1 ≤ m := by omega
  have hmM : m ≤ M := by
    rw [hm, hM]; exact Nat.succ_le_succ (Nat.floor_mono huv)
  have hsum : (Win.mk u v).sum (fun n => ind (n ∈ A)) = ∑ n ∈ Ico m M, ind (n ∈ A) / n := by
    show ∑ n ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, ind (n ∈ A) / n = _
    have : Ioc ⌊u⌋₊ ⌊v⌋₊ = Ico m M := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_Ico, hm, hM]; omega
    rw [this]
  have hle1 : ∑ n ∈ Ico m M, ind (n ∈ A) / n ≤ ∑ n ∈ Ico m M, φ n / n :=
    Finset.sum_le_sum fun n _ => div_le_div_of_nonneg_right (ind_A_le n) (Nat.cast_nonneg n)
  have hle2 := sum_le_int hφ0 hφ2 hm1 hmM
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun x => φ ⌊Real.exp x⌋₊) volume a b := fun a b =>
    Sm35.integrable_floor_exp (B := 2) (fun n => by rw [abs_of_nonneg (hφ0 n)]; exact hφ2 n) a b
  have hlu : Real.log u ≤ Real.log m := Real.log_le_log hu0 hum.le
  have hlv : Real.log v ≤ Real.log M := Real.log_le_log hv0 hvM.le
  have hmM' : Real.log m ≤ Real.log M := Real.log_le_log (by linarith) (by exact_mod_cast hmM)
  have hI1 : ∫ x in Real.log m..Real.log M, φ ⌊Real.exp x⌋₊ ≤
      ∫ x in Real.log u..Real.log M, φ ⌊Real.exp x⌋₊ :=
    intervalIntegral.integral_mono_interval hlu hmM' le_rfl
      (Filter.Eventually.of_forall fun x => hφ0 _) (hint _ _)
  have hI2 := intervalIntegral.integral_add_adjacent_intervals (hint (Real.log u) (Real.log v))
    (hint (Real.log v) (Real.log M))
  have hI3 : ∫ x in Real.log v..Real.log M, φ ⌊Real.exp x⌋₊ ≤ 2 * (Real.log M - Real.log v) := by
    have := intervalIntegral.integral_mono_on hlv (hint _ _) (intervalIntegrable_const (c := (2 : ℝ)))
      (fun x _ => hφ2 _)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have hI4 : Real.log M - Real.log v ≤ 1 / 2 := by
    rw [← Real.log_div (by linarith) hv0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one hv0.ne', div_le_iff₀ hv0]
    linarith
  have hlogd : Real.log (v / u) = Real.log v - Real.log u := Real.log_div hv0.ne' hu0.ne'
  have h2m : 2 / (m : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hM0 : (0 : ℝ) ≤ 2 / (M : ℝ) := by positivity
  rw [hsum] at hlb
  linarith

/-- The integers of a window as an `Ico`. -/
private theorem pts_eq_Ico (W : Win) : W.pts = Ico (⌊W.lo⌋₊ + 1) (⌊W.hi⌋₊ + 1) := by
  ext n; simp only [Win.pts, Finset.mem_Ioc, Finset.mem_Ico]; omega

/-- The sum over a window is at most the integral over a subinterval plus edges. -/
private theorem win_sum_le {g : ℕ → ℝ} (h0 : ∀ n, 0 ≤ g n) (h1 : ∀ n, g n ≤ 1) {W : Win}
    (hlt : W.lo < W.hi) {a b : ℝ}
    (ha : Real.log (⌊W.lo⌋₊ + 1 : ℕ) ≤ a) (hb : b ≤ Real.log (⌊W.hi⌋₊ + 1 : ℕ)) :
    W.sum g ≤ (∫ x in a..b, g ⌊Real.exp x⌋₊) + (a - Real.log (⌊W.lo⌋₊ + 1 : ℕ)) +
      (Real.log (⌊W.hi⌋₊ + 1 : ℕ) - b) + 1 := by
  have hm1 : 1 ≤ ⌊W.lo⌋₊ + 1 := by omega
  have hmM : ⌊W.lo⌋₊ + 1 ≤ ⌊W.hi⌋₊ + 1 := Nat.succ_le_succ (Nat.floor_mono hlt.le)
  have hs := sum_le_int h0 h1 hm1 hmM
  have hi := fun u v => Sm35.integrable_floor_exp (g := g) (B := 1)
    (fun n => by rw [abs_of_nonneg (h0 n)]; exact h1 n) u v
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hi (Real.log (⌊W.lo⌋₊ + 1 : ℕ)) a) (hi a b)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hi (Real.log (⌊W.lo⌋₊ + 1 : ℕ)) b) (hi b (Real.log (⌊W.hi⌋₊ + 1 : ℕ)))
  have e1 : ∫ x in Real.log (⌊W.lo⌋₊ + 1 : ℕ)..a, g ⌊Real.exp x⌋₊ ≤ a - Real.log (⌊W.lo⌋₊ + 1 : ℕ) := by
    have := intervalIntegral.integral_mono_on ha (hi _ _) (intervalIntegrable_const (c := (1 : ℝ)))
      (fun x _ => h1 _)
    simpa using this
  have e2 : ∫ x in b..Real.log (⌊W.hi⌋₊ + 1 : ℕ), g ⌊Real.exp x⌋₊ ≤ Real.log (⌊W.hi⌋₊ + 1 : ℕ) - b := by
    have := intervalIntegral.integral_mono_on hb (hi _ _) (intervalIntegrable_const (c := (1 : ℝ)))
      (fun x _ => h1 _)
    simpa using this
  have hmpos : (0 : ℝ) < ((⌊W.lo⌋₊ + 1 : ℕ) : ℝ) := by positivity
  have hMpos : (0 : ℝ) ≤ 1 / ((⌊W.hi⌋₊ + 1 : ℕ) : ℝ) := by positivity
  have hmle : 1 / ((⌊W.lo⌋₊ + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hmpos]; exact_mod_cast hm1
  rw [Win.sum, pts_eq_Ico]
  have e3 : (1 : ℝ) / ((⌊W.lo⌋₊ + 1 : ℕ) : ℝ) - 1 / ((⌊W.hi⌋₊ + 1 : ℕ) : ℝ) ≤ 1 := by linarith
  have e4 : (∫ x in Real.log (⌊W.lo⌋₊ + 1 : ℕ)..Real.log (⌊W.hi⌋₊ + 1 : ℕ), g ⌊Real.exp x⌋₊) =
      (∫ x in Real.log (⌊W.lo⌋₊ + 1 : ℕ)..a, g ⌊Real.exp x⌋₊) + (∫ x in a..b, g ⌊Real.exp x⌋₊) +
      ∫ x in b..Real.log (⌊W.hi⌋₊ + 1 : ℕ), g ⌊Real.exp x⌋₊ := by
    linarith
  simp only [one_div] at e3 hs
  linarith

/-- An integral over a subinterval is at most the sum over the window. -/
private theorem win_int_le {g : ℕ → ℝ} (h0 : ∀ n, 0 ≤ g n) (h1 : ∀ n, g n ≤ 1) {W : Win}
    (hlt : W.lo < W.hi) {a b : ℝ}
    (ha : Real.log (⌊W.lo⌋₊ + 1 : ℕ) ≤ a) (hab : a ≤ b) (hb : b ≤ Real.log (⌊W.hi⌋₊ + 1 : ℕ)) :
    (∫ x in a..b, g ⌊Real.exp x⌋₊) ≤ W.sum g := by
  have hm1 : 1 ≤ ⌊W.lo⌋₊ + 1 := by omega
  have hmM : ⌊W.lo⌋₊ + 1 ≤ ⌊W.hi⌋₊ + 1 := Nat.succ_le_succ (Nat.floor_mono hlt.le)
  have hi := fun u v => Sm35.integrable_floor_exp (g := g) (B := 1)
    (fun n => by rw [abs_of_nonneg (h0 n)]; exact h1 n) u v
  rw [Win.sum, pts_eq_Ico]
  refine le_trans ?_ (Sm35.int_floor h0 h1 hm1 hmM)
  exact intervalIntegral.integral_mono_interval ha hab hb (Filter.Eventually.of_forall fun x => h0 _) (hi _ _)

/-- Cauchy-Schwarz in the form `∫ |u| ≤ λ D` when `∫ u² ≤ λ² D` and `q - p ≤ D`. -/
private theorem l1_le {u : ℝ → ℝ} {p q lam D : ℝ} (hpq : p ≤ q) (hlam : 0 < lam) (hD : q - p ≤ D)
    (h1 : IntervalIntegrable (fun x => |u x|) volume p q)
    (h2 : IntervalIntegrable (fun x => u x ^ 2) volume p q)
    (hsq : ∫ x in p..q, u x ^ 2 ≤ lam ^ 2 * D) :
    ∫ x in p..q, |u x| ≤ lam * D := by
  have hpt : ∀ x ∈ Set.Icc p q, |u x| ≤ lam / 2 + u x ^ 2 / (2 * lam) := by
    intro x _
    rw [← sub_nonneg]
    have : lam / 2 + u x ^ 2 / (2 * lam) - |u x| = (|u x| - lam) ^ 2 / (2 * lam) := by
      have : u x ^ 2 = |u x| ^ 2 := (sq_abs _).symm
      rw [this]; field_simp; ring
    rw [this]; positivity
  have h3 := intervalIntegral.integral_mono_on hpq h1
    ((intervalIntegrable_const (c := lam / 2)).add (h2.div_const (2 * lam))) hpt
  rw [intervalIntegral.integral_add intervalIntegrable_const (h2.div_const (2 * lam))] at h3
  have h5 : ∫ x in p..q, u x ^ 2 / (2 * lam) = (∫ x in p..q, u x ^ 2) / (2 * lam) :=
    intervalIntegral.integral_div _ _
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h3
  rw [h5] at h3
  have h4 : (∫ x in p..q, u x ^ 2) / (2 * lam) ≤ lam / 2 * D := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  nlinarith

end E424
end

section
/-
# Section 9: helpers for Lemma 40, part 3

The core estimate of Lemma 40 for abstract functions: `g ∈ {0, 1}` (the step function `F (⌊e^x⌋)`),
`h` (the smoothed `F̄`), and `γ` (the exceptional set `G1`). If `g` is `≥ 1 - α + ...` on average over
every window `[z, z + L]`, and `h` is nearly constant on windows, then `g` is rarely `1`.
-/

open Finset MeasureTheory

namespace E424

/-- Bounded measurable functions are interval integrable along a window `z + x`, `x ∈ [0, L]`. -/
private theorem ii_shift {φ : ℝ → ℝ} (hφ : Measurable φ) {a b L M : ℝ} (hL : 0 ≤ L)
    (hM : ∀ x ∈ Set.Icc a (b + L), |φ x| ≤ M) {z : ℝ} (hz : z ∈ Set.Icc a b) :
    IntervalIntegrable (fun x => φ (z + x)) volume 0 L :=
  ii_of_bdd hL (hφ.comp (measurable_const.add measurable_id)) fun x hx =>
    hM _ ⟨by linarith [hz.1, hx.1], by linarith [hz.2, hx.2]⟩

set_option maxHeartbeats 800000 in
/-- Core estimate of Lemma 40. -/
private theorem core {g γ h : ℝ → ℝ} {α L a b R : ℝ} (hg : Measurable g) (hγ : Measurable γ)
    (hh : Measurable h) (hg01 : ∀ x, g x = 0 ∨ g x = 1) (hγ0 : ∀ x, 0 ≤ γ x) (hγ1 : ∀ x, γ x ≤ 1)
    (hh2 : ∀ x ∈ Set.Icc a (b + L), |h x| ≤ 2) (hα : 0 < α) (hL : 0 < L) (hab : a ≤ b)
    (hL3 : ∀ z ∈ Set.Icc a b, α * L - 3 ≤ ∫ x in z..(z + L), ((1 - g x) + γ x))
    (hR : ∀ x ∈ Set.Icc (0 : ℝ) L, ∫ z in a..b, |h z - h (z + x)| ≤ R) :
    α * (∫ z in a..b, g z) ≤ 2 * (∫ x in a..(b + L), |h x - g x|) + 3 * (b - a) / L +
      (∫ x in a..(b + L), γ x) + R := by
  have hg1 : ∀ x, |g x| ≤ 1 := fun x => by rcases hg01 x with h | h <;> simp [h]
  have hγ1' : ∀ x, |γ x| ≤ 1 := fun x => by rw [abs_of_nonneg (hγ0 x)]; exact hγ1 x
  have hu : Measurable fun x => |h x - g x| := (hh.sub hg).abs
  have hu3 : ∀ x ∈ Set.Icc a (b + L), |h x - g x| ≤ 3 := fun x hx => by
    calc |h x - g x| ≤ |h x| + |g x| := abs_sub _ _
      _ ≤ 3 := by linarith [hh2 x hx, hg1 x]
  set ψ : ℝ → ℝ := fun x => γ x + |h x - g x| with hψdef
  have hψm : Measurable ψ := hγ.add hu
  have hψ0 : ∀ x, 0 ≤ ψ x := fun x => add_nonneg (hγ0 x) (abs_nonneg _)
  have hψ4 : ∀ x ∈ Set.Icc a (b + L), |ψ x| ≤ 4 := fun x hx => by
    rw [abs_of_nonneg (hψ0 x)]; linarith [hγ1 x, hu3 x hx]
  have hLab : a ≤ b + L := by linarith
  -- per-window estimate
  have hwin : ∀ z ∈ Set.Icc a b, (∫ x in (0 : ℝ)..L, h (z + x)) ≤
      L * (1 - α) + 3 + ∫ x in (0 : ℝ)..L, ψ (z + x) := by
    intro z hz
    have ih := ii_shift hh hL.le hh2 hz
    have ig := ii_shift (M := 1) hg hL.le (fun x _ => hg1 x) hz
    have iγ := ii_shift (M := 1) hγ hL.le (fun x _ => hγ1' x) hz
    have iu := ii_shift (M := 3) hu hL.le (fun x hx => (abs_abs _).le.trans (hu3 x hx)) hz
    have h3 := hL3 z hz
    have e1 : ∫ x in z..(z + L), ((1 - g x) + γ x) =
        ∫ x in (0 : ℝ)..L, ((1 - g (z + x)) + γ (z + x)) := by
      have := intervalIntegral.integral_comp_add_left (a := 0) (b := L) (fun x => (1 - g x) + γ x) z
      simpa using this.symm
    rw [e1, intervalIntegral.integral_add (intervalIntegrable_const.sub ig) iγ,
      intervalIntegral.integral_sub intervalIntegrable_const ig] at h3
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at h3
    have h4 : ∫ x in (0 : ℝ)..L, h (z + x) ≤ ∫ x in (0 : ℝ)..L, (g (z + x) + |h (z + x) - g (z + x)|) :=
      intervalIntegral.integral_mono_on hL.le ih (ig.add iu) fun x _ => by
        have := le_abs_self (h (z + x) - g (z + x)); linarith
    rw [intervalIntegral.integral_add ig iu] at h4
    have h5 : ∫ x in (0 : ℝ)..L, ψ (z + x) =
        (∫ x in (0 : ℝ)..L, γ (z + x)) + ∫ x in (0 : ℝ)..L, |h (z + x) - g (z + x)| :=
      intervalIntegral.integral_add iγ iu
    linarith
  -- the averages
  set A : ℝ → ℝ := fun z => L⁻¹ * ∫ x in (0 : ℝ)..L, h (z + x) with hA
  set E : ℝ → ℝ := fun z => 3 / L + L⁻¹ * ∫ x in (0 : ℝ)..L, ψ (z + x) with hE
  have hAE : ∀ z ∈ Set.Icc a b, A z ≤ 1 - α + E z := by
    intro z hz
    have := hwin z hz
    simp only [hA, hE]
    have h1 := mul_le_mul_of_nonneg_left this (inv_nonneg.2 hL.le)
    calc L⁻¹ * ∫ x in (0 : ℝ)..L, h (z + x) ≤ L⁻¹ * (L * (1 - α) + 3 + ∫ x in (0 : ℝ)..L, ψ (z + x)) := h1
      _ = 1 - α + (3 / L + L⁻¹ * ∫ x in (0 : ℝ)..L, ψ (z + x)) := by field_simp; ring
  have hE0 : ∀ z ∈ Set.Icc a b, 0 ≤ E z := by
    intro z hz
    have : 0 ≤ ∫ x in (0 : ℝ)..L, ψ (z + x) :=
      intervalIntegral.integral_nonneg hL.le fun x _ => hψ0 _
    simp only [hE]; positivity
  have hpt : ∀ z ∈ Set.Icc a b, α * g z ≤ |h z - g z| + E z + |h z - A z| := by
    intro z hz
    have e0 := hE0 z hz
    have n1 := abs_nonneg (h z - g z)
    have n2 := abs_nonneg (h z - A z)
    rcases hg01 z with h0 | h0
    · rw [h0] at n1 ⊢
      linarith
    · rw [h0] at n1 ⊢
      have h1 := hAE z hz
      have h3 := le_abs_self (h z - A z)
      have h4 := neg_abs_le (h z - 1)
      linarith
  -- integrability
  have hψ4' := hψ4
  obtain ⟨hswap, hiE, -⟩ := swap_ii (M := 4) hab hL.le (G := fun z x => ψ (z + x))
    (hψm.comp measurable_add) fun z hz x hx => hψ4 _ ⟨by linarith [hz.1, hx.1], by linarith [hz.2, hx.2]⟩
  obtain ⟨-, hiA, -⟩ := swap_ii (M := 2) hab hL.le (G := fun z x => h (z + x))
    (hh.comp measurable_add) fun z hz x hx => hh2 _ ⟨by linarith [hz.1, hx.1], by linarith [hz.2, hx.2]⟩
  have iEab : IntervalIntegrable E volume a b :=
    intervalIntegrable_const.add (hiE.const_mul L⁻¹)
  have iAab : IntervalIntegrable A volume a b := hiA.const_mul L⁻¹
  have iuab : IntervalIntegrable (fun z => |h z - g z|) volume a b :=
    ii_of_bdd hab hu fun x hx => by rw [abs_abs]; exact hu3 x ⟨hx.1, by linarith [hx.2]⟩
  have ihab : IntervalIntegrable h volume a b :=
    ii_of_bdd hab hh fun x hx => hh2 x ⟨hx.1, by linarith [hx.2]⟩
  have igab : IntervalIntegrable g volume a b := ii_of_bdd (M := 1) hab hg fun x _ => hg1 x
  have hmain : ∫ z in a..b, α * g z ≤ ∫ z in a..b, (|h z - g z| + E z + |h z - A z|) :=
    intervalIntegral.integral_mono_on hab (igab.const_mul α) ((iuab.add iEab).add (ihab.sub iAab).abs)
      hpt
  rw [intervalIntegral.integral_add (iuab.add iEab) (ihab.sub iAab).abs,
    intervalIntegral.integral_add iuab iEab, intervalIntegral.integral_const_mul] at hmain
  -- the three pieces
  have hdev := avg_dev hh hab hL (M := 2) hh2 hR
  have hEint : ∫ z in a..b, E z ≤ 3 * (b - a) / L + ∫ x in a..(b + L), ψ x := by
    have h1 : ∫ z in a..b, E z = 3 / L * (b - a) + L⁻¹ * ∫ z in a..b, ∫ x in (0 : ℝ)..L, ψ (z + x) := by
      simp only [hE]
      rw [intervalIntegral.integral_add intervalIntegrable_const (hiE.const_mul L⁻¹),
        intervalIntegral.integral_const_mul]
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      ring
    have h2 := avg_le (M := 4) hψm hψ0 hab hL hψ4
    rw [h1]
    have h3 : L⁻¹ * ∫ z in a..b, ∫ x in (0 : ℝ)..L, ψ (z + x) ≤ ∫ x in a..(b + L), ψ x := by
      calc L⁻¹ * ∫ z in a..b, ∫ x in (0 : ℝ)..L, ψ (z + x) ≤ L⁻¹ * (L * ∫ x in a..(b + L), ψ x) :=
            mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hL.le)
        _ = _ := by field_simp
    have h4 : 3 / L * (b - a) = 3 * (b - a) / L := by ring
    linarith
  have hu_mono : ∫ z in a..b, |h z - g z| ≤ ∫ x in a..(b + L), |h x - g x| :=
    intervalIntegral.integral_mono_interval le_rfl hab (by linarith)
      (Filter.Eventually.of_forall fun x => abs_nonneg _)
      (ii_of_bdd hLab hu fun x hx => by rw [abs_abs]; exact hu3 x hx)
  have hψint : ∫ x in a..(b + L), ψ x = (∫ x in a..(b + L), γ x) + ∫ x in a..(b + L), |h x - g x| :=
    intervalIntegral.integral_add
      (ii_of_bdd (M := 1) hLab hγ fun x _ => hγ1' x)
      (ii_of_bdd hLab hu fun x hx => by rw [abs_abs]; exact hu3 x hx)
  linarith

end E424
end

section
/-
# Section 9 of the outline: L40 (assembly)
-/

open Finset MeasureTheory

namespace E424

set_option maxHeartbeats 1600000 in
/-- **Lemma 40.** `C` must not depend on `τ`. -/
private theorem L40 (hL3_in : ∃ α > (0 : ℝ), α ≤ 1 ∧ ∃ x0 ≥ (1 : ℝ), ∀ x ≥ x0, α * x ≤ (AIoc 0 x).card) (hPropD_G1 : ∀ (η : ℝ), 0 < η → ∀ (e : ℝ), 0 < e → ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → W.mu G1 ≤ e) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 1000) : ∃ C > 0, ∀ τ e : ℝ, 0 < τ → τ ≤ η / 4 → 0 < e →
    ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → W.len ≤ 21 / 10 * η * Real.log W.lo → ∀ ςn r0 : ℝ, 0 ≤ ςn → 0 ≤ r0 →
    L2err W ≤ ςn * W.len → (∀ x ∈ Set.Icc 0 (Lt W τ), rhoq W τ 0 x ≤ r0) →
      W.E F ≤ C * (r0 + Real.sqrt ςn + τ / η) + e := by
  obtain ⟨α, hα, hα1, x0, hx0, hL3⟩ := L3_int hL3_in
  obtain ⟨N1, hb⟩ := L35_bounds
  refine ⟨2 / α + 1, by positivity, fun τ e hτ hτη he => ?_⟩
  set e1 := α * e / 4 with he1
  have he1p : 0 < e1 := by positivity
  obtain ⟨N2, hD⟩ := hPropD_G1 η hη e1 he1p
  refine ⟨max (max N1 N2) (max x0 (Real.exp (30 / η + 15 / (2 * τ * e1) + 16 / (η * e)))), fun W hW _ ςn r0 hς hr0 hL2 hrho => ?_⟩
  have hlo1 : N1 ≤ W.lo := (le_max_left _ _).trans ((le_max_left _ _).trans hW.le_lo)
  have hlo2 : N2 ≤ W.lo := (le_max_right _ _).trans ((le_max_left _ _).trans hW.le_lo)
  have hlo3 : x0 ≤ W.lo := (le_max_left _ _).trans ((le_max_right _ _).trans hW.le_lo)
  have hlo4 := (le_max_right _ _).trans ((le_max_right _ _).trans hW.le_lo)
  have hT : 30 / η + 15 / (2 * τ * e1) + 16 / (η * e) ≤ Real.log W.lo := by
    have := Real.log_le_log (Real.exp_pos _) hlo4
    rwa [Real.log_exp] at this
  have hlo0 := hW.lo_pos
  have hhi0 := hW.hi_pos
  have hlt := hW.lo_lt
  have hlo1' : 1 ≤ W.lo := by linarith [hW.three_le]
  have hW2 : W.Adm η N2 := ⟨hW.three_le, hW.lo_lt, hlo2, hW.le_len, hW.len_le⟩
  have hmu : W.mu G1 ≤ e1 := hD W hW2
  have hT0 : 0 ≤ Real.log W.lo := by linarith [hW.one_lt_log]
  have t1 : 0 ≤ 30 / η := by positivity
  have t2 : 0 ≤ 15 / (2 * τ * e1) := by positivity
  have t3 : 0 ≤ 16 / (η * e) := by positivity
  have hT1 : 30 ≤ η * Real.log W.lo := by
    have : 30 / η ≤ Real.log W.lo := by linarith
    rwa [div_le_iff₀ hη, mul_comm] at this
  have hT2 : 15 ≤ 2 * τ * e1 * Real.log W.lo := by
    have : 15 / (2 * τ * e1) ≤ Real.log W.lo := by linarith
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have hT3 : 16 ≤ η * e * Real.log W.lo := by
    have : 16 / (η * e) ≤ Real.log W.lo := by linarith
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have hlen := hW.le_len
  have hlenp : 0 < W.len := by linarith
  have hL : Lt W τ = 0.4 * (τ * Real.log W.lo) := by
    show τ * (0.4 * Real.log W.lo) = _; ring
  have hLpos : 0 < Lt W τ := by rw [hL]; nlinarith [hW.one_lt_log]
  have hLlen : Lt W τ ≤ 0.1 * W.len := by
    rw [hL]
    have := mul_le_mul_of_nonneg_right hτη hT0
    linarith
  have hLe : 3 ≤ e1 * Lt W τ := by rw [hL]; linarith
  have hXe := Xlen_eq W τ hlo0 hhi0
  have hP : Xlen W τ = W.len - 6 - 2 * Lt W τ := rfl
  have hlenlog : W.len = Real.log W.hi - Real.log W.lo := Real.log_div hhi0.ne' hlo0.ne'
  have hPpos : 0 < Xlen W τ := by rw [hP]; linarith
  have hPlen : Xlen W τ ≤ W.len := by rw [hP]; linarith
  -- the ambient functions
  set T := Real.log W.lo with hTdef
  set L := Lt W τ with hLdef
  set a := T + 3 with hadef
  set b := Real.log W.hi - 3 - 2 * L with hbdef
  have hba : b - a = Xlen W τ := by linarith [hXe]
  have hab : a ≤ b := by linarith
  have hLb : b + L ≤ Real.log W.hi - 3 := by linarith
  set g : ℝ → ℝ := fun x => F ⌊Real.exp x⌋₊ with hgdef
  set γ : ℝ → ℝ := fun x => ind (⌊Real.exp x⌋₊ ∈ G1) with hγdef
  set h : ℝ → ℝ := Fb (Qs W.lo) with hhdef
  have hh2 : ∀ x ∈ Set.Icc a (b + L), |h x| ≤ 2 := by
    intro x hx
    obtain ⟨h0, h1, -⟩ := hb W.lo hlo1 x (by linarith [hx.1])
    have : W.lo ^ (-(0.4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlo1' (by norm_num)
    rw [abs_of_nonneg h0]; linarith
  have hR : ∀ x ∈ Set.Icc (0 : ℝ) L, ∫ z in a..b, |h z - h (z + x)| ≤ r0 * Xlen W τ := by
    intro x hx
    have := hrho x hx
    unfold rhoq at this
    rw [div_le_iff₀ hPpos] at this
    simpa [hhdef, hadef, hbdef, hTdef, hLdef] using this
  have hL3' : ∀ z ∈ Set.Icc a b, α * L - 3 ≤ ∫ x in z..(z + L), ((1 - g x) + γ x) := by
    intro z hz
    have hx0z : x0 ≤ Real.exp z := hlo3.trans (by
      rw [← Real.log_le_iff_le_exp hlo0]; linarith [hz.1])
    have := hL3 (Real.exp z) (Real.exp (z + L)) hx0z (Real.exp_le_exp.2 (by linarith))
    have e2 : Real.log (Real.exp (z + L) / Real.exp z) = L := by
      rw [← Real.exp_sub, Real.log_exp]; ring
    rw [e2, Real.log_exp, Real.log_exp] at this
    exact this
  have hcore := core (g := g) (γ := γ) (h := h) (α := α) (L := L) (a := a) (b := b)
    (R := r0 * Xlen W τ) (Sm35.measurable_floor_exp F) (Sm35.measurable_floor_exp fun n => ind (n ∈ G1))
    (measurable_Fb _) (fun x => f_eq_zero_or_one _) (fun x => ind_nonneg _) (fun x => ind_le_one _)
    hh2 hα hLpos hab hL3' hR
  -- `F̄` is bounded by 2 on all of `[a, ∞)`
  have hh2' : ∀ x, a ≤ x → |h x| ≤ 2 := by
    intro x hx
    obtain ⟨h0, h1, -⟩ := hb W.lo hlo1 x (by linarith)
    have : W.lo ^ (-(0.4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlo1' (by norm_num)
    rw [abs_of_nonneg h0]; linarith
  have hq : a ≤ Real.log W.hi - 3 := by linarith
  have hgm : Measurable g := Sm35.measurable_floor_exp F
  have hhm : Measurable h := measurable_Fb _
  have hg1 : ∀ x, |g x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (F_nonneg _)]; exact F_le_one _
  have hu3 : ∀ x, a ≤ x → |g x - h x| ≤ 3 := fun x hx =>
    (abs_sub _ _).trans (by linarith [hg1 x, hh2' x hx])
  -- (1) `L²` to `L¹`
  have hΔ : ∫ x in a..(b + L), |h x - g x| ≤ Real.sqrt ςn * W.len := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set lam := Real.sqrt ςn + ε / W.len with hlam
    have hlam0 : 0 < lam := by positivity
    have hlam2 : ςn ≤ lam ^ 2 := by
      have : Real.sqrt ςn ≤ lam := by rw [hlam]; have : 0 ≤ ε / W.len := by positivity
                                      linarith
      calc ςn = Real.sqrt ςn ^ 2 := (Real.sq_sqrt hς).symm
        _ ≤ lam ^ 2 := by gcongr
    have hii : ∀ φ : ℝ → ℝ, Measurable φ → (∀ x, a ≤ x → |φ x| ≤ 9) →
        IntervalIntegrable φ volume a (Real.log W.hi - 3) :=
      fun φ hφ hb9 => ii_of_bdd hq hφ fun x hx => hb9 x hx.1
    have hum : Measurable fun x => g x - h x := hgm.sub hhm
    have key := l1_le (u := fun x => g x - h x) hq hlam0 (D := W.len) (by linarith)
      (hii _ hum.abs fun x hx => by rw [abs_abs]; linarith [hu3 x hx])
      (hii _ (hum.pow_const 2) fun x hx => by
        rw [abs_of_nonneg (sq_nonneg _), sq]
        have := hu3 x hx
        have := abs_nonneg (g x - h x)
        nlinarith [abs_mul_abs_self (g x - h x)])
      (by
        have : (∫ x in a..(Real.log W.hi - 3), (g x - h x) ^ 2) = L2err W := rfl
        rw [this]
        calc L2err W ≤ ςn * W.len := hL2
          _ ≤ lam ^ 2 * W.len := mul_le_mul_of_nonneg_right hlam2 hlenp.le)
    have hmono : ∫ x in a..(b + L), |h x - g x| ≤ ∫ x in a..(Real.log W.hi - 3), |g x - h x| := by
      have e0 : ∀ x, |h x - g x| = |g x - h x| := fun x => abs_sub_comm _ _
      simp_rw [e0]
      exact intervalIntegral.integral_mono_interval le_rfl (by linarith) hLb
        (Filter.Eventually.of_forall fun x => abs_nonneg _)
        (hii _ hum.abs fun x hx => by rw [abs_abs]; linarith [hu3 x hx])
    have : lam * W.len = Real.sqrt ςn * W.len + ε := by rw [hlam]; field_simp
    linarith
  -- (2) the exceptional set
  have hm_le : ((⌊W.lo⌋₊ + 1 : ℕ) : ℝ) ≤ Real.exp a := by
    have h1 : ((⌊W.lo⌋₊ + 1 : ℕ) : ℝ) ≤ W.lo + 1 := by push_cast; linarith [Nat.floor_le hlo0.le]
    have h2 : Real.exp a = W.lo * Real.exp 3 := by
      rw [hadef, Real.exp_add, hTdef, Real.exp_log hlo0]
    have h3 := Real.add_one_le_exp (3 : ℝ)
    rw [h2]; nlinarith
  have hlogm : Real.log (⌊W.lo⌋₊ + 1 : ℕ) ≤ a := by
    rwa [Real.log_le_iff_le_exp (by positivity)]
  have hM_gt : W.hi < ((⌊W.hi⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one W.hi
  have hlogM : Real.log W.hi < Real.log (⌊W.hi⌋₊ + 1 : ℕ) := Real.log_lt_log hhi0 hM_gt
  have hΓ : ∫ x in a..(b + L), γ x ≤ e1 * W.len := by
    have := win_int_le (g := fun n => ind (n ∈ G1)) (fun n => ind_nonneg _) (fun n => ind_le_one _)
      hlt hlogm (by linarith : a ≤ b + L) (by linarith)
    refine this.trans ?_
    rw [Win.sum_eq_E_mul hlenp]
    exact mul_le_mul_of_nonneg_right hmu hlenp.le
  -- (3) the edge term
  have hedge : 3 * (b - a) / L ≤ e1 * W.len := by
    rw [div_le_iff₀ hLpos, hba]
    nlinarith [hLe, hPlen, hlenp]
  -- (4) from the sum to the integral
  have hlogm' : T ≤ Real.log (⌊W.lo⌋₊ + 1 : ℕ) := by
    refine Real.log_le_log hlo0 ?_
    push_cast; linarith [Nat.lt_floor_add_one W.lo]
  have hlogM2 : Real.log (⌊W.hi⌋₊ + 1 : ℕ) ≤ Real.log W.hi + 1 := by
    have hM2 : ((⌊W.hi⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * W.hi := by
      push_cast; linarith [Nat.floor_le hhi0.le, show 1 ≤ W.hi by linarith]
    calc Real.log (⌊W.hi⌋₊ + 1 : ℕ) ≤ Real.log (2 * W.hi) := Real.log_le_log (by positivity) hM2
      _ = Real.log 2 + Real.log W.hi := Real.log_mul (by norm_num) hhi0.ne'
      _ ≤ Real.log W.hi + 1 := by linarith [Real.log_two_lt_d9]
  have hsumF := win_sum_le (g := F) F_nonneg F_le_one hlt hlogm (b := b) (by linarith)
  -- (5) assembly
  have hX : α * ∫ z in a..b, g z ≤ W.len * (2 * Real.sqrt ςn + 2 * e1 + r0) := by
    have : r0 * Xlen W τ ≤ r0 * W.len := mul_le_mul_of_nonneg_left hPlen hr0
    linarith [hcore, hΔ, hΓ, hedge]
  have hXd : (∫ z in a..b, g z) ≤ W.len * ((2 * Real.sqrt ςn + r0) / α) + W.len * e / 2 := by
    have h1 : ∫ z in a..b, g z ≤ W.len * (2 * Real.sqrt ςn + 2 * e1 + r0) / α := by
      rw [le_div_iff₀ hα]; linarith
    have h2 : W.len * (2 * Real.sqrt ςn + 2 * e1 + r0) / α =
        W.len * ((2 * Real.sqrt ςn + r0) / α) + W.len * e / 2 := by
      rw [he1]; field_simp; ring
    linarith
  have hK : (2 * Real.sqrt ςn + r0) / α ≤ 2 / α * (r0 + Real.sqrt ςn) := by
    calc (2 * Real.sqrt ςn + r0) / α ≤ (2 * (r0 + Real.sqrt ςn)) / α :=
          div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg ςn]) hα.le
      _ = 2 / α * (r0 + Real.sqrt ςn) := by ring
  have hL2' : 2 * L ≤ 0.8 * (τ / η) * W.len := by
    rw [hL]
    have : τ * Real.log W.lo ≤ τ / η * W.len := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hη]
      linarith [mul_le_mul_of_nonneg_left hlen hτ.le]
    linarith
  have h8 : 8 ≤ W.len * e / 2 := by linarith [mul_le_mul_of_nonneg_right hlen he.le, hT3]
  have hK' := mul_le_mul_of_nonneg_left hK hlenp.le
  have hexp : W.len * (2 / α * (r0 + Real.sqrt ςn) + e + 0.8 * (τ / η)) =
      W.len * (2 / α * (r0 + Real.sqrt ςn)) + W.len * e + 0.8 * (τ / η) * W.len := by ring
  have hsum : W.sum F ≤ W.len * (2 / α * (r0 + Real.sqrt ςn) + e + 0.8 * (τ / η)) := by
    rw [hexp]
    linarith [hsumF, hXd, hlogm', hlogM2, hL2', h8, hK']
  unfold Win.E
  rw [div_le_iff₀ hlenp]
  have hpos : 0 ≤ 2 / α * (τ / η) + (r0 + Real.sqrt ςn) + 0.2 * (τ / η) := by positivity
  have hfin : ((2 / α + 1) * (r0 + Real.sqrt ςn + τ / η) + e) * W.len =
      W.len * (2 / α * (r0 + Real.sqrt ςn) + e + 0.8 * (τ / η)) +
        W.len * (2 / α * (τ / η) + (r0 + Real.sqrt ςn) + 0.2 * (τ / η)) := by ring
  rw [hfin]
  linarith [mul_nonneg hlenp.le hpos]

end E424
end

section
/-
# Section 9: low band (Lemmas 36-40), umbrella
-/
end

section
/-
# Proposition L, proved from Proposition G and Lemmas 10, 26, 27, 36, 38, 39, 40
-/

open Finset MeasureTheory Filter

namespace E424

set_option maxHeartbeats 1600000 in
/-- `β*_η = 0`. -/
private theorem beta_eq_zero (hL3_in : ∃ α > (0 : ℝ), α ≤ 1 ∧ ∃ x0 ≥ (1 : ℝ), ∀ x ≥ x0, α * x ≤ (AIoc 0 x).card) (hL10_in : ∃ cS > 0, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∃ Y0 : ℝ, ∀ Y ≥ Y0, ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 → ∃ S : Finset ℕ, MacroFam cS τ Y ρ S) (hPropD_G1 : ∀ (η : ℝ), 0 < η → ∀ (e : ℝ), 0 < e → ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → W.mu G1 ≤ e) (hL27_in : ∀ (η cS τ e : ℝ), 0 < η → η ≤ 1 / 1000 → 0 < cS → 0 < τ → τ ≤ 1 / 100 → 0 < e → ∃ N0 : ℝ, ∀ (β ε ε' Nε : ℝ), 0 ≤ ε → 0 ≤ ε' → Ext η β ε Nε → ∀ W : Win, W.Adm η N0 → W.len ≤ 4 * η * Real.log W.lo → β - ε' ≤ W.E F → ∀ κ : ℝ, 0.3 ≤ κ → κ ≤ 0.46 → Nε ≤ W.lo ^ (1 - κ * (1 + τ)) → ∀ (ρ : ℕ) (S : Finset ℕ), ρ = 53 ∨ ρ = 23 → MacroFam cS τ (W.lo ^ κ) ρ S → W.E (badCount S) / ms S ≤ ε + ε' + e ∧ β - ε' - e - 2 * τ / η ≤ (W.div (W.lo ^ κ)).E F) (hPropG_in : ∀ (η : ℝ), 0 < η → η ≤ 1 / 1000 → ∃ C > 0, ∀ e > 0, ∃ N0 : ℝ, ∀ (β ε ε' Nε : ℝ), 0 ≤ ε → 0 ≤ ε' → Ext η β ε Nε → ∀ W : Win, W.Adm η N0 → W.len ≤ 4 * η * Real.log W.lo → β - ε' ≤ W.E F → Nε ≤ W.lo ^ (1 / 2 : ℝ) → L2err W ≤ (C * (ε + ε') + e) * W.len) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 1000) (β : ℝ)
    (hup : ∀ ε > 0, ∃ N : ℝ, ∀ W : Win, W.Adm η N → W.E F ≤ β + ε)
    (hlow : ∀ ε > 0, ∀ N : ℝ, ∃ W : Win, W.Adm η N ∧ β - ε ≤ W.E F) : β ≤ 0 := by
  obtain ⟨cS, hcS, h10⟩ := hL10_in
  obtain ⟨CG, hCG, hG⟩ := hPropG_in η hη hη1
  obtain ⟨C36, hC36, h36⟩ := L36 η cS hη hη1 hcS
  obtain ⟨c1, hc1, h38⟩ := L38 cS hcS
  obtain ⟨C39, hC39, h39⟩ := L39 c1 hc1
  obtain ⟨C40, hC40, h40⟩ := L40 hL3_in hPropD_G1 η hη hη1
  refine le_of_forall_pos_le_add fun γ hγ => ?_
  rw [zero_add]
  -- `v`
  set w := min (1 / 2) (γ / (5 * C40 * C39)) with hw
  have hw0 : 0 < w := by positivity
  set v := w ^ 2 with hv
  have hv0 : 0 < v := by positivity
  have hsv : Real.sqrt v = w := Real.sqrt_sq hw0.le
  have hv4 : v ≤ 1 / 4 := by
    have : w ≤ 1 / 2 := min_le_left _ _
    rw [hv]; nlinarith
  have hvγ : C40 * (C39 * Real.sqrt v) ≤ γ / 5 := by
    rw [hsv]
    have : w ≤ γ / (5 * C40 * C39) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  -- `τ`
  set σy := (v / (4 * C36)) ^ 2 with hσy
  have hσy0 : 0 < σy := by positivity
  set τ := min (min (1 / 100) (η / 4)) (min (min (η * w) (γ * η / (5 * C40))) (σy * η / (4 * CG))) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 / 100 := (min_le_left _ _).trans (min_le_left _ _)
  have hτ2 : τ ≤ η / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hτ3 : τ ≤ η * Real.sqrt v := by
    rw [hsv]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτ4 : C40 * (τ / η) ≤ γ / 5 := by
    have : τ ≤ γ * η / (5 * C40) := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this
    rw [mul_div_assoc', div_le_iff₀ hη]; linarith
  have hτ5 : CG * (2 * τ / η) ≤ σy / 2 := by
    have : τ ≤ σy * η / (4 * CG) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    rw [mul_div_assoc', div_le_iff₀ hη]; linarith
  -- `δ`
  set σn := min ((v * τ / (4 * C36)) ^ 2) ((γ / (5 * C40)) ^ 2) with hσn
  have hσn0 : 0 < σn := by positivity
  set δ := min (min (γ / 5) (v / (12 * C36))) (min (σn / (2 * CG + 1)) (σy / (2 * (3 * CG + 1)))) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ γ / 5 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : C36 * (3 * δ) ≤ v / 4 := by
    have : δ ≤ v / (12 * C36) := (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hδ3 : CG * (δ + δ) + δ ≤ σn := by
    have : δ ≤ σn / (2 * CG + 1) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hδ4 : (3 * CG + 1) * δ ≤ σy / 2 := by
    have : δ ≤ σy / (2 * (3 * CG + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  -- thresholds
  obtain ⟨Nε, hext⟩ := hup δ hδ0
  obtain ⟨Y0, h10⟩ := h10 τ hτ0 (by linarith)
  obtain ⟨NG, hG⟩ := hG δ hδ0
  obtain ⟨N27, h27⟩ := hL27_in η cS τ δ hη hη1 hcS hτ0 hτ1 hδ0
  obtain ⟨N36, h36⟩ := h36 τ (v / 4) hτ0 hτ1 hτ2 (by positivity)
  obtain ⟨N38, h38⟩ := h38 η τ v hη hη1 hτ0 hτ1 hτ2 hv0 hv4
  obtain ⟨N39, h39⟩ := h39 η τ v hη hη1 hτ0 hτ2 hv0 hv4 hτ3
  obtain ⟨N40, h40⟩ := h40 τ (γ / 5) hτ0 hτ2 (by positivity)
  have ev : ∀ᶠ lo : ℝ in atTop, Y0 ≤ lo ^ (0.4 : ℝ) ∧ max 3 NG ≤ lo ^ (0.6 : ℝ) ∧ Nε ≤ lo ^ (0.3 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop Y0).and
      (((tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _).and
        ((tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop Nε))
  obtain ⟨Nv, hNv⟩ := eventually_atTop.mp ev
  obtain ⟨W, hW, hlen, hWE⟩ := L26 η hη hη1 β hlow δ hδ0
    (max Nv (max NG (max N27 (max N36 (max N38 (max N39 N40))))))
  obtain ⟨hY, hlo6, hlo3⟩ := hNv W.lo ((le_max_left _ _).trans hW.le_lo)
  have hlo := hW.lo_pos
  have hlo1 : 1 ≤ W.lo := by linarith [hW.three_le]
  have hl0 : 0 < Real.log W.lo := by linarith [hW.one_lt_log]
  have hηl : 0 < η * Real.log W.lo := by positivity
  have hL := hW.len_pos hη
  have hWG : W.Adm η NG := hW.mono (by simp)
  -- the family
  obtain ⟨S, hS⟩ := h10 (Y5 W) hY 53 (Or.inl rfl)
  -- the lower window
  have hY5 : 0 < Y5 W := Real.rpow_pos_of_pos hlo _
  have hdiv : W.lo / Y5 W = W.lo ^ (0.6 : ℝ) := by
    unfold Y5
    rw [div_eq_iff (Real.rpow_pos_of_pos hlo _).ne', ← Real.rpow_add hlo]
    norm_num
  have hlogdiv : Real.log (W.lo / Y5 W) = 0.6 * Real.log W.lo := by
    rw [hdiv, Real.log_rpow hlo]
  have hWy : (Wy W).Adm η NG := by
    refine Win.Adm.div hη.le hWG hlen (Real.one_le_rpow hlo1 (by norm_num)) ?_ ?_ ?_
    · rw [hdiv]; exact (le_max_left _ _).trans hlo6
    · rw [hdiv]; exact (le_max_right _ _).trans hlo6
    · rw [hlogdiv]; nlinarith
  have hWylen : (Wy W).len = W.len := Win.len_div hY5.ne'
  -- L27 at level `Y5`
  have hκ : Nε ≤ W.lo ^ (1 - 0.4 * (1 + τ)) :=
    hlo3.trans (Real.rpow_le_rpow_of_exponent_le hlo1 (by linarith))
  obtain ⟨hq, hWyE⟩ := h27 β δ δ Nε hδ0.le hδ0.le hext W (hW.mono (by simp)) (by linarith) hWE 0.4
    (by norm_num) (by norm_num) hκ 53 S (Or.inl rfl) hS
  -- Proposition G for both windows
  have hGn := hG β δ δ Nε hδ0.le hδ0.le hext W hWG (by linarith) hWE
    (hlo3.trans (Real.rpow_le_rpow_of_exponent_le hlo1 (by norm_num)))
  have hGy := hG β δ (δ + δ + 2 * τ / η) Nε hδ0.le (by positivity) hext (Wy W) hWy
    (by
      rw [hWylen]
      change W.len ≤ 4 * η * Real.log (W.lo / Y5 W)
      rw [hlogdiv]; linarith)
    (by change _ ≤ (W.div (Y5 W)).E F; unfold Y5; linarith)
    (by
      change Nε ≤ (W.lo / Y5 W) ^ (1 / 2 : ℝ)
      rw [hdiv, ← Real.rpow_mul hlo.le]
      norm_num
      norm_num at hlo3
      exact hlo3)
  rw [hWylen] at hGy
  set ςn := CG * (δ + δ) + δ with hςn
  set ςy := CG * (δ + (δ + δ + 2 * τ / η)) + δ with hςy
  have hςn0 : 0 ≤ ςn := by positivity
  have hςy0 : 0 ≤ ςy := by positivity
  have hςyσ : ςy ≤ σy := by
    have : ςy = (3 * CG + 1) * δ + CG * (2 * τ / η) := by rw [hςy]; ring
    linarith
  have hsn : Real.sqrt ςn ≤ v * τ / (4 * C36) :=
    (Real.sqrt_le_sqrt (hδ3.trans (min_le_left _ _))).trans (Real.sqrt_sq (by positivity)).le
  have hsn' : Real.sqrt ςn ≤ γ / (5 * C40) :=
    (Real.sqrt_le_sqrt (hδ3.trans (min_le_right _ _))).trans (Real.sqrt_sq (by positivity)).le
  have hsy : Real.sqrt ςy ≤ v / (4 * C36) :=
    (Real.sqrt_le_sqrt hςyσ).trans (Real.sqrt_sq (by positivity)).le
  have hd := h36 W (hW.mono (by simp)) hlen 53 S (Or.inl rfl) hS ςn ςy (δ + δ + δ) hςn0 hςy0 hGn hGy hq
  have hdv : (∑ s ∈ S, 1 / (s : ℝ) * dq W τ (Real.log s)) / ms S ≤ v := by
    refine hd.trans ?_
    have e1 : Real.sqrt ςn / τ ≤ v / (4 * C36) := by
      rw [div_le_iff₀ hτ0]; refine hsn.trans (le_of_eq ?_); ring
    have e2 : C36 * (v / (4 * C36)) = v / 4 := by field_simp
    have e3 : C36 * (Real.sqrt ςn / τ) ≤ v / 4 := by rw [← e2]; gcongr
    have e4 : C36 * Real.sqrt ςy ≤ v / 4 := by rw [← e2]; gcongr
    have e6 : C36 * (δ + δ + δ + Real.sqrt ςn / τ + Real.sqrt ςy) + v / 4 =
      C36 * (3 * δ) + C36 * (Real.sqrt ςn / τ) + C36 * Real.sqrt ςy + v / 4 := by ring
    rw [e6]; linarith
  obtain ⟨hUc, hUv⟩ := h38 W (hW.mono (by simp)) 53 S (Or.inl rfl) hS hdv
  have hρ := h39 W (hW.mono (by simp)) hUc hUv
  have hfin := h40 W (hW.mono (by simp)) hlen ςn (C39 * Real.sqrt v) hςn0 (by positivity) hGn hρ
  have e5 : C40 * Real.sqrt ςn ≤ γ / 5 := by
    calc C40 * Real.sqrt ςn ≤ C40 * (γ / (5 * C40)) := by gcongr
      _ = γ / 5 := by field_simp
  have e6 : C40 * (C39 * Real.sqrt v + Real.sqrt ςn + τ / η) + γ / 5 =
    C40 * (C39 * Real.sqrt v) + C40 * Real.sqrt ςn + C40 * (τ / η) + γ / 5 := by ring
  rw [e6] at hfin
  linarith

/-- **Proposition L** for `F`. -/
private theorem PropL_F (hL3_in : ∃ α > (0 : ℝ), α ≤ 1 ∧ ∃ x0 ≥ (1 : ℝ), ∀ x ≥ x0, α * x ≤ (AIoc 0 x).card) (hL10_in : ∃ cS > 0, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∃ Y0 : ℝ, ∀ Y ≥ Y0, ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 → ∃ S : Finset ℕ, MacroFam cS τ Y ρ S) (hPropD_G1 : ∀ (η : ℝ), 0 < η → ∀ (e : ℝ), 0 < e → ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → W.mu G1 ≤ e) (hL27_in : ∀ (η cS τ e : ℝ), 0 < η → η ≤ 1 / 1000 → 0 < cS → 0 < τ → τ ≤ 1 / 100 → 0 < e → ∃ N0 : ℝ, ∀ (β ε ε' Nε : ℝ), 0 ≤ ε → 0 ≤ ε' → Ext η β ε Nε → ∀ W : Win, W.Adm η N0 → W.len ≤ 4 * η * Real.log W.lo → β - ε' ≤ W.E F → ∀ κ : ℝ, 0.3 ≤ κ → κ ≤ 0.46 → Nε ≤ W.lo ^ (1 - κ * (1 + τ)) → ∀ (ρ : ℕ) (S : Finset ℕ), ρ = 53 ∨ ρ = 23 → MacroFam cS τ (W.lo ^ κ) ρ S → W.E (badCount S) / ms S ≤ ε + ε' + e ∧ β - ε' - e - 2 * τ / η ≤ (W.div (W.lo ^ κ)).E F) (hPropG_in : ∀ (η : ℝ), 0 < η → η ≤ 1 / 1000 → ∃ C > 0, ∀ e > 0, ∃ N0 : ℝ, ∀ (β ε ε' Nε : ℝ), 0 ≤ ε → 0 ≤ ε' → Ext η β ε Nε → ∀ W : Win, W.Adm η N0 → W.len ≤ 4 * η * Real.log W.lo → β - ε' ≤ W.E F → Nε ≤ W.lo ^ (1 / 2 : ℝ) → L2err W ≤ (C * (ε + ε') + e) * W.len) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 1000) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℝ, ∀ W : Win, W.Adm η N → W.E F ≤ ε := by
  obtain ⟨β, hβ0, hup, hlow⟩ := exists_beta η hη
  have hβ := beta_eq_zero hL3_in hL10_in hPropD_G1 hL27_in hPropG_in η hη hη1 β hup hlow
  obtain ⟨N, hN⟩ := hup ε hε
  exact ⟨N, fun W hW => (hN W hW).trans (by linarith)⟩

private theorem f_le_F_add (n : ℕ) : f n ≤ F n + ind (n ∈ G1) := by
  by_cases hU : n ∈ U
  · by_cases h : F n = f n
    · rw [h]; linarith [ind_nonneg (n ∈ G1)]
    · rw [ind_true (show n ∈ G1 from ⟨hU, h⟩)]; linarith [f_le_one n, F_nonneg n]
  · rw [f_eq_zero_of_not_U hU]; linarith [F_nonneg n, ind_nonneg (n ∈ G1)]

/-- **Proposition L.** -/
private theorem PropL (hL3_in : ∃ α > (0 : ℝ), α ≤ 1 ∧ ∃ x0 ≥ (1 : ℝ), ∀ x ≥ x0, α * x ≤ (AIoc 0 x).card) (hL10_in : ∃ cS > 0, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∃ Y0 : ℝ, ∀ Y ≥ Y0, ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 → ∃ S : Finset ℕ, MacroFam cS τ Y ρ S) (hPropD_G1 : ∀ (η : ℝ), 0 < η → ∀ (e : ℝ), 0 < e → ∃ N0 : ℝ, ∀ W : Win, W.Adm η N0 → W.mu G1 ≤ e) (hL27_in : ∀ (η cS τ e : ℝ), 0 < η → η ≤ 1 / 1000 → 0 < cS → 0 < τ → τ ≤ 1 / 100 → 0 < e → ∃ N0 : ℝ, ∀ (β ε ε' Nε : ℝ), 0 ≤ ε → 0 ≤ ε' → Ext η β ε Nε → ∀ W : Win, W.Adm η N0 → W.len ≤ 4 * η * Real.log W.lo → β - ε' ≤ W.E F → ∀ κ : ℝ, 0.3 ≤ κ → κ ≤ 0.46 → Nε ≤ W.lo ^ (1 - κ * (1 + τ)) → ∀ (ρ : ℕ) (S : Finset ℕ), ρ = 53 ∨ ρ = 23 → MacroFam cS τ (W.lo ^ κ) ρ S → W.E (badCount S) / ms S ≤ ε + ε' + e ∧ β - ε' - e - 2 * τ / η ≤ (W.div (W.lo ^ κ)).E F) (hPropG_in : ∀ (η : ℝ), 0 < η → η ≤ 1 / 1000 → ∃ C > 0, ∀ e > 0, ∃ N0 : ℝ, ∀ (β ε ε' Nε : ℝ), 0 ≤ ε → 0 ≤ ε' → Ext η β ε Nε → ∀ W : Win, W.Adm η N0 → W.len ≤ 4 * η * Real.log W.lo → β - ε' ≤ W.E F → Nε ≤ W.lo ^ (1 / 2 : ℝ) → L2err W ≤ (C * (ε + ε') + e) * W.len) (η : ℝ) (hη : 0 < η) (ε : ℝ) (hε : 0 < ε) : ∃ N : ℝ, ∀ W : Win, 3 ≤ W.lo → W.lo < W.hi →
    N ≤ W.lo → η * Real.log W.lo ≤ W.len → W.sum f ≤ ε * W.len := by
  set η' := min η (1 / 1000) with hη'
  have hη0 : 0 < η' := by positivity
  obtain ⟨N1, h1⟩ := PropL_F hL3_in hL10_in hPropD_G1 hL27_in hPropG_in η' hη0 (min_le_right _ _) (ε / 2) (by positivity)
  obtain ⟨N2, h2⟩ := hPropD_G1 η' hη0 (ε / 2) (by positivity)
  refine ⟨max N1 N2, fun W h3 hlt hN hl => ?_⟩
  have hl0 : 0 < Real.log W.lo := Real.log_pos (by linarith)
  refine cut_windows (N := max N1 N2) hη0 (min_le_right _ _) (show (21 / 10 : ℝ) ≤ 8 by norm_num) f
    (fun W' h3' hlt' hN' hl' hu' => ?_) W h3 hlt hN (le_trans ?_ hl)
  · have hA : W'.Adm η' (max N1 N2) := ⟨h3', hlt', hN', hl', hu'⟩
    have hL := hA.len_pos hη0
    rw [Win.sum_eq_E_mul hL]
    refine mul_le_mul_of_nonneg_right ?_ hL.le
    have e1 : W'.E f ≤ W'.E F + W'.mu G1 := by
      unfold Win.mu
      rw [← Win.E_add]
      exact Win.E_mono hL.le fun n _ => f_le_F_add n
    have e2 := h1 W' (hA.mono (le_max_left _ _))
    have e3 := h2 W' (hA.mono (le_max_right _ _))
    linarith
  · gcongr; exact min_le_left _ _

end E424
end

namespace OMA.R_Erdos424_erdos_424_variants_exact_density_R3_H1_R1

open Finset MeasureTheory
open Real (log logb smoothTransition sqrt exp)
open scoped Classical

def H1 : Prop :=
  let A := Erdos424.generatedSet
  let R := fun (z : ℝ) (n : ℕ) => ∀ p : ℕ, p.Prime → p ∣ n → z < p
  let m := fun S : Finset ℕ => ∑ s ∈ S, (1 : ℝ) / s
  (∃ α > (0 : ℝ), α ≤ 1 ∧ ∃ x0 ≥ (1 : ℝ), ∀ x ≥ x0,
    α * x ≤ ((Ioc 0 ⌊x⌋₊).filter (· ∈ A)).card) ∧
  (∃ c > (0 : ℝ), ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∃ Y0 : ℝ, ∀ Y ≥ Y0, ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 →
    ∃ S : Finset ℕ, (∀ s ∈ S, s ∈ A ∧ s % 54 = ρ ∧ Y ≤ s ∧ (s : ℝ) ≤ Y ^ (1 + τ) ∧ R (Y ^ (1 / 100 : ℝ)) s) ∧
      c * τ ≤ m S) ∧
  (∃ c > (0 : ℝ), ∃ z0 : ℝ, ∀ z ≥ z0, ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 →
    ∃ S : Finset ℕ, (∀ s ∈ S, z < s ∧ (s : ℝ) ≤ z ^ 200 ∧ R z s ∧ s ∈ A ∧ s % 54 = ρ ∧ z ^ 100 ≤ s) ∧
      c ≤ m S)

def H2 : Prop :=
  let A := Erdos424.generatedSet
  let F := fun n : ℕ => if 1 ≤ n ∧ 3 * n ∉ A then (1 : ℝ) else 0
  let E := fun (lo hi : ℝ) (g : ℕ → ℝ) => (∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, g n / n) / log (hi / lo)
  let Adm := fun (η N lo hi : ℝ) =>
    3 ≤ lo ∧ lo < hi ∧ N ≤ lo ∧ η * log lo ≤ log (hi / lo) ∧ log (hi / lo) ≤ 8 * η * log lo
  let R := fun (z : ℝ) (n : ℕ) => ∀ p : ℕ, p.Prime → p ∣ n → z < p
  let m := fun S : Finset ℕ => ∑ s ∈ S, (1 : ℝ) / s
  let bad := fun (S : Finset ℕ) (n : ℕ) => ∑ s ∈ S with s ∣ n, if F n ≠ F (n / s) then (1 : ℝ) else 0
  (∃ c > (0 : ℝ), ∃ z0 : ℝ, ∀ z ≥ z0, ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 →
    ∃ S : Finset ℕ, (∀ s ∈ S, z < s ∧ (s : ℝ) ≤ z ^ 200 ∧ R z s ∧ s ∈ A ∧ s % 54 = ρ ∧ z ^ 100 ≤ s) ∧ c ≤ m S) →
  (∀ η : ℝ, 0 < η → ∀ e : ℝ, 0 < e → ∃ N0 : ℝ, ∀ lo hi : ℝ, Adm η N0 lo hi →
    E lo hi (fun w => if 1 ≤ w ∧ w % 3 ≠ 1 ∧ F w ≠ (if 1 ≤ w ∧ w % 3 ≠ 1 ∧ w ∉ A then (1 : ℝ) else 0) then 1 else 0) ≤ e) ∧
  (∀ η c τ e : ℝ, 0 < η → η ≤ 1 / 1000 → 0 < c → 0 < τ → τ ≤ 1 / 100 → 0 < e →
    ∃ N0 : ℝ, ∀ β ε ε' Nε : ℝ, 0 ≤ ε → 0 ≤ ε' → (∀ a b, Adm η Nε a b → E a b F ≤ β + ε) →
    ∀ lo hi : ℝ, Adm η N0 lo hi → log (hi / lo) ≤ 4 * η * log lo → β - ε' ≤ E lo hi F →
    ∀ κ : ℝ, 0.3 ≤ κ → κ ≤ 0.46 → Nε ≤ lo ^ (1 - κ * (1 + τ)) →
    ∀ (ρ : ℕ) (S : Finset ℕ), ρ = 53 ∨ ρ = 23 →
    (∀ s ∈ S, s ∈ A ∧ s % 54 = ρ ∧ lo ^ κ ≤ s ∧ (s : ℝ) ≤ (lo ^ κ) ^ (1 + τ) ∧ R ((lo ^ κ) ^ (1 / 100 : ℝ)) s) →
    c * τ ≤ m S →
    E lo hi (bad S) / m S ≤ ε + ε' + e ∧ β - ε' - e - 2 * τ / η ≤ E (lo / lo ^ κ) (hi / lo ^ κ) F)

def H3 : Prop :=
  let A := Erdos424.generatedSet
  let F := fun n : ℕ => if 1 ≤ n ∧ 3 * n ∉ A then (1 : ℝ) else 0
  let E := fun (lo hi : ℝ) (g : ℕ → ℝ) => (∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, g n / n) / log (hi / lo)
  let Adm := fun (η N lo hi : ℝ) =>
    3 ≤ lo ∧ lo < hi ∧ N ≤ lo ∧ η * log lo ≤ log (hi / lo) ∧ log (hi / lo) ≤ 8 * η * log lo
  ∀ η : ℝ, 0 < η → η ≤ 1 / 1000 → ∃ C > (0 : ℝ), ∀ e > (0 : ℝ), ∃ N0 : ℝ,
    ∀ β ε ε' Nε : ℝ, 0 ≤ ε → 0 ≤ ε' → (∀ a b, Adm η Nε a b → E a b F ≤ β + ε) →
    ∀ lo hi : ℝ, Adm η N0 lo hi → log (hi / lo) ≤ 4 * η * log lo → β - ε' ≤ E lo hi F →
    Nε ≤ lo ^ (1 / 2 : ℝ) →
    ∫ x in (log lo + 3)..(log hi - 3),
      (F ⌊exp x⌋₊ - ∑ n ∈ Icc 1 ⌊exp (x + 1)⌋₊, F n / n * (lo ^ (0.59 : ℝ) * max 0 (1 - lo ^ (0.59 : ℝ) * |x - log n|))) ^ 2 ≤
    (C * (ε + ε') + e) * log (hi / lo)

theorem main : H1 → H2 → H3 → OMA.R_Erdos424_erdos_424_variants_exact_density_R3.H1 := by
  intro h1 h2 h3
  have hF : E424.F = fun n : ℕ => if 1 ≤ n ∧ 3 * n ∉ Erdos424.generatedSet then (1 : ℝ) else 0 :=
    funext E424.F_eq_clean
  have hf : E424.f = fun w : ℕ => if 1 ≤ w ∧ w % 3 ≠ 1 ∧ w ∉ Erdos424.generatedSet then (1 : ℝ) else 0 :=
    funext E424.f_eq_clean
  obtain ⟨hL3_raw, hL10_raw, hL11_raw⟩ := h1
  have hL3 : ∃ α > (0 : ℝ), α ≤ 1 ∧ ∃ x0 ≥ (1 : ℝ), ∀ x ≥ x0, α * x ≤ (E424.AIoc 0 x).card := by
    obtain ⟨α, hα, hα1, x0, hx0, h⟩ := hL3_raw
    exact ⟨α, hα, hα1, x0, hx0, fun x hx => by simpa [E424.AIoc, E424.A] using h x hx⟩
  have hL10 : ∃ cS > 0, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∃ Y0 : ℝ, ∀ Y ≥ Y0, ∀ ρ : ℕ, ρ = 53 ∨ ρ = 23 →
      ∃ S : Finset ℕ, E424.MacroFam cS τ Y ρ S := by
    obtain ⟨c, hc, h⟩ := hL10_raw
    refine ⟨c, hc, fun τ hτ hτ1 => ?_⟩
    obtain ⟨Y0, hY⟩ := h τ hτ hτ1
    refine ⟨Y0, fun Y hYY ρ hρ => ?_⟩
    obtain ⟨S, hSm, hSmass⟩ := hY Y hYY ρ hρ
    exact ⟨S, ⟨hSm, hSmass⟩⟩
  obtain ⟨hPropD_G1_raw, hL27_raw⟩ := h2 hL11_raw
  have hPropD_G1 : ∀ (η : ℝ), 0 < η → ∀ (e : ℝ), 0 < e → ∃ N0 : ℝ, ∀ W : E424.Win, W.Adm η N0 → W.mu E424.G1 ≤ e := by
    intro η hη e he
    obtain ⟨N0, hN0⟩ := hPropD_G1_raw η hη e he
    refine ⟨N0, fun W hW => ?_⟩
    have h := hN0 W.lo W.hi ⟨hW.three_le, hW.lo_lt, hW.le_lo, hW.le_len, hW.len_le⟩
    have hG1 : ∀ w : ℕ, E424.ind (w ∈ E424.G1) =
        if 1 ≤ w ∧ w % 3 ≠ 1 ∧ (if 1 ≤ w ∧ 3 * w ∉ Erdos424.generatedSet then (1 : ℝ) else 0) ≠
          (if 1 ≤ w ∧ w % 3 ≠ 1 ∧ w ∉ Erdos424.generatedSet then (1 : ℝ) else 0) then (1 : ℝ) else 0 := by
      intro w
      simp only [E424.ind, E424.G1, E424.U, Set.mem_ofPred_eq, hF, hf, and_assoc]
    simpa only [E424.Win.mu, E424.Win.E, E424.Win.sum, E424.Win.pts, E424.Win.len, hG1] using h
  have hL27 : ∀ (η cS τ e : ℝ), 0 < η → η ≤ 1 / 1000 → 0 < cS → 0 < τ → τ ≤ 1 / 100 → 0 < e →
      ∃ N0 : ℝ, ∀ (β ε ε' Nε : ℝ), 0 ≤ ε → 0 ≤ ε' → E424.Ext η β ε Nε →
      ∀ W : E424.Win, W.Adm η N0 → W.len ≤ 4 * η * Real.log W.lo → β - ε' ≤ W.E E424.F →
      ∀ κ : ℝ, 0.3 ≤ κ → κ ≤ 0.46 → Nε ≤ W.lo ^ (1 - κ * (1 + τ)) →
      ∀ (ρ : ℕ) (S : Finset ℕ), ρ = 53 ∨ ρ = 23 → E424.MacroFam cS τ (W.lo ^ κ) ρ S →
      W.E (E424.badCount S) / E424.ms S ≤ ε + ε' + e ∧ β - ε' - e - 2 * τ / η ≤ (W.div (W.lo ^ κ)).E E424.F := by
    intro η cS τ e hη hη1 hc hτ hτ1 he
    obtain ⟨N0, hN0⟩ := hL27_raw η cS τ e hη hη1 hc hτ hτ1 he
    refine ⟨N0, fun β ε ε' Nε hε hε' hext W hW hlen hβ κ hκ1 hκ2 hNε ρ S hρ hS => ?_⟩
    have hext' : ∀ a b : ℝ,
        (3 ≤ a ∧ a < b ∧ Nε ≤ a ∧ η * Real.log a ≤ Real.log (b / a) ∧ Real.log (b / a) ≤ 8 * η * Real.log a) →
        (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (if 1 ≤ n ∧ 3 * n ∉ Erdos424.generatedSet then (1 : ℝ) else 0) / n) / Real.log (b / a) ≤ β + ε := by
      intro a b hab
      have h := hext ⟨a, b⟩ ⟨hab.1, hab.2.1, hab.2.2.1, hab.2.2.2.1, hab.2.2.2.2⟩
      simpa only [E424.Win.E, E424.Win.sum, E424.Win.pts, E424.Win.len, hF] using h
    have hβ' : β - ε' ≤ (∑ n ∈ Finset.Ioc ⌊W.lo⌋₊ ⌊W.hi⌋₊, (if 1 ≤ n ∧ 3 * n ∉ Erdos424.generatedSet then (1 : ℝ) else 0) / n) / Real.log (W.hi / W.lo) := by
      simpa only [E424.Win.E, E424.Win.sum, E424.Win.pts, E424.Win.len, hF] using hβ
    have hres := hN0 β ε ε' Nε hε hε' hext' W.lo W.hi ⟨hW.three_le, hW.lo_lt, hW.le_lo, hW.le_len, hW.len_le⟩
      hlen hβ' κ hκ1 hκ2 hNε ρ S hρ hS.mem hS.mass
    simpa only [E424.Win.E, E424.Win.sum, E424.Win.pts, E424.Win.len, E424.Win.div,
      E424.badCount, E424.ms, E424.ind, hF] using hres
  have hPropG : ∀ (η : ℝ), 0 < η → η ≤ 1 / 1000 → ∃ C > 0, ∀ e > 0, ∃ N0 : ℝ,
      ∀ (β ε ε' Nε : ℝ), 0 ≤ ε → 0 ≤ ε' → E424.Ext η β ε Nε →
      ∀ W : E424.Win, W.Adm η N0 → W.len ≤ 4 * η * Real.log W.lo → β - ε' ≤ W.E E424.F →
      Nε ≤ W.lo ^ (1 / 2 : ℝ) → E424.L2err W ≤ (C * (ε + ε') + e) * W.len := by
    intro η hη hη1
    obtain ⟨C, hC, hG⟩ := h3 η hη hη1
    refine ⟨C, hC, fun e he => ?_⟩
    obtain ⟨N0, hN0⟩ := hG e he
    refine ⟨N0, fun β ε ε' Nε hε hε' hext W hW hlen hβ hNε => ?_⟩
    have hext' : ∀ a b : ℝ,
        (3 ≤ a ∧ a < b ∧ Nε ≤ a ∧ η * Real.log a ≤ Real.log (b / a) ∧ Real.log (b / a) ≤ 8 * η * Real.log a) →
        (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (if 1 ≤ n ∧ 3 * n ∉ Erdos424.generatedSet then (1 : ℝ) else 0) / n) / Real.log (b / a) ≤ β + ε := by
      intro a b hab
      have h := hext ⟨a, b⟩ ⟨hab.1, hab.2.1, hab.2.2.1, hab.2.2.2.1, hab.2.2.2.2⟩
      simpa only [E424.Win.E, E424.Win.sum, E424.Win.pts, E424.Win.len, hF] using h
    have hβ' : β - ε' ≤ (∑ n ∈ Finset.Ioc ⌊W.lo⌋₊ ⌊W.hi⌋₊, (if 1 ≤ n ∧ 3 * n ∉ Erdos424.generatedSet then (1 : ℝ) else 0) / n) / Real.log (W.hi / W.lo) := by
      simpa only [E424.Win.E, E424.Win.sum, E424.Win.pts, E424.Win.len, hF] using hβ
    have hres := hN0 β ε ε' Nε hε hε' hext' W.lo W.hi ⟨hW.three_le, hW.lo_lt, hW.le_lo, hW.le_len, hW.len_le⟩ hlen hβ' hNε
    simpa only [E424.L2err, E424.Fb, E424.Qs, E424.tri, E424.Win.len, hF] using hres
  intro η hη ε hε
  obtain ⟨N, hN⟩ := E424.PropL hL3 hL10 hPropD_G1 hL27 hPropG η hη ε hε
  refine ⟨N, fun lo hi h3 hlt hlo hlen => ?_⟩
  have h := hN ⟨lo, hi⟩ h3 hlt hlo hlen
  simpa only [E424.Win.sum, E424.Win.pts, E424.Win.len, hf] using h

end OMA.R_Erdos424_erdos_424_variants_exact_density_R3_H1_R1
