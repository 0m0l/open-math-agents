import OMAReductions.R_Erdos424_erdos_424_variants_exact_density_R3_H1_R1_H3_R1
import Mathlib

/-
Adapted from Dominik Opwis, Hofstadter's set has natural density 2/3.
Source: https://github.com/Dominik-O22/erdos424-density/tree/d60a2da731ba52bc0f9f6a06926595bd75979c32/E424
Licensed under the Apache License, Version 2.0. See LICENSE and
https://www.apache.org/licenses/LICENSE-2.0

Proof of R3.H1.R1.H3.R1.H3: Lemmas 31 and 33 (covering number of the bad set and high-frequency large sieve).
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
# Erdős 424: helpers for T5 (pointwise bound of `‖D t‖²` by a unit-window integral).
-/

open Finset MeasureTheory Set

namespace E424

/-- For a `C¹` function `D`, `‖D t‖²` is at most the integral of `‖D‖² + 2‖D‖‖D'‖` over the
unit window around `t`. -/
lemma pointwise_le_window (D D' : ℝ → ℂ) (hD : ∀ x, HasDerivAt D (D' x) x)
    (hD' : Continuous D') (t : ℝ) :
    ‖D t‖ ^ 2 ≤ ∫ u in Icc (t - 1 / 2) (t + 1 / 2), (‖D u‖ ^ 2 + 2 * ‖D u‖ * ‖D' u‖) := by
  have hDc : Continuous D := continuous_iff_continuousAt.2 fun x => (hD x).continuousAt
  set I : Set ℝ := Icc (t - 1 / 2) (t + 1 / 2) with hI
  set h : ℝ → ℝ := fun u => 2 * ‖D u‖ * ‖D' u‖ with hh
  have hhc : Continuous h := by simp only [hh]; fun_prop
  set g' : ℝ → ℝ := fun x => 2 * inner ℝ (D x) (D' x) with hg'
  have hg'c : Continuous g' := by
    simp only [hg']; exact continuous_const.mul (hDc.inner hD')
  have hg'h : ∀ x, |g' x| ≤ h x := fun x => by
    simp only [hg', hh, abs_mul]
    have := abs_real_inner_le_norm (D x) (D' x)
    rw [abs_two]; linarith [mul_comm ‖D x‖ ‖D' x‖]
  set K : ℝ := ∫ v in I, h v with hK
  have hIvol : volume I = 1 := by simp [hI]; norm_num
  have hIint : IntegrableOn (fun u => ‖D u‖ ^ 2) I := (by fun_prop : Continuous fun u => ‖D u‖ ^ 2).continuousOn.integrableOn_Icc
  have key : ∀ u ∈ I, ‖D t‖ ^ 2 ≤ ‖D u‖ ^ 2 + K := by
    intro u hu
    have hftc : ∫ v in u..t, g' v = ‖D t‖ ^ 2 - ‖D u‖ ^ 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => ‖D x‖ ^ 2)
        (fun x _ => (hD x).norm_sq) (hg'c.intervalIntegrable _ _)
    have h1 : ‖D t‖ ^ 2 - ‖D u‖ ^ 2 ≤ |∫ v in u..t, g' v| := by rw [hftc]; exact le_abs_self _
    rw [intervalIntegral.abs_integral_eq_abs_integral_uIoc] at h1
    have hsub : uIoc u t ⊆ I := by
      intro x hx
      rw [uIoc_eq_union] at hx
      simp only [hI, Set.mem_Icc] at hu ⊢
      rcases hx with hx | hx <;> simp only [Set.mem_Ioc] at hx <;> constructor <;> linarith [hx.1, hx.2]
    have hint : ∀ f : ℝ → ℝ, Continuous f → IntegrableOn f (uIoc u t) :=
      fun f hf => (hf.integrableOn_Icc (a := min u t) (b := max u t)).mono_set
        (by intro x hx; simp only [uIoc, Set.mem_Ioc, Set.mem_Icc] at hx ⊢; exact ⟨hx.1.le, hx.2⟩)
    have h2 : |∫ v in uIoc u t, g' v| ≤ ∫ v in uIoc u t, h v := by
      have := norm_integral_le_integral_norm (μ := volume.restrict (uIoc u t)) g'
      simp only [Real.norm_eq_abs] at this
      refine this.trans (integral_mono ?_ (hint _ hhc) hg'h)
      exact (hint _ hg'c).abs
    have h3 : ∫ v in uIoc u t, h v ≤ K :=
      setIntegral_mono_set (hhc.integrableOn_Icc) (Filter.Eventually.of_forall fun x => by
        simp only [hh]; positivity) (Filter.Eventually.of_forall hsub)
    linarith
  have hconst : ∫ _ in I, ‖D t‖ ^ 2 = ‖D t‖ ^ 2 := by
    simp [Measure.real, hIvol]
  calc ‖D t‖ ^ 2 = ∫ _ in I, ‖D t‖ ^ 2 := hconst.symm
    _ ≤ ∫ u in I, (‖D u‖ ^ 2 + K) :=
        setIntegral_mono_on (integrableOn_const (by simp [hIvol])) (hIint.add (integrableOn_const (by simp [hIvol])))
          measurableSet_Icc key
    _ = ∫ u in I, (‖D u‖ ^ 2 + h u) := by
        rw [integral_add hIint (integrableOn_const (by simp [hIvol])), integral_add hIint hhc.integrableOn_Icc]
        simp [Measure.real, hIvol, hK]
    _ = _ := rfl

/-- Termwise derivative of a Dirichlet polynomial in `t`. -/
lemma hasDerivAt_nit_sum (s : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ∑ n ∈ s, a n * nit n t)
      (∑ n ∈ s, (a n * (-(Real.log n : ℂ) * Complex.I)) * nit n t) t := by
  apply HasDerivAt.fun_sum
  intro n _
  have h1 : HasDerivAt (fun t : ℝ => -((t * Real.log n : ℝ) : ℂ) * Complex.I)
      (-(Real.log n : ℂ) * Complex.I) t := by
    have : HasDerivAt (fun t : ℝ => -(t * Real.log n)) (-Real.log n) t := by
      exact (hasDerivAt_mul_const (Real.log n)).neg
    have := (this.ofReal_comp).mul_const Complex.I
    simpa using this
  have h2 := (h1.cexp).const_mul (a n)
  unfold nit
  exact h2.congr_deriv (by ring)

end E424
end

section
/-
# Erdős 424: tool T5. Absolute existential constants; Mathlib only.
-/

open Finset MeasureTheory Set

namespace E424

/-- **T5**, discrete mean value at 1-separated points. -/
theorem T5_discrete_mean_value : ∃ C > 0, ∀ (N T : ℝ), 1 ≤ N → 1 ≤ T →
    ∀ (s : Finset ℕ) (a : ℕ → ℂ), (∀ n ∈ s, N ≤ n ∧ (n : ℝ) ≤ 16 * N) →
    ∀ τ : Finset ℝ, (∀ t ∈ τ, |t| ≤ T) → (∀ t ∈ τ, ∀ t' ∈ τ, t ≠ t' → 1 ≤ |t - t'|) →
    ∑ t ∈ τ, ‖∑ n ∈ s, a n * nit n t‖ ^ 2 ≤
      C * (T + N) * Real.log (2 * N) * ∑ n ∈ s, ‖a n‖ ^ 2 := by
  obtain ⟨C4, hC4pos, hC4⟩ := T4_mean_value
  refine ⟨20 * C4, by positivity, fun N T hN hT s a hs τ hτT hτsep => ?_⟩
  set S : ℝ := ∑ n ∈ s, ‖a n‖ ^ 2 with hS
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => by positivity
  set T' : ℝ := T + 1 / 2 with hT'
  set L : ℝ := Real.log (16 * N) with hL
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlog2N : Real.log 2 ≤ Real.log (2 * N) := Real.log_le_log (by norm_num) (by linarith)
  have hL1 : 1 ≤ L := by
    have : Real.log 2 ≤ Real.log (16 * N) := Real.log_le_log (by norm_num) (by linarith)
    have h16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have : Real.log 16 ≤ Real.log (16 * N) := Real.log_le_log (by norm_num) (by nlinarith)
    linarith
  have hL0 : 0 < L := by linarith
  have hL4 : L ≤ 4 * Real.log (2 * N) := by
    have : L = Real.log (2 * N) + 3 * Real.log 2 := by
      rw [hL, show 16 * N = 2 * N * 2 ^ 3 by ring, Real.log_mul (by positivity) (by positivity),
        Real.log_pow]; push_cast; ring
    linarith
  set D : ℝ → ℂ := fun t => ∑ n ∈ s, a n * nit n t with hD
  set b : ℕ → ℂ := fun n => a n * (-(Real.log n : ℂ) * Complex.I) with hb
  set D' : ℝ → ℂ := fun t => ∑ n ∈ s, b n * nit n t with hD'
  have hder : ∀ x, HasDerivAt D (D' x) x := fun x => hasDerivAt_nit_sum s a x
  have hcont : ∀ (c : ℕ → ℂ), Continuous fun t : ℝ => ∑ n ∈ s, c n * nit n t := fun c => by
    apply continuous_finsetSum; intro n _; unfold nit; fun_prop
  have hD'c : Continuous D' := hcont b
  have hDc : Continuous D := hcont a
  -- T4 for D and D'
  have hbs : ∀ n ∈ s, N ≤ n ∧ (n : ℝ) ≤ 16 * N := hs
  have hT'0 : 0 ≤ T' := by linarith
  have h4D : ∫ t in (-T')..T', ‖D t‖ ^ 2 ≤ C4 * (T' + N) * S := hC4 N T' hN hT'0 s a hs
  have hbsum : ∑ n ∈ s, ‖b n‖ ^ 2 ≤ L ^ 2 * S := by
    rw [hS, mul_sum]
    apply sum_le_sum
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := hN.trans (hs n hn).1
    have hlogn : Real.log n ≤ L := Real.log_le_log (by linarith) (by linarith [(hs n hn).2])
    have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg hn1
    have : ‖b n‖ = ‖a n‖ * Real.log n := by
      simp only [hb, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, abs_of_nonneg hlogn0]
    rw [this, mul_pow]
    have : Real.log n ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlogn0 hlogn 2
    nlinarith [sq_nonneg ‖a n‖]
  have h4D' : ∫ t in (-T')..T', ‖D' t‖ ^ 2 ≤ C4 * (T' + N) * (L ^ 2 * S) :=
    (hC4 N T' hN hT'0 s b hs).trans (by gcongr)
  -- pointwise
  set F2 : ℝ → ℝ := fun u => (1 + L) * ‖D u‖ ^ 2 + ‖D' u‖ ^ 2 / L with hF2
  have hF2c : Continuous F2 := by simp only [hF2]; fun_prop
  have hF2nn : ∀ u, 0 ≤ F2 u := fun u => by simp only [hF2]; positivity
  have hpt : ∀ t ∈ τ, ‖D t‖ ^ 2 ≤ ∫ u in Ioo (t - 1 / 2) (t + 1 / 2), F2 u := by
    intro t _
    rw [← integral_Icc_eq_integral_Ioo]
    refine (pointwise_le_window D D' hder hD'c t).trans ?_
    refine setIntegral_mono_on (Continuous.integrableOn_Icc (by fun_prop)) hF2c.integrableOn_Icc
      measurableSet_Icc fun u _ => ?_
    simp only [hF2]
    have : 2 * ‖D u‖ * ‖D' u‖ ≤ L * ‖D u‖ ^ 2 + ‖D' u‖ ^ 2 / L := by
      rw [← sub_nonneg]
      have : L * ‖D u‖ ^ 2 + ‖D' u‖ ^ 2 / L - 2 * ‖D u‖ * ‖D' u‖ = (L * ‖D u‖ - ‖D' u‖) ^ 2 / L := by
        field_simp; ring
      rw [this]; positivity
    linarith
  have hsum1 : ∑ t ∈ τ, ‖D t‖ ^ 2 ≤ ∑ t ∈ τ, ∫ u in Ioo (t - 1 / 2) (t + 1 / 2), F2 u :=
    sum_le_sum hpt
  have hdisj : Set.Pairwise (↑τ) (Function.onFun Disjoint fun t : ℝ => Ioo (t - 1 / 2) (t + 1 / 2)) := by
    intro t ht t' ht' hne
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hx hx'
    have := hτsep t ht t' ht' hne
    simp only [Set.mem_Ioo] at hx hx'
    have h1 : 1 ≤ |t - t'| := this
    rcases abs_cases (t - t') with h | h <;> linarith [h.1, h.2]
  have hbi : ∑ t ∈ τ, ∫ u in Ioo (t - 1 / 2) (t + 1 / 2), F2 u =
      ∫ u in ⋃ t ∈ τ, Ioo (t - 1 / 2) (t + 1 / 2), F2 u :=
    (integral_biUnion_finset τ (fun _ _ => measurableSet_Ioo) hdisj
      (fun _ _ => hF2c.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).symm
  have hsub : (⋃ t ∈ τ, Ioo (t - 1 / 2) (t + 1 / 2)) ⊆ Icc (-T') T' := by
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_Ioo] at hx
    obtain ⟨t, ht, h1, h2⟩ := hx
    have := abs_le.1 (hτT t ht)
    simp only [Set.mem_Icc, hT']
    constructor <;> linarith [this.1, this.2]
  have hmono : ∫ u in ⋃ t ∈ τ, Ioo (t - 1 / 2) (t + 1 / 2), F2 u ≤ ∫ u in Icc (-T') T', F2 u :=
    setIntegral_mono_set hF2c.integrableOn_Icc (Filter.Eventually.of_forall hF2nn)
      (Filter.Eventually.of_forall hsub)
  have hIcc : ∫ u in Icc (-T') T', F2 u = ∫ u in (-T')..T', F2 u := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
  have hsplit : ∫ u in (-T')..T', F2 u =
      (1 + L) * (∫ u in (-T')..T', ‖D u‖ ^ 2) + (∫ u in (-T')..T', ‖D' u‖ ^ 2) / L := by
    simp only [hF2]
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_div]
  have hTN : T' + N ≤ 2 * (T + N) := by linarith
  have hC4TN : 0 ≤ C4 * (T' + N) := by positivity
  have hfinal : (1 + L) * (∫ u in (-T')..T', ‖D u‖ ^ 2) + (∫ u in (-T')..T', ‖D' u‖ ^ 2) / L ≤
      (1 + 2 * L) * (C4 * (T' + N) * S) := by
    have e1 : (1 + L) * (∫ u in (-T')..T', ‖D u‖ ^ 2) ≤ (1 + L) * (C4 * (T' + N) * S) :=
      mul_le_mul_of_nonneg_left h4D (by linarith)
    have e2 : (∫ u in (-T')..T', ‖D' u‖ ^ 2) / L ≤ L * (C4 * (T' + N) * S) := by
      rw [div_le_iff₀ hL0]
      calc _ ≤ C4 * (T' + N) * (L ^ 2 * S) := h4D'
        _ = _ := by ring
    nlinarith
  have hlogs : 1 + 2 * L ≤ 10 * Real.log (2 * N) := by linarith
  have hM : 0 ≤ C4 * (T' + N) * S := by positivity
  calc ∑ t ∈ τ, ‖D t‖ ^ 2 ≤ (1 + 2 * L) * (C4 * (T' + N) * S) := by
        refine hsum1.trans ?_
        rw [hbi]
        exact hmono.trans (hIcc.le.trans (hsplit.le.trans hfinal))
    _ ≤ (10 * Real.log (2 * N)) * (C4 * (2 * (T + N)) * S) := by
        apply mul_le_mul hlogs _ hM (by linarith)
        gcongr
    _ = _ := by ring


end E424
end

section
/-
# Lemma 31 auxiliaries: coefficients of powers of a cell polynomial

For a finite set `S` of positive integers and `ℓ : ℕ`, the `ℓ`-th power of `∑_{s ∈ S} s^{-1-it}` is a
Dirichlet polynomial `∑_n (c(n)/n) n^{-it}`, where `c(n)` counts ordered `ℓ`-tuples in `S` with product `n`.
* `cardFactors_le_of_isFam`: a θ-family element has at most `200` prime factors.
* `card_divisors_cardFactors_le`: `#{d ∣ n : Ω d ≤ k} ≤ (Ω n + 1)^k`.
* `tupleCount_le`: `c(n) ≤ #{s ∈ S : s ∣ n}^(ℓ-1)`.
* `pow_sum_nit`: the expansion of the power.
-/

open Finset

namespace E424

/-- `z^{length L} ≤ ∏ L` when every entry of `L` is at least `z ≥ 0`. -/
theorem pow_length_le_prod_of_forall_le {z : ℝ} (hz : 0 ≤ z) :
    ∀ L : List ℕ, (∀ p ∈ L, z ≤ p) → z ^ L.length ≤ (L.prod : ℝ)
  | [], _ => by simp
  | p :: L, h => by
    have hp : z ≤ p := h p (by simp)
    have ih := pow_length_le_prod_of_forall_le hz L fun q hq => h q (by simp [hq])
    rw [List.length_cons, List.prod_cons, Nat.cast_mul, pow_succ']
    exact mul_le_mul hp ih (pow_nonneg hz _) (le_trans hz hp)

/-- Every element of a θ-family (`IsFam z`, `z ≥ 3`) has at most `200` prime factors, counted with
multiplicity, because each prime factor exceeds `z` and the element is at most `z^200`. -/
theorem cardFactors_le_of_isFam {z : ℝ} (hz : 3 ≤ z) {s : ℕ} (hs : z < s ∧ (s : ℝ) ≤ z ^ 200 ∧ Rough z s) :
    ArithmeticFunction.cardFactors s ≤ 200 := by
  obtain ⟨h1, h2, h3⟩ := hs
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at h1
    linarith
  have hL : ∀ p ∈ s.primeFactorsList, z ≤ p := fun p hp =>
    (h3 p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)).le
  have hpow := pow_length_le_prod_of_forall_le (by linarith) s.primeFactorsList hL
  rw [Nat.prod_primeFactorsList hs0] at hpow
  rw [ArithmeticFunction.cardFactors_apply]
  have hle : z ^ s.primeFactorsList.length ≤ z ^ 200 := hpow.trans h2
  exact_mod_cast (pow_le_pow_iff_right₀ (by linarith : (1 : ℝ) < z)).1 hle

/-- The divisors of `n` with at most `k` prime factors (with multiplicity) number at most
`(Ω n + 1)^k`. Each such `d ≠ 1` is `p * d'` with `p` a prime factor of `n` and `d'` of one fewer. -/
theorem card_divisors_cardFactors_le (n : ℕ) (hn : n ≠ 0) (k : ℕ) :
    ((n.divisors.filter fun d => ArithmeticFunction.cardFactors d ≤ k)).card ≤
      (ArithmeticFunction.cardFactors n + 1) ^ k := by
  induction k with
  | zero =>
    have hsub : n.divisors.filter (fun d => ArithmeticFunction.cardFactors d ≤ 0) ⊆ {1} := by
      intro d hd
      simp only [mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨hdn, -⟩, hk⟩ := hd
      have h0 : ArithmeticFunction.cardFactors d = 0 := by omega
      rcases ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.1 h0 with h | h
      · exact absurd (Nat.eq_zero_of_zero_dvd (h ▸ hdn)) (fun h' => hn h')
      · simp [h]
    simpa using (card_le_card hsub)
  | succ k ih =>
    set M := ArithmeticFunction.cardFactors n
    have hsub : n.divisors.filter (fun d => ArithmeticFunction.cardFactors d ≤ k + 1) ⊆
        insert 1 ((n.primeFactors ×ˢ (n.divisors.filter fun d => ArithmeticFunction.cardFactors d ≤ k)).image
          fun x => x.1 * x.2) := by
      intro d hd
      simp only [mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨hdn, -⟩, hk⟩ := hd
      by_cases h1 : d = 1
      · simp [h1]
      have hd0 : d ≠ 0 := fun h => hn (Nat.eq_zero_of_zero_dvd (h ▸ hdn))
      set p := d.minFac with hp_def
      have hpp : p.Prime := Nat.minFac_prime h1
      have hpd : p ∣ d := Nat.minFac_dvd d
      have hpn : p ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hpp, hpd.trans hdn, hn⟩
      have hdiv : d / p ∣ n := (Nat.div_dvd_of_dvd hpd).trans hdn
      have hdp0 : d / p ≠ 0 := fun h => hd0 (by
        rcases Nat.div_eq_zero_iff.1 h with h' | h'
        · exact absurd h' hpp.pos.ne'
        · exact absurd (Nat.le_of_dvd (by omega) hpd) (by omega))
      have hcard : ArithmeticFunction.cardFactors d = ArithmeticFunction.cardFactors p +
          ArithmeticFunction.cardFactors (d / p) := by
        rw [← ArithmeticFunction.cardFactors_mul hpp.ne_zero hdp0, Nat.mul_div_cancel' hpd]
      rw [ArithmeticFunction.cardFactors_apply_prime hpp] at hcard
      have hk' : ArithmeticFunction.cardFactors (d / p) ≤ k := by omega
      refine mem_insert_of_mem (mem_image.2 ⟨(p, d / p), mem_product.2 ⟨hpn, ?_⟩, Nat.mul_div_cancel' hpd⟩)
      exact mem_filter.2 ⟨Nat.mem_divisors.2 ⟨hdiv, hn⟩, hk'⟩
    have hprime : n.primeFactors.card ≤ M :=
      (List.toFinset_card_le _).trans (le_of_eq ArithmeticFunction.cardFactors_apply.symm)
    calc _ ≤ (insert 1 ((n.primeFactors ×ˢ (n.divisors.filter fun d => ArithmeticFunction.cardFactors d ≤ k)).image
          fun x => x.1 * x.2)).card := card_le_card hsub
      _ ≤ 1 + (n.primeFactors ×ˢ (n.divisors.filter fun d => ArithmeticFunction.cardFactors d ≤ k)).card := by
          exact (card_insert_le _ _).trans (by
            rw [add_comm 1]; exact Nat.add_le_add_right card_image_le 1)
      _ = 1 + n.primeFactors.card * (n.divisors.filter fun d => ArithmeticFunction.cardFactors d ≤ k).card := by
          rw [card_product]
      _ ≤ 1 + M * (M + 1) ^ k := by
          exact Nat.add_le_add_left (Nat.mul_le_mul hprime ih) 1
      _ ≤ (M + 1) ^ (k + 1) := by
          have h1 : 1 ≤ (M + 1) ^ k := Nat.one_le_pow _ _ (by omega)
          rw [pow_succ]
          nlinarith

/-- The number of ordered `ℓ`-tuples of `S` with product `n ≠ 0` (with `S` positive). -/
noncomputable def tupleCount (S : Finset ℕ) (ℓ n : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin ℓ => S).filter fun f => ∏ i, f i = n).card

/-- `c(n) ≤ #{s ∈ S : s ∣ n}^(ℓ - 1)`: the last entry of an `ℓ`-tuple with product `n` is determined by the
others. Stated with `ℓ + 1` entries. -/
theorem tupleCount_le (S : Finset ℕ) (hS : ∀ s ∈ S, s ≠ 0) (ℓ n : ℕ) :
    tupleCount S (ℓ + 1) n ≤ ((S.filter (· ∣ n)).card) ^ ℓ := by
  unfold tupleCount
  have hmaps : ∀ f ∈ (Fintype.piFinset fun _ : Fin (ℓ + 1) => S).filter (fun f => ∏ i, f i = n),
      (fun i : Fin ℓ => f i.castSucc) ∈ Fintype.piFinset fun _ : Fin ℓ => S.filter (· ∣ n) := by
    intro f hf
    obtain ⟨hf1, hf2⟩ := mem_filter.1 hf
    refine Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨Fintype.mem_piFinset.1 hf1 _, ?_⟩
    rw [← hf2]
    exact Finset.dvd_prod_of_mem f (mem_univ _)
  have hinj : Set.InjOn (fun f : Fin (ℓ + 1) → ℕ => fun i : Fin ℓ => f i.castSucc)
      ↑((Fintype.piFinset fun _ : Fin (ℓ + 1) => S).filter (fun f => ∏ i, f i = n)) := by
    intro f hf g hg hfg
    simp only [coe_filter, Fintype.mem_piFinset, Set.mem_ofPred_eq] at hf hg
    have hfg' : ∀ i : Fin ℓ, f i.castSucc = g i.castSucc := fun i => congrFun hfg i
    have hP : (∏ i : Fin ℓ, f i.castSucc) = ∏ i : Fin ℓ, g i.castSucc :=
      Finset.prod_congr rfl fun i _ => hfg' i
    have hlast : f (Fin.last ℓ) = g (Fin.last ℓ) := by
      have hf' := hf.2
      have hg' := hg.2
      rw [Fin.prod_univ_castSucc] at hf' hg'
      rw [hP] at hf'
      have hpos : (∏ i : Fin ℓ, g i.castSucc) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun i _ => hS _ (hg.1 _)
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hpos) (hf'.trans hg'.symm)
    funext i
    refine Fin.lastCases ?_ (fun j => hfg' j) i
    exact hlast
  have := card_le_card_of_injOn _ hmaps hinj
  simpa [Fintype.card_piFinset, Finset.prod_const] using this

/-- `nit` turns a product of nonzero naturals into the product of the `nit` values. -/
theorem nit_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) (t : ℝ) :
    nit (∏ i ∈ s, f i) t = ∏ i ∈ s, nit (f i) t := by
  unfold nit
  rw [Nat.cast_prod, Real.log_prod (fun i hi => by exact_mod_cast hf i hi), ← Complex.exp_sum]
  congr 1
  push_cast
  simp [Finset.mul_sum, Finset.sum_mul, Finset.sum_neg_distrib]

/-- The `ℓ`-th power of the cell sum `∑_{s ∈ S} s^{-1} s^{-it}` is the Dirichlet polynomial
`∑_n (c(n)/n) n^{-it}`, `c(n) = tupleCount S ℓ n` counting ordered `ℓ`-tuples with product `n`. -/
theorem pow_sum_nit (S : Finset ℕ) (hS : ∀ s ∈ S, s ≠ 0) (ℓ : ℕ) (t : ℝ) :
    (∑ s ∈ S, ((1 / (s : ℝ) : ℝ) : ℂ) * nit s t) ^ ℓ =
      ∑ n ∈ (Fintype.piFinset fun _ : Fin ℓ => S).image (fun f => ∏ i, f i),
        ((tupleCount S ℓ n : ℕ) : ℂ) / (n : ℂ) * nit n t := by
  set P := Fintype.piFinset fun _ : Fin ℓ => S with hP
  have hnz : ∀ x ∈ P, ∀ i, x i ≠ 0 := fun x hx i => hS _ (Fintype.mem_piFinset.1 hx i)
  have hpow : (∑ s ∈ S, ((1 / (s : ℝ) : ℝ) : ℂ) * nit s t) ^ ℓ =
      ∏ _i : Fin ℓ, ∑ s ∈ S, ((1 / (s : ℝ) : ℝ) : ℂ) * nit s t := by
    simp [Finset.prod_const]
  have key : ∀ x ∈ P, ∏ i, ((1 / (x i : ℝ) : ℝ) : ℂ) * nit (x i) t =
      (1 / ((∏ i, x i : ℕ) : ℂ)) * nit (∏ i, x i) t := by
    intro x hx
    rw [nit_prod _ _ (fun i _ => hnz x hx i), Finset.prod_mul_distrib]
    congr 1
    push_cast
    simp
  rw [hpow, Finset.prod_univ_sum, Finset.sum_congr rfl key,
    ← Finset.sum_fiberwise_of_maps_to (g := fun f => ∏ i, f i)
      (t := P.image fun f => ∏ i, f i) fun x hx => mem_image_of_mem _ hx]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hc : ∀ x ∈ P.filter (fun f => ∏ i, f i = n),
      (1 / ((∏ i, x i : ℕ) : ℂ)) * nit (∏ i, x i) t = (1 / (n : ℂ)) * nit n t := by
    intro x hx
    rw [(mem_filter.1 hx).2]
  rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, tupleCount]
  rw [hP]
  ring

/-- The elements of a θ-family dividing `n` number at most `(Ω n + 1)^200`. -/
theorem card_filter_dvd_le {z : ℝ} (hz : 3 ≤ z) {S : Finset ℕ} (hS : IsFam z S) {n : ℕ} (hn : n ≠ 0) :
    (S.filter (· ∣ n)).card ≤ (ArithmeticFunction.cardFactors n + 1) ^ 200 :=
  (card_le_card fun s hs => by
    obtain ⟨hsS, hsn⟩ := mem_filter.1 hs
    exact mem_filter.2 ⟨Nat.mem_divisors.2 ⟨hsn, hn⟩, cardFactors_le_of_isFam hz (hS s hsS)⟩).trans
    (card_divisors_cardFactors_le n hn 200)

/-- Main coefficient bound for Lemma 31: for a θ-family `S` at `z ≥ 3`, the number of ordered
`(ℓ+1)`-tuples in `S` with product `n` is at most `((Ω n + 1)^200)^ℓ`. -/
theorem tupleCount_le_isFam {z : ℝ} (hz : 3 ≤ z) {S : Finset ℕ} (hS : IsFam z S) (ℓ : ℕ) {n : ℕ}
    (hn : n ≠ 0) :
    tupleCount S (ℓ + 1) n ≤ ((ArithmeticFunction.cardFactors n + 1) ^ 200) ^ ℓ := by
  have hS0 : ∀ s ∈ S, s ≠ 0 := fun s hs h0 => by
    have := (hS s hs).1
    rw [h0] at this
    norm_num at this
    linarith
  exact (tupleCount_le S hS0 ℓ n).trans (Nat.pow_le_pow_left (card_filter_dvd_le hz hS hn) ℓ)

end E424
end

section
/-
# Lemma 31 auxiliaries, part 2

* `blocks_bound`: T5 applied block by block on `[N 16^j, N 16^{j+1})`, combined by Cauchy-Schwarz.
* `card_le_of_separated`: counting integers `k` with a point of `E` in `[k, k+1)` via two parity classes.
-/

open Finset

namespace E424

/-- T5 over all of `[N, R]`: split into `≤ log(R/N) + 1` blocks `[N 16^j, N 16^{j+1})` and use
Cauchy-Schwarz over the blocks. The coefficients satisfy `‖a n‖ ≤ cmax / n` and have total mass `≤ 1`. -/
theorem blocks_bound : ∃ C > 0, ∀ (N R T : ℝ), 1 ≤ N → 1 ≤ T → T ≤ N → N ≤ R →
    ∀ (𝒩 : Finset ℕ) (a : ℕ → ℂ) (cmax : ℝ), 0 ≤ cmax → (∀ n ∈ 𝒩, N ≤ n ∧ (n : ℝ) ≤ R) →
    (∀ n ∈ 𝒩, ‖a n‖ ≤ cmax / n) → ∑ n ∈ 𝒩, ‖a n‖ ≤ 1 →
    ∀ τ : Finset ℝ, (∀ t ∈ τ, |t| ≤ T) → (∀ t ∈ τ, ∀ t' ∈ τ, t ≠ t' → 1 ≤ |t - t'|) →
    ∑ t ∈ τ, ‖∑ n ∈ 𝒩, a n * nit n t‖ ^ 2 ≤
      (Real.log (R / N) + 1) * (2 * C * Real.log (2 * R)) * cmax := by
  obtain ⟨C, hC, h5⟩ := T5_discrete_mean_value
  refine ⟨C, hC, fun N R T hN hT hTN hNR 𝒩 a cmax hc hrange ha hmass τ hτT hsep => ?_⟩
  have hN0 : 0 < N := by linarith
  have hl16 : (1 : ℝ) ≤ Real.log 16 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have hl16' : 0 < Real.log 16 := by linarith
  -- block index
  set j : ℕ → ℕ := fun n => ⌊Real.log ((n : ℝ) / N) / Real.log 16⌋₊ with hj
  have hnpos : ∀ n ∈ 𝒩, 0 < (n : ℝ) := fun n hn => by linarith [(hrange n hn).1]
  have hy : ∀ n ∈ 𝒩, 0 ≤ Real.log ((n : ℝ) / N) / Real.log 16 := fun n hn => by
    apply div_nonneg _ hl16'.le
    apply Real.log_nonneg
    rw [le_div_iff₀ hN0]; linarith [(hrange n hn).1]
  -- n lies in [N 16^j, N 16^(j+1))
  have hblock : ∀ n ∈ 𝒩, N * 16 ^ j n ≤ n ∧ (n : ℝ) ≤ 16 * (N * 16 ^ j n) := by
    intro n hn
    have h1 := Nat.floor_le (hy n hn)
    have h2 := Nat.lt_floor_add_one (Real.log ((n : ℝ) / N) / Real.log 16)
    have hnN : 0 < (n : ℝ) / N := div_pos (hnpos n hn) hN0
    rw [le_div_iff₀ hl16'] at h1
    rw [div_lt_iff₀ hl16'] at h2
    have e1 : ((16 : ℝ) ^ j n) ≤ (n : ℝ) / N := by
      rw [← Real.log_le_log_iff (by positivity) hnN, Real.log_pow]; exact h1
    have e2 : (n : ℝ) / N ≤ 16 ^ (j n + 1) := by
      rw [← Real.log_le_log_iff hnN (by positivity), Real.log_pow]; push_cast; exact h2.le
    constructor
    · rw [le_div_iff₀ hN0] at e1; linarith
    · rw [div_le_iff₀ hN0] at e2; rw [pow_succ] at e2; linarith
  have hjmem : ∀ n ∈ 𝒩, j n ∈ range (⌊Real.log (R / N)⌋₊ + 1) := by
    intro n hn
    rw [mem_range, Nat.lt_succ_iff]
    apply Nat.le_floor
    have h1 := Nat.floor_le (hy n hn)
    have h3 : Real.log ((n : ℝ) / N) ≤ Real.log (R / N) :=
      Real.log_le_log (div_pos (hnpos n hn) hN0) (div_le_div_of_nonneg_right (hrange n hn).2 hN0.le)
    have h4 : Real.log ((n : ℝ) / N) / Real.log 16 ≤ Real.log (R / N) :=
      (div_le_self (Real.log_nonneg (by rw [le_div_iff₀ hN0]; linarith [(hrange n hn).1])) hl16).trans h3
    exact (show (j n : ℝ) ≤ _ from h1).trans h4
  set blk : ℕ → Finset ℕ := fun i => 𝒩.filter fun n => j n = i with hblk
  have hsplit : ∀ t, ∑ n ∈ 𝒩, a n * nit n t = ∑ i ∈ range (⌊Real.log (R / N)⌋₊ + 1),
      ∑ n ∈ blk i, a n * nit n t := fun t =>
    (Finset.sum_fiberwise_of_maps_to (g := j) hjmem _).symm
  have hlogR : 0 ≤ Real.log (2 * R) := Real.log_nonneg (by linarith)
  -- per block bound
  have hper : ∀ i ∈ range (⌊Real.log (R / N)⌋₊ + 1),
      ∑ t ∈ τ, ‖∑ n ∈ blk i, a n * nit n t‖ ^ 2 ≤
        2 * C * Real.log (2 * R) * cmax * ∑ n ∈ blk i, ‖a n‖ := by
    intro i _
    rcases (blk i).eq_empty_or_nonempty with he | hne
    · simp [he]
    set M := N * 16 ^ i with hM
    have hM1 : N ≤ M := le_mul_of_one_le_right hN0.le (one_le_pow₀ (by norm_num))
    have hMn : ∀ n ∈ blk i, M ≤ n ∧ (n : ℝ) ≤ 16 * M := fun n hn => by
      obtain ⟨hn1, hn2⟩ := mem_filter.1 hn
      have := hblock n hn1
      rw [hn2] at this
      exact this
    obtain ⟨n0, hn0⟩ := hne
    have hMR : M ≤ R := (hMn n0 hn0).1.trans (hrange n0 (mem_filter.1 hn0).1).2
    have hbound := h5 M T (by linarith) hT (blk i) a hMn τ hτT hsep
    have hlogM : Real.log (2 * M) ≤ Real.log (2 * R) :=
      Real.log_le_log (by linarith) (by linarith)
    have hsq : ∑ n ∈ blk i, ‖a n‖ ^ 2 ≤ cmax / M * ∑ n ∈ blk i, ‖a n‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have h1 := ha n (mem_filter.1 hn).1
      have h2 : cmax / n ≤ cmax / M := div_le_div_of_nonneg_left hc (by linarith) (hMn n hn).1
      calc ‖a n‖ ^ 2 = ‖a n‖ * ‖a n‖ := sq _
        _ ≤ cmax / M * ‖a n‖ := mul_le_mul_of_nonneg_right (h1.trans h2) (norm_nonneg _)
        _ = _ := by ring
    have hMpos : 0 < M := by linarith
    calc _ ≤ C * (T + M) * Real.log (2 * M) * ∑ n ∈ blk i, ‖a n‖ ^ 2 := hbound
      _ ≤ C * (2 * M) * Real.log (2 * R) * (cmax / M * ∑ n ∈ blk i, ‖a n‖) := by
        have hlM : 0 ≤ Real.log (2 * M) := Real.log_nonneg (by linarith)
        gcongr
        linarith
      _ = _ := by field_simp
  have hcs : ∀ t, ‖∑ n ∈ 𝒩, a n * nit n t‖ ^ 2 ≤
      ((range (⌊Real.log (R / N)⌋₊ + 1)).card : ℝ) *
        ∑ i ∈ range (⌊Real.log (R / N)⌋₊ + 1), ‖∑ n ∈ blk i, a n * nit n t‖ ^ 2 := by
    intro t
    rw [hsplit t]
    calc _ ≤ (∑ i ∈ range (⌊Real.log (R / N)⌋₊ + 1), ‖∑ n ∈ blk i, a n * nit n t‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ _ := sq_sum_le_card_mul_sum_sq
  have hmassfib : ∑ i ∈ range (⌊Real.log (R / N)⌋₊ + 1), ∑ n ∈ blk i, ‖a n‖ = ∑ n ∈ 𝒩, ‖a n‖ :=
    Finset.sum_fiberwise_of_maps_to (g := j) hjmem _
  have hJ : ((range (⌊Real.log (R / N)⌋₊ + 1)).card : ℝ) ≤ Real.log (R / N) + 1 := by
    rw [card_range]; push_cast
    linarith [Nat.floor_le (Real.log_nonneg (show 1 ≤ R / N by rw [le_div_iff₀ hN0]; linarith))]
  have hK : 0 ≤ 2 * C * Real.log (2 * R) * cmax := by positivity
  calc _ ≤ ∑ t ∈ τ, ((range (⌊Real.log (R / N)⌋₊ + 1)).card : ℝ) *
        ∑ i ∈ range (⌊Real.log (R / N)⌋₊ + 1), ‖∑ n ∈ blk i, a n * nit n t‖ ^ 2 :=
        Finset.sum_le_sum fun t _ => hcs t
    _ = ((range (⌊Real.log (R / N)⌋₊ + 1)).card : ℝ) *
        ∑ i ∈ range (⌊Real.log (R / N)⌋₊ + 1), ∑ t ∈ τ, ‖∑ n ∈ blk i, a n * nit n t‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ ((range (⌊Real.log (R / N)⌋₊ + 1)).card : ℝ) *
        ∑ i ∈ range (⌊Real.log (R / N)⌋₊ + 1),
          2 * C * Real.log (2 * R) * cmax * ∑ n ∈ blk i, ‖a n‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper) (Nat.cast_nonneg _)
    _ = ((range (⌊Real.log (R / N)⌋₊ + 1)).card : ℝ) *
        (2 * C * Real.log (2 * R) * cmax * ∑ n ∈ 𝒩, ‖a n‖) := by
        rw [← Finset.mul_sum, hmassfib]
    _ ≤ (Real.log (R / N) + 1) * (2 * C * Real.log (2 * R) * cmax * 1) := by
        have hlg : 0 ≤ Real.log (R / N) :=
          Real.log_nonneg (by rw [le_div_iff₀ hN0]; linarith)
        exact mul_le_mul hJ (mul_le_mul_of_nonneg_left hmass hK) (by positivity) (by linarith)
    _ = _ := by ring

/-- If every `1`-separated finite subset of `E ∩ [-N, N]` has at most `X` points, then a finite set `K` of
integers each of which is `⌊t⌋` for some `t ∈ E`, `|t| ≤ N` has at most `2 X` elements (split by parity,
so that the chosen points `t_k ∈ [k, k+1)` are separated). -/
theorem card_le_of_separated (E : Set ℝ) (N X : ℝ)
    (hX : ∀ τ : Finset ℝ, (∀ t ∈ τ, t ∈ E ∧ |t| ≤ N) → (∀ t ∈ τ, ∀ t' ∈ τ, t ≠ t' → 1 ≤ |t - t'|) →
      (τ.card : ℝ) ≤ X)
    (K : Finset ℤ) (hK : ∀ k ∈ K, ∃ t ∈ E, |t| ≤ N ∧ ⌊t⌋ = k) : (K.card : ℝ) ≤ 2 * X := by
  choose! tt htE htN htk using hK
  have hpar : ∀ (P : ℤ → Prop) [DecidablePred P], (∀ k ∈ K, ∀ k' ∈ K, P k → P k' → k ≠ k' → 2 ≤ |k - k'|) →
      ((K.filter P).card : ℝ) ≤ X := by
    intro P _ hP
    have hinj : Set.InjOn tt ↑(K.filter P) := by
      intro k hk k' hk' h
      have := htk k (mem_filter.1 hk).1
      have := htk k' (mem_filter.1 hk').1
      rw [← htk k (mem_filter.1 hk).1, ← htk k' (mem_filter.1 hk').1, h]
    have hc : ((K.filter P).image tt).card = (K.filter P).card := card_image_of_injOn hinj
    rw [← hc]
    refine hX _ (fun t ht => ?_) (fun t ht t' ht' hne => ?_)
    · obtain ⟨k, hk, rfl⟩ := mem_image.1 ht
      exact ⟨htE k (mem_filter.1 hk).1, htN k (mem_filter.1 hk).1⟩
    · obtain ⟨k, hk, rfl⟩ := mem_image.1 ht
      obtain ⟨k', hk', rfl⟩ := mem_image.1 ht'
      have hkk : k ≠ k' := fun h => hne (by rw [h])
      have h2 := hP k (mem_filter.1 hk).1 k' (mem_filter.1 hk').1 (mem_filter.1 hk).2
        (mem_filter.1 hk').2 hkk
      have a1 := Int.floor_le (tt k)
      have a2 := Int.lt_floor_add_one (tt k)
      have b1 := Int.floor_le (tt k')
      have b2 := Int.lt_floor_add_one (tt k')
      rw [htk k (mem_filter.1 hk).1] at a1 a2
      rw [htk k' (mem_filter.1 hk').1] at b1 b2
      have h2' : (2 : ℝ) ≤ |((k : ℝ) - k')| := by exact_mod_cast h2
      rcases le_abs'.1 h2' with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
  have hev := hpar Even (by
    intro k _ k' _ hk hk' hne
    obtain ⟨a, rfl⟩ := hk
    obtain ⟨b, rfl⟩ := hk'
    have : a ≠ b := fun h => hne (by rw [h])
    rw [show a + a - (b + b) = 2 * (a - b) by ring, abs_mul]
    have : 1 ≤ |a - b| := Int.one_le_abs (sub_ne_zero.2 this)
    simp; omega)
  have hod := hpar (fun k => ¬ Even k) (by
    intro k _ k' _ hk hk' hne
    rw [Int.not_even_iff_odd] at hk hk'
    obtain ⟨a, rfl⟩ := hk
    obtain ⟨b, rfl⟩ := hk'
    have : a ≠ b := fun h => hne (by rw [h])
    rw [show 2 * a + 1 - (2 * b + 1) = 2 * (a - b) by ring, abs_mul]
    have : 1 ≤ |a - b| := Int.one_le_abs (sub_ne_zero.2 this)
    simp; omega)
  have h' : (K.card : ℝ) = (K.filter Even).card + (K.filter fun k => ¬ Even k).card := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := K) (p := Even)).symm
  linarith

/-- `Ω` of a product of nonzero naturals is the sum of the `Ω`s. -/
theorem cardFactors_prod_eq {ι : Type*} (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    ArithmeticFunction.cardFactors (∏ i ∈ s, f i) = ∑ i ∈ s, ArithmeticFunction.cardFactors (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, ArithmeticFunction.cardFactors_mul (hf a (mem_insert_self _ _))
      (prod_ne_zero_iff.2 fun i hi => hf i (mem_insert_of_mem hi)),
      ih fun i hi => hf i (mem_insert_of_mem hi)]

/-- **Counting at one cell.** `Sv` a θ-family of elements in `[m, M]` of mass `≤ 1`, `ℓ + 1` with `N ≤ m^(ℓ+1)`.
A `1`-separated set `τ ⊂ [-N, N]` of points with `|P(t)| > δ` has `|τ| δ^{2(ℓ+1)}` at most the T5 bound for
`P^{ℓ+1}`, whose coefficients are `≤ ((200(ℓ+1)+1)^200)^ℓ / n`. -/
theorem cell_count : ∃ C > 0, ∀ (z : ℝ), 3 ≤ z → ∀ Sv : Finset ℕ, IsFam z Sv →
    ∑ s ∈ Sv, 1 / (s : ℝ) ≤ 1 → ∀ (ℓ : ℕ) (N m M : ℝ), 1 ≤ N → 1 ≤ m → m ≤ M →
    (∀ s ∈ Sv, m ≤ (s : ℝ) ∧ (s : ℝ) ≤ M) → N ≤ m ^ (ℓ + 1) → ∀ δ : ℝ, 0 < δ →
    ∀ τ : Finset ℝ, (∀ t ∈ τ, |t| ≤ N) → (∀ t ∈ τ, ∀ t' ∈ τ, t ≠ t' → 1 ≤ |t - t'|) →
    (∀ t ∈ τ, δ < ‖∑ s ∈ Sv, ((1 / (s : ℝ) : ℝ) : ℂ) * nit s t‖) →
    (τ.card : ℝ) * δ ^ (2 * (ℓ + 1)) ≤
      (Real.log (M ^ (ℓ + 1) / N) + 1) * (2 * C * Real.log (2 * M ^ (ℓ + 1))) *
        (((200 * (ℓ + 1) + 1 : ℝ) ^ 200) ^ ℓ) := by
  obtain ⟨C, hC, hB⟩ := blocks_bound
  refine ⟨C, hC, fun z hz Sv hS hmass ℓ N m M hN hm hmM hrng hNm δ hδ τ hτN hsep hτδ => ?_⟩
  have hS0 : ∀ s ∈ Sv, s ≠ 0 := fun s hs h0 => by
    have := (hrng s hs).1
    rw [h0] at this
    simp at this
    linarith
  set 𝒩 := (Fintype.piFinset fun _ : Fin (ℓ + 1) => Sv).image (fun f => ∏ i, f i) with h𝒩
  set a : ℕ → ℂ := fun n => ((tupleCount Sv (ℓ + 1) n : ℕ) : ℂ) / (n : ℂ) with ha
  set cmax : ℝ := ((200 * (ℓ + 1) + 1 : ℝ) ^ 200) ^ ℓ with hcmax
  have hpow := fun t => pow_sum_nit Sv hS0 (ℓ + 1) t
  have hmem : ∀ n ∈ 𝒩, ∃ f ∈ Fintype.piFinset (fun _ : Fin (ℓ + 1) => Sv), ∏ i, f i = n := fun n hn =>
    mem_image.1 hn
  have hn0 : ∀ n ∈ 𝒩, n ≠ 0 := by
    intro n hn
    obtain ⟨f, hf, rfl⟩ := hmem n hn
    exact prod_ne_zero_iff.2 fun i _ => hS0 _ (Fintype.mem_piFinset.1 hf i)
  have hrange : ∀ n ∈ 𝒩, N ≤ n ∧ (n : ℝ) ≤ M ^ (ℓ + 1) := by
    intro n hn
    obtain ⟨f, hf, rfl⟩ := hmem n hn
    have hf' := fun i => hrng _ (Fintype.mem_piFinset.1 hf i)
    rw [Nat.cast_prod]
    constructor
    · calc N ≤ m ^ (ℓ + 1) := hNm
        _ = ∏ _i : Fin (ℓ + 1), m := by simp
        _ ≤ _ := prod_le_prod (fun i _ => by linarith) fun i _ => (hf' i).1
    · calc _ ≤ ∏ _i : Fin (ℓ + 1), M :=
            prod_le_prod (fun i _ => by have := (hf' i).1; positivity) fun i _ => (hf' i).2
        _ = _ := by simp
  have hcoef : ∀ n ∈ 𝒩, ‖a n‖ ≤ cmax / n := by
    intro n hn
    have hnn : (0 : ℝ) < n := by
      have := Nat.pos_of_ne_zero (hn0 n hn)
      exact_mod_cast this
    have hΩ : ArithmeticFunction.cardFactors n ≤ 200 * (ℓ + 1) := by
      obtain ⟨f, hf, rfl⟩ := hmem n hn
      rw [cardFactors_prod_eq _ _ fun i _ => hS0 _ (Fintype.mem_piFinset.1 hf i)]
      calc _ ≤ ∑ _i : Fin (ℓ + 1), 200 :=
            sum_le_sum fun i _ => cardFactors_le_of_isFam hz (hS _ (Fintype.mem_piFinset.1 hf i))
        _ = _ := by simp [mul_comm]
    have hc := tupleCount_le_isFam hz hS ℓ (hn0 n hn)
    have hc' : (tupleCount Sv (ℓ + 1) n : ℝ) ≤ cmax := by
      refine (Nat.cast_le.2 hc).trans ?_
      rw [hcmax]
      push_cast
      gcongr
      exact_mod_cast hΩ
    rw [ha]
    simp only [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right hc' hnn.le
  have hmass' : ∑ n ∈ 𝒩, ‖a n‖ ≤ 1 := by
    have h0 := hpow 0
    have e : ∀ n, nit n 0 = 1 := fun n => by simp [nit]
    simp only [e, mul_one] at h0
    have h1 : ((∑ s ∈ Sv, 1 / (s : ℝ) : ℝ) ^ (ℓ + 1) : ℝ) =
        ∑ n ∈ 𝒩, (tupleCount Sv (ℓ + 1) n : ℝ) / (n : ℝ) := by
      apply Complex.ofReal_injective
      push_cast at h0 ⊢
      exact h0
    have h2 : ∑ n ∈ 𝒩, ‖a n‖ = ∑ n ∈ 𝒩, (tupleCount Sv (ℓ + 1) n : ℝ) / (n : ℝ) := by
      refine sum_congr rfl fun n _ => ?_
      rw [ha]
      simp only [norm_div, Complex.norm_natCast]
    rw [h2, ← h1]
    exact pow_le_one₀ (sum_nonneg fun s _ => by positivity) hmass
  have hcmax0 : 0 ≤ cmax := by positivity
  have hmain := hB N (M ^ (ℓ + 1)) N hN hN le_rfl
    (hNm.trans (pow_le_pow_left₀ (by linarith) hmM _)) 𝒩 a cmax hcmax0 hrange hcoef hmass' τ hτN hsep
  have hexp : ∀ t, (∑ n ∈ 𝒩, a n * nit n t) = (∑ s ∈ Sv, ((1 / (s : ℝ) : ℝ) : ℂ) * nit s t) ^ (ℓ + 1) := by
    intro t
    rw [hpow t]
  calc (τ.card : ℝ) * δ ^ (2 * (ℓ + 1)) = ∑ _t ∈ τ, δ ^ (2 * (ℓ + 1)) := by simp
    _ ≤ ∑ t ∈ τ, ‖∑ n ∈ 𝒩, a n * nit n t‖ ^ 2 := by
        refine sum_le_sum fun t ht => ?_
        rw [hexp t, norm_pow, ← pow_mul, mul_comm (ℓ + 1) 2]
        exact pow_le_pow_left₀ hδ.le (hτδ t ht).le _
    _ ≤ _ := hmain

end E424
end

section
/-
# Lemma 31 auxiliaries, part 3: the parameter arithmetic
-/

open Finset

namespace E424

/-- `log L ≤ c L` for large `L`. -/
theorem log_le_mul_eventually (c : ℝ) (hc : 0 < c) : ∃ L1 : ℝ, ∀ L ≥ L1, Real.log L ≤ c * L := by
  obtain ⟨L1, h⟩ := Filter.eventually_atTop.1 (Real.isLittleO_log_id_atTop.def hc)
  refine ⟨max L1 1, fun L hL => ?_⟩
  have := h L (le_trans (le_max_left _ _) hL)
  have h1 : 0 ≤ L := by linarith [le_max_right L1 1]
  have h2 : 0 ≤ Real.log L := Real.log_nonneg (by linarith [le_max_right L1 1])
  simpa [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2] using this

/-- The final parameter arithmetic of Lemma 31. `L = log lo`, `u = log N`, `la = log a` where the cell has
`a ∈ [z^99, z^200]`, `z = L^200000`, `ℓ + 1` is the power with `u ≤ (ℓ+1) la`, `ℓ la < u`, `ε = 1/ξ`. -/
theorem arith_final (C : ℝ) (hC : 0 < C) : ∃ L0 : ℝ, ∀ (L u la ε : ℝ) (ℓ : ℕ), L0 ≤ L → L ≤ u →
    u ≤ 1.01 * L → 0 ≤ ε → ε ≤ 1 → 1.98e7 * Real.log L ≤ la → la ≤ 4e7 * Real.log L →
    (ℓ : ℝ) * la < u → u ≤ ((ℓ : ℝ) + 1) * la →
    2 * (200 * L ^ 100 * (200000 * Real.log L) + 1) *
      ((((ℓ : ℝ) + 1) * (la + ε) - u + 1) * (2 * C * (Real.log 2 + ((ℓ : ℝ) + 1) * (la + ε))) *
        (((200 * ((ℓ : ℝ) + 1) + 1) ^ 200) ^ ℓ)) * ((L ^ 200) ^ (2 * (ℓ + 1))) ≤
      Real.exp (0.006 * u) := by
  obtain ⟨L1, hL1⟩ := log_le_mul_eventually 1e-8 (by norm_num)
  refine ⟨max 5e7 (max L1 (1000 * |Real.log (80 * C)|)), fun L u la ε ℓ hL hLu hu hε0 hε1 hla1 hla2
    hl1 hl2 => ?_⟩
  have hL5 : 5e7 ≤ L := le_trans (le_max_left _ _) hL
  have hLL1 : L1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hLC : 1000 * |Real.log (80 * C)| ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hL0 : 0 < L := by linarith
  set LL := Real.log L with hLLdef
  have hLLle : LL ≤ 1e-8 * L := hL1 L hLL1
  have hLL1' : 1 ≤ LL := by
    rw [hLLdef, Real.le_log_iff_exp_le hL0]
    have := Real.exp_one_lt_d9
    linarith
  have hl0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have hla : 1 ≤ la := by linarith
  have hlu : (ℓ : ℝ) < u := by nlinarith
  have hk : (ℓ : ℝ) + 1 ≤ 2 * L := by linarith
  have hkLL : (ℓ : ℝ) * LL ≤ u / 1.98e7 := by
    have : (ℓ : ℝ) * (1.98e7 * LL) ≤ (ℓ : ℝ) * la := mul_le_mul_of_nonneg_left hla1 hl0
    linarith
  have hεk : ((ℓ : ℝ) + 1) * ε ≤ (ℓ : ℝ) + 1 := by nlinarith
  have hεk0 : 0 ≤ ((ℓ : ℝ) + 1) * ε := by positivity
  -- the factors
  have hA1u : ((ℓ : ℝ) + 1) * (la + ε) - u + 1 ≤ 4 * L := by nlinarith
  have hA1l : 0 ≤ ((ℓ : ℝ) + 1) * (la + ε) - u + 1 := by nlinarith
  have hlog2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hlog2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hA2u : Real.log 2 + ((ℓ : ℝ) + 1) * (la + ε) ≤ 5 * L := by nlinarith
  have hA2l : 0 ≤ Real.log 2 + ((ℓ : ℝ) + 1) * (la + ε) := by nlinarith
  have hLge1 : 1 ≤ L := by linarith
  have hcmax : (((200 * ((ℓ : ℝ) + 1) + 1) ^ 200) ^ ℓ) ≤ (L ^ 400) ^ (ℓ + 1) := by
    have h1 : 200 * ((ℓ : ℝ) + 1) + 1 ≤ L ^ 2 := by nlinarith
    calc _ ≤ ((L ^ 2) ^ 200) ^ ℓ :=
          pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) h1 _) _
      _ = (L ^ 400) ^ ℓ := by rw [← pow_mul L 2 200]
      _ ≤ _ := pow_le_pow_right₀ (one_le_pow₀ hLge1) (Nat.le_succ ℓ)
  have hVb : 200 * L ^ 100 * (200000 * LL) + 1 ≤ L ^ 102 := by
    have hLLL : LL ≤ L := Real.log_le_self hL0.le
    have hP : 1 ≤ L ^ 100 := one_le_pow₀ hLge1
    have : L ^ 102 = L * L * L ^ 100 := by ring
    rw [this]
    have h1 : 4e7 * LL * L ^ 100 ≤ 4e7 * L * L ^ 100 := by gcongr
    have h2 : 5e7 * (L * L ^ 100) ≤ L * (L * L ^ 100) := by gcongr
    have h3 : 1 ≤ L * L ^ 100 := by nlinarith
    nlinarith
  have hcmax0 : 0 ≤ (((200 * ((ℓ : ℝ) + 1) + 1) ^ 200) ^ ℓ) := by positivity
  have hpow : (L ^ 200) ^ (2 * (ℓ + 1)) = (L ^ 400) ^ (ℓ + 1) := by
    rw [← pow_mul, ← pow_mul]; ring_nf
  rw [hpow]
  have hmain : 2 * (200 * L ^ 100 * (200000 * LL) + 1) *
      ((((ℓ : ℝ) + 1) * (la + ε) - u + 1) * (2 * C * (Real.log 2 + ((ℓ : ℝ) + 1) * (la + ε))) *
        (((200 * ((ℓ : ℝ) + 1) + 1) ^ 200) ^ ℓ)) * ((L ^ 400) ^ (ℓ + 1)) ≤
      80 * C * L ^ 104 * (L ^ 800) ^ (ℓ + 1) := by
    have hP4 : 0 ≤ (L ^ 400) ^ (ℓ + 1) := by positivity
    calc _ ≤ 2 * L ^ 102 * ((4 * L) * (2 * C * (5 * L)) * ((L ^ 400) ^ (ℓ + 1))) *
          ((L ^ 400) ^ (ℓ + 1)) := by
          gcongr
      _ = 80 * C * L ^ 104 * ((L ^ 400) ^ (ℓ + 1) * (L ^ 400) ^ (ℓ + 1)) := by ring
      _ = _ := by rw [← mul_pow, ← pow_add]
  refine hmain.trans ?_
  have hCpos : 0 < 80 * C := by positivity
  have e1 : L ^ 104 = Real.exp (104 * LL) := by
    rw [show (104 : ℝ) = ((104 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, hLLdef, Real.exp_log hL0]
  have e2 : (L ^ 800) ^ (ℓ + 1) = Real.exp (((ℓ : ℝ) + 1) * (800 * LL)) := by
    have : L ^ 800 = Real.exp (800 * LL) := by
      rw [show (800 : ℝ) = ((800 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, hLLdef, Real.exp_log hL0]
    rw [this, ← Real.exp_nat_mul]; push_cast; rfl
  rw [e1, e2, mul_assoc, ← Real.exp_add]
  conv_lhs => rw [show 80 * C = Real.exp (Real.log (80 * C)) from (Real.exp_log hCpos).symm]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have hlogC : Real.log (80 * C) ≤ 0.001 * L := by
    have := le_abs_self (Real.log (80 * C))
    linarith
  have h4 : (ℓ : ℝ) * (800 * LL) ≤ 800 * (u / 1.98e7) := by linarith
  linarith

end E424
end

section
/-
# Lemma 31 auxiliaries, part 4: one cell
-/

open Finset

namespace E424

/-- Geometry of the cell of `s0 ∈ S`: with `v = ⌊ξ log s0⌋`, `a = e^{v/ξ}` satisfies `z^99 ≤ a ≤ z^200`
and every `s ∈ S` of the same cell lies in `[a, a e^{1/ξ}]`. -/
theorem cell_geom {z xi : ℝ} (hz : 3 ≤ z) (hxi : 1 ≤ xi) {S : Finset ℕ} (hS : IsFam z S)
    (hlow : ∀ s ∈ S, z ^ 100 ≤ s) {s0 : ℕ} (hs0 : s0 ∈ S) :
    ∃ a : ℝ, z ^ 99 ≤ a ∧ a ≤ z ^ 200 ∧ Real.log a = (⌊xi * Real.log s0⌋₊ : ℝ) / xi ∧
      ∀ s ∈ S, ⌊xi * Real.log s⌋₊ = ⌊xi * Real.log s0⌋₊ → a ≤ s ∧ (s : ℝ) ≤ a * Real.exp (1 / xi) := by
  have hxi0 : 0 < xi := by linarith
  set v := ⌊xi * Real.log s0⌋₊ with hv
  set a := Real.exp ((v : ℝ) / xi) with ha
  have hgen : ∀ s ∈ S, ⌊xi * Real.log s⌋₊ = v → a ≤ s ∧ (s : ℝ) < a * Real.exp (1 / xi) := by
    intro s hs hsv
    have hs1 : (1 : ℝ) < s := by linarith [(hS s hs).1]
    have hlog : 0 ≤ Real.log s := (Real.log_pos hs1).le
    have h1 := Nat.floor_le (mul_nonneg hxi0.le hlog)
    have h2 := Nat.lt_floor_add_one (xi * Real.log s)
    rw [hsv] at h1 h2
    have hspos : (0 : ℝ) < s := by linarith
    constructor
    · rw [ha, ← Real.exp_log hspos]
      apply Real.exp_le_exp.2
      rw [div_le_iff₀ hxi0]; linarith
    · rw [ha, ← Real.exp_add, ← Real.exp_log hspos]
      apply Real.exp_lt_exp.2
      rw [← add_div, lt_div_iff₀ hxi0]; linarith
  obtain ⟨h0a, h0b⟩ := hgen s0 hs0 hv.symm
  have hs0z := hS s0 hs0
  have hexp : Real.exp (1 / xi) ≤ 3 := by
    have h1 : 1 / xi ≤ 1 := by rw [div_le_one hxi0]; exact hxi
    have := Real.exp_one_lt_d9
    linarith [Real.exp_le_exp.2 h1]
  have hapos : 0 < a := Real.exp_pos _
  refine ⟨a, ?_, h0a.trans hs0z.2.1, by rw [ha, Real.log_exp], fun s hs hsv => ?_⟩
  · have h1 : z ^ 100 < 3 * a := by
      have := hlow s0 hs0
      nlinarith [Real.exp_pos (1 / xi)]
    have h2 : z * z ^ 99 < z * a := by
      calc z * z ^ 99 = z ^ 100 := by ring
        _ < 3 * a := h1
        _ ≤ z * a := by gcongr
    exact le_of_lt (lt_of_mul_lt_mul_left h2 (by linarith))
  · exact ⟨(hgen s hs hsv).1, (hgen s hs hsv).2.le⟩

/-- Mass of a cell: `∑_{s ∈ S, a ≤ s ≤ a e^ε} 1/s ≤ 1` from Lemma 12(c), when `log z` is large. -/
theorem cell_mass : ∃ C12 > 0, ∀ z : ℝ, 3 ≤ z → 5 * C12 ≤ Real.log z → ∀ S : Finset ℕ, IsFam z S →
    ∀ a ε : ℝ, z ^ 99 ≤ a → 0 ≤ ε → ε ≤ 1 →
    ∑ s ∈ S.filter (fun s : ℕ => a ≤ (s : ℝ) ∧ (s : ℝ) ≤ a * Real.exp ε), 1 / (s : ℝ) ≤ 1 := by
  obtain ⟨C, hC, h12⟩ := L12_short
  refine ⟨C, hC, fun z hz hlogz S hS a ε ha hε0 hε1 => ?_⟩
  have hz1 : 1 < z := by linarith
  have hlz : 0 < Real.log z := Real.log_pos hz1
  have hexp1 : 1 ≤ Real.exp ε := Real.one_le_exp hε0
  have hexp3 : Real.exp ε ≤ 3 := by
    have := Real.exp_one_lt_d9
    linarith [Real.exp_le_exp.2 hε1]
  have hza : z ≤ a / 2 := by
    have : z * z ^ 98 = z ^ 99 := by ring
    have h98 : 2 ≤ z ^ 98 := by
      calc (2 : ℝ) ≤ z := by linarith
        _ = z ^ 1 := (pow_one z).symm
        _ ≤ z ^ 98 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have hxpos : 0 < a / 2 := by linarith
  have hl : z ≤ a / 2 * (2 * Real.exp ε - 1) := by
    have : a / 2 ≤ a / 2 * (2 * Real.exp ε - 1) := by
      apply le_mul_of_one_le_right hxpos.le; linarith
    linarith
  have hsub : (S.filter fun s : ℕ => a ≤ (s : ℝ) ∧ (s : ℝ) ≤ a * Real.exp ε) ⊆
      S.filter fun s : ℕ => a / 2 < (s : ℝ) ∧ (s : ℝ) ≤ a / 2 * (1 + (2 * Real.exp ε - 1)) := by
    intro s hs
    obtain ⟨hs1, hs2, hs3⟩ := mem_filter.1 hs
    refine mem_filter.2 ⟨hs1, by linarith, ?_⟩
    nlinarith
  have := h12 z (by linarith) S hS (a / 2) (2 * Real.exp ε - 1) hxpos hl
  calc _ ≤ ∑ s ∈ S.filter (fun s : ℕ => a / 2 < (s : ℝ) ∧ (s : ℝ) ≤ a / 2 * (1 + (2 * Real.exp ε - 1))),
        1 / (s : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ C * (2 * Real.exp ε - 1) / Real.log z := this
    _ ≤ 1 := by
        rw [div_le_one hlz]
        nlinarith

/-- **One cell.** For `lo` with `log lo` large, a `1`-separated set `τ ⊂ [-N, N]` on which the cell
polynomial of `s0 ∈ S` exceeds `(log lo)^{-200}` has at most `N^{0.006} / (2 V)` points,
where `V = 200 ξ log z + 1` bounds the number of cells. -/
theorem cell_sep : ∃ L0 : ℝ, ∀ lo : ℝ, Real.exp L0 ≤ lo → ∀ (cS : ℝ) (ρ : ℕ) (S : Finset ℕ),
    BlockFam cS (K2 lo) ρ S → ∀ N : ℝ, lo ≤ N → N ≤ lo ^ (1.01 : ℝ) → ∀ s0 ∈ S,
    ∀ τ : Finset ℝ, (∀ t ∈ τ, |t| ≤ N) → (∀ t ∈ τ, ∀ t' ∈ τ, t ≠ t' → 1 ≤ |t - t'|) →
    (∀ t ∈ τ, (Real.log lo ^ 200)⁻¹ < ‖Pv lo S ⌊xi lo * Real.log (s0 : ℕ)⌋₊ t‖) →
    (τ.card : ℝ) ≤ Real.exp (0.006 * Real.log N) /
      (2 * (200 * Real.log lo ^ 100 * (200000 * Real.log (Real.log lo)) + 1)) := by
  obtain ⟨C, hC, hcc⟩ := cell_count
  obtain ⟨C12, hC12, hm⟩ := cell_mass
  obtain ⟨L0a, harith⟩ := arith_final C hC
  refine ⟨max L0a (max (Real.exp (5 * C12)) 3), fun lo hlo' cS ρ S hSB N hloN hNlo s0 hs0 τ hτN hsep hτδ => ?_⟩
  have hlo : max L0a (max (Real.exp (5 * C12)) 3) ≤ Real.log lo :=
    (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hlo')).2 hlo'
  have hL0a : L0a ≤ Real.log lo := le_trans (le_max_left _ _) hlo
  have hLe : Real.exp (5 * C12) ≤ Real.log lo := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlo
  have hL3 : 3 ≤ Real.log lo := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlo
  set L := Real.log lo with hLdef
  set LL := Real.log L with hLLdef
  have hL0 : 0 < L := by linarith
  have hlo0 : 0 < lo := lt_of_lt_of_le (Real.exp_pos _) hlo'
  have hlo1 : 1 < lo := (Real.log_pos_iff hlo0.le).1 (by linarith)
  have hN0 : 0 < N := by linarith
  have hz_eq : K2 lo = L ^ 200000 := by simp [K2, C2, hLdef]
  have hxi_eq : xi lo = L ^ 100 := rfl
  set z := K2 lo with hzdef
  have hz3 : 3 ≤ z := by
    rw [hz_eq]
    calc (3 : ℝ) ≤ L := hL3
      _ = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 200000 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hlogz : Real.log z = 200000 * LL := by rw [hz_eq, Real.log_pow]; push_cast; ring
  have hLL5 : 5 * C12 ≤ LL := by
    rw [hLLdef, Real.le_log_iff_exp_le hL0]; exact hLe
  clear_value z
  have hxi1 : 1 ≤ xi lo := by rw [hxi_eq]; exact one_le_pow₀ (by linarith)
  have hxi0 : 0 < xi lo := by linarith
  obtain ⟨hfam, hmem, -⟩ := hSB
  have hlow : ∀ s ∈ S, z ^ 100 ≤ (s : ℝ) := fun s hs => (hmem s hs).2.2
  obtain ⟨a, haz1, haz2, hlog_a, hcell⟩ := cell_geom hz3 hxi1 hfam hlow hs0
  set v := ⌊xi lo * Real.log (s0 : ℕ)⌋₊ with hv
  set ε := 1 / xi lo with hε
  have hε0 : 0 ≤ ε := div_nonneg zero_le_one hxi0.le
  have hε1 : ε ≤ 1 := by rw [hε, div_le_one hxi0]; exact hxi1
  have hz1 : 1 ≤ z := by linarith
  have ha1 : 1 ≤ a := le_trans (one_le_pow₀ hz1) haz1
  have ha0 : 0 < a := by linarith
  set la := Real.log a with hla
  have hla1 : 1.98e7 * LL ≤ la := by
    have := Real.log_le_log (pow_pos (by linarith) _) haz1
    rw [Real.log_pow, hlogz] at this
    push_cast at this
    linarith
  have hla2 : la ≤ 4e7 * LL := by
    have := Real.log_le_log ha0 haz2
    rw [Real.log_pow, hlogz] at this
    push_cast at this
    linarith
  have hLL1 : 1 ≤ LL := by
    rw [hLLdef, Real.le_log_iff_exp_le hL0]
    have := Real.exp_one_lt_d9
    linarith
  have hla0 : 0 < la := by linarith
  -- u = log N
  set u := Real.log N with hu
  have hLu : L ≤ u := Real.log_le_log hlo0 hloN
  have huL : u ≤ 1.01 * L := by
    have := Real.log_le_log hN0 hNlo
    rwa [Real.log_rpow hlo0] at this
  -- the exponent
  set k := ⌈u / la⌉₊ with hk
  have hupos : 0 < u / la := div_pos (by linarith) hla0
  have hk1 : 1 ≤ k := Nat.ceil_pos.2 hupos
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, k = ℓ + 1 := ⟨k - 1, by omega⟩
  have hl1 : (ℓ : ℝ) * la < u := by
    have h := Nat.ceil_lt_add_one hupos.le
    rw [← hk, hℓ] at h
    push_cast at h
    have : (ℓ : ℝ) < u / la := by linarith
    rwa [lt_div_iff₀ hla0] at this
  have hl2 : u ≤ ((ℓ : ℝ) + 1) * la := by
    have h := Nat.le_ceil (u / la)
    rw [← hk, hℓ] at h
    push_cast at h
    rwa [div_le_iff₀ hla0] at h
  have hNa : N ≤ a ^ (ℓ + 1) := by
    rw [← Real.log_le_log_iff hN0 (by positivity), Real.log_pow]
    push_cast; exact hl2
  -- the cell
  set Sv := S.filter (fun s => ⌊xi lo * Real.log (s : ℕ)⌋₊ = v) with hSv
  have hSvfam : IsFam z Sv := fun s hs => hfam s (mem_filter.1 hs).1
  have hSvmass : ∑ s ∈ Sv, 1 / (s : ℝ) ≤ 1 := by
    have hsub : Sv ⊆ S.filter (fun s : ℕ => a ≤ (s : ℝ) ∧ (s : ℝ) ≤ a * Real.exp ε) := by
      intro s hs
      obtain ⟨hsS, hsv⟩ := mem_filter.1 hs
      exact mem_filter.2 ⟨hsS, hcell s hsS hsv⟩
    refine le_trans (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) ?_
    refine hm z hz3 ?_ S hfam a ε haz1 hε0 hε1
    rw [hlogz]; linarith
  have hrng : ∀ s ∈ Sv, a ≤ (s : ℝ) ∧ (s : ℝ) ≤ a * Real.exp ε := fun s hs =>
    hcell s (mem_filter.1 hs).1 (mem_filter.1 hs).2
  have hδ : 0 < (L ^ 200)⁻¹ := by positivity
  have hmain := hcc z hz3 Sv hSvfam hSvmass ℓ N a (a * Real.exp ε) (by linarith) ha1
    (le_mul_of_one_le_right ha0.le (Real.one_le_exp hε0)) hrng hNa _ hδ τ hτN hsep hτδ
  have hlogM : Real.log (a * Real.exp ε) = la + ε := by
    rw [Real.log_mul ha0.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hA : Real.log ((a * Real.exp ε) ^ (ℓ + 1) / N) + 1 =
      ((ℓ : ℝ) + 1) * (la + ε) - u + 1 := by
    rw [Real.log_div (by positivity) hN0.ne', Real.log_pow, hlogM]; push_cast; ring
  have hB : Real.log (2 * (a * Real.exp ε) ^ (ℓ + 1)) = Real.log 2 + ((ℓ : ℝ) + 1) * (la + ε) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, hlogM]; push_cast; ring
  rw [hA, hB] at hmain
  have hfin := harith L u la ε ℓ hL0a hLu huL hε0 hε1 hla1 hla2 hl1 hl2
  have hVb : 0 < 2 * (200 * L ^ 100 * (200000 * LL) + 1) := by positivity
  rw [le_div_iff₀ hVb]
  have hP : 0 < (L ^ 200) ^ (2 * (ℓ + 1)) := by positivity
  rw [inv_pow] at hmain
  have h := (mul_inv_le_iff₀ hP).1 hmain
  calc (τ.card : ℝ) * (2 * (200 * L ^ 100 * (200000 * LL) + 1)) ≤
        ((L ^ 200) ^ (2 * (ℓ + 1)) *
          ((((ℓ : ℝ) + 1) * (la + ε) - u + 1) * (2 * C * (Real.log 2 + ((ℓ : ℝ) + 1) * (la + ε))) *
            (((200 * ((ℓ : ℝ) + 1) + 1) ^ 200) ^ ℓ))) * (2 * (200 * L ^ 100 * (200000 * LL) + 1)) := by
        exact mul_le_mul_of_nonneg_right (by rw [mul_comm]; exact h) hVb.le
    -- hide the powers: `ring` would expand `(200 * (ℓ + 1) + 1) ^ 200` and the kernel would need minutes
    _ = _ := by
      generalize ((200 * ((ℓ : ℝ) + 1) + 1) ^ 200) ^ ℓ = Y, L ^ 100 = X, L ^ 200 = Z; ring
    _ ≤ _ := hfin

end E424
end

section
/-
# Section 8 of the outline: L31
-/

open Finset MeasureTheory

namespace E424

/-- **Lemma 31** (`𝒰` is sparse). Proof: for each nonempty cell `v` (at most `V` of them), the points of
`𝒰_v ∩ [-N, N]` that are `1`-separated number at most `N^{0.006}/(2V)` (`cell_sep`: `P_v^ℓ` is a Dirichlet
polynomial on `[N, N z^200]`, T5 over dyadic-16 blocks); two parity classes give separation. -/
theorem L31 : ∃ N0 : ℝ, ∀ lo ≥ N0, ∀ (cS : ℝ) (ρ : ℕ) (S : Finset ℕ), BlockFam cS (K2 lo) ρ S →
    ∀ N : ℝ, lo ≤ N → N ≤ lo ^ (1.01 : ℝ) → ∃ 𝒦 : Finset ℤ,
      (𝒦.card : ℝ) ≤ N ^ (0.006 : ℝ) ∧ ∀ t ∈ Ubad lo S, |t| ≤ N → ⌊t⌋ ∈ 𝒦 := by
  classical
  obtain ⟨L0, hcs⟩ := cell_sep
  refine ⟨Real.exp (max L0 3), fun lo hlo cS ρ S hSB N hloN hNlo => ?_⟩
  have hlo' : Real.exp L0 ≤ lo :=
    le_trans (Real.exp_le_exp.2 (le_max_left _ _)) hlo
  have hlo0 : 0 < lo := lt_of_lt_of_le (Real.exp_pos _) hlo
  have hL3 : 3 ≤ Real.log lo :=
    le_trans (le_max_right _ _) ((Real.le_log_iff_exp_le hlo0).2 hlo)
  set L := Real.log lo with hLdef
  set LL := Real.log L with hLLdef
  have hL0 : 0 < L := by linarith
  have hLL0 : 0 ≤ LL := Real.log_nonneg (by linarith)
  have hN0 : 0 < N := by linarith
  set Vb : ℝ := 200 * L ^ 100 * (200000 * LL) + 1 with hVb
  have hVb0 : 0 < Vb := by positivity
  set δ : ℝ := (L ^ 200)⁻¹ with hδ
  have hδ0 : 0 < δ := by positivity
  set V : Finset ℕ := S.image (fun s => ⌊xi lo * Real.log (s : ℕ)⌋₊) with hV
  set 𝒦 : Finset ℤ := (Icc (-⌈N⌉) ⌈N⌉).filter
    (fun k => ∃ t ∈ Ubad lo S, |t| ≤ N ∧ ⌊t⌋ = k) with h𝒦
  refine ⟨𝒦, ?_, fun t ht hN => ?_⟩
  swap
  · refine mem_filter.2 ⟨mem_Icc.2 ⟨?_, ?_⟩, t, ht, hN, rfl⟩
    · have h1 : -N ≤ t := (abs_le.1 hN).1
      have := Int.floor_mono h1
      rwa [Int.floor_neg] at this
    · have h1 : t ≤ N := (abs_le.1 hN).2
      exact (Int.floor_mono h1).trans (Int.floor_le_ceil N)
  -- cardinality
  have hV_card : (V.card : ℝ) ≤ Vb := by
    have hz : K2 lo = L ^ 200000 := by simp [K2, C2, hLdef]
    have hlogz : Real.log (K2 lo ^ 200) = 200 * (200000 * LL) := by
      rw [Real.log_pow, hz, Real.log_pow]; push_cast; ring
    have hsub : V ⊆ range (⌊200 * L ^ 100 * (200000 * LL)⌋₊ + 1) := by
      intro v hv
      obtain ⟨s, hs, rfl⟩ := mem_image.1 hv
      rw [mem_range, Nat.lt_succ_iff]
      apply Nat.le_floor
      have hfam := hSB.fam s hs
      have hs1 : (1 : ℝ) < s := by
        have := hfam.1
        have h3 : (3 : ℝ) ≤ K2 lo := by
          rw [hz]
          calc (3 : ℝ) ≤ L := hL3
            _ = L ^ 1 := (pow_one L).symm
            _ ≤ L ^ 200000 := pow_le_pow_right₀ (by linarith) (by norm_num)
        linarith
      have hlogs : Real.log (s : ℝ) ≤ Real.log (K2 lo ^ 200) :=
        Real.log_le_log (by linarith) hfam.2.1
      have hxi : xi lo = L ^ 100 := rfl
      have hxi0 : 0 ≤ xi lo := by rw [hxi]; positivity
      calc ((⌊xi lo * Real.log (s : ℕ)⌋₊ : ℕ) : ℝ) ≤ xi lo * Real.log (s : ℕ) :=
            Nat.floor_le (mul_nonneg hxi0 (Real.log_nonneg hs1.le))
        _ ≤ xi lo * (200 * (200000 * LL)) := by
            apply mul_le_mul_of_nonneg_left _ hxi0; rw [← hlogz]; exact hlogs
        _ = _ := by rw [hxi]; ring
    calc (V.card : ℝ) ≤ ((range (⌊200 * L ^ 100 * (200000 * LL)⌋₊ + 1)).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ = (⌊200 * L ^ 100 * (200000 * LL)⌋₊ : ℝ) + 1 := by rw [card_range]; push_cast; ring
      _ ≤ Vb := by
          have := Nat.floor_le (show (0 : ℝ) ≤ 200 * L ^ 100 * (200000 * LL) by positivity)
          rw [hVb]; linarith
  have hnonV : ∀ v ∉ V, ∀ t, Pv lo S v t = 0 := by
    intro v hv t
    unfold Pv
    refine sum_eq_zero fun s hs => ?_
    obtain ⟨hsS, hsv⟩ := mem_filter.1 hs
    exact absurd (mem_image.2 ⟨s, hsS, hsv⟩) hv
  let 𝒦v : ℕ → Finset ℤ := fun v => 𝒦.filter fun k => ∃ t : ℝ, δ < ‖Pv lo S v t‖ ∧ |t| ≤ N ∧ ⌊t⌋ = k
  have hcover : 𝒦 ⊆ V.biUnion 𝒦v := by
    intro k hk
    obtain ⟨hkI, t, htU, htN, htk⟩ := mem_filter.1 hk
    obtain ⟨v, hv⟩ := htU
    have hvV : v ∈ V := by
      by_contra hvn
      rw [hnonV v hvn t, norm_zero] at hv
      linarith
    exact mem_biUnion.2 ⟨v, hvV, mem_filter.2 ⟨hk, t, hv, htN, htk⟩⟩
  have hper : ∀ v ∈ V, ((𝒦v v).card : ℝ) ≤ 2 * (Real.exp (0.006 * Real.log N) / (2 * Vb)) := by
    intro v hv
    obtain ⟨s0, hs0, rfl⟩ := mem_image.1 hv
    refine card_le_of_separated {t | δ < ‖Pv lo S ⌊xi lo * Real.log (s0 : ℕ)⌋₊ t‖} N _ ?_ _ ?_
    · intro τ hτ hsep
      exact hcs lo hlo' cS ρ S hSB N hloN hNlo s0 hs0 τ (fun t ht => (hτ t ht).2) hsep
        (fun t ht => (hτ t ht).1)
    · intro k hk
      obtain ⟨-, t, hδt, htN, htk⟩ := mem_filter.1 hk
      exact ⟨t, hδt, htN, htk⟩
  calc (𝒦.card : ℝ) ≤ ((V.biUnion 𝒦v).card : ℝ) := by exact_mod_cast card_le_card hcover
    _ ≤ ∑ v ∈ V, ((𝒦v v).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _v ∈ V, 2 * (Real.exp (0.006 * Real.log N) / (2 * Vb)) := sum_le_sum hper
    _ = (V.card : ℝ) * (2 * (Real.exp (0.006 * Real.log N) / (2 * Vb))) := by simp
    _ ≤ Vb * (2 * (Real.exp (0.006 * Real.log N) / (2 * Vb))) :=
        mul_le_mul_of_nonneg_right hV_card (by positivity)
    _ = Real.exp (0.006 * Real.log N) := by field_simp
    _ = N ^ (0.006 : ℝ) := by rw [Real.rpow_def_of_pos hN0, mul_comm]

end E424
end

section
/-
# Erdős 424: helpers for tool T7 (Kusmin-Landau).

`kl_sum_le`: `‖∑_{i<n} e(y i)‖ ≤ 2/θ` when the increments `y (i+1) - y i` are monotone in `i` and lie
in `[k+θ, k+1-θ]` for one integer `k`. Proof: `e(y i) = d_i (e(y i) - e(y (i+1)))` with
`d_i = 1/(1 - e(u_i)) = 1/2 + (cot(π u_i)/2) i`, Abel summation, and `cot` is antitone on `(0, π)`.
-/


namespace E424

open Finset

/-- `e` is 1-periodic. -/
lemma kl_ee_add_int (x : ℝ) (k : ℤ) : ee (x + k) = ee x := by
  unfold ee
  have h : ((2 * Real.pi * (x + k) : ℝ) : ℂ) * Complex.I
      = (2 * Real.pi * x : ℝ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `e` is additive. -/
lemma kl_ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by
  unfold ee
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `e(x) = (cos πx + i sin πx)²`. -/
lemma kl_ee_eq (x : ℝ) :
    ee x = ((Real.cos (Real.pi * x) : ℂ) + (Real.sin (Real.pi * x) : ℂ) * Complex.I) ^ 2 := by
  have h1 : Complex.exp (((Real.pi * x : ℝ) : ℂ) * Complex.I)
      = (Real.cos (Real.pi * x) : ℂ) + (Real.sin (Real.pi * x) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : ee x = Complex.exp (((Real.pi * x : ℝ) : ℂ) * Complex.I) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    unfold ee
    congr 1
    push_cast
    ring
  rw [h2, h1]

/-- Algebra behind `kl_inv_one_sub_ee`: `(1 - (c + s i)²)(1/2 + (c/s)/2 · i) = 1` for `s² + c² = 1`. -/
lemma kl_inv_aux (c s : ℝ) (hs : s ≠ 0) (hc : s ^ 2 + c ^ 2 = 1) :
    (1 - ((c : ℂ) + (s : ℂ) * Complex.I) ^ 2) * (1 / 2 + ((c / s / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
  apply Complex.ext
  · simp [pow_two]
    field_simp
    linear_combination hc
  · simp [pow_two]
    field_simp
    linear_combination (-c) * hc

/-- `1/(1 - e(x)) = 1/2 + (cot(πx)/2) i` when `sin(πx) ≠ 0`. -/
lemma kl_inv_one_sub_ee (x : ℝ) (hs : Real.sin (Real.pi * x) ≠ 0) :
    (1 - ee x)⁻¹ = 1 / 2 + ((Real.cos (Real.pi * x) / Real.sin (Real.pi * x) / 2 : ℝ) : ℂ) * Complex.I := by
  have hc : Real.sin (Real.pi * x) ^ 2 + Real.cos (Real.pi * x) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  rw [kl_ee_eq]
  exact inv_eq_of_mul_eq_one_right (kl_inv_aux _ _ hs hc)

/-- `1 - e(x) ≠ 0` when `sin(πx) ≠ 0`. -/
lemma kl_one_sub_ee_ne (x : ℝ) (hs : Real.sin (Real.pi * x) ≠ 0) : 1 - ee x ≠ 0 := by
  intro h
  have h' := kl_inv_one_sub_ee x hs
  rw [h, inv_zero] at h'
  generalize ((Real.cos (Real.pi * x) / Real.sin (Real.pi * x) / 2 : ℝ)) = r at h'
  norm_num [Complex.ext_iff] at h'


/-- `cot` is antitone on `(0, π)`. -/
lemma kl_cot_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < Real.pi) :
    Real.cos b / Real.sin b ≤ Real.cos a / Real.sin a := by
  have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi (by linarith) hb
  have hsab : 0 ≤ Real.sin (b - a) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsa' := hsa.ne'
  have hsb' := hsb.ne'
  have key : Real.cos a / Real.sin a - Real.cos b / Real.sin b
      = Real.sin (b - a) / (Real.sin a * Real.sin b) := by
    rw [Real.sin_sub]
    field_simp
  have : 0 ≤ Real.sin (b - a) / (Real.sin a * Real.sin b) := div_nonneg hsab (mul_pos hsa hsb).le
  linarith

/-- Abel summation: `∑_{i≤L} d_i (z_i - z_{i+1}) = d_0 z_0 - d_L z_{L+1} + ∑_{i<L} (d_{i+1} - d_i) z_{i+1}`. -/
lemma kl_abel (d z : ℕ → ℂ) (L : ℕ) :
    ∑ i ∈ range (L + 1), d i * (z i - z (i + 1))
      = d 0 * z 0 - d L * z (L + 1) + ∑ i ∈ range L, (d (i + 1) - d i) * z (i + 1) := by
  induction L with
  | zero => simp [mul_sub]
  | succ L ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i => (d (i + 1) - d i) * z (i + 1)) L]
    ring

/-- `‖r · i‖ = |r|` for real `r`. -/
lemma kl_norm_ofReal_mul_I (r : ℝ) : ‖(r : ℂ) * Complex.I‖ = |r| := by
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Kusmin-Landau. If the increments `y (i+1) - y i` (`i < n`) are monotone in `i` and lie in
`[k+θ, k+1-θ]` for one integer `k`, then `‖∑_{i<n} e(y i)‖ ≤ 2/θ`. -/
theorem kl_sum_le (y : ℕ → ℝ) (n : ℕ) (k : ℤ) (θ : ℝ) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hinc : ∀ i < n, (k : ℝ) + θ ≤ y (i + 1) - y i ∧ y (i + 1) - y i ≤ k + 1 - θ)
    (hmono : ∀ i < n, ∀ j < n, i ≤ j → y (i + 1) - y i ≤ y (j + 1) - y j) :
    ‖∑ i ∈ range n, ee (y i)‖ ≤ 2 / θ := by
  rcases n with _ | L
  · simp only [range_zero, sum_empty, norm_zero]
    positivity
  -- `u i` is the fractional part of the increment, `c i = cot(π u i)`, `d i = 1/(1 - e(u i))`
  let u : ℕ → ℝ := fun i => y (i + 1) - y i - k
  let c : ℕ → ℝ := fun i => Real.cos (Real.pi * u i) / Real.sin (Real.pi * u i)
  let d : ℕ → ℂ := fun i => 1 / 2 + ((c i / 2 : ℝ) : ℂ) * Complex.I
  have hu : ∀ i < L + 1, θ ≤ u i ∧ u i ≤ 1 - θ := by
    intro i hi
    obtain ⟨h1, h2⟩ := hinc i hi
    constructor <;> simp only [u] <;> linarith
  have hpos : ∀ i < L + 1, 0 < Real.pi * u i := fun i hi =>
    mul_pos Real.pi_pos (by linarith [(hu i hi).1])
  have hlt : ∀ i < L + 1, Real.pi * u i < Real.pi := fun i hi => by
    have h := mul_lt_mul_of_pos_left (show u i < 1 by linarith [(hu i hi).2]) Real.pi_pos
    linarith [mul_one Real.pi]
  have hsin : ∀ i < L + 1, Real.sin (Real.pi * u i) ≠ 0 := fun i hi =>
    (Real.sin_pos_of_pos_of_lt_pi (hpos i hi) (hlt i hi)).ne'
  -- one Abel term: `e(y i) = d i (e(y i) - e(y (i+1)))`
  have hstep : ∀ i < L + 1, ee (y i) = d i * (ee (y i) - ee (y (i + 1))) := by
    intro i hi
    have hy : y (i + 1) = y i + (u i + k) := by simp only [u]; ring
    have hee : ee (y (i + 1)) = ee (y i) * ee (u i) := by
      rw [hy, kl_ee_add, kl_ee_add_int]
    have hinv : (1 - ee (u i))⁻¹ = d i := kl_inv_one_sub_ee (u i) (hsin i hi)
    have hne := kl_one_sub_ee_ne (u i) (hsin i hi)
    have hfac : ee (y i) - ee (y i) * ee (u i) = ee (y i) * (1 - ee (u i)) := by ring
    rw [hee, ← hinv, hfac]
    field_simp
  have hz : ∀ i, ‖ee (y i)‖ = 1 := fun i => by
    unfold ee
    exact Complex.norm_exp_ofReal_mul_I _
  have hsum : ∑ i ∈ range (L + 1), ee (y i)
      = d 0 * ee (y 0) - d L * ee (y (L + 1)) + ∑ i ∈ range L, (d (i + 1) - d i) * ee (y (i + 1)) := by
    have hS : ∑ i ∈ range (L + 1), ee (y i)
        = ∑ i ∈ range (L + 1), d i * (ee (y i) - ee (y (i + 1))) :=
      sum_congr rfl (fun i hi => hstep i (mem_range.mp hi))
    exact hS.trans (kl_abel d (fun i => ee (y i)) L)
  -- cot is antitone along the increasing `u`, and bounded by `K = cot(πθ)`
  have hcanti : ∀ i j, i < L + 1 → j < L + 1 → i ≤ j → c j ≤ c i := by
    intro i j hi hj hij
    have huij : u i ≤ u j := by
      have := hmono i hi j hj hij
      simp only [u]
      linarith
    exact kl_cot_anti (hpos i hi) (mul_le_mul_of_nonneg_left huij Real.pi_pos.le) (hlt j hj)
  set K : ℝ := Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ) with hKdef
  have hsinθ : 2 * θ ≤ Real.sin (Real.pi * θ) := by
    have h := Real.mul_le_sin (x := Real.pi * θ) (mul_pos Real.pi_pos hθ).le
      (by nlinarith [Real.pi_pos])
    have e : 2 / Real.pi * (Real.pi * θ) = 2 * θ := by field_simp
    linarith
  have hKle : 2 * K ≤ 1 / θ := by
    have hs : 0 < Real.sin (Real.pi * θ) := by linarith
    have h1 : K ≤ 1 / Real.sin (Real.pi * θ) := by
      rw [hKdef]
      gcongr
      exact Real.cos_le_one _
    have h2 : 1 / Real.sin (Real.pi * θ) ≤ 1 / (2 * θ) :=
      one_div_le_one_div_of_le (by positivity) hsinθ
    have h3 : 2 * (1 / (2 * θ)) = 1 / θ := by field_simp
    linarith
  have hc0 : c 0 ≤ K := kl_cot_anti (mul_pos Real.pi_pos hθ)
    (mul_le_mul_of_nonneg_left (hu 0 (by omega)).1 Real.pi_pos.le) (hlt 0 (by omega))
  have hcL : -K ≤ c L := by
    have hrefl : Real.cos (Real.pi * (1 - θ)) / Real.sin (Real.pi * (1 - θ)) = -K := by
      rw [hKdef, show Real.pi * (1 - θ) = Real.pi - Real.pi * θ by ring, Real.cos_pi_sub,
        Real.sin_pi_sub, neg_div]
    have h := kl_cot_anti (hpos L (by omega))
      (mul_le_mul_of_nonneg_left (hu L (by omega)).2 Real.pi_pos.le)
      (by nlinarith [Real.pi_pos])
    rw [hrefl] at h
    exact h
  have hcK : ∀ i < L + 1, |c i| ≤ K := fun i hi =>
    abs_le.mpr ⟨by linarith [hcanti i L hi (by omega) (by omega)],
      by linarith [hcanti 0 i (by omega) hi (Nat.zero_le i)]⟩
  -- norms of the Abel weights
  have hdnorm : ∀ i < L + 1, ‖d i‖ ≤ 1 / 2 + K / 2 := fun i hi => by
    have h := norm_add_le (1 / 2 : ℂ) (((c i / 2 : ℝ) : ℂ) * Complex.I)
    have e1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [kl_norm_ofReal_mul_I, e1] at h
    change ‖d i‖ ≤ _ at h ⊢
    have := hcK i hi
    rw [abs_div, abs_two] at h
    linarith
  have hde : ∀ i, d (i + 1) - d i = ((c (i + 1) - c i) / 2 : ℝ) * Complex.I := fun i => by
    simp only [d]
    push_cast
    ring
  have hdiff : ∀ i ∈ range L, ‖d (i + 1) - d i‖ = (c i - c (i + 1)) / 2 := by
    intro i hi
    have hi' := mem_range.mp hi
    have hmon : c (i + 1) ≤ c i := hcanti i (i + 1) (by omega) (by omega) (by omega)
    rw [hde i, kl_norm_ofReal_mul_I, abs_of_nonpos (by linarith)]
    ring
  -- assemble
  have hnorm : ‖∑ i ∈ range (L + 1), ee (y i)‖ ≤ ‖d 0‖ + ‖d L‖ + ∑ i ∈ range L, ‖d (i + 1) - d i‖ := by
    rw [hsum]
    have hA := norm_add_le (d 0 * ee (y 0) - d L * ee (y (L + 1)))
      (∑ i ∈ range L, (d (i + 1) - d i) * ee (y (i + 1)))
    have hB := norm_sub_le (d 0 * ee (y 0)) (d L * ee (y (L + 1)))
    have hC := norm_sum_le (range L) (fun i => (d (i + 1) - d i) * ee (y (i + 1)))
    simp only [norm_mul, hz, mul_one] at hB hC
    linarith
  have htele : ∑ i ∈ range L, (c i - c (i + 1)) / 2 = (c 0 - c L) / 2 := by
    rw [← sum_div, sum_range_sub' c L]
  have hsumd : ∑ i ∈ range L, ‖d (i + 1) - d i‖ ≤ K := by
    rw [sum_congr rfl hdiff, htele]
    linarith [hc0, hcL]
  have h1 := hdnorm 0 (by omega)
  have h2 := hdnorm L (by omega)
  have hθ1 : 1 ≤ 1 / θ := by rw [le_div_iff₀ hθ]; linarith
  have h2θ : 2 / θ = 1 / θ + 1 / θ := by ring
  linarith

end E424
end

section
/-
# Erdős 424: helpers for tool T7 (counting blocks).

`core_sum`: for increments `D i = y (i+1) - y i` that are monotone with `λ (j-i-1) ≤ D j - D i ≤ hλ (j-i+1)`,
`‖∑_{i<N} e(y i)‖ ≤ 7 h N √λ + 14/√λ`. Group the indices by `⌊D i - θ⌋` (`θ = √λ/2`); each group is a
Kusmin-Landau block `D i ∈ [k+θ, k+1-θ]` plus at most `2θ/λ+2` indices with `D i` near `k+1`.
-/


namespace E424

open Finset

/-- At most `w/λ + 2` indices have `D i` in an open window of width `w`. -/
lemma window_card (y : ℕ → ℝ) (N : ℕ) (lam : ℝ) (hlam : 0 < lam)
    (hlow : ∀ i j, i ≤ j → j < N → lam * ((j : ℝ) - i - 1) ≤ (y (j + 1) - y j) - (y (i + 1) - y i))
    (c w : ℝ) (hw : 0 ≤ w) :
    (((range N).filter (fun i => c < y (i + 1) - y i ∧ y (i + 1) - y i < c + w)).card : ℝ)
      ≤ w / lam + 2 := by
  set S := (range N).filter (fun i => c < y (i + 1) - y i ∧ y (i + 1) - y i < c + w) with hS
  rcases S.eq_empty_or_nonempty with h0 | hne
  · rw [h0]; simp only [card_empty, Nat.cast_zero]; positivity
  have hmem : ∀ i, i ∈ S ↔ i < N ∧ (c < y (i + 1) - y i ∧ y (i + 1) - y i < c + w) := fun i => by
    rw [hS, mem_filter, mem_range]
  have hmM := S.min'_le _ (S.max'_mem hne)
  have hm := (hmem _).mp (S.min'_mem hne)
  have hM := (hmem _).mp (S.max'_mem hne)
  have hsub : S ⊆ Icc (S.min' hne) (S.max' hne) := fun i hi =>
    mem_Icc.mpr ⟨S.min'_le i hi, S.le_max' i hi⟩
  have hc := card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hcR : (S.card : ℝ) ≤ ((S.max' hne : ℕ) : ℝ) + 1 - (S.min' hne : ℕ) := by
    have : ((S.max' hne + 1 - S.min' hne : ℕ) : ℝ)
        = ((S.max' hne : ℕ) : ℝ) + 1 - (S.min' hne : ℕ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← this]; exact_mod_cast hc
  have h1 := hlow _ _ hmM hM.1
  have h2 : lam * (((S.max' hne : ℕ) : ℝ) - (S.min' hne : ℕ) - 1) < lam * (w / lam) := by
    rw [mul_div_cancel₀ _ hlam.ne']
    linarith [hm.2.1, hm.2.2, hM.2.1, hM.2.2]
  have h3 := lt_of_mul_lt_mul_left h2 hlam.le
  linarith

/-- A Kusmin-Landau block: indices with `D i ∈ [k+θ, k+1-θ]` form an interval. -/
lemma kl_block (y : ℕ → ℝ) (N : ℕ) (k : ℤ) (θ : ℝ) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hmono : ∀ i j, i ≤ j → j < N → y (i + 1) - y i ≤ y (j + 1) - y j) :
    ‖∑ i ∈ (range N).filter (fun i => (k : ℝ) + θ ≤ y (i + 1) - y i ∧
        y (i + 1) - y i ≤ k + 1 - θ), ee (y i)‖ ≤ 2 / θ := by
  set F := (range N).filter (fun i => (k : ℝ) + θ ≤ y (i + 1) - y i ∧
        y (i + 1) - y i ≤ k + 1 - θ) with hF
  rcases F.eq_empty_or_nonempty with h0 | hne
  · rw [h0]; simp only [sum_empty, norm_zero]; positivity
  have hmem : ∀ i, i ∈ F ↔ i < N ∧ ((k : ℝ) + θ ≤ y (i + 1) - y i ∧
        y (i + 1) - y i ≤ k + 1 - θ) := fun i => by
    rw [hF, mem_filter, mem_range]
  have hm := (hmem _).mp (F.min'_mem hne)
  have hM := (hmem _).mp (F.max'_mem hne)
  have hin : ∀ i, F.min' hne ≤ i → i ≤ F.max' hne → i ∈ F := fun i h1 h2 => by
    have hiN : i < N := by omega
    rw [hmem]
    refine ⟨hiN, ?_, ?_⟩
    · linarith [hmono _ _ h1 hiN, hm.2.1]
    · linarith [hmono _ _ h2 hM.1, hM.2.2]
  have hFeq : F = Ico (F.min' hne) (F.max' hne + 1) := by
    ext i
    simp only [mem_Ico]
    constructor
    · intro hi
      exact ⟨F.min'_le i hi, Nat.lt_succ_of_le (F.le_max' i hi)⟩
    · rintro ⟨h1, h2⟩
      exact hin i h1 (Nat.lt_succ_iff.mp h2)
  rw [hFeq, sum_Ico_eq_sum_range]
  refine kl_sum_le (fun i => y (F.min' hne + i)) _ k θ hθ hθ2 ?_ ?_
  · intro i hi
    have hmem' : F.min' hne + i ∈ F := hin _ (by omega) (by omega)
    simpa [Nat.add_assoc] using ((hmem _).mp hmem').2
  · intro i hi j hj hij
    have hmem' : F.min' hne + j ∈ F := hin _ (by omega) (by omega)
    simpa [Nat.add_assoc] using hmono _ _ (Nat.add_le_add_left hij _) ((hmem _).mp hmem').1

/-- One fiber `{i : ⌊D i - θ⌋ = k}`: a Kusmin-Landau block plus indices with `D i` near `k+1`. -/
lemma fiber_bound (y : ℕ → ℝ) (N : ℕ) (lam : ℝ) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (hmono : ∀ i j, i ≤ j → j < N → y (i + 1) - y i ≤ y (j + 1) - y j)
    (hlow : ∀ i j, i ≤ j → j < N → lam * ((j : ℝ) - i - 1) ≤ (y (j + 1) - y j) - (y (i + 1) - y i))
    (k : ℤ) :
    ‖∑ i ∈ (range N).filter (fun i => ⌊y (i + 1) - y i - Real.sqrt lam / 2⌋ = k), ee (y i)‖
      ≤ 7 / Real.sqrt lam := by
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hs1 : Real.sqrt lam ≤ 1 := by
    rw [Real.sqrt_le_one]; exact hlam1
  have hss : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam.le
  set θ := Real.sqrt lam / 2 with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ2 : θ ≤ 1 / 2 := by rw [hθ]; linarith
  set F1 := (range N).filter (fun i => (k : ℝ) + θ ≤ y (i + 1) - y i ∧
        y (i + 1) - y i ≤ k + 1 - θ) with hF1
  set F2 := (range N).filter (fun i => ((k : ℝ) + 1 - θ) < y (i + 1) - y i ∧
        y (i + 1) - y i < ((k : ℝ) + 1 - θ) + 2 * θ) with hF2
  have hunion : (range N).filter (fun i => ⌊y (i + 1) - y i - θ⌋ = k) = F1 ∪ F2 := by
    ext i
    simp only [hF1, hF2, mem_union, mem_filter, mem_range, Int.floor_eq_iff]
    constructor
    · rintro ⟨hi, h1, h2⟩
      by_cases hc : y (i + 1) - y i ≤ k + 1 - θ
      · exact Or.inl ⟨hi, by linarith, hc⟩
      · exact Or.inr ⟨hi, by linarith, by linarith⟩
    · rintro (⟨hi, h1, h2⟩ | ⟨hi, h1, h2⟩)
      · exact ⟨hi, by linarith, by linarith⟩
      · exact ⟨hi, by linarith, by linarith⟩
  have hdisj : Disjoint F1 F2 := by
    rw [disjoint_left]
    intro i h1 h2
    simp only [hF1, hF2, mem_filter] at h1 h2
    linarith [h1.2.2, h2.2.1]
  rw [hunion, sum_union hdisj]
  have hA := kl_block y N k θ hθ0 hθ2 hmono
  have hB := window_card y N lam hlam hlow ((k : ℝ) + 1 - θ) (2 * θ) (by positivity)
  have hnB : ‖∑ i ∈ F2, ee (y i)‖ ≤ (F2.card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i ∈ F2, ‖ee (y i)‖ = 1 := fun i _ => by
      unfold ee; exact Complex.norm_exp_ofReal_mul_I _
    rw [sum_congr rfl this]; simp
  have e1 : 2 / θ = 4 / Real.sqrt lam := by rw [hθ]; field_simp; ring
  have e2 : 2 * θ / lam = 1 / Real.sqrt lam := by
    rw [hθ, div_eq_div_iff hlam.ne' hs.ne']; linear_combination hss
  have e3 : 2 ≤ 2 / Real.sqrt lam := by rw [le_div_iff₀ hs]; linarith
  have e4 : 7 / Real.sqrt lam = 4 / Real.sqrt lam + 1 / Real.sqrt lam + 2 / Real.sqrt lam := by ring
  refine (norm_add_le _ _).trans ?_
  rw [e1] at hA
  rw [e2] at hB
  linarith

/-- Counting blocks: `‖∑_{i<N} e(y i)‖ ≤ 7 h N √λ + 14/√λ`. -/
theorem core_sum (y : ℕ → ℝ) (N : ℕ) (lam h : ℝ) (hlam : 0 < lam) (hlam1 : lam ≤ 1) (h1 : 1 ≤ h)
    (hmono : ∀ i j, i ≤ j → j < N → y (i + 1) - y i ≤ y (j + 1) - y j)
    (hlow : ∀ i j, i ≤ j → j < N → lam * ((j : ℝ) - i - 1) ≤ (y (j + 1) - y j) - (y (i + 1) - y i))
    (hup : ∀ i j, i ≤ j → j < N → (y (j + 1) - y j) - (y (i + 1) - y i) ≤ h * lam * ((j : ℝ) - i + 1)) :
    ‖∑ i ∈ range N, ee (y i)‖ ≤ 7 * h * N * Real.sqrt lam + 14 / Real.sqrt lam := by
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hss : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam.le
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [range_zero, sum_empty, norm_zero]; positivity
  set g : ℕ → ℤ := fun i => ⌊y (i + 1) - y i - Real.sqrt lam / 2⌋ with hg
  have hgmono : ∀ i j, i ≤ j → j < N → g i ≤ g j := fun i j hij hj =>
    Int.floor_le_floor (by linarith [hmono i j hij hj])
  have hmaps : ∀ i ∈ range N, g i ∈ Icc (g 0) (g (N - 1)) := fun i hi => by
    have hi' := mem_range.mp hi
    exact mem_Icc.mpr ⟨hgmono 0 i (Nat.zero_le _) hi', hgmono i (N - 1) (by omega) (by omega)⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine (norm_sum_le _ _).trans ?_
  have hfib := fun k : ℤ => fiber_bound y N lam hlam hlam1 hmono hlow k
  have hbd := sum_le_card_nsmul (Icc (g 0) (g (N - 1))) _ (7 / Real.sqrt lam)
    (fun k _ => hfib k)
  refine hbd.trans ?_
  rw [nsmul_eq_mul]
  -- number of fibers
  have hcard : ((Icc (g 0) (g (N - 1))).card : ℝ) ≤ h * lam * N + 2 := by
    have h0 : g 0 ≤ g (N - 1) := hgmono 0 (N - 1) (Nat.zero_le _) (by omega)
    have hc : ((Icc (g 0) (g (N - 1))).card : ℤ) = g (N - 1) + 1 - g 0 := by
      rw [Int.card_Icc]; omega
    have hcR : ((Icc (g 0) (g (N - 1))).card : ℝ) = (g (N - 1) : ℝ) + 1 - g 0 := by
      exact_mod_cast hc
    have hup' := hup 0 (N - 1) (Nat.zero_le _) (by omega)
    have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub hN]; simp
    have f1 : (g (N - 1) : ℝ) ≤ y (N - 1 + 1) - y (N - 1) - Real.sqrt lam / 2 := Int.floor_le _
    have f2 : y (0 + 1) - y 0 - Real.sqrt lam / 2 < (g 0 : ℝ) + 1 := Int.lt_floor_add_one _
    rw [hcR]
    rw [hN1] at hup'
    simp only [Nat.cast_zero] at hup'
    nlinarith
  have h7 : (0 : ℝ) ≤ 7 / Real.sqrt lam := by positivity
  calc ((Icc (g 0) (g (N - 1))).card : ℝ) * (7 / Real.sqrt lam)
      ≤ (h * lam * N + 2) * (7 / Real.sqrt lam) := mul_le_mul_of_nonneg_right hcard h7
    _ = 7 * h * N * (lam / Real.sqrt lam) + 14 / Real.sqrt lam := by ring
    _ = 7 * h * N * Real.sqrt lam + 14 / Real.sqrt lam := by
      rw [div_eq_of_eq_mul hs.ne' hss.symm]

end E424
end

section
/-
# Erdős 424: helpers for tool T7 (mean value estimates).
-/


namespace E424

open Finset

/-- Mean value theorem for a function with derivative on `[x, x+1] ⊆ [a, b]`. -/
lemma mvt_unit {a b : ℝ} {f f' : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    {x : ℝ} (hx : a ≤ x) (hx1 : x + 1 ≤ b) : ∃ ξ ∈ Set.Ioo x (x + 1), f' ξ = f (x + 1) - f x := by
  have hc : ContinuousOn f (Set.Icc x (x + 1)) := fun t ht =>
    (hf t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, h⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : x < x + 1) hc
    (fun t ht => hf t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  exact ⟨ξ, hξ, by rw [h]; simp⟩

/-- Increments `D n = φ(n+1) - φ n` of a function with `λ ≤ φ'' ≤ hλ`. -/
lemma incr_bounds {a b lam h : ℝ} {φ φ' φ'' : ℝ → ℝ} (hlam : 0 < lam)
    (hφ : ∀ x ∈ Set.Icc a b, HasDerivAt φ (φ' x) x ∧ HasDerivAt φ' (φ'' x) x ∧
      lam ≤ φ'' x ∧ φ'' x ≤ h * lam)
    {n n' : ℕ} (hnn : n ≤ n') (han : a ≤ n) (hnb : (n' : ℝ) + 1 ≤ b) :
    (φ (n + 1) - φ n ≤ φ (n' + 1) - φ n') ∧
    lam * ((n' : ℝ) - n - 1) ≤ (φ (n' + 1) - φ n') - (φ (n + 1) - φ n) ∧
    (φ (n' + 1) - φ n') - (φ (n + 1) - φ n) ≤ h * lam * ((n' : ℝ) - n + 1) := by
  have hnn' : (n : ℝ) ≤ n' := by exact_mod_cast hnn
  have hh : 0 ≤ h * lam - lam := by
    have := (hφ n ⟨han, by linarith⟩).2.2
    linarith [this.1, this.2]
  rcases hnn.eq_or_lt with rfl | hlt
  · simp only [sub_self, zero_add, le_refl, true_and]
    refine ⟨by nlinarith, by nlinarith⟩
  have hlt' : (n : ℝ) + 1 ≤ n' := by exact_mod_cast hlt
  obtain ⟨ξ, hξ, hξe⟩ := mvt_unit (fun x hx => (hφ x hx).1) han (by linarith : (n : ℝ) + 1 ≤ b)
  obtain ⟨ξ', hξ', hξe'⟩ := mvt_unit (fun x hx => (hφ x hx).1) (by linarith : a ≤ (n' : ℝ)) hnb
  have hord : ξ < ξ' := by linarith [hξ.2, hξ'.1]
  have hc : ContinuousOn φ' (Set.Icc ξ ξ') := fun t ht =>
    (hφ t ⟨by linarith [ht.1, hξ.1], by linarith [ht.2, hξ'.2]⟩).2.1.continuousAt.continuousWithinAt
  obtain ⟨η, hη, hηe⟩ := exists_hasDerivAt_eq_slope φ' φ'' hord hc
    (fun t ht => (hφ t ⟨by linarith [ht.1, hξ.1], by linarith [ht.2, hξ'.2]⟩).2.1)
  have hηb := (hφ η ⟨by linarith [hη.1, hξ.1], by linarith [hη.2, hξ'.2]⟩).2.2
  have hd : φ' ξ' - φ' ξ = φ'' η * (ξ' - ξ) := by
    rw [hηe, div_mul_cancel₀ _ (by linarith : ξ' - ξ ≠ 0)]
  have hpos : 0 < ξ' - ξ := by linarith
  have hD : (φ (n' + 1) - φ n') - (φ (n + 1) - φ n) = φ'' η * (ξ' - ξ) := by
    rw [← hξe, ← hξe', hd]
  rw [hD]
  refine ⟨?_, ?_, ?_⟩
  · have : 0 ≤ φ'' η * (ξ' - ξ) := mul_nonneg (by linarith [hηb.1]) hpos.le
    linarith [hD]
  · nlinarith [hηb.1, hξ.2, hξ'.1]
  · nlinarith [hηb.2, hξ.1, hξ'.2]

/-- Unit increments of `G` are bounded by `G1`. -/
lemma unit_incr_le {a b G1 : ℝ} {G G' : ℝ → ℝ}
    (hG : ∀ x ∈ Set.Icc a b, HasDerivAt G (G' x) x ∧ |G' x| ≤ G1)
    {x : ℝ} (hx : a ≤ x) (hx1 : x + 1 ≤ b) : |G (x + 1) - G x| ≤ G1 := by
  obtain ⟨ξ, hξ, h⟩ := mvt_unit (fun x hx => (hG x hx).1) hx hx1
  rw [← h]
  exact (hG ξ ⟨by linarith [hξ.1], by linarith [hξ.2]⟩).2

end E424
end

section
/-
# Erdős 424: tool T7. Absolute existential constants; Mathlib only.
-/

open Finset

namespace E424

/-- **T7**, second derivative test for sums. `λ ≤ 1` is needed (v2 omits it): for `λ > 1` and a short
interval around one integer the bound fails. -/
theorem T7_second_derivative_sum : ∃ C > 0, ∀ (a b lam h G0 G1 : ℝ) (φ φ' φ'' G G' : ℝ → ℝ),
    0 ≤ a → a ≤ b → 0 < lam → lam ≤ 1 → 1 ≤ h → 0 ≤ G0 → 0 ≤ G1 →
    (∀ x ∈ Set.Icc a b, HasDerivAt φ (φ' x) x ∧ HasDerivAt φ' (φ'' x) x ∧
      lam ≤ φ'' x ∧ φ'' x ≤ h * lam) →
    (∀ x ∈ Set.Icc a b, HasDerivAt G (G' x) x ∧ |G x| ≤ G0 ∧ |G' x| ≤ G1) →
    ‖∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (G n : ℂ) * ee (φ n)‖ ≤
      C * h * (G0 + G1 * (b - a)) * ((b - a) * Real.sqrt lam + 1 / Real.sqrt lam) := by
  refine ⟨15, by norm_num, ?_⟩
  intro a b lam h G0 G1 φ φ' φ'' G G' ha hab hlam hlam1 hh hG0 hG1 hφ hG
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hs1 : Real.sqrt lam ≤ 1 := by rw [Real.sqrt_le_one]; exact hlam1
  have hba : 0 ≤ b - a := by linarith
  set s := Real.sqrt lam with hsdef
  set Bd := (b - a) * s + 1 / s with hBd
  have hBd0 : 0 < Bd := by positivity
  have hGsum : 0 ≤ G0 + G1 * (b - a) := by positivity
  have hrhs : 0 ≤ 15 * h * (G0 + G1 * (b - a)) * Bd := by
    have : 0 ≤ h := by linarith
    positivity
  set m := ⌊a⌋₊ with hm
  set M := ⌊b⌋₊ with hM
  have hma : (m : ℝ) ≤ a := Nat.floor_le ha
  have ham : a < m + 1 := Nat.lt_floor_add_one a
  have hMb : (M : ℝ) ≤ b := Nat.floor_le (by linarith)
  rcases le_or_gt M m with hMm | hMm
  · rw [Ioc_eq_empty (by omega)]
    simp only [sum_empty, norm_zero]
    exact hrhs
  -- reindex
  obtain ⟨N, hN⟩ : ∃ N, N = M - m := ⟨_, rfl⟩
  have hNpos : 1 ≤ N := by omega
  have hNb : (N : ℝ) < b - a + 1 := by
    have : (N : ℝ) = M - m := by rw [hN, Nat.cast_sub hMm.le]
    linarith
  have hIoc : ∑ n ∈ Ioc m M, (G n : ℂ) * ee (φ n)
      = ∑ i ∈ range N, (G ((m + 1 + i : ℕ) : ℝ) : ℂ) * ee (φ ((m + 1 + i : ℕ) : ℝ)) := by
    rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range]
    have : M + 1 - (m + 1) = N := by omega
    rw [this]
  rw [hIoc]
  set y : ℕ → ℝ := fun i => φ ((m + 1 + i : ℕ) : ℝ) with hy
  set E : ℕ → ℂ := fun i => ee (y i) with hE
  set g : ℕ → ℂ := fun i => (G ((m + 1 + i : ℕ) : ℝ) : ℂ) with hg
  have hEn : ∀ i, ‖E i‖ = 1 := fun i => by
    simp only [hE, ee]; exact Complex.norm_exp_ofReal_mul_I _
  -- partial sums
  set B := 7 * h * (b - a) * s + 15 / s with hB
  have hB0 : 0 ≤ B := by
    have : 0 ≤ h := by linarith
    positivity
  have hpart : ∀ r, r ≤ N → ‖∑ i ∈ range r, E i‖ ≤ B := by
    intro r hr
    rcases r with _ | q
    · simpa using hB0
    have hq : (q : ℝ) < b - a := by
      have : ((q + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hr
      push_cast at this
      linarith
    have hcast : ∀ j : ℕ, y (j + 1) = φ (((m + 1 + j : ℕ) : ℝ) + 1) := fun j => by
      simp only [hy]; congr 1; push_cast; ring
    have hbnd : ∀ i j, i ≤ j → j < q → (φ (((m + 1 + i : ℕ) : ℝ) + 1) - φ ((m + 1 + i : ℕ) : ℝ)
        ≤ φ (((m + 1 + j : ℕ) : ℝ) + 1) - φ ((m + 1 + j : ℕ) : ℝ)) ∧
        lam * ((j : ℝ) - i - 1) ≤ (φ (((m + 1 + j : ℕ) : ℝ) + 1) - φ ((m + 1 + j : ℕ) : ℝ))
          - (φ (((m + 1 + i : ℕ) : ℝ) + 1) - φ ((m + 1 + i : ℕ) : ℝ)) ∧
        (φ (((m + 1 + j : ℕ) : ℝ) + 1) - φ ((m + 1 + j : ℕ) : ℝ))
          - (φ (((m + 1 + i : ℕ) : ℝ) + 1) - φ ((m + 1 + i : ℕ) : ℝ)) ≤ h * lam * ((j : ℝ) - i + 1) := by
      intro i j hij hj
      have := incr_bounds hlam hφ (n := m + 1 + i) (n' := m + 1 + j) (by omega)
        (by push_cast; linarith)
        (by
          have : ((m + 1 + j + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast (by omega : m + 1 + j + 1 ≤ M)
          push_cast at this ⊢; linarith)
      push_cast at this ⊢
      convert this using 3 <;> ring
    have hcore := core_sum y q lam h hlam hlam1 hh
      (fun i j hij hj => by
        rw [hcast, hcast]; exact (hbnd i j hij hj).1)
      (fun i j hij hj => by
        rw [hcast, hcast]; exact (hbnd i j hij hj).2.1)
      (fun i j hij hj => by
        rw [hcast, hcast]; exact (hbnd i j hij hj).2.2)
    rw [sum_range_succ]
    refine (norm_add_le _ _).trans ?_
    rw [hEn]
    have h1s : 1 ≤ 1 / s := by rw [le_div_iff₀ hs]; linarith
    have hh0 : 0 ≤ h := by linarith
    have : 7 * h * q * s ≤ 7 * h * (b - a) * s := by gcongr
    have h15 : 14 / s + 1 ≤ 15 / s := by
      have : 14 / s + 1 / s = 15 / s := by ring
      linarith
    simp only [hE]
    linarith
  -- Abel summation
  have habel := sum_range_by_parts g E N
  simp only [smul_eq_mul] at habel
  have hterm : ∀ i, g i * E i = (G ((m + 1 + i : ℕ) : ℝ) : ℂ) * ee (φ ((m + 1 + i : ℕ) : ℝ)) :=
    fun i => rfl
  have hfinal : ‖∑ i ∈ range N, g i * E i‖ ≤ G0 * B + ((N : ℝ) - 1) * (G1 * B) := by
    rw [habel]
    refine (norm_sub_le _ _).trans ?_
    have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hNpos]; simp
    have hlast : ‖g (N - 1)‖ ≤ G0 := by
      simp only [hg, Complex.norm_real, Real.norm_eq_abs]
      refine (hG _ ⟨?_, ?_⟩).2.1
      · push_cast; linarith
      · have : ((m + 1 + (N - 1) : ℕ) : ℝ) ≤ M := by
          exact_mod_cast (by omega : m + 1 + (N - 1) ≤ M)
        linarith
    have h1 : ‖g (N - 1) * ∑ i ∈ range N, E i‖ ≤ G0 * B := by
      rw [norm_mul]
      exact mul_le_mul hlast (hpart N le_rfl) (norm_nonneg _) hG0
    have h2 : ‖∑ i ∈ range (N - 1), (g (i + 1) - g i) * ∑ j ∈ range (i + 1), E j‖
        ≤ ((N - 1 : ℕ) : ℝ) * (G1 * B) := by
      refine (norm_sum_le _ _).trans ?_
      have : ∀ i ∈ range (N - 1), ‖(g (i + 1) - g i) * ∑ j ∈ range (i + 1), E j‖ ≤ G1 * B := by
        intro i hi
        have hi' := mem_range.mp hi
        rw [norm_mul]
        have hd : ‖g (i + 1) - g i‖ ≤ G1 := by
          have hx : ((m + 1 + (i + 1) : ℕ) : ℝ) = ((m + 1 + i : ℕ) : ℝ) + 1 := by push_cast; ring
          simp only [hg]
          rw [hx, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          refine unit_incr_le (fun x hx => ⟨(hG x hx).1, (hG x hx).2.2⟩) (by push_cast; linarith) ?_
          have : ((m + 1 + i + 1 : ℕ) : ℝ) ≤ M := by
            exact_mod_cast (by omega : m + 1 + i + 1 ≤ M)
          push_cast at this ⊢; linarith
        exact mul_le_mul hd (hpart (i + 1) (by omega)) (norm_nonneg _) hG1
      refine (sum_le_card_nsmul _ _ _ this).trans ?_
      simp
    rw [hN1] at h2
    linarith
  have hNm : (N : ℝ) - 1 ≤ b - a := by linarith
  have hBle : B ≤ 15 * h * Bd := by
    have hh0 : 0 ≤ h := by linarith
    have e1 : 7 * h * (b - a) * s ≤ 15 * h * ((b - a) * s) := by
      have : 0 ≤ h * ((b - a) * s) := by positivity
      linarith
    have e2 : 15 / s ≤ 15 * h * (1 / s) := by
      have : 15 / s * 1 ≤ 15 / s * h := mul_le_mul_of_nonneg_left hh (by positivity)
      calc 15 / s = 15 / s * 1 := by ring
        _ ≤ 15 / s * h := this
        _ = 15 * h * (1 / s) := by ring
    simp only [hB, hBd]
    linarith
  have hG1B : 0 ≤ G1 * B := by positivity
  calc _ ≤ G0 * B + ((N : ℝ) - 1) * (G1 * B) := hfinal
    _ ≤ G0 * B + (b - a) * (G1 * B) := by gcongr
    _ = (G0 + G1 * (b - a)) * B := by ring
    _ ≤ (G0 + G1 * (b - a)) * (15 * h * Bd) := mul_le_mul_of_nonneg_left hBle hGsum
    _ = 15 * h * (G0 + G1 * (b - a)) * Bd := by ring

end E424
end

section
/-
# Erdős 424: helpers for tool T8 (second derivative test).
-/


namespace E424

open Real

/-- `∫_c^d dt/(t²+λ)` is at most `π/√λ` in absolute value, for any `c, d`. -/
theorem abs_intervalIntegral_inv_sq_add_le (c d lam : ℝ) (hlam : 0 < lam) :
    |∫ t in c..d, 1 / (t ^ 2 + lam)| ≤ π / √lam := by
  have hs : 0 < √lam := Real.sqrt_pos.mpr hlam
  have hs2 : √lam ^ 2 = lam := Real.sq_sqrt hlam.le
  set s := √lam with hs_def
  let F : ℝ → ℝ := fun t => arctan (t / s) / s
  have hF : ∀ t ∈ Set.uIcc c d, HasDerivAt F (1 / (t ^ 2 + lam)) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => t / s) (1 / s) t := (hasDerivAt_id t).div_const s
    have h2 := (h1.arctan).div_const s
    refine h2.congr_deriv ?_
    have hD : t ^ 2 + lam ≠ 0 := (by nlinarith [sq_nonneg t] : (0:ℝ) < t ^ 2 + lam).ne'
    rw [div_pow]
    field_simp
    rw [hs2]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF]
  · have hb : |arctan (d / s) - arctan (c / s)| ≤ π := by
      have := arctan_lt_pi_div_two (d / s)
      have := neg_pi_div_two_lt_arctan (d / s)
      have := arctan_lt_pi_div_two (c / s)
      have := neg_pi_div_two_lt_arctan (c / s)
      rw [abs_le]; constructor <;> linarith
    show |arctan (d / s) / s - arctan (c / s) / s| ≤ π / s
    rw [← sub_div, abs_div, abs_of_pos hs]
    exact div_le_div_of_nonneg_right hb hs.le
  · exact (Continuous.div continuous_const (by fun_prop)
      (fun t => (by nlinarith [sq_nonneg t] : (0:ℝ) < t ^ 2 + lam).ne')).intervalIntegrable _ _

/-- Change of variables for the kernel `1/(g(x)²+λ) · g'(x)`: its integral is `∫ dt/(t²+λ)` over
`g(a)..g(b)`, hence at most `π/√λ` in absolute value. -/
theorem abs_intervalIntegral_kernel_le (a b lam : ℝ) (hlam : 0 < lam) (g g' : ℝ → ℝ)
    (hg : ∀ x ∈ Set.uIcc a b, HasDerivAt g (g' x) x) (hg' : ContinuousOn g' (Set.uIcc a b)) :
    |∫ x in a..b, 1 / (g x ^ 2 + lam) * g' x| ≤ π / √lam := by
  have hc : Continuous fun t : ℝ => 1 / (t ^ 2 + lam) :=
    continuous_const.div (by fun_prop) fun t => (by nlinarith [sq_nonneg t] : (0 : ℝ) < t ^ 2 + lam).ne'
  have := intervalIntegral.integral_comp_mul_deriv hg hg' hc
  simp only [Function.comp_apply] at this
  rw [this]
  exact abs_intervalIntegral_inv_sq_add_le _ _ lam hlam

/-- Derivative of `t ↦ t/(t²+λ)`. -/
theorem hasDerivAt_q (lam t : ℝ) (hlam : 0 < lam) :
    HasDerivAt (fun t : ℝ => t / (t ^ 2 + lam)) ((lam - t ^ 2) / (t ^ 2 + lam) ^ 2) t := by
  have hD : t ^ 2 + lam ≠ 0 := (by nlinarith [sq_nonneg t] : (0 : ℝ) < t ^ 2 + lam).ne'
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + lam) (2 * t) t :=
    ((hasDerivAt_pow 2 t).add_const lam).congr_deriv (by ring)
  refine ((hasDerivAt_id t).div h1 hD).congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- `|t/(t²+λ)| ≤ 1/(2√λ)` (AM-GM). -/
theorem abs_q_le (lam t : ℝ) (hlam : 0 < lam) :
    |t / (t ^ 2 + lam)| ≤ 1 / (2 * √lam) := by
  have hs : 0 < √lam := Real.sqrt_pos.mpr hlam
  have hs2 : √lam ^ 2 = lam := Real.sq_sqrt hlam.le
  have hD : 0 < t ^ 2 + lam := by nlinarith [sq_nonneg t]
  rw [abs_div, abs_of_pos hD, div_le_div_iff₀ hD (by positivity)]
  nlinarith [sq_nonneg (|t| - √lam), sq_abs t]

/-- `|(λ - t²)/(t²+λ)²| ≤ 1/(t²+λ)`. -/
theorem abs_q'_le (lam t : ℝ) (hlam : 0 < lam) :
    |(lam - t ^ 2) / (t ^ 2 + lam) ^ 2| ≤ 1 / (t ^ 2 + lam) := by
  have hD : 0 < t ^ 2 + lam := by nlinarith [sq_nonneg t]
  rw [abs_div, abs_of_pos (pow_pos hD 2), div_le_div_iff₀ (pow_pos hD 2) hD]
  have h2 : |lam - t ^ 2| ≤ t ^ 2 + lam := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg t]
  nlinarith [abs_nonneg (lam - t ^ 2)]

end E424
end

section
/-
# Erdős 424: tool T8. Absolute existential constants; Mathlib only.
-/

open Finset MeasureTheory intervalIntegral

namespace E424

/-- **T8**, second derivative test for integrals. Proof: with `μ = √λ` and `q(t) = t/(t²+λ)`,
`G e^{iφ} = (-i G q(φ')) (i φ' e^{iφ}) + G λ/(φ'²+λ) e^{iφ}`. Integrate the first term by parts
(`|q| ≤ 1/(2μ)`, `∫|(Gq)'| ≤ G1 (b-a)/(2μ) + G0 ∫ φ''/(φ'²+λ)`), and bound the second by
`G0 ∫ φ''/(φ'²+λ)`. The last integral is `≤ π/μ` by the substitution `t = φ'(x)`. -/
theorem T8_second_derivative_integral : ∃ C > 0,
    ∀ (a b lam G0 G1 : ℝ) (φ φ' φ'' G G' : ℝ → ℝ),
    a ≤ b → 0 < lam → 0 ≤ G0 → 0 ≤ G1 →
    (∀ x ∈ Set.Icc a b, HasDerivAt φ (φ' x) x ∧ HasDerivAt φ' (φ'' x) x ∧ lam ≤ φ'' x) →
    ContinuousOn φ'' (Set.Icc a b) →
    (∀ x ∈ Set.Icc a b, HasDerivAt G (G' x) x ∧ |G x| ≤ G0 ∧ |G' x| ≤ G1) →
    ContinuousOn G' (Set.Icc a b) →
    ‖∫ x in a..b, (G x : ℂ) * Complex.exp ((φ x : ℂ) * Complex.I)‖ ≤
      C * (G0 + G1 * (b - a)) / Real.sqrt lam := by
  refine ⟨8, by norm_num, ?_⟩
  intro a b lam G0 G1 φ φ' φ'' G G' hab hlam hG0 hG1 hφ hφ''c hG hG'c
  have hs : 0 < √lam := Real.sqrt_pos.mpr hlam
  have huI : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hφ0 : ∀ x ∈ Set.Icc a b, HasDerivAt φ (φ' x) x := fun x hx => (hφ x hx).1
  have hφ1 : ∀ x ∈ Set.Icc a b, HasDerivAt φ' (φ'' x) x := fun x hx => (hφ x hx).2.1
  have hφlb : ∀ x ∈ Set.Icc a b, lam ≤ φ'' x := fun x hx => (hφ x hx).2.2
  have cφ : ContinuousOn φ (Set.Icc a b) := fun x hx => (hφ0 x hx).continuousAt.continuousWithinAt
  have cφ' : ContinuousOn φ' (Set.Icc a b) := fun x hx => (hφ1 x hx).continuousAt.continuousWithinAt
  have cG : ContinuousOn G (Set.Icc a b) := fun x hx => (hG x hx).1.continuousAt.continuousWithinAt
  have cK : ContinuousOn (fun x => 1 / (φ' x ^ 2 + lam) * φ'' x) (Set.Icc a b) := by
    refine ContinuousOn.mul (ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => ?_) hφ''c
    nlinarith [sq_nonneg (φ' x)]
  -- the pieces of the integrand
  have hDerivP : ∀ x ∈ Set.Icc a b, HasDerivAt (fun x => G x * (φ' x / (φ' x ^ 2 + lam)))
      (G' x * (φ' x / (φ' x ^ 2 + lam)) + G x * ((lam - φ' x ^ 2) / (φ' x ^ 2 + lam) ^ 2 * φ'' x)) x :=
    fun x hx => (hG x hx).1.mul ((hasDerivAt_q lam (φ' x) hlam).comp x (hφ1 x hx))
  have hDerivE : ∀ x ∈ Set.Icc a b, HasDerivAt (fun x => Complex.exp ((φ x : ℂ) * Complex.I))
      (Complex.I * (φ' x : ℂ) * Complex.exp ((φ x : ℂ) * Complex.I)) x := by
    intro x hx
    refine (((hφ0 x hx).ofReal_comp.mul_const Complex.I).cexp).congr_deriv ?_
    ring
  -- bounds on the real pieces
  have hPb : ∀ x ∈ Set.Icc a b, |G x * (φ' x / (φ' x ^ 2 + lam))| ≤ G0 * (1 / (2 * √lam)) := by
    intro x hx
    rw [abs_mul]
    exact mul_le_mul (hG x hx).2.1 (abs_q_le lam (φ' x) hlam) (abs_nonneg _) hG0
  have hPd' : ∀ x ∈ Set.Icc a b,
      |G' x * (φ' x / (φ' x ^ 2 + lam)) + G x * ((lam - φ' x ^ 2) / (φ' x ^ 2 + lam) ^ 2 * φ'' x)|
        ≤ G1 * (1 / (2 * √lam)) + G0 * (1 / (φ' x ^ 2 + lam) * φ'' x) := by
    intro x hx
    have hK0 : 0 ≤ φ'' x := by linarith [hφlb x hx]
    have e1 : |G' x * (φ' x / (φ' x ^ 2 + lam))| ≤ G1 * (1 / (2 * √lam)) := by
      rw [abs_mul]
      exact mul_le_mul (hG x hx).2.2 (abs_q_le lam (φ' x) hlam) (abs_nonneg _) hG1
    have e2 : |G x * ((lam - φ' x ^ 2) / (φ' x ^ 2 + lam) ^ 2 * φ'' x)|
        ≤ G0 * (1 / (φ' x ^ 2 + lam) * φ'' x) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hK0]
      have h4 : |(lam - φ' x ^ 2) / (φ' x ^ 2 + lam) ^ 2| * φ'' x ≤ 1 / (φ' x ^ 2 + lam) * φ'' x :=
        mul_le_mul_of_nonneg_right (abs_q'_le lam (φ' x) hlam) hK0
      exact mul_le_mul (hG x hx).2.1 h4 (mul_nonneg (abs_nonneg _) hK0) hG0
    exact (abs_add_le _ _).trans (add_le_add e1 e2)
  have hK : ∀ x ∈ Set.Icc a b, 0 ≤ 1 / (φ' x ^ 2 + lam) * φ'' x := fun x hx =>
    mul_nonneg (one_div_nonneg.mpr (by nlinarith [sq_nonneg (φ' x)])) (by linarith [hφlb x hx])
  -- continuity on [a, b] of the pieces of the integrand
  have cP : ContinuousOn (fun x => G x * (φ' x / (φ' x ^ 2 + lam))) (Set.Icc a b) :=
    fun x hx => (hDerivP x hx).continuousAt.continuousWithinAt
  have cE : ContinuousOn (fun x => Complex.exp ((φ x : ℂ) * Complex.I)) (Set.Icc a b) :=
    fun x hx => (hDerivE x hx).continuousAt.continuousWithinAt
  have cPd : ContinuousOn (fun x => G' x * (φ' x / (φ' x ^ 2 + lam)) + G x * ((lam - φ' x ^ 2) / (φ' x ^ 2 + lam) ^ 2 * φ'' x)) (Set.Icc a b) := by
    have hq : ContinuousOn (fun x => φ' x / (φ' x ^ 2 + lam)) (Set.Icc a b) :=
      ContinuousOn.div cφ' (by fun_prop) fun x _ => by nlinarith [sq_nonneg (φ' x)]
    have hq' : ContinuousOn (fun x => (lam - φ' x ^ 2) / (φ' x ^ 2 + lam) ^ 2) (Set.Icc a b) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun x _ => by nlinarith [sq_nonneg (φ' x)]
    exact (hG'c.mul hq).add (cG.mul (hq'.mul hφ''c))
  -- splitting the integrand: `G e^{iφ} = (-i G q(φ')) (i φ' e^{iφ}) + G λ/(φ'²+λ) e^{iφ}`
  have hsplit : ∀ x ∈ Set.Icc a b, (G x : ℂ) * Complex.exp ((φ x : ℂ) * Complex.I) =
      ((G x * (φ' x / (φ' x ^ 2 + lam)) : ℝ) : ℂ) * (-Complex.I) *
        (Complex.I * (φ' x : ℂ) * Complex.exp ((φ x : ℂ) * Complex.I)) +
      ((G x * (lam / (φ' x ^ 2 + lam)) : ℝ) : ℂ) * Complex.exp ((φ x : ℂ) * Complex.I) := by
    intro x hx
    have hD : φ' x ^ 2 + lam ≠ 0 := (by nlinarith [sq_nonneg (φ' x)] : (0 : ℝ) < φ' x ^ 2 + lam).ne'
    have hDc : (φ' x : ℂ) ^ 2 + lam ≠ 0 := by exact_mod_cast hD
    have hr : (G x : ℂ) * ((φ' x : ℂ) / ((φ' x : ℂ) ^ 2 + lam)) * (φ' x : ℂ) +
        (G x : ℂ) * ((lam : ℂ) / ((φ' x : ℂ) ^ 2 + lam)) = G x := by
      field_simp
    push_cast
    linear_combination ((G x : ℂ) * ((φ' x : ℂ) / ((φ' x : ℂ) ^ 2 + lam)) * (φ' x : ℂ) *
      Complex.exp ((φ x : ℂ) * Complex.I)) * Complex.I_mul_I - Complex.exp ((φ x : ℂ) * Complex.I) * hr
  -- continuity of the two integrands
  have cPc : ContinuousOn (fun x => ((G x * (φ' x / (φ' x ^ 2 + lam)) : ℝ) : ℂ)) (Set.Icc a b) :=
    Complex.continuous_ofReal.comp_continuousOn cP
  have cφc : ContinuousOn (fun x => (φ' x : ℂ)) (Set.Icc a b) :=
    Complex.continuous_ofReal.comp_continuousOn cφ'
  have cF1 : ContinuousOn (fun x => ((G x * (φ' x / (φ' x ^ 2 + lam)) : ℝ) : ℂ) * (-Complex.I) *
      (Complex.I * (φ' x : ℂ) * Complex.exp ((φ x : ℂ) * Complex.I))) (Set.Icc a b) :=
    (cPc.mul continuousOn_const).mul (continuousOn_const.mul cφc |>.mul cE)
  have cF2 : ContinuousOn (fun x => ((G x * (lam / (φ' x ^ 2 + lam)) : ℝ) : ℂ) *
      Complex.exp ((φ x : ℂ) * Complex.I)) (Set.Icc a b) := by
    have cm : ContinuousOn (fun x => G x * (lam / (φ' x ^ 2 + lam))) (Set.Icc a b) :=
      cG.mul (ContinuousOn.div continuousOn_const (by fun_prop) fun x _ =>
        (by nlinarith [sq_nonneg (φ' x)] : (0 : ℝ) < φ' x ^ 2 + lam).ne')
    exact (Complex.continuous_ofReal.comp_continuousOn cm).mul cE
  -- integration by parts on the first piece `(-i G q(φ')) · (i φ' e^{iφ})`
  have hu : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun x => ((G x * (φ' x / (φ' x ^ 2 + lam)) : ℝ) : ℂ) * (-Complex.I))
        (((G' x * (φ' x / (φ' x ^ 2 + lam)) + G x * ((lam - φ' x ^ 2) / (φ' x ^ 2 + lam) ^ 2 * φ'' x) :
          ℝ) : ℂ) * (-Complex.I)) x := by
    intro x hx
    rw [huI] at hx
    exact (hDerivP x hx).ofReal_comp.mul_const _
  have hv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun x => Complex.exp ((φ x : ℂ) * Complex.I))
      (Complex.I * (φ' x : ℂ) * Complex.exp ((φ x : ℂ) * Complex.I)) x := by
    intro x hx
    rw [huI] at hx
    exact hDerivE x hx
  have cPd' : ContinuousOn (fun x => ((G' x * (φ' x / (φ' x ^ 2 + lam)) +
      G x * ((lam - φ' x ^ 2) / (φ' x ^ 2 + lam) ^ 2 * φ'' x) : ℝ) : ℂ) * (-Complex.I))
      (Set.uIcc a b) := by
    rw [huI]
    exact (Complex.continuous_ofReal.comp_continuousOn cPd).mul continuousOn_const
  have cF1' : ContinuousOn (fun x => ((G x * (φ' x / (φ' x ^ 2 + lam)) : ℝ) : ℂ) * (-Complex.I) *
      (Complex.I * (φ' x : ℂ) * Complex.exp ((φ x : ℂ) * Complex.I))) (Set.uIcc a b) := by
    rw [huI]; exact cF1
  have cF2' : ContinuousOn (fun x => ((G x * (lam / (φ' x ^ 2 + lam)) : ℝ) : ℂ) *
      Complex.exp ((φ x : ℂ) * Complex.I)) (Set.uIcc a b) := by
    rw [huI]; exact cF2
  have cV : ContinuousOn (fun x => Complex.I * (φ' x : ℂ) * Complex.exp ((φ x : ℂ) * Complex.I))
      (Set.uIcc a b) := by
    rw [huI]; exact (continuousOn_const.mul cφc).mul cE
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv cPd'.intervalIntegrable
    cV.intervalIntegrable
  beta_reduce at ibp
  -- the integrand splits into the two pieces
  have hsplitI : Set.EqOn (fun x => (G x : ℂ) * Complex.exp ((φ x : ℂ) * Complex.I))
      (fun x => ((G x * (φ' x / (φ' x ^ 2 + lam)) : ℝ) : ℂ) * (-Complex.I) *
        (Complex.I * (φ' x : ℂ) * Complex.exp ((φ x : ℂ) * Complex.I)) +
      ((G x * (lam / (φ' x ^ 2 + lam)) : ℝ) : ℂ) * Complex.exp ((φ x : ℂ) * Complex.I))
      (Set.uIcc a b) := fun x hx => by rw [huI] at hx; exact hsplit x hx
  rw [intervalIntegral.integral_congr hsplitI,
    intervalIntegral.integral_add cF1'.intervalIntegrable cF2'.intervalIntegrable, ibp]
  -- norms: each piece of the bound
  have hE1 : ∀ x : ℝ, ‖Complex.exp ((φ x : ℂ) * Complex.I)‖ = 1 :=
    fun x => Complex.norm_exp_ofReal_mul_I (φ x)
  -- the kernel `1/(φ'²+λ) · φ''` and its integral
  have hKi : IntervalIntegrable (fun x => 1 / (φ' x ^ 2 + lam) * φ'' x) volume a b :=
    (show ContinuousOn (fun x => 1 / (φ' x ^ 2 + lam) * φ'' x) (Set.uIcc a b) by
      rw [huI]; exact cK).intervalIntegrable
  have hIK : ∫ x in a..b, 1 / (φ' x ^ 2 + lam) * φ'' x ≤ Real.pi / √lam :=
    le_trans (le_abs_self _) (abs_intervalIntegral_kernel_le a b lam hlam φ' φ''
      (fun x hx => by rw [huI] at hx; exact hφ1 x hx) (by rw [huI]; exact hφ''c))
  -- endpoint terms
  have hend : ∀ x ∈ Set.Icc a b, ‖((G x * (φ' x / (φ' x ^ 2 + lam)) : ℝ) : ℂ) * (-Complex.I) *
      Complex.exp ((φ x : ℂ) * Complex.I)‖ ≤ G0 * (1 / (2 * √lam)) := by
    intro x hx
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_neg, Complex.norm_I,
      hE1, mul_one, mul_one]
    exact hPb x hx
  -- the derivative term
  have hD1 : ‖∫ x in a..b, ((G' x * (φ' x / (φ' x ^ 2 + lam)) +
      G x * ((lam - φ' x ^ 2) / (φ' x ^ 2 + lam) ^ 2 * φ'' x) : ℝ) : ℂ) * (-Complex.I) *
      Complex.exp ((φ x : ℂ) * Complex.I)‖ ≤
      ∫ x in a..b, (G1 * (1 / (2 * √lam)) + G0 * (1 / (φ' x ^ 2 + lam) * φ'' x)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall fun x hx => ?_) ?_
    · have hx' : x ∈ Set.Icc a b := Set.Ioc_subset_Icc_self hx
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_neg, Complex.norm_I,
        hE1, mul_one, mul_one]
      exact hPd' x hx'
    · exact (show ContinuousOn (fun x => G1 * (1 / (2 * √lam)) + G0 * (1 / (φ' x ^ 2 + lam) * φ'' x))
        (Set.uIcc a b) by rw [huI]; exact continuousOn_const.add (continuousOn_const.mul cK)).intervalIntegrable
  have hgint : ∫ x in a..b, (G1 * (1 / (2 * √lam)) + G0 * (1 / (φ' x ^ 2 + lam) * φ'' x)) =
      (b - a) * (G1 * (1 / (2 * √lam))) + G0 * ∫ x in a..b, 1 / (φ' x ^ 2 + lam) * φ'' x := by
    rw [intervalIntegral.integral_add intervalIntegrable_const (hKi.const_mul G0),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
  -- the second piece
  have hD2 : ‖∫ x in a..b, ((G x * (lam / (φ' x ^ 2 + lam)) : ℝ) : ℂ) *
      Complex.exp ((φ x : ℂ) * Complex.I)‖ ≤ G0 * ∫ x in a..b, 1 / (φ' x ^ 2 + lam) * φ'' x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall fun x hx => ?_) (hKi.const_mul G0)
    have hx' : x ∈ Set.Icc a b := Set.Ioc_subset_Icc_self hx
    have hD : 0 < φ' x ^ 2 + lam := by nlinarith [sq_nonneg (φ' x)]
    have hm : lam / (φ' x ^ 2 + lam) ≤ 1 / (φ' x ^ 2 + lam) * φ'' x := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (hφlb x hx') hD.le
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hE1, mul_one, abs_mul,
      abs_of_nonneg (div_nonneg hlam.le hD.le)]
    exact mul_le_mul (hG x hx').2.1 hm (by positivity) hG0
  -- assemble
  have hIK' := hIK
  have hLa : 0 ≤ b - a := by linarith
  have hA := hend b ⟨hab, le_refl b⟩
  have hB := hend a ⟨le_refl a, hab⟩
  have hsum : ‖((G b * (φ' b / (φ' b ^ 2 + lam)) : ℝ) : ℂ) * (-Complex.I) * Complex.exp ((φ b : ℂ) * Complex.I) - ((G a * (φ' a / (φ' a ^ 2 + lam)) : ℝ) : ℂ) * (-Complex.I) * Complex.exp ((φ a : ℂ) * Complex.I) - (∫ x in a..b, ((G' x * (φ' x / (φ' x ^ 2 + lam)) + G x * ((lam - φ' x ^ 2) / (φ' x ^ 2 + lam) ^ 2 * φ'' x) : ℝ) : ℂ) * (-Complex.I) * Complex.exp ((φ x : ℂ) * Complex.I))‖ ≤ G0 * (1 / (2 * √lam)) + G0 * (1 / (2 * √lam)) +
      ((b - a) * (G1 * (1 / (2 * √lam))) + G0 * ∫ x in a..b, 1 / (φ' x ^ 2 + lam) * φ'' x) := by
    have h1 := norm_sub_le (((G b * (φ' b / (φ' b ^ 2 + lam)) : ℝ) : ℂ) * (-Complex.I) * Complex.exp ((φ b : ℂ) * Complex.I)) (((G a * (φ' a / (φ' a ^ 2 + lam)) : ℝ) : ℂ) * (-Complex.I) * Complex.exp ((φ a : ℂ) * Complex.I))
    have h2 := norm_sub_le (((G b * (φ' b / (φ' b ^ 2 + lam)) : ℝ) : ℂ) * (-Complex.I) * Complex.exp ((φ b : ℂ) * Complex.I) - ((G a * (φ' a / (φ' a ^ 2 + lam)) : ℝ) : ℂ) * (-Complex.I) * Complex.exp ((φ a : ℂ) * Complex.I)) (∫ x in a..b, ((G' x * (φ' x / (φ' x ^ 2 + lam)) + G x * ((lam - φ' x ^ 2) / (φ' x ^ 2 + lam) ^ 2 * φ'' x) : ℝ) : ℂ) * (-Complex.I) * Complex.exp ((φ x : ℂ) * Complex.I))
    linarith
  rw [hgint] at hD1
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hfinal : G0 * (1 / (2 * √lam)) + G0 * (1 / (2 * √lam)) +
      ((b - a) * (G1 * (1 / (2 * √lam))) + G0 * ∫ x in a..b, 1 / (φ' x ^ 2 + lam) * φ'' x) +
      G0 * ∫ x in a..b, 1 / (φ' x ^ 2 + lam) * φ'' x ≤ 8 * (G0 + G1 * (b - a)) / √lam := by
    have ht : 0 < 1 / √lam := by positivity
    have hI2 : ∫ x in a..b, 1 / (φ' x ^ 2 + lam) * φ'' x ≤ Real.pi * (1 / √lam) := by
      rw [← div_eq_mul_one_div]; exact hIK
    have e1 : 1 / (2 * √lam) = (1 / √lam) * (1 / 2) := by rw [one_div_mul_one_div]; ring
    have e2 : 8 * (G0 + G1 * (b - a)) / √lam = 8 * (G0 + G1 * (b - a)) * (1 / √lam) := by ring
    rw [e1, e2]
    nlinarith [mul_nonneg hG0 ht.le, mul_nonneg (mul_nonneg hG1 hLa) ht.le,
      mul_le_mul_of_nonneg_left hI2 hG0, mul_nonneg hG0 (by linarith : (0:ℝ) ≤ 3.15 - Real.pi)]
  refine (norm_add_le _ _).trans ?_
  linarith [hsum, hD2, hfinal]

end E424
end

section
/-
# Erdős 424: helpers for tool T9 (trapezoid error on a unit interval).
-/


namespace E424

open MeasureTheory intervalIntegral

/-- Weight of the trapezoid error on `[a, a+1]`; it vanishes at both ends and lies in `[0, 1/8]`. -/
noncomputable def trapW (a x : ℝ) : ℝ := (x - a) * (a + 1 - x) / 2

/-- Trapezoid identity on a unit interval, by integrating by parts twice. -/
theorem trap_unit_identity (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f) (a : ℝ) :
    (f a + f (a + 1)) / 2 - ∫ x in a..(a + 1), f x =
      ∫ x in a..(a + 1), (trapW a x : ℂ) * deriv (deriv f) x := by
  have h1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf)).2.2
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hddf : Differentiable ℝ (deriv f) := h1.differentiable (by norm_num)
  have hc : Continuous (deriv (deriv f)) := h1.continuous_deriv (by norm_num)
  have hcf : Continuous f := hf.continuous
  have hK : ∀ x, HasDerivAt (fun y => (trapW a y : ℂ)) (((2 * a + 1 - 2 * x) / 2 : ℝ) : ℂ) x := by
    intro x
    have : HasDerivAt (fun y => trapW a y) ((2 * a + 1 - 2 * x) / 2) x := by
      unfold trapW
      refine ((((hasDerivAt_id x).sub_const a).mul ((hasDerivAt_id x).const_sub (a + 1))).div_const 2).congr_deriv ?_
      simp only [id]
      ring
    exact this.ofReal_comp
  have hK' : ∀ x, HasDerivAt (fun y : ℝ => (((2 * a + 1 - 2 * y) / 2 : ℝ) : ℂ)) ((-1 : ℝ) : ℂ) x := by
    intro x
    have : HasDerivAt (fun y : ℝ => (2 * a + 1 - 2 * y) / 2) (-1 : ℝ) x := by
      refine ((((hasDerivAt_id x).const_mul 2).const_sub (2 * a + 1)).div_const 2).congr_deriv ?_
      ring
    exact this.ofReal_comp
  have hf' : ∀ x, HasDerivAt f (deriv f x) x := fun x => (hdf x).hasDerivAt
  have hdf' : ∀ x, HasDerivAt (deriv f) (deriv (deriv f) x) x := fun x => (hddf x).hasDerivAt
  have hint : ∀ g : ℝ → ℂ, Continuous g → IntervalIntegrable g volume a (a + 1) :=
    fun g hg => hg.intervalIntegrable _ _
  -- first integration by parts: ∫ K f'' = - ∫ K' f'
  have step1 := integral_mul_deriv_eq_deriv_mul (a := a) (b := a + 1)
    (u := fun y => (trapW a y : ℂ)) (v := deriv f)
    (u' := fun y => (((2 * a + 1 - 2 * y) / 2 : ℝ) : ℂ)) (v' := deriv (deriv f))
    (fun x _ => hK x) (fun x _ => hdf' x)
    (hint _ (by fun_prop)) (hint _ hc)
  -- second: ∫ K' f' = K'(a+1) f(a+1) - K'(a) f(a) - ∫ f
  have step2 := integral_mul_deriv_eq_deriv_mul (a := a) (b := a + 1)
    (u := fun y => (((2 * a + 1 - 2 * y) / 2 : ℝ) : ℂ)) (v := f) (u' := fun _ => ((-1 : ℝ) : ℂ))
    (v' := deriv f)
    (fun x _ => hK' x) (fun x _ => hf' x)
    (hint _ continuous_const) (hint _ (hddf.continuous))
  have e0 : trapW a a = 0 := by unfold trapW; ring
  have e1 : trapW a (a + 1) = 0 := by unfold trapW; ring
  have k0 : (2 * a + 1 - 2 * a) / 2 = (1 / 2 : ℝ) := by ring
  have k1 : (2 * a + 1 - 2 * (a + 1)) / 2 = (-1 / 2 : ℝ) := by ring
  have hneg : ∫ x in a..(a + 1), ((-1 : ℝ) : ℂ) * f x = -∫ x in a..(a + 1), f x := by
    simp
  simp only [e0, e1, k0, k1, Complex.ofReal_zero, zero_mul, sub_zero, zero_sub, hneg] at step1 step2
  rw [step1, step2]
  push_cast
  ring

/-- The trapezoid error on `[a, a+1]` is at most the integral of `‖f''‖` there (weight `≤ 1/8 ≤ 1`). -/
theorem trap_unit_bound (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f) (a : ℝ) :
    ‖(f a + f (a + 1)) / 2 - ∫ x in a..(a + 1), f x‖ ≤ ∫ x in a..(a + 1), ‖deriv (deriv f) x‖ := by
  rw [trap_unit_identity f hf a]
  have hc : Continuous (deriv (deriv f)) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf)).2.2.continuous_deriv (by norm_num)
  refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans ?_
  refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ fun x hx => ?_
  · have hK : Continuous fun x => (trapW a x : ℂ) := Complex.continuous_ofReal.comp (by unfold trapW; fun_prop)
    exact ((hK.mul hc).norm).intervalIntegrable _ _
  · exact hc.norm.intervalIntegrable _ _
  · have h0 : 0 ≤ trapW a x := by
      unfold trapW; nlinarith [hx.1, hx.2]
    have h1 : trapW a x ≤ 1 := by
      unfold trapW; nlinarith [hx.1, hx.2, sq_nonneg (x - a - 1 / 2)]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
    exact mul_le_of_le_one_left (norm_nonneg _) h1

end E424
end

section
/-
# Erdős 424: tool T9. Absolute existential constants; Mathlib only.
-/

open Finset MeasureTheory intervalIntegral

namespace E424

/-- Telescoping sum: `∑_{k<m} (g k + g (k+1)) = 2 ∑_{k<m} g k + g m - g 0`. -/
lemma sum_adjacent_add (g : ℕ → ℂ) (m : ℕ) :
    ∑ k ∈ range m, (g k + g (k + 1)) = 2 * ∑ k ∈ range m, g k + g m - g 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, sum_range_succ]; ring

/-- **T9**, second order Euler-Maclaurin (any absolute constant; true with `1/12`). -/
theorem T9_euler_maclaurin : ∀ h : ℝ → ℂ, ContDiff ℝ 2 h → HasCompactSupport h →
    ‖∑' n : ℤ, h n - ∫ x, h x‖ ≤ ∫ x, ‖deriv (deriv h) x‖ := by
  intro h hh hcs
  -- support inside `(-R, R)`
  obtain ⟨r, hr⟩ := hcs.isCompact.isBounded.subset_closedBall 0
  obtain ⟨R, hRr⟩ := exists_nat_gt r
  have hout : ∀ x : ℝ, x ∉ Set.Ioo (-(R : ℝ)) R → h x = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hxs
    have := hr hxs
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at this
    exact hx ⟨by linarith [this.1], by linarith [this.2]⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ k, a k = (k : ℝ) - R := ⟨_, fun _ => rfl⟩
  have ha1 : ∀ k, a (k + 1) = a k + 1 := by intro k; rw [ha, ha]; push_cast; ring
  have ha0 : h (a 0) = 0 := hout _ (by rw [ha]; simp)
  have ha2 : h (a (2 * R)) = 0 := hout _ (by rw [ha]; push_cast; intro hx; linarith [hx.2])
  have hA0 : a 0 = -(R : ℝ) := by rw [ha]; simp
  have hA2 : a (2 * R) = (R : ℝ) := by rw [ha]; push_cast; ring
  have hc : Continuous h := hh.continuous
  have hc2 : Continuous (deriv (deriv h)) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) h from hh)).2.2.continuous_deriv (by norm_num)
  -- the lattice sum is a sum over `range (2R)` of `h (a k)`
  have hsum : ∑' n : ℤ, h n = ∑ k ∈ range (2 * R), h (a k) := by
    rw [tsum_eq_sum (s := Finset.Ico (-(R : ℤ)) R)]
    · apply Finset.sum_nbij' (fun n : ℤ => (n + R).toNat) (fun k : ℕ => (k : ℤ) - R)
      · intro n hn; rw [Finset.mem_Ico] at hn; rw [Finset.mem_range]; omega
      · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
      · intro n hn; rw [Finset.mem_Ico] at hn; omega
      · intro k hk; omega
      · intro n hn
        rw [ha]
        congr 1
        have h1 : (((n + R).toNat : ℕ) : ℤ) = n + R := Int.toNat_of_nonneg (by rw [Finset.mem_Ico] at hn; omega)
        have h2 : (((n + R).toNat : ℕ) : ℝ) = ((n + R : ℤ) : ℝ) := by exact_mod_cast h1
        rw [h2]; push_cast; ring
    · intro n hn
      apply hout
      intro hI
      apply hn
      have h1 : -(R : ℤ) < n := by exact_mod_cast hI.1
      have h2 : n < (R : ℤ) := by exact_mod_cast hI.2
      rw [Finset.mem_Ico]; exact ⟨by omega, by omega⟩
  -- the integral over ℝ is the sum of the unit-interval integrals
  have hI : ∫ x, h x = ∑ k ∈ range (2 * R), ∫ x in a k..a (k + 1), h x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hc.intervalIntegrable _ _),
      hA0, hA2, intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hout x ?_).symm
    exact fun hI => hx ⟨hI.1, hI.2.le⟩
  have hpiece : ∀ k ∈ range (2 * R), ‖(h (a k) + h (a (k + 1))) / 2 - ∫ x in a k..a (k + 1), h x‖ ≤
      ∫ x in a k..a (k + 1), ‖deriv (deriv h) x‖ := by
    intro k _
    have := trap_unit_bound h hh (a k)
    rw [← ha1 k] at this
    exact this
  have hS : ∑' n : ℤ, h n - ∫ x, h x =
      ∑ k ∈ range (2 * R), ((h (a k) + h (a (k + 1))) / 2 - ∫ x in a k..a (k + 1), h x) := by
    rw [hsum, hI, Finset.sum_sub_distrib]
    congr 1
    have hT := sum_adjacent_add (fun k => h (a k)) (2 * R)
    rw [ha0, ha2, sub_zero, add_zero] at hT
    rw [← Finset.sum_div, hT]
    ring
  calc ‖∑' n : ℤ, h n - ∫ x, h x‖
      = ‖∑ k ∈ range (2 * R), ((h (a k) + h (a (k + 1))) / 2 - ∫ x in a k..a (k + 1), h x)‖ := by
        rw [hS]
    _ ≤ ∑ k ∈ range (2 * R), ‖(h (a k) + h (a (k + 1))) / 2 - ∫ x in a k..a (k + 1), h x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ range (2 * R), ∫ x in a k..a (k + 1), ‖deriv (deriv h) x‖ :=
        sum_le_sum hpiece
    _ = ∫ x in a 0..a (2 * R), ‖deriv (deriv h) x‖ :=
        intervalIntegral.sum_integral_adjacent_intervals fun k _ => hc2.norm.intervalIntegrable _ _
    _ = ∫ x in Set.Ioc (-(R : ℝ)) R, ‖deriv (deriv h) x‖ := by
        rw [hA0, hA2, intervalIntegral.integral_of_le (by linarith)]
    _ ≤ ∫ x, ‖deriv (deriv h) x‖ := by
        refine setIntegral_le_integral ?_ (Filter.Eventually.of_forall fun x => norm_nonneg _)
        exact (hc2.norm.integrable_of_hasCompactSupport (hcs.deriv.deriv.norm))

end E424
end

section
/-
# Lemma 32, auxiliary part 1: the weight `qw`, the scaled summand `HH`, its second derivative
-/

open Finset MeasureTheory

namespace E424

/-- `gw v / v`, smooth with support in `[1,4]`. -/
noncomputable def qw (v : ℝ) : ℝ := gw v / v

theorem qw_eq_zero {v : ℝ} (h : v ≤ 1 ∨ 4 ≤ v) : qw v = 0 := by
  rw [qw, gw_eq_zero h, zero_div]

theorem qw_contDiff : ContDiff ℝ 2 qw := by
  rw [contDiff_iff_contDiffAt]
  intro v
  rcases lt_or_ge v 1 with h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with w hw using qw_eq_zero (Or.inl (le_of_lt hw))
  · exact (gw_contDiff.contDiffAt.of_le (by norm_num)).div contDiffAt_id (by simp; linarith)

theorem qw_hasDerivAt (v : ℝ) : HasDerivAt qw (deriv qw v) v :=
  (qw_contDiff.differentiable (by norm_num) v).hasDerivAt

theorem qw'_contDiff : ContDiff ℝ 1 (deriv qw) := by
  have := qw_contDiff
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at this
  exact this.2.2

theorem qw'_hasDerivAt (v : ℝ) : HasDerivAt (deriv qw) (deriv (deriv qw) v) v :=
  (qw'_contDiff.differentiable (by norm_num) v).hasDerivAt

theorem qw_compact : HasCompactSupport qw :=
  HasCompactSupport.intro (K := Set.Icc 1 4) isCompact_Icc fun x hx => by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    exact qw_eq_zero (hx.imp le_of_lt le_of_lt)

theorem qw_bound : ∃ B : ℝ, 0 < B ∧ ∀ v, |qw v| ≤ B ∧ |deriv qw v| ≤ B ∧ |deriv (deriv qw) v| ≤ B := by
  obtain ⟨b0, h0⟩ := qw_compact.exists_bound_of_continuous qw_contDiff.continuous
  obtain ⟨b1, h1⟩ := qw_compact.deriv.exists_bound_of_continuous qw'_contDiff.continuous
  obtain ⟨b2, h2⟩ := qw_compact.deriv.deriv.exists_bound_of_continuous
    (qw'_contDiff.continuous_deriv le_rfl)
  refine ⟨max 1 (max b0 (max b1 b2)), by positivity, fun v => ⟨?_, ?_, ?_⟩⟩
  · exact (h0 v).trans (by simp)
  · exact (h1 v).trans (by simp)
  · exact (h2 v).trans (by simp)

/-- Scaled summand of the Gram sum, `v = (y - j')/Y`, `κ = (j - j')/Y`. -/
noncomputable def HH (κ t t' v : ℝ) : ℂ :=
  ((qw (v - κ) * qw v : ℝ) : ℂ) *
    Complex.exp (((t' * Real.log v - t * Real.log (v - κ) : ℝ) : ℂ) * Complex.I)

theorem HH_eq_zero {κ t t' v : ℝ} (h : v ≤ 1 ∨ 4 ≤ v) : HH κ t t' v = 0 := by
  simp [HH, qw_eq_zero h]

theorem HH_compact (κ t t' : ℝ) : HasCompactSupport (HH κ t t') :=
  HasCompactSupport.intro (K := Set.Icc 1 4) isCompact_Icc fun x hx => by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    exact HH_eq_zero (hx.imp le_of_lt le_of_lt)

theorem Q_contDiff (s : ℝ) : ContDiff ℝ 2 fun v : ℝ =>
    ((qw v : ℝ) : ℂ) * Complex.exp (((s * Real.log v : ℝ) : ℂ) * Complex.I) := by
  rw [contDiff_iff_contDiffAt]
  intro v
  rcases lt_or_ge v 1 with h | h
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with w hw
    simp [qw_eq_zero (Or.inl (le_of_lt hw))]
  · have hv : v ≠ 0 := by linarith
    refine (Complex.ofRealCLM.contDiff.contDiffAt.comp v qw_contDiff.contDiffAt).mul ?_
    refine ContDiffAt.cexp (ContDiffAt.mul ?_ contDiffAt_const)
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp v
      (contDiffAt_const.mul (Real.contDiffAt_log.2 hv))

theorem HH_contDiff (κ t t' : ℝ) : ContDiff ℝ 2 (HH κ t t') := by
  have h1 := (Q_contDiff (-t)).comp (contDiff_id.sub (contDiff_const (c := κ)))
  have h2 := h1.mul (Q_contDiff t')
  refine (congrArg (ContDiff ℝ 2) (funext fun v => ?_)).mpr h2
  simp only [HH, Function.comp, id]
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  push_cast
  congr 2
  ring

/-- Second derivative of `G e^{iφ}`. -/
theorem L32_second_bound {U : Set ℝ} (hU : IsOpen U) {G G1 G2 φ φ1 φ2 : ℝ → ℝ}
    (hG : ∀ x ∈ U, HasDerivAt G (G1 x) x) (hG1 : ∀ x ∈ U, HasDerivAt G1 (G2 x) x)
    (hφ : ∀ x ∈ U, HasDerivAt φ (φ1 x) x) (hφ1 : ∀ x ∈ U, HasDerivAt φ1 (φ2 x) x)
    {x : ℝ} (hx : x ∈ U) :
    ‖deriv (deriv fun v => (G v : ℂ) * Complex.exp ((φ v : ℂ) * Complex.I)) x‖ ≤
      |G2 x| + 2 * |G1 x| * |φ1 x| + |G x| * (|φ2 x| + |φ1 x| ^ 2) := by
  have hE : ∀ v ∈ U, HasDerivAt (fun v => Complex.exp ((φ v : ℂ) * Complex.I))
      (Complex.exp ((φ v : ℂ) * Complex.I) * ((φ1 v : ℂ) * Complex.I)) v := fun v hv =>
    (((hφ v hv).ofReal_comp).mul_const Complex.I).cexp
  have h1 : ∀ v ∈ U, HasDerivAt (fun v => (G v : ℂ) * Complex.exp ((φ v : ℂ) * Complex.I))
      (((G1 v : ℂ) + (G v : ℂ) * ((φ1 v : ℂ) * Complex.I)) *
        Complex.exp ((φ v : ℂ) * Complex.I)) v := fun v hv => by
    refine ((hG v hv).ofReal_comp.mul (hE v hv)).congr_deriv ?_
    ring
  have h2 : deriv (fun v => (G v : ℂ) * Complex.exp ((φ v : ℂ) * Complex.I)) =ᶠ[nhds x]
      fun v => ((G1 v : ℂ) + (G v : ℂ) * ((φ1 v : ℂ) * Complex.I)) *
        Complex.exp ((φ v : ℂ) * Complex.I) := by
    filter_upwards [hU.mem_nhds hx] with v hv using (h1 v hv).deriv
  have h3 := (((hG1 x hx).ofReal_comp.add ((hG x hx).ofReal_comp.mul
    ((hφ1 x hx).ofReal_comp.mul_const Complex.I))).mul (hE x hx))
  rw [h2.deriv_eq]
  refine (le_of_eq (congrArg norm (HasDerivAt.deriv h3))).trans ?_
  have hn : ‖Complex.exp ((φ x : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  set E := Complex.exp ((φ x : ℂ) * Complex.I)
  have hrw : ((G2 x : ℂ) + ((G1 x : ℂ) * ((φ1 x : ℂ) * Complex.I) +
        (G x : ℂ) * ((φ2 x : ℂ) * Complex.I))) * E +
      ((G1 x : ℂ) + (G x : ℂ) * ((φ1 x : ℂ) * Complex.I)) * (E * ((φ1 x : ℂ) * Complex.I)) =
      ((G2 x : ℂ) + 2 * (G1 x : ℂ) * (φ1 x : ℂ) * Complex.I +
        (G x : ℂ) * ((φ2 x : ℂ) * Complex.I + (φ1 x : ℂ) ^ 2 * Complex.I ^ 2)) * E := by ring
  refine (le_of_eq (congrArg norm hrw)).trans ?_
  rw [norm_mul, hn, mul_one]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · simp
  · simp
  · rw [norm_mul]
    refine mul_le_mul (by simp) ((norm_add_le _ _).trans (by simp)) (norm_nonneg _) (abs_nonneg _)

theorem L32_psi_deriv {κ t t' v : ℝ} (h1 : v ≠ 0) (h2 : v - κ ≠ 0) :
    HasDerivAt (fun v => t' * Real.log v - t * Real.log (v - κ)) (t' * v⁻¹ - t * (v - κ)⁻¹) v := by
  have := ((hasDerivAt_id v).sub_const κ).log h2
  refine (((Real.hasDerivAt_log h1).const_mul t').sub (this.const_mul t)).congr_deriv ?_
  simp [one_div]

theorem L32_psi_deriv2 {κ t t' v : ℝ} (h1 : v ≠ 0) (h2 : v - κ ≠ 0) :
    HasDerivAt (fun v => t' * v⁻¹ - t * (v - κ)⁻¹) (t * ((v - κ)⁻¹) ^ 2 - t' * (v⁻¹) ^ 2) v := by
  have := ((hasDerivAt_id v).sub_const κ).fun_inv h2
  refine (((hasDerivAt_inv h1).const_mul t').sub (this.const_mul t)).congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- The derivatives of the weight `qw (v - κ) qw v`. -/
theorem Gq_deriv (κ v : ℝ) : HasDerivAt (fun v => qw (v - κ) * qw v)
    (deriv qw (v - κ) * qw v + qw (v - κ) * deriv qw v) v :=
  ((qw_hasDerivAt (v - κ)).comp_sub_const v κ).mul (qw_hasDerivAt v)

theorem Gq_deriv2 (κ v : ℝ) :
    HasDerivAt (fun v => deriv qw (v - κ) * qw v + qw (v - κ) * deriv qw v)
    ((deriv (deriv qw) (v - κ) * qw v + deriv qw (v - κ) * deriv qw v) +
      (deriv qw (v - κ) * deriv qw v + qw (v - κ) * deriv (deriv qw) v)) v :=
  (((qw'_hasDerivAt (v - κ)).comp_sub_const v κ).mul (qw_hasDerivAt v)).add
    (((qw_hasDerivAt (v - κ)).comp_sub_const v κ).mul (qw'_hasDerivAt v))

theorem HH_deriv2_eq_zero {κ t t' v : ℝ} (h : v < 1 ∨ 4 < v) :
    deriv (deriv (HH κ t t')) v = 0 := by
  have hop : ∃ U : Set ℝ, IsOpen U ∧ v ∈ U ∧ ∀ w ∈ U, HH κ t t' w = 0 := by
    rcases h with h | h
    · exact ⟨Set.Iio 1, isOpen_Iio, h, fun w hw => HH_eq_zero (Or.inl (le_of_lt hw))⟩
    · exact ⟨Set.Ioi 4, isOpen_Ioi, h, fun w hw => HH_eq_zero (Or.inr (le_of_lt hw))⟩
  obtain ⟨U, hU, hv, hz⟩ := hop
  have h0 : HH κ t t' =ᶠ[nhds v] fun _ => 0 := by
    filter_upwards [hU.mem_nhds hv] with w hw using hz w hw
  have h1 := h0.deriv.deriv_eq
  rw [h1]; simp

theorem HH_second : ∃ C > 0, ∀ κ t t' : ℝ, |κ| ≤ 1 / 4 → ∀ v,
    ‖deriv (deriv (HH κ t t')) v‖ ≤ C * (1 + |t' - t| + |t * κ|) ^ 2 := by
  obtain ⟨B, hB, hq⟩ := qw_bound
  refine ⟨30 * B ^ 2, by positivity, fun κ t t' hκ v => ?_⟩
  rcases lt_or_ge v 1 with hv | hv
  · rw [HH_deriv2_eq_zero (Or.inl hv), norm_zero]; positivity
  have hκ' := abs_le.1 hκ
  have hb := L32_second_bound (U := Set.Ioi (3 / 4)) isOpen_Ioi
    (fun x _ => Gq_deriv κ x) (fun x _ => Gq_deriv2 κ x)
    (fun x hx => L32_psi_deriv (κ := κ) (t := t) (t' := t')
      (by rw [Set.mem_Ioi] at hx; linarith) (by rw [Set.mem_Ioi] at hx; linarith))
    (fun x hx => L32_psi_deriv2 (by rw [Set.mem_Ioi] at hx; linarith)
      (by rw [Set.mem_Ioi] at hx; linarith)) (x := v) (by rw [Set.mem_Ioi]; linarith)
  refine (show ‖deriv (deriv (HH κ t t')) v‖ ≤ _ from hb).trans ?_
  clear hb
  have ha0 : 0 ≤ v⁻¹ := by positivity
  have hb0 : 0 ≤ (v - κ)⁻¹ := inv_nonneg.2 (by linarith)
  have ha2 : v⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv
  have hb2 : (v - κ)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hab : v⁻¹ - (v - κ)⁻¹ = -κ * v⁻¹ * (v - κ)⁻¹ := by
    have : v - κ ≠ 0 := by linarith
    have : v ≠ 0 := by linarith
    field_simp; ring
  set a := v⁻¹
  set b := (v - κ)⁻¹
  set u := t' - t with hu
  have e1 : t' * a - t * b = u * a - t * κ * (a * b) := by
    rw [hu]; linear_combination t * hab
  have e2 : t * b ^ 2 - t' * a ^ 2 = -(u * a ^ 2) + t * κ * (a * b * (a + b)) := by
    rw [hu]; linear_combination (-t * (a + b)) * hab
  have f1 : |t' * a - t * b| ≤ |u| + 2 * |t * κ| := by
    rw [e1]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul (t * κ), abs_of_nonneg ha0, abs_of_nonneg (mul_nonneg ha0 hb0)]
    have : a * b ≤ 2 := by nlinarith
    nlinarith [abs_nonneg u, abs_nonneg (t * κ)]
  have f2 : |t * b ^ 2 - t' * a ^ 2| ≤ |u| + 6 * |t * κ| := by
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul (t * κ), abs_of_nonneg (by positivity : 0 ≤ a ^ 2),
      abs_of_nonneg (by positivity : 0 ≤ a * b * (a + b))]
    have h1 : a * b ≤ 2 := by nlinarith
    have h2 : a * b * (a + b) ≤ 6 := by nlinarith [mul_nonneg ha0 hb0]
    have h3 : a ^ 2 ≤ 1 := by nlinarith
    nlinarith [abs_nonneg u, abs_nonneg (t * κ)]
  have pm : ∀ x y : ℝ, |x| ≤ B → |y| ≤ B → |x * y| ≤ B ^ 2 := fun x y hx hy => by
    rw [abs_mul, sq]; exact mul_le_mul hx hy (abs_nonneg _) hB.le
  obtain ⟨q0, q1, q2⟩ := hq v
  obtain ⟨p0, p1, p2⟩ := hq (v - κ)
  have g0 := pm _ _ p0 q0
  have g1 : |deriv qw (v - κ) * qw v + qw (v - κ) * deriv qw v| ≤ 2 * B ^ 2 :=
    (abs_add_le _ _).trans (by linarith [pm _ _ p1 q0, pm _ _ p0 q1])
  have g2 : |(deriv (deriv qw) (v - κ) * qw v + deriv qw (v - κ) * deriv qw v) +
      (deriv qw (v - κ) * deriv qw v + qw (v - κ) * deriv (deriv qw) v)| ≤ 4 * B ^ 2 :=
    (abs_add_le _ _).trans (by
      linarith [pm _ _ p2 q0, pm _ _ p1 q1, pm _ _ p0 q2,
        abs_add_le (deriv (deriv qw) (v - κ) * qw v) (deriv qw (v - κ) * deriv qw v),
        abs_add_le (deriv qw (v - κ) * deriv qw v) (qw (v - κ) * deriv (deriv qw) v)])
  set U := |u|
  set K := |t * κ|
  have hU : 0 ≤ U := abs_nonneg _
  have hK : 0 ≤ K := abs_nonneg _
  calc _ ≤ 4 * B ^ 2 + 2 * (2 * B ^ 2) * (U + 2 * K) + B ^ 2 * ((U + 6 * K) + (U + 2 * K) ^ 2) := by
        gcongr
    _ = B ^ 2 * (4 + 4 * (U + 2 * K) + (U + 6 * K) + (U + 2 * K) ^ 2) := by ring
    _ ≤ B ^ 2 * (30 * (1 + U + K) ^ 2) := by
        gcongr; nlinarith [mul_nonneg hU hK, sq_nonneg U, sq_nonneg K]
    _ = _ := by ring

/-- Riemann sums of a `C²` function with compact support, from T9. -/
theorem L32_riemann_sum (H : ℝ → ℂ) (hH : ContDiff ℝ 2 H) (hc : HasCompactSupport H)
    (Y s : ℝ) (hY : 0 < Y) :
    ‖(Y : ℂ)⁻¹ * ∑' n : ℤ, H (((n : ℝ) - s) / Y) - ∫ v, H v‖ ≤
      (Y ^ 2)⁻¹ * ∫ v, ‖deriv (deriv H) v‖ := by
  have hY0 : Y ≠ 0 := hY.ne'
  have hYc : (Y : ℂ) ≠ 0 := by exact_mod_cast hY0
  have hl : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (x - s) / Y) (1 / Y) x := fun x =>
    ((hasDerivAt_id x).sub_const s).div_const Y
  have hH' : ContDiff ℝ 1 (deriv H) := by
    have := hH
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at this
    exact this.2.2
  have d1 : deriv (fun x : ℝ => H ((x - s) / Y)) = fun x => (1 / Y : ℝ) • deriv H ((x - s) / Y) := by
    ext x
    exact ((hH.differentiable (by norm_num) _).hasDerivAt.scomp x (hl x)).deriv
  have d2 : deriv (deriv fun x : ℝ => H ((x - s) / Y)) =
      fun x => (1 / Y : ℝ) • (1 / Y : ℝ) • deriv (deriv H) ((x - s) / Y) := by
    rw [d1]
    ext x
    exact (((hH'.differentiable (by norm_num) _).hasDerivAt.scomp x (hl x)).const_smul (1 / Y : ℝ)).deriv
  have key := T9_euler_maclaurin (fun x => H ((x - s) / Y))
    (hH.comp ((contDiff_id.sub contDiff_const).div_const Y))
    (hc.comp_isClosedEmbedding (((Homeomorph.addRight (-s)).trans
      (Homeomorph.mulRight₀ Y⁻¹ (inv_ne_zero hY0))).isClosedEmbedding))
  have i1 : ∫ x : ℝ, H ((x - s) / Y) = (Y : ℂ) * ∫ v, H v := by
    rw [integral_sub_right_eq_self (fun x => H (x / Y)) s, Measure.integral_comp_div, abs_of_pos hY,
      Complex.real_smul]
  have i2 : ∫ x : ℝ, ‖deriv (deriv fun x : ℝ => H ((x - s) / Y)) x‖ =
      Y⁻¹ * ∫ v, ‖deriv (deriv H) v‖ := by
    rw [d2]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hY)]
    rw [integral_const_mul, integral_const_mul,
      integral_sub_right_eq_self (fun x => ‖deriv (deriv H) (x / Y)‖) s,
      Measure.integral_comp_div (fun x => ‖deriv (deriv H) x‖), abs_of_pos hY, smul_eq_mul]
    field_simp
  rw [i1, i2] at key
  have e : (Y : ℂ)⁻¹ * ∑' n : ℤ, H (((n : ℝ) - s) / Y) - ∫ v, H v =
      (Y : ℂ)⁻¹ * (∑' n : ℤ, H (((n : ℝ) - s) / Y) - (Y : ℂ) * ∫ v, H v) := by
    field_simp
  rw [e, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY]
  calc _ ≤ Y⁻¹ * (Y⁻¹ * ∫ v, ‖deriv (deriv H) v‖) := by gcongr
    _ = _ := by ring

theorem HH_riemann : ∃ C > 0, ∀ κ t t' Y s : ℝ, |κ| ≤ 1 / 4 → 0 < Y →
    ‖(Y : ℂ)⁻¹ * ∑' n : ℤ, HH κ t t' (((n : ℝ) - s) / Y) - ∫ v, HH κ t t' v‖ ≤
      C * (Y ^ 2)⁻¹ * (1 + |t' - t| + |t * κ|) ^ 2 := by
  obtain ⟨C, hC, h⟩ := HH_second
  refine ⟨3 * C, by positivity, fun κ t t' Y s hκ hY => ?_⟩
  refine (L32_riemann_sum _ (HH_contDiff κ t t') (HH_compact κ t t') Y s hY).trans ?_
  have hI : ∫ v, ‖deriv (deriv (HH κ t t')) v‖ ≤ C * (1 + |t' - t| + |t * κ|) ^ 2 * 3 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc 1 4) (fun x hx => by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rw [HH_deriv2_eq_zero hx, norm_zero])]
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc (1 : ℝ) 4)
      (f := fun v => ‖deriv (deriv (HH κ t t')) v‖) (C := C * (1 + |t' - t| + |t * κ|) ^ 2)
      (by simp) (fun x _ => by rw [norm_norm]; exact h κ t t' hκ x)
    refine (le_abs_self _).trans (this.trans (le_of_eq ?_))
    norm_num [Measure.real]
  calc _ ≤ (Y ^ 2)⁻¹ * (C * (1 + |t' - t| + |t * κ|) ^ 2 * 3) := by gcongr
    _ = _ := by ring

end E424
end

section
/-
# Lemma 32, auxiliary part 2: the integral of `HH` (diagonal and off-diagonal) and the sum test
-/

open Finset MeasureTheory

namespace E424

/-- `qw (e^x - κ) qw (e^x) e^x`. -/
noncomputable def GE (κ x : ℝ) : ℝ := qw (Real.exp x - κ) * qw (Real.exp x) * Real.exp x

theorem HH_integral (κ t t' : ℝ) : ∫ v, HH κ t t' v =
    ∫ x in (0 : ℝ)..Real.log 4, (GE κ x : ℂ) *
      Complex.exp (((t' * x - t * Real.log (Real.exp x - κ) : ℝ) : ℂ) * Complex.I) := by
  have h1 : ∫ v in (1 : ℝ)..4, HH κ t t' v = ∫ v, HH κ t t' v := by
    refine intervalIntegral.integral_eq_integral_of_support_subset fun v hv => ?_
    by_contra hc
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hc
    exact hv (HH_eq_zero (hc.imp id le_of_lt))
  have h2 := intervalIntegral.integral_deriv_smul_comp (a := 0) (b := Real.log 4) (f := Real.exp)
    (f' := Real.exp) (g := HH κ t t') (fun x _ => Real.hasDerivAt_exp x)
    Real.continuous_exp.continuousOn (HH_contDiff κ t t').continuous
  rw [Real.exp_zero, Real.exp_log (by norm_num)] at h2
  rw [← h1, ← h2]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [Function.comp, HH, GE, Real.log_exp, Complex.real_smul]
  push_cast
  ring

/-- Integration by L32_parts against `e^{iux}`. -/
theorem L32_parts (F : ℝ → ℂ) (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) (u : ℝ) :
    ((u : ℂ) * Complex.I) * ∫ x : ℝ, F x * Complex.exp (((u * x : ℝ) : ℂ) * Complex.I) =
      -∫ x : ℝ, deriv F x * Complex.exp (((u * x : ℝ) : ℂ) * Complex.I) := by
  have hE : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Complex.exp (((u * x : ℝ) : ℂ) * Complex.I))
      (Complex.exp (((u * x : ℝ) : ℂ) * Complex.I) * ((u : ℂ) * Complex.I)) x := fun x => by
    have := (((hasDerivAt_id x).const_mul u).ofReal_comp.mul_const Complex.I).cexp
    simpa using this
  have cE : Continuous fun x : ℝ => Complex.exp (((u * x : ℝ) : ℂ) * Complex.I) := by fun_prop
  have cF := hF.continuous
  have cF' := hF.continuous_deriv le_rfl
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (u := F) (u' := deriv F)
    (v := fun x : ℝ => Complex.exp (((u * x : ℝ) : ℂ) * Complex.I))
    (v' := fun x : ℝ => Complex.exp (((u * x : ℝ) : ℂ) * Complex.I) * ((u : ℂ) * Complex.I))
    (fun x _ => (hF.differentiable (by norm_num) x).hasDerivAt) (fun x _ => hE x)
    ((cF.mul (cE.mul continuous_const)).integrable_of_hasCompactSupport hc.mul_right)
    ((cF'.mul cE).integrable_of_hasCompactSupport hc.deriv.mul_right)
    ((cF.mul cE).integrable_of_hasCompactSupport hc.mul_right)
  rw [← key, ← integral_const_mul]
  congr 1; ext x; ring

theorem GE_contDiff (κ : ℝ) : ContDiff ℝ 2 (GE κ) := by
  unfold GE
  have he : ContDiff ℝ 2 Real.exp := Real.contDiff_exp
  exact ((qw_contDiff.comp (he.sub contDiff_const)).mul (qw_contDiff.comp he)).mul he

theorem GE_eq_zero {κ x : ℝ} (h : x ≤ 0 ∨ Real.log 4 ≤ x) : GE κ x = 0 := by
  have : qw (Real.exp x) = 0 := qw_eq_zero (h.imp Real.exp_le_one_iff.2 fun h =>
    (Real.log_le_iff_le_exp (by norm_num)).1 h)
  simp [GE, this]

theorem GE_compact (κ : ℝ) : HasCompactSupport fun x => (GE κ x : ℂ) :=
  HasCompactSupport.intro (K := Set.Icc 0 (Real.log 4)) isCompact_Icc fun x hx => by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rw [GE_eq_zero (hx.imp le_of_lt le_of_lt), Complex.ofReal_zero]

/-- Diagonal case. -/
theorem L32_caseA : ∃ C > 0, ∀ t t' : ℝ, ‖∫ v, HH 0 t t' v‖ ≤ C / (1 + |t' - t|) ^ 2 := by
  have hc : ContDiff ℝ 2 fun x => (GE 0 x : ℂ) := Complex.ofRealCLM.contDiff.comp (GE_contDiff 0)
  set F : ℝ → ℂ := fun x => (GE 0 x : ℂ) with hFdef
  have hF' : ContDiff ℝ 1 (deriv F) := by
    have := hc
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at this
    exact this.2.2
  have hk : HasCompactSupport F := GE_compact 0
  have hn : ∀ (f : ℝ → ℂ) (u : ℝ),
      ‖∫ x : ℝ, f x * Complex.exp (((u * x : ℝ) : ℂ) * Complex.I)‖ ≤ ∫ x, ‖f x‖ := fun f u => by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1; ext x
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  set M0 := ∫ x, ‖F x‖
  set M2 := ∫ x, ‖deriv (deriv F) x‖
  have hM0 : 0 ≤ M0 := integral_nonneg fun _ => norm_nonneg _
  have hM2 : 0 ≤ M2 := integral_nonneg fun _ => norm_nonneg _
  refine ⟨2 * (M0 + M2) + 1, by positivity, fun t t' => ?_⟩
  have hI : ∫ v, HH 0 t t' v =
      ∫ x : ℝ, F x * Complex.exp ((((t' - t) * x : ℝ) : ℂ) * Complex.I) := by
    rw [HH_integral, ← intervalIntegral.integral_eq_integral_of_support_subset (a := 0)
      (b := Real.log 4)]
    · refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [sub_zero, Real.log_exp, hFdef, sub_mul]
    · intro x hx
      by_contra hcon
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hcon
      exact hx (by simp [hFdef, GE_eq_zero (hcon.imp id le_of_lt)])
  rw [hI]
  set u := t' - t
  have p1 := L32_parts F (hc.of_le (by norm_num)) hk u
  have p2 := L32_parts (deriv F) hF' hk.deriv u
  set I0 := ∫ x : ℝ, F x * Complex.exp (((u * x : ℝ) : ℂ) * Complex.I)
  have b0 : ‖I0‖ ≤ M0 := hn F u
  have b2 : u ^ 2 * ‖I0‖ ≤ M2 := by
    have e : ((u : ℂ) * Complex.I) * (((u : ℂ) * Complex.I) * I0) =
        ∫ x : ℝ, deriv (deriv F) x * Complex.exp (((u * x : ℝ) : ℂ) * Complex.I) := by
      rw [p1, mul_neg, p2, neg_neg]
    have := hn (deriv (deriv F)) u
    rw [← e] at this
    simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs] at this
    rw [← mul_assoc, ← sq, sq_abs] at this
    exact this
  rw [le_div_iff₀ (by positivity)]
  have h3 : (1 + |u|) ^ 2 ≤ 2 * (1 + u ^ 2) := by
    nlinarith [sq_abs u, sq_nonneg (1 - |u|)]
  nlinarith [mul_le_mul_of_nonneg_left h3 (norm_nonneg I0)]

/-- Off-diagonal case. -/
theorem L32_caseB : ∃ C > 0, ∀ κ t t' : ℝ, |κ| ≤ 1 / 4 → 0 < t * κ →
    ‖∫ v, HH κ t t' v‖ ≤ C / Real.sqrt (t * κ) := by
  obtain ⟨B, hB, hq⟩ := qw_bound
  obtain ⟨C, hC, hT⟩ := T8_second_derivative_integral
  refine ⟨C * (4 * B ^ 2 + 36 * B ^ 2 * Real.log 4) * 5, by positivity, fun κ t t' hκ htκ => ?_⟩
  have hκ' := abs_le.1 hκ
  have hl : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hx : ∀ x ∈ Set.Icc 0 (Real.log 4), 1 ≤ Real.exp x ∧ Real.exp x ≤ 4 := fun x hx =>
    ⟨Real.one_le_exp hx.1, (Real.le_log_iff_exp_le (by norm_num)).1 hx.2⟩
  have hne : ∀ x ∈ Set.Icc 0 (Real.log 4), 0 < Real.exp x - κ := fun x h => by
    linarith [(hx x h).1]
  rw [HH_integral]
  have key := hT 0 (Real.log 4) (t * κ / 25) (4 * B ^ 2) (36 * B ^ 2)
    (fun x => t' * x - t * Real.log (Real.exp x - κ))
    (fun x => t' - t * (Real.exp x / (Real.exp x - κ)))
    (fun x => t * κ * (Real.exp x / (Real.exp x - κ) ^ 2))
    (GE κ)
    (fun x => (deriv qw (Real.exp x - κ) * Real.exp x * qw (Real.exp x) +
      qw (Real.exp x - κ) * (deriv qw (Real.exp x) * Real.exp x)) * Real.exp x +
      qw (Real.exp x - κ) * qw (Real.exp x) * Real.exp x)
    hl (by positivity) (by positivity) (by positivity) ?_ ?_ ?_ ?_
  · refine key.trans ?_
    rw [Real.sqrt_div htκ.le, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [sub_zero]
    apply le_of_eq
    field_simp
  · intro x hxI
    have hn := (hne x hxI).ne'
    have hd : HasDerivAt (fun x => Real.exp x - κ) (Real.exp x) x :=
      (Real.hasDerivAt_exp x).sub_const κ
    refine ⟨?_, ?_, ?_⟩
    · refine (((hasDerivAt_id x).const_mul t').sub ((hd.log hn).const_mul t)).congr_deriv ?_
      simp
    · refine ((((Real.hasDerivAt_exp x).div hd hn).const_mul t).const_sub t').congr_deriv ?_
      field_simp
      ring
    · have h1 : 1 / 25 ≤ Real.exp x / (Real.exp x - κ) ^ 2 := by
        rw [div_le_div_iff₀ (by norm_num) (by have := hne x hxI; positivity)]
        nlinarith [hx x hxI, hne x hxI]
      calc t * κ / 25 = t * κ * (1 / 25) := by ring
        _ ≤ _ := by gcongr
  · refine ContinuousOn.mul continuousOn_const (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
    intro x hxI
    have := hne x hxI
    positivity
  · intro x hxI
    have hd : HasDerivAt (fun x => Real.exp x - κ) (Real.exp x) x :=
      (Real.hasDerivAt_exp x).sub_const κ
    obtain ⟨e1, e4⟩ := hx x hxI
    have e0 := Real.exp_pos x
    have pm : ∀ x y : ℝ, |x| ≤ B → |y| ≤ B → |x * y| ≤ B ^ 2 := fun x y hx hy => by
      rw [abs_mul, sq]; exact mul_le_mul hx hy (abs_nonneg _) hB.le
    obtain ⟨q0, q1, -⟩ := hq (Real.exp x)
    obtain ⟨p0, p1, -⟩ := hq (Real.exp x - κ)
    refine ⟨?_, ?_, ?_⟩
    · exact (((qw_hasDerivAt _).comp x hd).mul ((qw_hasDerivAt _).comp x (Real.hasDerivAt_exp x))).mul
        (Real.hasDerivAt_exp x)
    · rw [GE, abs_mul, abs_of_pos e0]
      nlinarith [pm _ _ p0 q0, abs_nonneg (qw (Real.exp x - κ) * qw (Real.exp x))]
    · have r1 := pm _ _ p1 q0
      have r2 := pm _ _ p0 q1
      have r3 := pm _ _ p0 q0
      have e : (deriv qw (Real.exp x - κ) * Real.exp x * qw (Real.exp x) +
          qw (Real.exp x - κ) * (deriv qw (Real.exp x) * Real.exp x)) * Real.exp x +
          qw (Real.exp x - κ) * qw (Real.exp x) * Real.exp x =
          (deriv qw (Real.exp x - κ) * qw (Real.exp x) + qw (Real.exp x - κ) * deriv qw (Real.exp x)) *
            Real.exp x ^ 2 + qw (Real.exp x - κ) * qw (Real.exp x) * Real.exp x := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul _ (Real.exp x), abs_of_pos e0,
        abs_of_nonneg (by positivity : 0 ≤ Real.exp x ^ 2)]
      have r4 := (abs_add_le (deriv qw (Real.exp x - κ) * qw (Real.exp x))
        (qw (Real.exp x - κ) * deriv qw (Real.exp x))).trans (add_le_add r1 r2)
      have s1 : Real.exp x ^ 2 ≤ 16 := by nlinarith
      calc _ ≤ (B ^ 2 + B ^ 2) * 16 + B ^ 2 * 4 := by gcongr
        _ = _ := by ring
  · have c := qw_contDiff.continuous
    have c' := qw'_contDiff.continuous
    exact Continuous.continuousOn (by fun_prop)

theorem L32_psi2_bounds {κ t t' v : ℝ} (hκ : |κ| ≤ 1 / 4) (h1 : 3 / 4 ≤ v) (h2 : v ≤ 5)
    (hκt : 800 * |t * κ| ≤ t - t') :
    (t - t') / 50 ≤ t * ((v - κ)⁻¹) ^ 2 - t' * (v⁻¹) ^ 2 ∧
      t * ((v - κ)⁻¹) ^ 2 - t' * (v⁻¹) ^ 2 ≤ 2 * (t - t') := by
  have hκ' := abs_le.1 hκ
  have ha0 : 0 ≤ v⁻¹ := inv_nonneg.2 (by linarith)
  have hb0 : 0 ≤ (v - κ)⁻¹ := inv_nonneg.2 (by linarith)
  have ha2 : v⁻¹ ≤ 4 / 3 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have ha5 : 1 / 5 ≤ v⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (by linarith)]; linarith
  have hb2 : (v - κ)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hab : v⁻¹ - (v - κ)⁻¹ = -κ * v⁻¹ * (v - κ)⁻¹ := by
    have : v ≠ 0 := by linarith
    have : v - κ ≠ 0 := by linarith
    field_simp; ring
  generalize v⁻¹ = a at *
  generalize (v - κ)⁻¹ = b at *
  have e2 : t * b ^ 2 - t' * a ^ 2 = (t - t') * a ^ 2 + t * κ * (a * b * (a + b)) := by
    linear_combination (-t * (a + b)) * hab
  have hab0 : 0 ≤ a * b := mul_nonneg ha0 hb0
  have h3 : |t * κ * (a * b * (a + b))| ≤ |t * κ| * 9 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ a * b * (a + b))]
    have : a * b ≤ 8 / 3 := by nlinarith
    have : a * b * (a + b) ≤ 9 := by nlinarith
    gcongr
  have h4 := abs_le.1 h3
  have a1 : 1 / 25 ≤ a ^ 2 := by nlinarith
  have a2 : a ^ 2 ≤ 16 / 9 := by nlinarith
  have hu : 0 ≤ t - t' := le_trans (by positivity) hκt
  have m1 := mul_le_mul_of_nonneg_left a1 hu
  have m2 := mul_le_mul_of_nonneg_left a2 hu
  rw [e2]
  constructor <;> linarith [h4.1, h4.2]

/-- Large difference: van der Corput. -/
theorem L32_caseC : ∃ C > 0, ∀ κ t t' Y s : ℝ, |κ| ≤ 1 / 4 → 1 ≤ Y → 0 ≤ s → s ≤ Y / 4 →
    t' < t → 800 * |t * κ| ≤ t - t' → t - t' ≤ Y ^ 2 →
    ‖∑ n ∈ Ioc ⌊Y⌋₊ ⌊5 * Y⌋₊, HH κ t t' (((n : ℝ) - s) / Y)‖ ≤
      C * (Real.sqrt (t - t') + Y / Real.sqrt (t - t')) := by
  obtain ⟨B, hB, hq⟩ := qw_bound
  obtain ⟨C, hC, hT⟩ := T7_second_derivative_sum
  refine ⟨C * 100 * (9 * B ^ 2) * 20, by positivity, fun κ t t' Y s hκ hY hs hsY htt hκt hu => ?_⟩
  have hκ' := abs_le.1 hκ
  have hY0 : 0 < Y := by linarith
  have hu0 : 0 < t - t' := by linarith
  have hπ := Real.pi_pos
  set w := Real.sqrt (100 * Real.pi) with hw
  have hw2 : w ^ 2 = 100 * Real.pi := Real.sq_sqrt (by positivity)
  have hw0 : 0 < w := Real.sqrt_pos.2 (by positivity)
  have hw1 : 1 ≤ w := by nlinarith [Real.pi_gt_three]
  have hw20 : w ≤ 20 := by nlinarith [Real.pi_lt_four]
  set r := Real.sqrt (t - t') with hr
  have hr2 : r ^ 2 = t - t' := Real.sq_sqrt hu0.le
  have hr0 : 0 < r := Real.sqrt_pos.2 hu0
  have hlam : Real.sqrt ((t - t') / (100 * Real.pi * Y ^ 2)) = r / (w * Y) := by
    rw [Real.sqrt_div hu0.le, Real.sqrt_mul (by positivity), Real.sqrt_sq hY0.le]
  have hl : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (x - s) / Y) (1 / Y) x := fun x =>
    ((hasDerivAt_id x).sub_const s).div_const Y
  have hv : ∀ x ∈ Set.Icc Y (5 * Y), 3 / 4 ≤ (x - s) / Y ∧ (x - s) / Y ≤ 5 := fun x hx =>
    ⟨by rw [le_div_iff₀ hY0]; linarith [hx.1], by rw [div_le_iff₀ hY0]; linarith [hx.2]⟩
  have key := hT Y (5 * Y) ((t - t') / (100 * Real.pi * Y ^ 2)) 100 (B ^ 2) (2 * B ^ 2 / Y)
    (fun x => (t' * Real.log ((x - s) / Y) - t * Real.log ((x - s) / Y - κ)) / (2 * Real.pi))
    (fun x => (t' * ((x - s) / Y)⁻¹ - t * ((x - s) / Y - κ)⁻¹) * (1 / Y) / (2 * Real.pi))
    (fun x => (t * (((x - s) / Y - κ)⁻¹) ^ 2 - t' * (((x - s) / Y)⁻¹) ^ 2) * (1 / Y) * (1 / Y) /
      (2 * Real.pi))
    (fun x => qw ((x - s) / Y - κ) * qw ((x - s) / Y))
    (fun x => (deriv qw ((x - s) / Y - κ) * qw ((x - s) / Y) +
      qw ((x - s) / Y - κ) * deriv qw ((x - s) / Y)) * (1 / Y))
    hY0.le (by linarith) (by positivity) ?_ (by norm_num) (by positivity) (by positivity) ?_ ?_
  · have e : ∀ n ∈ Ioc ⌊Y⌋₊ ⌊5 * Y⌋₊, HH κ t t' (((n : ℝ) - s) / Y) =
        ((qw (((n : ℝ) - s) / Y - κ) * qw (((n : ℝ) - s) / Y) : ℝ) : ℂ) *
        ee ((t' * Real.log (((n : ℝ) - s) / Y) - t * Real.log (((n : ℝ) - s) / Y - κ)) /
          (2 * Real.pi)) := fun n _ => by
      rw [HH, ee, mul_div_cancel₀ _ (by positivity)]
    rw [sum_congr rfl e]
    refine key.trans ?_
    rw [hlam]
    have e1 : B ^ 2 + 2 * B ^ 2 / Y * (5 * Y - Y) = 9 * B ^ 2 := by field_simp; ring
    have e2 : 1 / (r / (w * Y)) = w * (Y / r) := by field_simp
    have e3 : (5 * Y - Y) * (r / (w * Y)) = 4 * r / w := by field_simp; ring
    rw [e1, e2, e3, mul_assoc (C * 100 * (9 * B ^ 2))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h4 : 4 * r / w ≤ 20 * r := by
      rw [div_le_iff₀ hw0]; nlinarith
    have h5 : w * (Y / r) ≤ 20 * (Y / r) := by gcongr
    linarith
  · rw [div_le_one (by positivity)]
    nlinarith [Real.pi_gt_three, sq_nonneg Y]
  · intro x hx
    obtain ⟨h1, h2⟩ := hv x hx
    have n1 : (x - s) / Y ≠ 0 := by linarith
    have n2 : (x - s) / Y - κ ≠ 0 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · exact ((L32_psi_deriv n1 n2).comp x (hl x)).div_const _
    · exact (((L32_psi_deriv2 n1 n2).comp x (hl x)).mul_const _).div_const _
    · obtain ⟨l1, l2⟩ := L32_psi2_bounds hκ h1 h2 hκt
      constructor
      · calc (t - t') / (100 * Real.pi * Y ^ 2) = (t - t') / 50 * (1 / Y) * (1 / Y) / (2 * Real.pi) := by
              field_simp; ring
          _ ≤ _ := by gcongr
      · calc _ ≤ 2 * (t - t') * (1 / Y) * (1 / Y) / (2 * Real.pi) := by gcongr
          _ = 100 * ((t - t') / (100 * Real.pi * Y ^ 2)) := by field_simp
  · intro x hx
    have pm : ∀ x y : ℝ, |x| ≤ B → |y| ≤ B → |x * y| ≤ B ^ 2 := fun x y hx hy => by
      rw [abs_mul, sq]; exact mul_le_mul hx hy (abs_nonneg _) hB.le
    obtain ⟨q0, q1, -⟩ := hq ((x - s) / Y)
    obtain ⟨p0, p1, -⟩ := hq ((x - s) / Y - κ)
    refine ⟨(Gq_deriv κ _).comp x (hl x), pm _ _ p0 q0, ?_⟩
    rw [abs_mul, abs_of_pos (one_div_pos.2 hY0), mul_one_div]
    have := (abs_add_le (deriv qw ((x - s) / Y - κ) * qw ((x - s) / Y))
      (qw ((x - s) / Y - κ) * deriv qw ((x - s) / Y))).trans (add_le_add (pm _ _ p1 q0) (pm _ _ p0 q1))
    gcongr
    linarith

end E424
end

section
/-
# Section 8 of the outline: L32
-/

open Finset MeasureTheory

namespace E424

/-- `g((y-j)/Y) g((y-j')/Y) (y-j)^{-1-it} (y-j')^{-1+it'}` summed over `y`, times `Y`. -/
noncomputable def gram (Y : ℝ) (j j' : ℕ) (t t' : ℝ) : ℂ :=
  (Y : ℂ) * ∑ y ∈ Icc 1 ⌊5 * Y⌋₊,
    ((gw (((y : ℝ) - j) / Y) * gw (((y : ℝ) - j') / Y) / (((y : ℝ) - j) * ((y : ℝ) - j')) : ℝ) : ℂ) *
      Complex.exp (((t' * Real.log ((y : ℝ) - j') - t * Real.log ((y : ℝ) - j) : ℝ) : ℂ) * Complex.I)

/-- The Gram sum is a Riemann sum of `HH`, up to a unimodular constant. -/
theorem gram_eq {Y : ℝ} (hY : 0 < Y) (j j' : ℕ) (t t' : ℝ) :
    gram Y j j' t t' = Complex.exp ((((t' - t) * Real.log Y : ℝ) : ℂ) * Complex.I) *
      ((Y : ℂ)⁻¹ * ∑ y ∈ Icc 1 ⌊5 * Y⌋₊, HH (((j : ℝ) - j') / Y) t t' (((y : ℝ) - j') / Y)) := by
  rw [gram, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have hv : ((y : ℝ) - j') / Y - ((j : ℝ) - j') / Y = ((y : ℝ) - j) / Y := by ring
  rw [HH, hv]
  have hYc : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  by_cases h1 : ((y : ℝ) - j) / Y ≤ 1
  · simp [gw_eq_zero (Or.inl h1), qw_eq_zero (Or.inl h1)]
  by_cases h2 : ((y : ℝ) - j') / Y ≤ 1
  · simp [gw_eq_zero (Or.inl h2), qw_eq_zero (Or.inl h2)]
  rw [not_le, lt_div_iff₀ hY] at h1 h2
  have p1 : 0 < (y : ℝ) - j := by linarith
  have p2 : 0 < (y : ℝ) - j' := by linarith
  rw [Real.log_div p1.ne' hY.ne', Real.log_div p2.ne' hY.ne', qw, qw]
  have e1 : (gw (((y : ℝ) - j) / Y) * gw (((y : ℝ) - j') / Y) / (((y : ℝ) - j) * ((y : ℝ) - j')) : ℝ) =
      Y⁻¹ * Y⁻¹ * (gw (((y : ℝ) - j) / Y) / (((y : ℝ) - j) / Y) *
        (gw (((y : ℝ) - j') / Y) / (((y : ℝ) - j') / Y))) := by
    field_simp
  have e2 : (((t' * Real.log ((y : ℝ) - j') - t * Real.log ((y : ℝ) - j) : ℝ) : ℂ) * Complex.I) =
      (((t' - t) * Real.log Y : ℝ) : ℂ) * Complex.I +
      ((t' * (Real.log ((y : ℝ) - j') - Real.log Y) - t * (Real.log ((y : ℝ) - j) - Real.log Y) : ℝ) : ℂ)
        * Complex.I := by
    push_cast; ring
  rw [e1, e2, Complex.exp_add]
  generalize gw (((y : ℝ) - j) / Y) / (((y : ℝ) - j) / Y) *
        (gw (((y : ℝ) - j') / Y) / (((y : ℝ) - j') / Y)) = g
  push_cast
  field_simp

theorem gram_norm {Y : ℝ} (hY : 0 < Y) (j j' : ℕ) (t t' : ℝ) :
    ‖gram Y j j' t t'‖ = ‖(Y : ℂ)⁻¹ *
      ∑ y ∈ Icc 1 ⌊5 * Y⌋₊, HH (((j : ℝ) - j') / Y) t t' (((y : ℝ) - j') / Y)‖ := by
  rw [gram_eq hY, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem gram_symm (Y : ℝ) (j j' : ℕ) (t t' : ℝ) :
    ‖gram Y j j' t t'‖ = ‖gram Y j' j t' t‖ := by
  rw [← Complex.norm_conj, gram, gram, map_mul, map_sum, Complex.conj_ofReal]
  congr 2
  refine sum_congr rfl fun y _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  · push_cast; ring
  · congr 1; push_cast; ring

theorem gram_tsum {Y : ℝ} (hY : 0 < Y) {j' : ℕ} (hj : (j' : ℝ) ≤ Y) (κ t t' : ℝ) :
    ∑ y ∈ Icc 1 ⌊5 * Y⌋₊, HH κ t t' (((y : ℝ) - j') / Y) =
      ∑' n : ℤ, HH κ t t' (((n : ℝ) - j') / Y) := by
  rw [tsum_eq_sum (s := (Icc 1 ⌊5 * Y⌋₊).map Nat.castEmbedding), sum_map]
  · simp
  · intro n hn
    by_contra hc
    have h1 : 1 < ((n : ℝ) - j') / Y := by
      by_contra h; exact hc (HH_eq_zero (Or.inl (not_lt.1 h)))
    have h2 : ((n : ℝ) - j') / Y < 4 := by
      by_contra h; exact hc (HH_eq_zero (Or.inr (not_lt.1 h)))
    rw [lt_div_iff₀ hY] at h1
    rw [div_lt_iff₀ hY] at h2
    have hj0 : (0 : ℝ) ≤ j' := Nat.cast_nonneg _
    have hn0 : 0 < n := by
      have : (0 : ℝ) < n := by linarith
      exact_mod_cast this
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn0.le
    refine hn (mem_map.2 ⟨m, mem_Icc.2 ⟨by omega, Nat.le_floor ?_⟩, rfl⟩)
    simp only [Int.cast_natCast] at h2
    linarith

theorem gram_Ioc {Y : ℝ} (hY : 0 < Y) (j' : ℕ) (κ t t' : ℝ) :
    ∑ y ∈ Icc 1 ⌊5 * Y⌋₊, HH κ t t' (((y : ℝ) - j') / Y) =
      ∑ y ∈ Ioc ⌊Y⌋₊ ⌊5 * Y⌋₊, HH κ t t' (((y : ℝ) - j') / Y) := by
  symm
  refine sum_subset (fun y hy => ?_) fun y hy hy' => ?_
  · rw [mem_Ioc] at hy; rw [mem_Icc]; omega
  · rw [mem_Icc] at hy
    rw [mem_Ioc, not_and_or] at hy'
    have h : y ≤ ⌊Y⌋₊ := by omega
    have h := (Nat.le_floor_iff hY.le).1 h
    refine HH_eq_zero (Or.inl ?_)
    rw [div_le_one hY]
    linarith [(Nat.cast_nonneg j' : (0 : ℝ) ≤ j')]

theorem L32_large_Y : ∃ Y0 : ℝ, ∀ Y ≥ Y0, 2 ≤ Y ∧ 2 ≤ Y ^ (0.14 : ℝ) ∧
    800 * Real.log Y ≤ Y ^ (0.04 : ℝ) := by
  have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 0.04 by norm_num)).bound
    (show (0 : ℝ) < 1 / 800 by norm_num)
  have h2 := (tendsto_rpow_atTop (show (0 : ℝ) < 0.14 by norm_num)).eventually_ge_atTop 2
  obtain ⟨Y0, h⟩ := Filter.eventually_atTop.1
    ((h1.and h2).and (Filter.eventually_ge_atTop (2 : ℝ)))
  refine ⟨Y0, fun Y hY => ?_⟩
  obtain ⟨⟨a, b⟩, c⟩ := h Y hY
  refine ⟨c, b, ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith)),
    abs_of_nonneg (by positivity)] at a
  linarith

/-- The facts about the parameters used in all cases. -/
theorem L32_kappa_bounds {Y : ℝ} (hY2 : 2 ≤ Y) (hlog : 800 * Real.log Y ≤ Y ^ (0.04 : ℝ))
    {j j' : ℕ} {t : ℝ} (hj : (j : ℝ) ≤ Real.log Y) (hj' : (j' : ℝ) ≤ Real.log Y)
    (ht : |t| ≤ Y ^ (1.86 : ℝ)) :
    |((j : ℝ) - j') / Y| ≤ 1 / 4 ∧ 800 * |t * (((j : ℝ) - j') / Y)| ≤ Y ^ (0.9 : ℝ) ∧
      (j' : ℝ) ≤ Y / 4 := by
  have hY0 : 0 < Y := by linarith
  have hY4 : Y ^ (0.04 : ℝ) ≤ Y := by
    conv_rhs => rw [← Real.rpow_one Y]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hl0 : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  have hd : |(j : ℝ) - j'| ≤ Real.log Y := by
    rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j), (Nat.cast_nonneg j' : (0 : ℝ) ≤ j')]
  refine ⟨?_, ?_, by linarith⟩
  · rw [abs_div, abs_of_pos hY0, div_le_iff₀ hY0]; linarith
  · rw [abs_mul, abs_div, abs_of_pos hY0]
    calc 800 * (|t| * (|(j : ℝ) - j'| / Y)) ≤ 800 * (Y ^ (1.86 : ℝ) * (Real.log Y / Y)) := by gcongr
      _ = Y ^ (1.86 : ℝ) / Y * (800 * Real.log Y) := by ring
      _ ≤ Y ^ (1.86 : ℝ) / Y * Y ^ (0.04 : ℝ) := by gcongr
      _ = Y ^ (0.9 : ℝ) := by
        rw [← Real.rpow_sub_one hY0.ne', ← Real.rpow_add hY0]; norm_num

/-- Small difference: the sum is the integral. -/
theorem L32_small_diff : ∃ C > 0, ∀ Y : ℝ, 2 ≤ Y → 800 * Real.log Y ≤ Y ^ (0.04 : ℝ) →
    ∀ (j j' : ℕ) (t t' : ℝ), (j : ℝ) ≤ Real.log Y → (j' : ℝ) ≤ Real.log Y → |t| ≤ Y ^ (1.86 : ℝ) →
    |t' - t| ≤ Y ^ (0.9 : ℝ) →
    ‖gram Y j j' t t'‖ ≤ ‖∫ v, HH (((j : ℝ) - j') / Y) t t' v‖ + C * Y ^ (-(0.015 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := HH_riemann
  refine ⟨9 * C, by positivity, fun Y hY2 hlog j j' t t' hj hj' ht hu => ?_⟩
  have hY0 : 0 < Y := by linarith
  obtain ⟨k1, k2, k3⟩ := L32_kappa_bounds hY2 hlog hj hj' ht
  have hb := h _ t t' Y j' k1 hY0
  rw [gram_norm hY0, gram_tsum hY0 (by linarith)]
  set κ := ((j : ℝ) - j') / Y
  set P := Y ^ (0.9 : ℝ) with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow (by linarith) (by norm_num)
  have e : (Y ^ 2)⁻¹ * P ^ 2 = Y ^ (-(0.2 : ℝ)) := by
    rw [hP, ← Real.rpow_natCast Y 2, ← Real.rpow_neg hY0.le, ← Real.rpow_natCast (Y ^ (0.9 : ℝ)) 2,
      ← Real.rpow_mul hY0.le, ← Real.rpow_add hY0]
    norm_num
  have e2 : Y ^ (-(0.2 : ℝ)) ≤ Y ^ (-(0.015 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hb2 : C * (Y ^ 2)⁻¹ * (1 + |t' - t| + |t * κ|) ^ 2 ≤ 9 * C * Y ^ (-(0.015 : ℝ)) := by
    calc _ ≤ C * (Y ^ 2)⁻¹ * (P + P + P) ^ 2 := by
          gcongr
          linarith [abs_nonneg (t * κ)]
      _ = 9 * C * ((Y ^ 2)⁻¹ * P ^ 2) := by ring
      _ ≤ _ := by rw [e]; gcongr
  linarith [norm_le_norm_add_norm_sub' ((Y : ℂ)⁻¹ * ∑' n : ℤ, HH κ t t' (((n : ℝ) - j') / Y))
    (∫ v, HH κ t t' v)]

/-- Off-diagonal, small difference, after choosing the sign. -/
theorem L32_off_diag : ∃ C > 0, ∀ Y : ℝ, 2 ≤ Y → 800 * Real.log Y ≤ Y ^ (0.04 : ℝ) →
    ∀ (j j' : ℕ) (t t' : ℝ), (j : ℝ) ≤ Real.log Y → (j' : ℝ) ≤ Real.log Y →
    Y ^ (1.03 : ℝ) ≤ |t| → |t| ≤ Y ^ (1.86 : ℝ) → |t' - t| ≤ Y ^ (0.9 : ℝ) →
    0 < t * ((j : ℝ) - j') → ‖gram Y j j' t t'‖ ≤ C * Y ^ (-(0.015 : ℝ)) := by
  obtain ⟨C1, hC1, h1⟩ := L32_small_diff
  obtain ⟨C2, hC2, h2⟩ := L32_caseB
  refine ⟨C1 + C2, by positivity, fun Y hY2 hlog j j' t t' hj hj' ht0 ht hu hpos => ?_⟩
  have hY0 : 0 < Y := by linarith
  obtain ⟨k1, k2, k3⟩ := L32_kappa_bounds hY2 hlog hj hj' ht
  have hp : t * (((j : ℝ) - j') / Y) = t * ((j : ℝ) - j') / Y := by ring
  have hpos' : 0 < t * (((j : ℝ) - j') / Y) := by rw [hp]; positivity
  have hb := h2 _ t t' k1 hpos'
  have hk : (1 : ℝ) ≤ |(j : ℝ) - j'| := by
    have hne : (j : ℤ) - j' ≠ 0 := by
      intro h0
      have : (j : ℝ) - j' = 0 := by exact_mod_cast h0
      rw [this, mul_zero] at hpos; exact lt_irrefl _ hpos
    have := Int.one_le_abs hne
    exact_mod_cast this
  have hge : Y ^ (0.015 : ℝ) ≤ Real.sqrt (t * (((j : ℝ) - j') / Y)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le, hp, ← abs_of_pos hpos, abs_mul, le_div_iff₀ hY0,
      ← Real.rpow_add_one hY0.ne']
    calc _ = Y ^ (1.03 : ℝ) := by norm_num
      _ ≤ |t| * 1 := by rw [mul_one]; exact ht0
      _ ≤ _ := by gcongr
  have hb2 : C2 / Real.sqrt (t * (((j : ℝ) - j') / Y)) ≤ C2 * Y ^ (-(0.015 : ℝ)) := by
    rw [Real.rpow_neg hY0.le, ← div_eq_mul_inv]
    gcongr
  linarith [h1 Y hY2 hlog j j' t t' hj hj' ht hu]

/-- Large difference, after choosing the sign. -/
theorem L32_large_diff : ∃ C > 0, ∀ Y : ℝ, 2 ≤ Y → 2 ≤ Y ^ (0.14 : ℝ) →
    800 * Real.log Y ≤ Y ^ (0.04 : ℝ) →
    ∀ (j j' : ℕ) (t t' : ℝ), (j : ℝ) ≤ Real.log Y → (j' : ℝ) ≤ Real.log Y →
    |t| ≤ Y ^ (1.86 : ℝ) → |t'| ≤ Y ^ (1.86 : ℝ) → Y ^ (0.9 : ℝ) < t - t' →
    ‖gram Y j j' t t'‖ ≤ C * Y ^ (-(0.015 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := L32_caseC
  refine ⟨3 * C, by positivity, fun Y hY2 h14 hlog j j' t t' hj hj' ht ht' hu => ?_⟩
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  obtain ⟨k1, k2, k3⟩ := L32_kappa_bounds hY2 hlog hj hj' ht
  have hP0 : 0 < Y ^ (0.9 : ℝ) := by positivity
  have hle : t - t' ≤ 2 * Y ^ (1.86 : ℝ) := by linarith [(abs_le.1 ht).2, (abs_le.1 ht').1]
  have h2 : 2 * Y ^ (1.86 : ℝ) ≤ Y ^ 2 := by
    calc 2 * Y ^ (1.86 : ℝ) ≤ Y ^ (0.14 : ℝ) * Y ^ (1.86 : ℝ) := by gcongr
      _ = Y ^ 2 := by rw [← Real.rpow_add hY0, ← Real.rpow_natCast]; norm_num
  have hb := h _ t t' Y j' k1 hY1 (Nat.cast_nonneg _) k3 (by linarith) (by linarith) (by linarith)
  rw [gram_norm hY0, gram_Ioc hY0, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hY0]
  have s1 : Real.sqrt (t - t') ≤ 2 * Y ^ (0.93 : ℝ) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, ← Real.rpow_natCast (Y ^ (0.93 : ℝ)),
      ← Real.rpow_mul hY0.le]
    norm_num at hle ⊢
    linarith [Real.rpow_nonneg hY0.le (93 / 50 : ℝ)]
  have s2 : Y ^ (0.45 : ℝ) ≤ Real.sqrt (t - t') := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
    norm_num at hu ⊢
    linarith
  have m1 : Y⁻¹ * Y ^ (0.93 : ℝ) ≤ Y ^ (-(0.015 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hY0]
    exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  have m2 : Y⁻¹ * (Y / Y ^ (0.45 : ℝ)) ≤ Y ^ (-(0.015 : ℝ)) := by
    rw [← mul_div_assoc, inv_mul_cancel₀ hY0.ne', one_div, ← Real.rpow_neg hY0.le]
    exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  calc _ ≤ Y⁻¹ * (C * (2 * Y ^ (0.93 : ℝ) + Y / Y ^ (0.45 : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (hb.trans ?_) (by positivity)
        gcongr
    _ = C * (2 * (Y⁻¹ * Y ^ (0.93 : ℝ)) + Y⁻¹ * (Y / Y ^ (0.45 : ℝ))) := by ring
    _ ≤ C * (2 * Y ^ (-(0.015 : ℝ)) + Y ^ (-(0.015 : ℝ))) := by gcongr
    _ = _ := by ring

/-- **Lemma 32** (Gram bound), the three cases of the outline merged. -/
theorem L32 : ∃ C > 0, ∃ Y0 : ℝ, ∀ Y ≥ Y0, ∀ (j j' : ℕ) (t t' : ℝ),
    (j : ℝ) ≤ Real.log Y → (j' : ℝ) ≤ Real.log Y →
    Y ^ (1.03 : ℝ) ≤ |t| → |t| ≤ Y ^ (1.86 : ℝ) → Y ^ (1.03 : ℝ) ≤ |t'| → |t'| ≤ Y ^ (1.86 : ℝ) →
    ‖gram Y j j' t t'‖ ≤ (if j = j' then C / (1 + |t' - t|) ^ 2 else 0) + C * Y ^ (-(0.015 : ℝ)) := by
  obtain ⟨Y0, hY0⟩ := L32_large_Y
  obtain ⟨C1, hC1, h1⟩ := L32_small_diff
  obtain ⟨CA, hCA, hA⟩ := L32_caseA
  obtain ⟨CB, hCB, hB⟩ := L32_off_diag
  obtain ⟨CC, hCC, hC⟩ := L32_large_diff
  refine ⟨C1 + CA + CB + CC, by positivity, Y0, fun Y hY j j' t t' hj hj' ht0 ht ht0' ht' => ?_⟩
  obtain ⟨hY2, h14, hlog⟩ := hY0 Y hY
  have hYpos : 0 < Y := by linarith
  set ε := Y ^ (-(0.015 : ℝ))
  have hε : 0 < ε := by positivity
  have hcard : ∀ D, D ≤ C1 + CA + CB + CC → ‖gram Y j j' t t'‖ ≤ D * ε →
      ‖gram Y j j' t t'‖ ≤ (if j = j' then (C1 + CA + CB + CC) / (1 + |t' - t|) ^ 2 else 0) +
        (C1 + CA + CB + CC) * ε := fun D hD h => by
    have : (0 : ℝ) ≤ if j = j' then (C1 + CA + CB + CC) / (1 + |t' - t|) ^ 2 else 0 := by
      split_ifs <;> positivity
    nlinarith
  rcases le_or_gt |t' - t| (Y ^ (0.9 : ℝ)) with hu | hu
  · by_cases hjj : j = j'
    · subst hjj
      have a := h1 Y hY2 hlog j j t t' hj hj ht hu
      rw [sub_self, zero_div] at a
      rw [if_pos rfl]
      have b : CA / (1 + |t' - t|) ^ 2 ≤ (C1 + CA + CB + CC) / (1 + |t' - t|) ^ 2 := by
        gcongr; linarith
      have c : C1 * ε ≤ (C1 + CA + CB + CC) * ε := by gcongr; linarith
      exact (a.trans (add_le_add ((hA t t').trans b) c))
    · refine hcard CB (by linarith) ?_
      have hlt : Y ^ (0.9 : ℝ) < Y ^ (1.03 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
      have hsq : (t' - t) ^ 2 < t ^ 2 := sq_lt_sq.2 (by linarith)
      have htt : 0 < t * t' := by nlinarith [sq_nonneg t']
      have ht00 : t ≠ 0 := fun h => by simp [h] at htt
      have hjne : (j : ℝ) - j' ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hjj)
      rcases lt_or_gt_of_ne (mul_ne_zero ht00 hjne) with hneg | hpos
      · rw [gram_symm]
        refine hB Y hY2 hlog j' j t' t hj' hj ht0' ht' (by rwa [abs_sub_comm]) ?_
        by_contra hcon
        have hcon := not_lt.1 hcon
        have e : (t * t') * ((j : ℝ) - j') ^ 2 = (t * ((j : ℝ) - j')) * (t' * ((j : ℝ) - j')) := by
          ring
        have p : 0 < (t * t') * ((j : ℝ) - j') ^ 2 := by positivity
        nlinarith
      · exact hB Y hY2 hlog j j' t t' hj hj' ht0 ht hu hpos
  · refine hcard CC (by linarith) ?_
    rcases lt_abs.1 hu with h | h
    · rw [gram_symm]
      exact hC Y hY2 h14 hlog j' j t' t hj' hj ht' ht h
    · exact hC Y hY2 h14 hlog j j' t t' hj hj' ht ht' (by linarith)

end E424
end

section
/-
# Erdős 424: tool T12. Absolute existential constants; Mathlib only.
-/

open Finset

namespace E424

/-- Schur test for a nonnegative symmetric kernel `K` on `R` with row sums at most `Δ`:
the weighted form `∑ f r f r' K r r'` is at most `Δ ∑ f r ^ 2`. -/
theorem T12_schur {ι : Type} (R : Finset ι) (K : ι → ι → ℝ) (Δ : ℝ)
    (hK0 : ∀ r r', 0 ≤ K r r') (hsymm : ∀ r r', K r r' = K r' r)
    (hK : ∀ r ∈ R, ∑ r' ∈ R, K r r' ≤ Δ) (f : ι → ℝ) :
    ∑ r ∈ R, ∑ r' ∈ R, f r * f r' * K r r' ≤ Δ * ∑ r ∈ R, f r ^ 2 := by
  have key : ∀ r r', 2 * (f r * f r' * K r r') ≤ f r ^ 2 * K r r' + f r' ^ 2 * K r r' := by
    intro r r'
    nlinarith [mul_nonneg (sq_nonneg (f r - f r')) (hK0 r r')]
  have h2 : 2 * ∑ r ∈ R, ∑ r' ∈ R, f r * f r' * K r r' ≤
      ∑ r ∈ R, ∑ r' ∈ R, (f r ^ 2 * K r r' + f r' ^ 2 * K r r') := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun r' _ => key r r'
  have h3 : ∑ r ∈ R, ∑ r' ∈ R, (f r ^ 2 * K r r' + f r' ^ 2 * K r r') =
      ∑ r ∈ R, f r ^ 2 * ∑ r' ∈ R, K r r' + ∑ r ∈ R, f r ^ 2 * ∑ r' ∈ R, K r' r := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
  have h4 : ∑ r ∈ R, f r ^ 2 * ∑ r' ∈ R, K r r' ≤ Δ * ∑ r ∈ R, f r ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun r hr => by
      nlinarith [hK r hr, sq_nonneg (f r)]
  have h5 : ∑ r ∈ R, f r ^ 2 * ∑ r' ∈ R, K r' r ≤ Δ * ∑ r ∈ R, f r ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun r hr => by
      have : ∑ r' ∈ R, K r' r = ∑ r' ∈ R, K r r' := Finset.sum_congr rfl fun r' _ => hsymm r' r
      nlinarith [hK r hr, sq_nonneg (f r)]
  linarith

/-- Duality: the squared norms of the `b`-pairings with the vectors `v r` are bounded by the
largest row sum `Δ` of the Gram matrix times `‖b‖²`. Proof: with `x r = ⟨b, v r⟩` and
`y n = ∑ r x r conj(v r n)`, one has `∑ |x r|² = ∑ conj(b n) y n`, `∑ |y n|² ≤ Δ ∑ |x r|²`
by the Schur test, and Cauchy-Schwarz closes it. -/
theorem T12_duality (ι : Type) (s : Finset ℕ) (R : Finset ι) (v : ι → ℕ → ℂ) (b : ℕ → ℂ) (Δ : ℝ)
    (hΔ0 : 0 ≤ Δ) (hΔ : ∀ r ∈ R, ∑ r' ∈ R, ‖∑ n ∈ s, v r n * starRingEnd ℂ (v r' n)‖ ≤ Δ) :
    ∑ r ∈ R, ‖∑ n ∈ s, b n * v r n‖ ^ 2 ≤ Δ * ∑ n ∈ s, ‖b n‖ ^ 2 := by
  set x : ι → ℂ := fun r => ∑ n ∈ s, b n * v r n with hx
  set G : ι → ι → ℂ := fun r r' => ∑ n ∈ s, v r n * starRingEnd ℂ (v r' n) with hG
  set y : ℕ → ℂ := fun n => ∑ r ∈ R, x r * starRingEnd ℂ (v r n) with hy
  set S : ℝ := ∑ r ∈ R, ‖x r‖ ^ 2 with hS
  set B : ℝ := ∑ n ∈ s, ‖b n‖ ^ 2 with hB
  set Y : ℝ := ∑ n ∈ s, ‖y n‖ ^ 2 with hY
  -- `↑‖z‖² = z * conj z`
  have hnorm2 : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
    intro z
    rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have hGs : ∀ r r', starRingEnd ℂ (G r r') = G r' r := by
    intro r r'
    simp only [hG, map_sum, map_mul, Complex.conj_conj, mul_comm]
  have hsymm : ∀ r r', ‖G r r'‖ = ‖G r' r‖ := by
    intro r r'
    rw [← hGs r r', RCLike.norm_conj]
  -- Step A: `S = ∑ conj(b n) * y n`
  have hA : (S : ℂ) = ∑ n ∈ s, starRingEnd ℂ (b n) * y n := by
    have hxc : ∀ r, ((‖x r‖ ^ 2 : ℝ) : ℂ) = ∑ n ∈ s, starRingEnd ℂ (b n) * (x r * starRingEnd ℂ (v r n)) := by
      intro r
      rw [hnorm2, hx]
      simp only [map_sum, map_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [hS, Complex.ofReal_sum]
    simp only [hxc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hy, Finset.mul_sum]
  -- Step B: `Y = ∑ r r' x r conj(x r') conj(G r r')`
  have hB' : (Y : ℂ) = ∑ r ∈ R, ∑ r' ∈ R, x r * starRingEnd ℂ (x r') * starRingEnd ℂ (G r r') := by
    have hyy : ∀ n, ((‖y n‖ ^ 2 : ℝ) : ℂ) = ∑ r ∈ R, ∑ r' ∈ R,
        x r * starRingEnd ℂ (x r') * (starRingEnd ℂ (v r n) * v r' n) := by
      intro n
      rw [hnorm2, hy]
      simp only [map_sum, map_mul, Finset.sum_mul_sum, Complex.conj_conj]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => by ring
    have hconjG : ∀ r r', starRingEnd ℂ (G r r') = ∑ n ∈ s, starRingEnd ℂ (v r n) * v r' n := by
      intro r r'
      simp only [hG, map_sum, map_mul, Complex.conj_conj]
    rw [hY, Complex.ofReal_sum]
    simp only [hyy]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [hconjG, Finset.mul_sum]
  -- Step C: `Y ≤ Δ S` by the Schur test
  have hC : Y ≤ Δ * S := by
    have hZ : Y = (∑ r ∈ R, ∑ r' ∈ R, x r * starRingEnd ℂ (x r') * starRingEnd ℂ (G r r')).re := by
      rw [← hB']; simp
    have hschur := T12_schur R (fun r r' => ‖G r r'‖) Δ (fun _ _ => norm_nonneg _) hsymm
      (fun r hr => hΔ r hr) (fun r => ‖x r‖)
    have hnorm : ‖∑ r ∈ R, ∑ r' ∈ R, x r * starRingEnd ℂ (x r') * starRingEnd ℂ (G r r')‖
        ≤ ∑ r ∈ R, ∑ r' ∈ R, ‖x r‖ * ‖x r'‖ * ‖G r r'‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ =>
        (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun r' _ => by simp)))
    have hS' : S = ∑ r ∈ R, ‖x r‖ ^ 2 := rfl
    rw [hZ]
    exact (Complex.re_le_norm _).trans (hnorm.trans (by rw [hS']; exact hschur))
  -- Step D: `S ≤ ∑ ‖b n‖ ‖y n‖`
  have hD : S ≤ ∑ n ∈ s, ‖b n‖ * ‖y n‖ := by
    have h1 : S = (∑ n ∈ s, starRingEnd ℂ (b n) * y n).re := by
      rw [← hA]; simp
    rw [h1]
    exact (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun n _ => by simp))
  -- Step E: Cauchy-Schwarz, then solve `S² ≤ B Δ S`
  have hE : (∑ n ∈ s, ‖b n‖ * ‖y n‖) ^ 2 ≤ B * Y :=
    Finset.sum_mul_sq_le_sq_mul_sq s (fun n => ‖b n‖) (fun n => ‖y n‖)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun r _ => sq_nonneg _
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun n _ => sq_nonneg _
  have hSS : S ^ 2 ≤ B * Y := le_trans (pow_le_pow_left₀ hS0 hD 2) hE
  have hBY : B * Y ≤ B * (Δ * S) := mul_le_mul_of_nonneg_left hC hB0
  rcases hS0.eq_or_lt with h | h
  · rw [← h]; exact mul_nonneg hΔ0 hB0
  · exact le_of_mul_le_mul_right (by nlinarith) h

end E424
end

section
/-
# Lemma 33, auxiliary: Gram row sums of the frequency vectors

`vR Y t x = g(x/Y) x^{-1-it}` on real `x`; `ww Y H t n` is its average over the shifts `j < H`.
`sS Y` is the summation range of L33. Everything here is about one level `Y`.
-/

open Finset MeasureTheory

namespace E424

/-- `g(x/Y) x^{-1-it}` for real `x`, the summand of L33 without the coefficient `b`.
Zero unless `Y < x < 4Y`. -/
noncomputable def vR (Y t x : ℝ) : ℂ :=
  ((gw (x / Y) / x : ℝ) : ℂ) * Complex.exp (-(t * Real.log x : ℝ) * Complex.I)

/-- The average of `vR` over the shifts `j < H`, evaluated at `n`. -/
noncomputable def ww (Y : ℝ) (H : ℕ) (t : ℝ) (n : ℕ) : ℂ :=
  (H : ℂ)⁻¹ * ∑ j ∈ range H, vR Y t ((n : ℝ) - j)

/-- The summation range of L33: `(Y/2, 8Y]`. -/
noncomputable def sS (Y : ℝ) : Finset ℕ := Ioc ⌊Y / 2⌋₊ ⌊8 * Y⌋₊

lemma vR_eq_zero_of_le {Y t x : ℝ} (hY : 0 < Y) (h : x ≤ Y) : vR Y t x = 0 := by
  have : gw (x / Y) = 0 := gw_eq_zero (Or.inl ((div_le_one hY).2 h))
  simp [vR, this]

lemma vR_eq_zero_of_ge {Y t x : ℝ} (hY : 0 < Y) (h : 4 * Y ≤ x) : vR Y t x = 0 := by
  have : gw (x / Y) = 0 := gw_eq_zero (Or.inr ((le_div_iff₀ hY).2 (by linarith)))
  simp [vR, this]

/-- Points at distance at least `1` have distinct floors, so the weights `(1 + |t' - t|)^{-2}`
of such a set add up to a constant. -/
lemma sep_sum_le : ∃ C > 0, ∀ τ : Finset ℝ, (∀ t ∈ τ, ∀ t' ∈ τ, t ≠ t' → 1 ≤ |t - t'|) →
    ∀ t ∈ τ, ∑ t' ∈ τ, ((1 + |t' - t|) ^ 2)⁻¹ ≤ C := by
  have hsum : Summable fun m : ℤ => 1 / (m : ℝ) ^ 2 :=
    Real.summable_one_div_int_pow.2 (by norm_num)
  have hnn : ∀ m : ℤ, 0 ≤ 1 / (m : ℝ) ^ 2 := fun m => by positivity
  refine ⟨1 + ∑' m : ℤ, 1 / (m : ℝ) ^ 2, by linarith [tsum_nonneg (L := SummationFilter.unconditional ℤ) hnn], fun τ hsep t ht => ?_⟩
  rw [← add_sum_erase τ _ ht]
  have hself : ((1 + |t - t|) ^ 2)⁻¹ = 1 := by simp
  rw [hself]
  have hmem : ∀ t' ∈ τ.erase t, t' ≠ t ∧ t' ∈ τ := fun t' h => ⟨ne_of_mem_erase h, mem_of_mem_erase h⟩
  -- the shifted floor `⌊t'⌋ - ⌊t⌋`
  set f : ℝ → ℤ := fun t' => ⌊t'⌋ - ⌊t⌋ with hf
  have hfinj : Set.InjOn f (τ.erase t : Set ℝ) := by
    intro a ha b hb hab
    obtain ⟨ha1, ha2⟩ := hmem a ha
    obtain ⟨hb1, hb2⟩ := hmem b hb
    have hfl : ⌊a⌋ = ⌊b⌋ := by simp only [hf] at hab; omega
    by_contra hne
    have := hsep a ha2 b hb2 hne
    have := Int.abs_sub_lt_one_of_floor_eq_floor hfl
    linarith
  have hbound : ∀ t' ∈ τ.erase t, ((1 + |t' - t|) ^ 2)⁻¹ ≤ 1 / ((f t' : ℝ)) ^ 2 := by
    intro t' ht'
    obtain ⟨hne, hmem'⟩ := hmem t' ht'
    have hne0 : (f t' : ℝ) ≠ 0 := by
      intro h0
      have h0' : ⌊t'⌋ = ⌊t⌋ := by
        have : f t' = 0 := by exact_mod_cast h0
        simp only [hf] at this; omega
      have := hsep t' hmem' t ht hne
      have := Int.abs_sub_lt_one_of_floor_eq_floor h0'
      linarith
    have hle : |(f t' : ℝ)| ≤ 1 + |t' - t| := by
      have h1 := Int.floor_le t'
      have h2 := Int.lt_floor_add_one t'
      have h3 := Int.floor_le t
      have h4 := Int.lt_floor_add_one t
      have hfe : (f t' : ℝ) = (⌊t'⌋ : ℝ) - ⌊t⌋ := by simp [hf]
      rw [hfe, abs_le]
      have := le_abs_self (t' - t)
      have := neg_abs_le (t' - t)
      constructor <;> linarith [abs_nonneg (t' - t)]
    have hpos : 0 < (f t' : ℝ) ^ 2 := by positivity
    have hsq : (f t' : ℝ) ^ 2 ≤ (1 + |t' - t|) ^ 2 := by
      have := sq_abs (f t' : ℝ)
      nlinarith [abs_nonneg (f t' : ℝ)]
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le hpos hsq
  have hrest : ∑ t' ∈ τ.erase t, ((1 + |t' - t|) ^ 2)⁻¹ ≤ ∑' m : ℤ, 1 / (m : ℝ) ^ 2 :=
    calc ∑ t' ∈ τ.erase t, ((1 + |t' - t|) ^ 2)⁻¹
        ≤ ∑ t' ∈ τ.erase t, 1 / (f t' : ℝ) ^ 2 := sum_le_sum hbound
      _ = ∑ m ∈ (τ.erase t).image f, 1 / (m : ℝ) ^ 2 := by rw [sum_image hfinj]
      _ ≤ ∑' m : ℤ, 1 / (m : ℝ) ^ 2 := Summable.sum_le_tsum _ (fun m _ => hnn m) hsum
  linarith

/-- Product of a `vR` with the conjugate of another, as one exponential. -/
lemma vR_mul_conj (Y t t' x x' : ℝ) :
    vR Y t x * starRingEnd ℂ (vR Y t' x') =
      ((gw (x / Y) * gw (x' / Y) / (x * x') : ℝ) : ℂ) *
        Complex.exp (((t' * Real.log x' - t * Real.log x : ℝ) : ℂ) * Complex.I) := by
  have hc : ∀ y : ℝ, starRingEnd ℂ (Complex.exp (-(y : ℂ) * Complex.I)) =
      Complex.exp ((y : ℂ) * Complex.I) := by
    intro y
    rw [← Complex.exp_conj]
    congr 1
    simp
  have hE : Complex.exp (-((t * Real.log x : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((t' * Real.log x' : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((t' * Real.log x' - t * Real.log x : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [vR, map_mul, Complex.conj_ofReal, hc]
  rw [← hE]
  push_cast
  ring

/-- The Gram sum of the shifted vectors over `sS Y` is `Y⁻¹` times the Gram function of L32. -/
lemma vR_gram_sum {Y : ℝ} (hY : 0 < Y) {j j' : ℕ} (hj : (j : ℝ) ≤ Y)
    (t t' : ℝ) :
    ∑ n ∈ sS Y, vR Y t ((n : ℝ) - j) * starRingEnd ℂ (vR Y t' ((n : ℝ) - j')) =
      (Y : ℂ)⁻¹ * gram Y j j' t t' := by
  have hterm : ∀ n : ℕ, vR Y t ((n : ℝ) - j) * starRingEnd ℂ (vR Y t' ((n : ℝ) - j')) =
      ((gw (((n : ℝ) - j) / Y) * gw (((n : ℝ) - j') / Y) / (((n : ℝ) - j) * ((n : ℝ) - j')) : ℝ) : ℂ) *
        Complex.exp (((t' * Real.log ((n : ℝ) - j') - t * Real.log ((n : ℝ) - j) : ℝ) : ℂ) *
          Complex.I) := fun n => vR_mul_conj Y t t' _ _
  have hset : ∑ n ∈ sS Y, vR Y t ((n : ℝ) - j) * starRingEnd ℂ (vR Y t' ((n : ℝ) - j')) =
      ∑ n ∈ Icc 1 ⌊5 * Y⌋₊, vR Y t ((n : ℝ) - j) * starRingEnd ℂ (vR Y t' ((n : ℝ) - j')) := by
    have h58 : ⌊5 * Y⌋₊ ≤ ⌊8 * Y⌋₊ := Nat.floor_mono (by linarith)
    refine (sum_subset subset_union_left ?_).trans (sum_subset subset_union_right ?_).symm
    · intro n hn hns
      have hn' : n ∈ Icc 1 ⌊5 * Y⌋₊ := (mem_union.1 hn).resolve_left hns
      rw [mem_Icc] at hn'
      have hn'' : n ≤ ⌊Y / 2⌋₊ := by
        by_contra h
        exact hns (mem_Ioc.2 ⟨by omega, by omega⟩)
      have hx : ((n : ℝ) - j) ≤ Y := by
        have : (n : ℝ) ≤ Y / 2 := (Nat.cast_le.2 hn'').trans (Nat.floor_le (by positivity))
        linarith
      simp [vR_eq_zero_of_le hY hx]
    · intro n hn hnI
      have hn' : n ∈ sS Y := (mem_union.1 hn).resolve_right hnI
      rw [sS, mem_Ioc] at hn'
      have hgt : 5 * Y < n := by
        have h1 := Nat.lt_floor_add_one (5 * Y)
        have h2 : ⌊5 * Y⌋₊ + 1 ≤ n := by
          by_contra h
          exact hnI (mem_Icc.2 ⟨by omega, by omega⟩)
        have h3 : ((⌊5 * Y⌋₊ + 1 : ℕ) : ℝ) ≤ n := Nat.cast_le.2 h2
        push_cast at h3
        linarith
      simp [vR_eq_zero_of_ge hY (by linarith : 4 * Y ≤ (n : ℝ) - j)]
  rw [hset, gram, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hY.ne' : (Y : ℂ) ≠ 0), one_mul]
  exact sum_congr rfl fun n _ => hterm n

/-- The Gram sum of the averaged vectors, expanded over the shifts. -/
lemma ww_gram_eq {Y : ℝ} (hY : 0 < Y) {H : ℕ} (hH : ∀ j ∈ range H, (j : ℝ) ≤ Y) (t t' : ℝ) :
    ∑ n ∈ sS Y, ww Y H t n * starRingEnd ℂ (ww Y H t' n) =
      ((H : ℂ)⁻¹ * (H : ℂ)⁻¹) * ∑ j ∈ range H, ∑ j' ∈ range H,
        (Y : ℂ)⁻¹ * gram Y j j' t t' := by
  have hpt : ∀ n : ℕ, ww Y H t n * starRingEnd ℂ (ww Y H t' n) =
      ((H : ℂ)⁻¹ * (H : ℂ)⁻¹) * ∑ j ∈ range H, ∑ j' ∈ range H,
        vR Y t ((n : ℝ) - j) * starRingEnd ℂ (vR Y t' ((n : ℝ) - j')) := by
    intro n
    unfold ww
    rw [map_mul, map_sum, map_inv₀, Complex.conj_natCast, mul_mul_mul_comm, sum_mul_sum]
  rw [sum_congr rfl fun n _ => hpt n, ← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j' hj' => ?_
  exact vR_gram_sum hY (hH j hj) t t'

/-- Summing `(if j = j' then A else 0) + E` over `j, j' < H`. -/
lemma diag_sum (H : ℕ) (A E : ℝ) :
    ∑ j ∈ range H, ∑ j' ∈ range H, ((if j = j' then A else 0) + E) = H * A + H * H * E := by
  have hin : ∀ j ∈ range H, ∑ j' ∈ range H, ((if j = j' then A else 0) + E) = A + H * E := by
    intro j hj
    rw [sum_add_distrib, sum_ite_eq, if_pos hj, sum_const, card_range, nsmul_eq_mul]
  rw [sum_congr rfl hin, sum_const, card_range, nsmul_eq_mul]
  ring

/-- Row sums of the Gram matrix of the averaged vectors `ww Y H` over a `1`-separated set of
frequencies in the L33 range: `C/(H Y)` from the diagonal shifts, `C Y^{-0.003}/Y` from the rest. -/
theorem ww_row_bound : ∃ C > 0, ∃ Y0 : ℝ, ∀ Y ≥ Y0, ∀ H : ℕ, 1 ≤ H → (H : ℝ) ≤ Real.log Y →
    ∀ τ : Finset ℝ, (∀ t ∈ τ, Y ^ (1.03 : ℝ) ≤ |t| ∧ |t| ≤ Y ^ (1.86 : ℝ)) →
    (∀ t ∈ τ, ∀ t' ∈ τ, t ≠ t' → 1 ≤ |t - t'|) → (τ.card : ℝ) ≤ Y ^ (0.012 : ℝ) →
    ∀ t ∈ τ, ∑ t' ∈ τ, ‖∑ n ∈ sS Y, ww Y H t n * starRingEnd ℂ (ww Y H t' n)‖ ≤
      C / (H * Y) + C * Y ^ (-(0.003 : ℝ)) / Y := by
  obtain ⟨Cs, hCs, hsep⟩ := sep_sum_le
  obtain ⟨C0, hC0, Y0, hL⟩ := L32
  refine ⟨C0 * Cs + C0, by positivity, max Y0 1, fun Y hY H hH hHlog τ hτ hsep' hcard t ht => ?_⟩
  have hY1 : (1 : ℝ) ≤ Y := le_trans (le_max_right _ _) hY
  have hYY0 : Y0 ≤ Y := le_trans (le_max_left _ _) hY
  have hY0 : 0 < Y := by linarith
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hjlog : ∀ j ∈ range H, (j : ℝ) ≤ Real.log Y := fun j hj => by
    have h1 : (j : ℝ) + 1 ≤ H := by exact_mod_cast Nat.succ_le_of_lt (mem_range.1 hj)
    linarith
  have hjY : ∀ j ∈ range H, (j : ℝ) ≤ Y := fun j hj =>
    (hjlog j hj).trans ((Real.log_le_sub_one_of_pos hY0).trans (by linarith))
  have hYn : ‖(Y : ℂ)⁻¹‖ = Y⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hY0.le]
  have hHn : ‖(H : ℂ)⁻¹‖ = (H : ℝ)⁻¹ := by rw [norm_inv, Complex.norm_natCast]
  have hrow : ∀ t' ∈ τ, ‖∑ n ∈ sS Y, ww Y H t n * starRingEnd ℂ (ww Y H t' n)‖ ≤
      ((H : ℝ)⁻¹ * (H : ℝ)⁻¹) * (Y⁻¹ * (H * (C0 / (1 + |t' - t|) ^ 2) +
        H * H * (C0 * Y ^ (-(0.015 : ℝ))))) := by
    intro t' ht'
    rw [ww_gram_eq hY0 hjY t t', norm_mul, norm_mul, hHn]
    have hgb : ∀ j ∈ range H, ∀ j' ∈ range H, ‖gram Y j j' t t'‖ ≤
        (if j = j' then C0 / (1 + |t' - t|) ^ 2 else 0) + C0 * Y ^ (-(0.015 : ℝ)) :=
      fun j hj j' hj' => hL Y hYY0 j j' t t' (hjlog j hj) (hjlog j' hj')
        (hτ t ht).1 (hτ t ht).2 (hτ t' ht').1 (hτ t' ht').2
    have hsum : ‖∑ j ∈ range H, ∑ j' ∈ range H, (Y : ℂ)⁻¹ * gram Y j j' t t'‖ ≤
        Y⁻¹ * ∑ j ∈ range H, ∑ j' ∈ range H,
          ((if j = j' then C0 / (1 + |t' - t|) ^ 2 else 0) + C0 * Y ^ (-(0.015 : ℝ))) := by
      simp only [mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => (norm_sum_le _ _).trans
        (sum_le_sum fun j' hj' => ?_))
      rw [norm_mul, hYn]
      exact mul_le_mul_of_nonneg_left (hgb j hj j' hj') (by positivity)
    rw [diag_sum] at hsum
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  have hcalc : ∑ t' ∈ τ, ((H : ℝ)⁻¹ * (H : ℝ)⁻¹) * (Y⁻¹ * (H * (C0 / (1 + |t' - t|) ^ 2) +
        H * H * (C0 * Y ^ (-(0.015 : ℝ))))) =
      ((H : ℝ)⁻¹ * (H : ℝ)⁻¹) * (Y⁻¹ * (H * (C0 * ∑ t' ∈ τ, ((1 + |t' - t|) ^ 2)⁻¹) +
        H * H * ((τ.card : ℝ) * (C0 * Y ^ (-(0.015 : ℝ)))))) := by
    simp only [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, div_eq_mul_inv]
    ring
  have hpow : Y ^ (0.012 : ℝ) * Y ^ (-(0.015 : ℝ)) = Y ^ (-(0.003 : ℝ)) := by
    rw [← Real.rpow_add hY0]; norm_num
  have hR : (τ.card : ℝ) * (C0 * Y ^ (-(0.015 : ℝ))) ≤ C0 * Y ^ (-(0.003 : ℝ)) := by
    have hE0 : 0 ≤ Y ^ (-(0.015 : ℝ)) := by positivity
    calc (τ.card : ℝ) * (C0 * Y ^ (-(0.015 : ℝ))) = C0 * ((τ.card : ℝ) * Y ^ (-(0.015 : ℝ))) := by
          ring
      _ ≤ C0 * (Y ^ (0.012 : ℝ) * Y ^ (-(0.015 : ℝ))) := by gcongr
      _ = C0 * Y ^ (-(0.003 : ℝ)) := by rw [hpow]
  have hSv := hsep τ hsep' t ht
  set Sv := ∑ t' ∈ τ, ((1 + |t' - t|) ^ 2)⁻¹ with hSv_def
  have hkey : ((H : ℝ)⁻¹ * (H : ℝ)⁻¹) * (Y⁻¹ * (H * (C0 * Sv) +
        H * H * ((τ.card : ℝ) * (C0 * Y ^ (-(0.015 : ℝ)))))) =
      C0 * Sv / (H * Y) + ((τ.card : ℝ) * (C0 * Y ^ (-(0.015 : ℝ)))) / Y := by
    field_simp
  have hC1 : C0 * Sv ≤ C0 * Cs + C0 := by
    nlinarith [mul_le_mul_of_nonneg_left hSv hC0.le]
  have hC2 : (τ.card : ℝ) * (C0 * Y ^ (-(0.015 : ℝ))) ≤ (C0 * Cs + C0) * Y ^ (-(0.003 : ℝ)) := by
    have : 0 ≤ Y ^ (-(0.003 : ℝ)) := by positivity
    nlinarith [mul_nonneg (mul_nonneg hC0.le hCs.le) this, mul_nonneg hC0.le this]
  calc ∑ t' ∈ τ, ‖∑ n ∈ sS Y, ww Y H t n * starRingEnd ℂ (ww Y H t' n)‖
      ≤ ∑ t' ∈ τ, ((H : ℝ)⁻¹ * (H : ℝ)⁻¹) * (Y⁻¹ * (H * (C0 / (1 + |t' - t|) ^ 2) +
          H * H * (C0 * Y ^ (-(0.015 : ℝ))))) := sum_le_sum hrow
    _ = _ := hcalc
    _ = C0 * Sv / (H * Y) + ((τ.card : ℝ) * (C0 * Y ^ (-(0.015 : ℝ)))) / Y := hkey
    _ ≤ (C0 * Cs + C0) / (H * Y) + (C0 * Cs + C0) * Y ^ (-(0.003 : ℝ)) / Y := by
      gcongr

/-- With `k = 1` the average is `vR` itself. -/
lemma ww_one (Y t : ℝ) (n : ℕ) : ww Y 1 t n = vR Y t n := by
  simp [ww]

/-- Summing a function against `vR` over `[1, 4Y]` is the same as over `sS Y`. -/
lemma icc_sum_eq_sS {Y : ℝ} (hY : 0 < Y) (g : ℕ → ℂ) (t : ℝ) :
    ∑ y ∈ Icc 1 ⌊4 * Y⌋₊, g y * vR Y t y = ∑ n ∈ sS Y, g n * vR Y t n := by
  refine (sum_subset subset_union_right ?_).trans (sum_subset subset_union_left ?_).symm
  · -- `n ∈ sS Y` outside `Icc 1 ⌊4Y⌋`: `n > 4Y`
    intro n hn hnI
    have hn' : n ∈ sS Y := (mem_union.1 hn).resolve_right hnI
    rw [sS, mem_Ioc] at hn'
    have hgt : 4 * Y < n := by
      have h1 := Nat.lt_floor_add_one (4 * Y)
      have h2 : ⌊4 * Y⌋₊ + 1 ≤ n := by
        by_contra h
        exact hnI (mem_Icc.2 ⟨by omega, by omega⟩)
      have h3 : ((⌊4 * Y⌋₊ + 1 : ℕ) : ℝ) ≤ n := Nat.cast_le.2 h2
      push_cast at h3
      linarith
    simp [vR_eq_zero_of_ge hY hgt.le]
  · -- `n ∈ Icc 1 ⌊4Y⌋` outside `sS Y`: `n ≤ Y/2`
    intro n hn hns
    have hn' : n ∈ Icc 1 ⌊4 * Y⌋₊ := (mem_union.1 hn).resolve_left hns
    rw [mem_Icc] at hn'
    have h48 : ⌊4 * Y⌋₊ ≤ ⌊8 * Y⌋₊ := Nat.floor_mono (by linarith)
    have hn'' : n ≤ ⌊Y / 2⌋₊ := by
      by_contra h
      exact hns (mem_Ioc.2 ⟨by omega, by omega⟩)
    have hx : (n : ℝ) ≤ Y := by
      have : (n : ℝ) ≤ Y / 2 := (Nat.cast_le.2 hn'').trans (Nat.floor_le (by positivity))
      linarith
    simp [vR_eq_zero_of_le hY hx]

/-- The shifted sum: `∑_{y ∈ [1, 4Y]} b(y+j) vR(y) = ∑_{n ∈ sS Y} b(n) vR(n-j)`. -/
lemma shift_sum {Y : ℝ} (hY : 0 < Y) {j : ℕ} (hj : (j : ℝ) ≤ Y) (b : ℕ → ℂ) (t : ℝ) :
    ∑ y ∈ Icc 1 ⌊4 * Y⌋₊, b (y + j) * vR Y t y =
      ∑ n ∈ sS Y, b n * vR Y t ((n : ℝ) - j) := by
  have hinj : ∀ a ∈ Icc 1 ⌊4 * Y⌋₊, ∀ c ∈ Icc 1 ⌊4 * Y⌋₊, a + j = c + j → a = c :=
    fun a _ c _ h => by omega
  have hLHS : ∑ y ∈ Icc 1 ⌊4 * Y⌋₊, b (y + j) * vR Y t y =
      ∑ n ∈ (Icc 1 ⌊4 * Y⌋₊).image (· + j), b n * vR Y t ((n : ℝ) - j) := by
    rw [sum_image (fun a ha c hc h => hinj a ha c hc h)]
    refine sum_congr rfl fun y _ => ?_
    congr 2
    push_cast
    ring
  have h48 : ⌊4 * Y⌋₊ ≤ ⌊8 * Y⌋₊ := Nat.floor_mono (by linarith)
  have hmemb : ∀ y ∈ Icc 1 ⌊4 * Y⌋₊, y + j ≤ ⌊8 * Y⌋₊ := fun y hy => by
    rw [mem_Icc] at hy
    have h1 : (y : ℝ) ≤ 4 * Y := (Nat.le_floor_iff (by linarith)).1 hy.2
    have h2 : ((y + j : ℕ) : ℝ) ≤ 8 * Y := by push_cast; linarith
    exact Nat.le_floor h2
  rw [hLHS]
  refine (sum_subset subset_union_right ?_).trans (sum_subset subset_union_left ?_).symm
  · -- `n ∈ sS Y` outside the image: `n - j` lies outside `(Y, 4Y)`
    intro n hn hnI
    have hn' : n ∈ sS Y := (mem_union.1 hn).resolve_right hnI
    by_cases hx : (n : ℝ) - j ≤ Y
    · simp [vR_eq_zero_of_le hY hx]
    by_cases hx4 : 4 * Y ≤ (n : ℝ) - j
    · simp [vR_eq_zero_of_ge hY hx4]
    exfalso
    replace hx := not_le.1 hx
    replace hx4 := not_le.1 hx4
    have hjn : j < n := by
      have : (j : ℝ) < n := by linarith
      exact_mod_cast this
    have hy1 : 1 ≤ n - j := by
      have : (0 : ℝ) < ((n - j : ℕ) : ℝ) := by rw [Nat.cast_sub hjn.le]; linarith
      exact_mod_cast this
    have hy4 : n - j ≤ ⌊4 * Y⌋₊ := Nat.le_floor (by rw [Nat.cast_sub hjn.le]; linarith)
    apply hnI
    refine mem_image.2 ⟨n - j, mem_Icc.2 ⟨hy1, hy4⟩, ?_⟩
    omega
  · -- `n` in the image outside `sS Y`: the shifted point is `≤ Y/2`
    intro n hn hns
    obtain ⟨y, hy, rfl⟩ := mem_image.1 ((mem_union.1 hn).resolve_left hns)
    have hy' := hmemb y hy
    have hle : y + j ≤ ⌊Y / 2⌋₊ := by
      by_contra h
      exact hns (mem_Ioc.2 ⟨by omega, hy'⟩)
    have hy2 : (y : ℝ) ≤ Y / 2 := by
      have h1 : ((y + j : ℕ) : ℝ) ≤ Y / 2 := (Nat.cast_le.2 hle).trans (Nat.floor_le (by positivity))
      have h2 : ((y + j : ℕ) : ℝ) = (y : ℝ) + j := by push_cast; ring
      linarith
    simp [vR_eq_zero_of_le hY (hy2.trans (by linarith))]

end E424
end

section
/-
# Section 8 of the outline: L33

Split `b = (b - b̃) + b̃` with `b̃` the `H`-average. Duality (`T12_duality`) bounds the centred part by
the row sums of the Gram matrix of `vR` (`ww Y 1`), and the averaged part by those of `ww Y H`.
-/

open Finset MeasureTheory

namespace E424

/-- The `H`-average `b̃(y) = H⁻¹ ∑_{j<H} b(y+j)` of L33. -/
noncomputable def avgB (b : ℕ → ℝ) (H y : ℕ) : ℝ := (∑ j ∈ range H, b (y + j)) / H

/-- The centred part `b(y) - b̃(y)` of L33. -/
noncomputable def cen (b : ℕ → ℝ) (H y : ℕ) : ℝ := b y - avgB b H y

lemma summand_eq (Y t : ℝ) (b : ℕ → ℝ) (y : ℕ) :
    ((gw ((y : ℝ) / Y) * b y / y : ℝ) : ℂ) * nit y t = (b y : ℂ) * vR Y t y := by
  unfold nit vR
  push_cast
  ring

lemma norm_ofReal_sq' (x : ℝ) : ‖(x : ℂ)‖ ^ 2 = x ^ 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma norm_add_sq_le' (A B : ℂ) : ‖A + B‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * ‖B‖ ^ 2 := by
  have := norm_add_le A B
  nlinarith [norm_nonneg A, norm_nonneg B, norm_nonneg (A + B), sq_nonneg (‖A‖ - ‖B‖)]

/-- The averaged part, summed against `vR`, is the average of `ww`. -/
lemma avg_part_eq {Y : ℝ} (hY : 0 < Y) {H : ℕ} (hH : ∀ j ∈ range H, (j : ℝ) ≤ Y)
    (b : ℕ → ℝ) (t : ℝ) :
    ∑ y ∈ Icc 1 ⌊4 * Y⌋₊, ((avgB b H y : ℝ) : ℂ) * vR Y t y =
      ∑ n ∈ sS Y, (b n : ℂ) * ww Y H t n := by
  have h1 : ∀ y : ℕ, ((avgB b H y : ℝ) : ℂ) * vR Y t y =
      (H : ℂ)⁻¹ * ∑ j ∈ range H, (b (y + j) : ℂ) * vR Y t y := by
    intro y
    simp only [avgB, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
    rw [div_eq_inv_mul, mul_assoc, sum_mul]
  have h2 : ∀ n : ℕ, (b n : ℂ) * ww Y H t n =
      (H : ℂ)⁻¹ * ∑ j ∈ range H, (b n : ℂ) * vR Y t ((n : ℝ) - j) := by
    intro n
    unfold ww
    rw [mul_left_comm, mul_sum]
  rw [sum_congr rfl fun y _ => h1 y, sum_congr rfl fun n _ => h2 n, ← mul_sum, ← mul_sum]
  congr 1
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun j hj => shift_sum hY (hH j hj) (fun n => (b n : ℂ)) t

/-- **Lemma 33** (few frequencies at level `Y`). -/
theorem L33 : ∃ C > 0, ∃ Y0 : ℝ, ∀ Y ≥ Y0, ∀ τ : Finset ℝ,
    (∀ t ∈ τ, Y ^ (1.03 : ℝ) ≤ |t| ∧ |t| ≤ Y ^ (1.86 : ℝ)) →
    (∀ t ∈ τ, ∀ t' ∈ τ, t ≠ t' → 1 ≤ |t - t'|) → (τ.card : ℝ) ≤ Y ^ (0.012 : ℝ) →
    ∀ H : ℕ, 1 ≤ H → (H : ℝ) ≤ Real.log Y → ∀ b : ℕ → ℝ, (∀ n, 0 ≤ b n ∧ b n ≤ 1) →
    ∑ t ∈ τ, ‖∑ y ∈ Icc 1 ⌊4 * Y⌋₊, ((gw (y / Y) * b y / y : ℝ) : ℂ) * nit y t‖ ^ 2 ≤
      C / H + C * Y ^ (-(0.003 : ℝ)) +
      C / Y * ∑ y ∈ Ioc ⌊Y / 2⌋₊ ⌊8 * Y⌋₊, (b y - (∑ j ∈ range H, b (y + j)) / H) ^ 2 := by
  obtain ⟨Cw, hCw, Y0, hw⟩ := ww_row_bound
  refine ⟨16 * Cw, by positivity, max (max Y0 1) (Real.exp 1),
    fun Y hY τ hτ hsep hcard H hH hHlog b hb => ?_⟩
  have hYY0 : Y0 ≤ Y := le_trans (le_trans (le_max_left Y0 1) (le_max_left _ _)) hY
  have hY1 : (1 : ℝ) ≤ Y := le_trans (le_trans (le_max_right Y0 1) (le_max_left _ _)) hY
  have hYe : Real.exp 1 ≤ Y := le_trans (le_max_right _ _) hY
  have hY0 : 0 < Y := by linarith
  have hlog1 : (1 : ℝ) ≤ Real.log Y := by
    rw [Real.le_log_iff_exp_le hY0]
    exact hYe
  have hHY : ∀ j ∈ range H, (j : ℝ) ≤ Y := fun j hj => by
    have h1 : (j : ℝ) + 1 ≤ H := by exact_mod_cast Nat.succ_le_of_lt (mem_range.1 hj)
    have h2 := Real.log_le_sub_one_of_pos hY0
    linarith
  have hΔ0 : ∀ K : ℕ, (0 : ℝ) ≤ Cw / ((K : ℝ) * Y) + Cw * Y ^ (-(0.003 : ℝ)) / Y := fun K =>
    add_nonneg (div_nonneg hCw.le (mul_nonneg (Nat.cast_nonneg _) hY0.le))
      (div_nonneg (mul_nonneg hCw.le (Real.rpow_nonneg hY0.le _)) hY0.le)
  have hΔ1 := hw Y hYY0 1 le_rfl (by exact_mod_cast hlog1) τ hτ hsep hcard
  have hΔ2 := hw Y hYY0 H hH hHlog τ hτ hsep hcard
  set D1 := Cw / (((1 : ℕ) : ℝ) * Y) + Cw * Y ^ (-(0.003 : ℝ)) / Y with hD1
  set D2 := Cw / ((H : ℝ) * Y) + Cw * Y ^ (-(0.003 : ℝ)) / Y with hD2
  have hD1nn : 0 ≤ D1 := hΔ0 1
  have hD2nn : 0 ≤ D2 := hΔ0 H
  -- the two duality bounds
  have hTA : ∑ r ∈ τ, ‖∑ n ∈ sS Y, ((cen b H n : ℝ) : ℂ) * ww Y 1 r n‖ ^ 2 ≤
      D1 * ∑ n ∈ sS Y, ‖((cen b H n : ℝ) : ℂ)‖ ^ 2 :=
    T12_duality ℝ (sS Y) τ (ww Y 1) (fun n => ((cen b H n : ℝ) : ℂ)) D1 hD1nn hΔ1
  have hTB : ∑ r ∈ τ, ‖∑ n ∈ sS Y, (b n : ℂ) * ww Y H r n‖ ^ 2 ≤
      D2 * ∑ n ∈ sS Y, ‖(b n : ℂ)‖ ^ 2 :=
    T12_duality ℝ (sS Y) τ (ww Y H) (fun n => (b n : ℂ)) D2 hD2nn hΔ2
  simp only [norm_ofReal_sq'] at hTA
  -- the split of the summand
  have hdiff : ∀ y : ℕ, ((b y : ℝ) : ℂ) = ((cen b H y : ℝ) : ℂ) + ((avgB b H y : ℝ) : ℂ) :=
    fun y => by simp only [cen]; push_cast; ring
  have hA_part : ∀ t : ℝ, ∑ y ∈ Icc 1 ⌊4 * Y⌋₊, ((cen b H y : ℝ) : ℂ) * vR Y t y =
      ∑ n ∈ sS Y, ((cen b H n : ℝ) : ℂ) * ww Y 1 t n := fun t =>
    (icc_sum_eq_sS hY0 _ t).trans (sum_congr rfl fun n _ => by rw [ww_one])
  have hB_part : ∀ t : ℝ, ∑ y ∈ Icc 1 ⌊4 * Y⌋₊, ((avgB b H y : ℝ) : ℂ) * vR Y t y =
      ∑ n ∈ sS Y, (b n : ℂ) * ww Y H t n := fun t => avg_part_eq hY0 hHY b t
  have hsplit : ∀ t : ℝ, ∑ y ∈ Icc 1 ⌊4 * Y⌋₊, ((gw (y / Y) * b y / y : ℝ) : ℂ) * nit y t =
      (∑ n ∈ sS Y, ((cen b H n : ℝ) : ℂ) * ww Y 1 t n) +
        ∑ n ∈ sS Y, (b n : ℂ) * ww Y H t n := by
    intro t
    rw [← hA_part t, ← hB_part t, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [summand_eq, hdiff y]
    ring
  -- `b̃` and `b - b̃` have their norms bounded
  have hNb : ∑ n ∈ sS Y, ‖(b n : ℂ)‖ ^ 2 ≤ 8 * Y := by
    have hcard : (sS Y).card ≤ ⌊8 * Y⌋₊ := by
      rw [sS, Nat.card_Ioc]
      exact Nat.sub_le _ _
    have hle : ((sS Y).card : ℝ) ≤ 8 * Y :=
      (Nat.cast_le.2 hcard).trans (Nat.floor_le (by linarith))
    calc ∑ n ∈ sS Y, ‖(b n : ℂ)‖ ^ 2 ≤ ∑ n ∈ sS Y, (1 : ℝ) := by
          refine sum_le_sum fun n _ => ?_
          rw [norm_ofReal_sq' (b n)]
          exact pow_le_one₀ (hb n).1 (hb n).2
      _ = ((sS Y).card : ℝ) := by simp
      _ ≤ 8 * Y := hle
  have hD1le : D1 ≤ 2 * Cw / Y := by
    have hE : Y ^ (-(0.003 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY1 (by norm_num)
    have h1 : Cw * Y ^ (-(0.003 : ℝ)) / Y ≤ Cw / Y :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_right hCw.le hE) hY0.le
    have h2 : Cw / (((1 : ℕ) : ℝ) * Y) = Cw / Y := by simp
    rw [hD1, h2]
    have h3 : 2 * Cw / Y = Cw / Y + Cw / Y := by ring
    linarith
  have hQn0 : 0 ≤ ∑ n ∈ sS Y, (cen b H n) ^ 2 := sum_nonneg fun n _ => sq_nonneg _
  have hfinal1 : 2 * (D1 * ∑ n ∈ sS Y, (cen b H n) ^ 2) ≤
      16 * Cw / Y * ∑ n ∈ sS Y, (cen b H n) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hD1le hQn0
    have h2 : 0 ≤ Cw / Y * ∑ n ∈ sS Y, (cen b H n) ^ 2 :=
      mul_nonneg (div_nonneg hCw.le hY0.le) hQn0
    have h5 : 16 * Cw / Y * ∑ n ∈ sS Y, (cen b H n) ^ 2 = 16 * (Cw / Y * ∑ n ∈ sS Y, (cen b H n) ^ 2) := by
      ring
    have h6 : 2 * Cw / Y * ∑ n ∈ sS Y, (cen b H n) ^ 2 = 2 * (Cw / Y * ∑ n ∈ sS Y, (cen b H n) ^ 2) := by
      ring
    rw [h5]
    linarith [mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 by norm_num)]
  have hfinal2 : 2 * (D2 * ∑ n ∈ sS Y, ‖(b n : ℂ)‖ ^ 2) ≤
      16 * Cw / H + 16 * Cw * Y ^ (-(0.003 : ℝ)) := by
    have hHne : (H : ℝ) ≠ 0 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hNb hD2nn
    have h2 : 2 * (D2 * (8 * Y)) = 16 * Cw / H + 16 * Cw * Y ^ (-(0.003 : ℝ)) := by
      rw [hD2]
      field_simp
      ring
    nlinarith
  calc ∑ t ∈ τ, ‖∑ y ∈ Icc 1 ⌊4 * Y⌋₊, ((gw (y / Y) * b y / y : ℝ) : ℂ) * nit y t‖ ^ 2
      = ∑ t ∈ τ, ‖(∑ n ∈ sS Y, ((cen b H n : ℝ) : ℂ) * ww Y 1 t n) +
          ∑ n ∈ sS Y, (b n : ℂ) * ww Y H t n‖ ^ 2 :=
        sum_congr rfl fun t _ => by rw [hsplit t]
    _ ≤ ∑ t ∈ τ, (2 * ‖∑ n ∈ sS Y, ((cen b H n : ℝ) : ℂ) * ww Y 1 t n‖ ^ 2 +
          2 * ‖∑ n ∈ sS Y, (b n : ℂ) * ww Y H t n‖ ^ 2) :=
        sum_le_sum fun t _ => norm_add_sq_le' _ _
    _ = 2 * ∑ t ∈ τ, ‖∑ n ∈ sS Y, ((cen b H n : ℝ) : ℂ) * ww Y 1 t n‖ ^ 2 +
          2 * ∑ t ∈ τ, ‖∑ n ∈ sS Y, (b n : ℂ) * ww Y H t n‖ ^ 2 := by
        rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ 2 * (D1 * ∑ n ∈ sS Y, (cen b H n) ^ 2) + 2 * (D2 * ∑ n ∈ sS Y, ‖(b n : ℂ)‖ ^ 2) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hTA (by norm_num))
          (mul_le_mul_of_nonneg_left hTB (by norm_num))
    _ ≤ 16 * Cw / Y * ∑ n ∈ sS Y, (cen b H n) ^ 2 + (16 * Cw / H + 16 * Cw * Y ^ (-(0.003 : ℝ))) :=
        add_le_add hfinal1 hfinal2
    _ = 16 * Cw / H + 16 * Cw * Y ^ (-(0.003 : ℝ)) +
          16 * Cw / Y * ∑ n ∈ sS Y, (cen b H n) ^ 2 := by ring

end E424
end

theorem OMA.solution : OMA.R_Erdos424_erdos_424_variants_exact_density_R3_H1_R1_H3_R1.H3 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨N0, hN0⟩ := E424.L31
    refine ⟨N0, fun lo hlo c ρ S hSm hSmass N hN1 hN2 => ?_⟩
    have hS : E424.BlockFam c (E424.K2 lo) ρ S :=
      ⟨fun s hs => ⟨(hSm s hs).1, (hSm s hs).2.1, (hSm s hs).2.2.1⟩,
       fun s hs => ⟨(hSm s hs).2.2.2.1, (hSm s hs).2.2.2.2.1, (hSm s hs).2.2.2.2.2⟩, hSmass⟩
    obtain ⟨Ck, hcard, hcov⟩ := hN0 lo hlo c ρ S hS N hN1 hN2
    refine ⟨Ck, hcard, fun t ht htn => hcov t ?_ htn⟩
    simp only [E424.Ubad, E424.Pv, E424.xi, E424.nit, Set.mem_ofPred_eq]
    convert ht
    all_goals congr!
  · exact E424.L33
