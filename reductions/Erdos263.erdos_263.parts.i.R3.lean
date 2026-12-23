import FormalConjectures.ErdosProblems.«263»
import Mathlib

open Filter Finset
open scoped Topology

/-! # Reduction Erdos263.erdos_263.parts.i.R3: the lcm branch

Erdős 263 (i): is `a n = 2 ^ 2 ^ n` an irrationality sequence? This file splits the problem at
`L n := lcm (b 0) … (b (n-1))` (see the full discussion at the END of this file):

* `H2` (**proved in this file** as `lcm_branch`): if `liminf L n / a n = 0` — for every `c > 0`
  there are arbitrarily large `n` with `L n ≤ c · a n` — then `∑ 1/b n` is irrational.
* `H1` (open): the same conclusion when `liminf L n / a n > 0`.
* `main : H1 → H2 → type_of% @Erdos263.erdos_263.parts.i`.

The statement of `main`, `H1` and `H2`, the whole proof of `H2` and the full credit /
provenance discussion (this is a formalisation of Erdős–Straus 1963 with its Sylvester exception
removed, not new mathematics) follow below.
-/

namespace OMA.R_Erdos263_erdos_263_parts_i_R3

open Filter Finset
open scoped Topology

/-- **H2** -- the lcm branch, LIMINF form: `liminf L n / a n = 0`, i.e. for every `c > 0` there
are arbitrarily large `n` with `lcm (b 0) … (b (n-1)) ≤ c · a n`. PROVED here (`lcm_branch`). -/
def H2 : Prop :=
  ∀ b : ℕ → ℕ, (∀ n : ℕ, 0 < b n) →
    (∀ c : ℝ, 0 < c → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
        (((Finset.range n).lcm b : ℕ) : ℝ) ≤ c * (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ)) →
    Tendsto (fun n : ℕ => (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ) / (b n : ℝ)) atTop (𝓝 1) →
      Irrational (∑' n : ℕ, (1:ℝ) / (b n : ℝ))

/-- **H1** -- the residual branch: `liminf L n / a n > 0`. (open) -/
def H1 : Prop :=
  ∀ b : ℕ → ℕ, (∀ n : ℕ, 0 < b n) →
    ¬ (∀ c : ℝ, 0 < c → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
        (((Finset.range n).lcm b : ℕ) : ℝ) ≤ c * (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ)) →
    Tendsto (fun n : ℕ => (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ) / (b n : ℝ)) atTop (𝓝 1) →
      Irrational (∑' n : ℕ, (1:ℝ) / (b n : ℝ))

theorem main : H1 → H2 → type_of% @Erdos263.erdos_263.parts.i := by
  intro h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro n; positivity
  · intro n m hnm
    exact Nat.pow_lt_pow_right (by norm_num) (Nat.pow_lt_pow_right (by norm_num) hnm)
  · rintro b ⟨hb, hratio⟩
    by_cases hL : ∀ c : ℝ, 0 < c → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
        (((Finset.range n).lcm b : ℕ) : ℝ) ≤ c * (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ)
    · exact h2 b hb hL hratio
    · exact h1 b hb hL hratio

end OMA.R_Erdos263_erdos_263_parts_i_R3

namespace Erdos263P1Lcm

/- ### Elementary facts about `2 ^ (2 ^ n)` -/

lemma a_pos (n : ℕ) : 0 < 2 ^ (2 ^ n) := by
  positivity

lemma a_succ (n : ℕ) : 2 ^ (2 ^ (n + 1)) = 2 ^ (2 ^ n) * 2 ^ (2 ^ n) := by
  have h : 2 ^ (n + 1) = 2 ^ n * 2 := by ring
  rw [h, pow_mul, pow_two]

lemma pow_two_le_a (n : ℕ) : 2 ^ n ≤ 2 ^ (2 ^ n) :=
  pow_le_pow_right₀ (by norm_num) (le_of_lt Nat.lt_two_pow_self)

/- ### (A1) Every `b k` with `k < n` divides the `n`-th lcm -/

/-- **(A1) `b_dvd_L`**: `∀ k < n, b k ∣ lcm (b 0) … (b (n-1))`. -/
theorem b_dvd_L {b : ℕ → ℕ} {k n : ℕ} (hkn : k < n) :
    b k ∣ (Finset.range n).lcm b :=
  Finset.dvd_lcm (Finset.mem_range.mpr hkn)

/- ### (A4) Splitting the tail -/

lemma summable_shift {b : ℕ → ℕ} (hs : Summable fun n : ℕ => (1 : ℝ) / (b n : ℝ)) (n : ℕ) :
    Summable fun k : ℕ => (1 : ℝ) / (b (n + k) : ℝ) :=
  hs.comp_injective (add_right_injective n)

/-- **(A4) `tail_eq`**: `T n = 1/b n + T (n+1)`, i.e.
`∑' k, 1/b (n+k) = 1/b n + ∑' k, 1/b (n+1+k)`. -/
theorem tail_eq {b : ℕ → ℕ} (hs : Summable fun n : ℕ => (1 : ℝ) / (b n : ℝ)) (n : ℕ) :
    (∑' k : ℕ, (1 : ℝ) / (b (n + k) : ℝ))
      = (1 : ℝ) / (b n : ℝ) + ∑' k : ℕ, (1 : ℝ) / (b ((n + 1) + k) : ℝ) := by
  have h := summable_shift hs n
  have hstep := h.tsum_eq_zero_add
  rw [hstep]
  simp only [Nat.add_zero]
  congr 1
  exact tsum_congr (fun k => by
    show (1 : ℝ) / (b (n + (k + 1)) : ℝ) = (1 : ℝ) / (b ((n + 1) + k) : ℝ)
    rw [show n + (k + 1) = (n + 1) + k by omega])

/- ### (A2) Summability of `1 / b n` -/

/-- Termwise comparison of `1 / a n = 1 / 2^(2^n)` with the geometric `(1/2)^n`. -/
lemma one_div_a_le_geom (n : ℕ) : (1 : ℝ) / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) ≤ (1 / 2 : ℝ) ^ n := by
  have hcast : (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) = (2 : ℝ) ^ (2 ^ n) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hle : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (2 ^ n) :=
    pow_le_pow_right₀ (by norm_num) (le_of_lt Nat.lt_two_pow_self)
  calc (1 : ℝ) / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) = (1 : ℝ) / (2 : ℝ) ^ (2 ^ n) := by rw [hcast]
    _ = (1 / 2 : ℝ) ^ (2 ^ n) := by rw [one_div_pow]
    _ ≤ (1 / 2 : ℝ) ^ n := by
        rw [show (1 / 2 : ℝ) ^ (2 ^ n) = (1 : ℝ) / (2 : ℝ) ^ (2 ^ n) by rw [one_div_pow],
          show (1 / 2 : ℝ) ^ n = (1 : ℝ) / (2 : ℝ) ^ n by rw [one_div_pow]]
        exact one_div_le_one_div_of_le h2n hle

/-- `∑ 1/a n` converges. -/
theorem summable_one_div_a : Summable fun n : ℕ => (1 : ℝ) / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) :=
  Summable.of_nonneg_of_le (fun n => by positivity) (fun n => one_div_a_le_geom n)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

/-- **(A2) `summable_inv_b`**: `a n / b n → 1` implies `∑ 1/b n` converges
(stated in the real form `b n / a n → 1`). -/
theorem summable_inv_b {b : ℕ → ℕ} (hb : ∀ n, 0 < b n)
    (h : Tendsto (fun n => (b n : ℝ) / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ)) atTop (𝓝 1)) :
    Summable fun n : ℕ => (1 : ℝ) / (b n : ℝ) := by
  have hapos : ∀ n, (0 : ℝ) < (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) := fun n => by
    exact_mod_cast a_pos n
  have hev : ∀ᶠ n in atTop, (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) ≤ 2 * (b n : ℝ) := by
    have hhalf : ∀ᶠ n in atTop,
        (1 : ℝ) / 2 < (b n : ℝ) / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) :=
      h.eventually (eventually_gt_nhds (show (1 : ℝ) / 2 < 1 by norm_num))
    filter_upwards [hhalf] with n hn
    have hlt : (1 : ℝ) / 2 * (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) < (b n : ℝ) :=
      (lt_div_iff₀ (hapos n)).mp hn
    linarith
  have hbound : ∀ᶠ n in atTop,
      ‖(1 : ℝ) / (b n : ℝ)‖ ≤ 2 * ((1 : ℝ) / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ)) := by
    filter_upwards [hev] with n hn
    have hbpos : (0 : ℝ) < (b n : ℝ) := by exact_mod_cast hb n
    have hle : (1 : ℝ) / (b n : ℝ) ≤ 2 * ((1 : ℝ) / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ)) := by
      have h2 : (1 : ℝ) / (b n : ℝ) ≤ 2 / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hbpos (hapos n)]
        linarith
      calc (1 : ℝ) / (b n : ℝ) ≤ 2 / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) := h2
        _ = 2 * ((1 : ℝ) / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ)) := by ring
    rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine Summable.of_norm_bounded_eventually (summable_one_div_a.mul_left 2) ?_
  rw [Nat.cofinite_eq_atTop]
  exact hbound

/- ### (A3) The tail bound `T n ≤ 2 / b n` -/

/-- One step of the geometric decay of the reciprocal sequence, under doubling of `b`. -/
lemma one_div_le_half {b : ℕ → ℕ} (hb : ∀ n, 0 < b n) {n : ℕ}
    (hd : 2 * b n ≤ b (n + 1)) :
    (1 : ℝ) / (b (n + 1) : ℝ) ≤ (1 / 2) * ((1 : ℝ) / (b n : ℝ)) := by
  have hbpos : (0 : ℝ) < (b n : ℝ) := by exact_mod_cast hb n
  have h1 : (2 : ℝ) * (b n : ℝ) ≤ (b (n + 1) : ℝ) := by exact_mod_cast hd
  have h2 : (0 : ℝ) < (2 : ℝ) * (b n : ℝ) := by positivity
  calc (1 : ℝ) / (b (n + 1) : ℝ) ≤ 1 / ((2 : ℝ) * (b n : ℝ)) :=
        one_div_le_one_div_of_le h2 h1
    _ = (1 / 2) * ((1 : ℝ) / (b n : ℝ)) := by field_simp

/-- **(A3a) `tail_bound_of_growth`**: if `b` at least doubles from some `N` on, the tail
from `n ≥ N` is at most `2 / b n`. -/
theorem tail_bound_of_growth {b : ℕ → ℕ} (hb : ∀ n, 0 < b n)
    (hs : Summable fun n : ℕ => (1 : ℝ) / (b n : ℝ)) (N : ℕ)
    (hdbl : ∀ m, N ≤ m → 2 * b m ≤ b (m + 1)) {n : ℕ} (hn : N ≤ n) :
    (∑' k : ℕ, (1 : ℝ) / (b (n + k) : ℝ)) ≤ 2 / (b n : ℝ) := by
  have hpow : ∀ k : ℕ,
      (1 : ℝ) / (b (n + k) : ℝ) ≤ ((1 : ℝ) / (b n : ℝ)) * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hle_n : N ≤ n + k := le_trans hn (Nat.le_add_right n k)
      have hstep : (1 : ℝ) / (b (n + (k + 1)) : ℝ)
          ≤ (1 / 2) * ((1 : ℝ) / (b (n + k) : ℝ)) :=
        one_div_le_half hb (hdbl (n + k) hle_n)
      have hmono : (1 / 2) * ((1 : ℝ) / (b (n + k) : ℝ))
          ≤ (1 / 2) * (((1 : ℝ) / (b n : ℝ)) * (1 / 2 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      calc (1 : ℝ) / (b (n + (k + 1)) : ℝ)
          ≤ (1 / 2) * ((1 : ℝ) / (b (n + k) : ℝ)) := hstep
        _ ≤ (1 / 2) * (((1 : ℝ) / (b n : ℝ)) * (1 / 2 : ℝ) ^ k) := hmono
        _ = ((1 : ℝ) / (b n : ℝ)) * (1 / 2 : ℝ) ^ (k + 1) := by ring
  have hsum_l : Summable fun k : ℕ => (1 : ℝ) / (b (n + k) : ℝ) := summable_shift hs n
  have hsum_r : Summable fun k : ℕ => ((1 : ℝ) / (b n : ℝ)) * (1 / 2 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hle := Summable.tsum_le_tsum hpow hsum_l hsum_r
  have hgeom : (∑' k : ℕ, ((1 : ℝ) / (b n : ℝ)) * (1 / 2 : ℝ) ^ k)
      = 2 * ((1 : ℝ) / (b n : ℝ)) := by
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1),
      mul_comm]
    norm_num
  rw [hgeom] at hle
  rw [div_eq_mul_one_div]
  exact hle

/-- **(A3b) `eventually_double`**: `b n / a n → 1` makes `b` at least double eventually. -/
theorem eventually_double {b : ℕ → ℕ} (_hb : ∀ n, 0 < b n)
    (h : Tendsto (fun n => (b n : ℝ) / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ)) atTop (𝓝 1)) :
    ∀ᶠ n in atTop, 2 * b n ≤ b (n + 1) := by
  have hP : ∀ᶠ n in atTop, (1 : ℝ) / 2 * (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) < (b n : ℝ) := by
    have hhalf : ∀ᶠ n in atTop,
        (1 : ℝ) / 2 < (b n : ℝ) / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) :=
      h.eventually (eventually_gt_nhds (show (1 : ℝ) / 2 < 1 by norm_num))
    filter_upwards [hhalf] with n hn
    have hapos : (0 : ℝ) < (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) := by exact_mod_cast a_pos n
    exact (lt_div_iff₀ hapos).mp hn
  have hQ : ∀ᶠ n in atTop, (b n : ℝ) < 2 * (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) := by
    have hlt : ∀ᶠ n in atTop,
        (b n : ℝ) / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) < 2 :=
      h.eventually (eventually_lt_nhds (show (1 : ℝ) < 2 by norm_num))
    filter_upwards [hlt] with n hn
    have hapos : (0 : ℝ) < (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) := by exact_mod_cast a_pos n
    exact (div_lt_iff₀ hapos).mp hn
  have hA : ∀ᶠ n in atTop, (8 : ℝ) ≤ (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) := by
    refine eventually_atTop.2 ⟨3, fun n hn => ?_⟩
    have h1 : (2 : ℕ) ^ 3 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    have h2 : 2 ^ n ≤ 2 ^ (2 ^ n) := pow_two_le_a n
    have h3 : (8 : ℕ) ≤ 2 ^ (2 ^ n) := by
      have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
      rw [h8]
      exact le_trans h1 h2
    exact_mod_cast h3
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 hP
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 hQ
  obtain ⟨N3, hN3⟩ := eventually_atTop.1 hA
  refine eventually_atTop.2 ⟨max (max N1 N2) N3, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left N1 N2) (le_max_left _ N3)) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right N1 N2) (le_max_left _ N3)) hn
  have hn3 : N3 ≤ n := le_trans (le_max_right _ N3) hn
  have hcast : (((2 : ℕ) ^ (2 ^ (n + 1)) : ℕ) : ℝ)
      = (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) * (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) := by
    rw [a_succ]
    push_cast
    ring
  have h1 : (1 : ℝ) / 2 * (((2 : ℕ) ^ (2 ^ (n + 1)) : ℕ) : ℝ) < (b (n + 1) : ℝ) :=
    hN1 (n + 1) (by omega)
  rw [hcast] at h1
  have h2 : (b n : ℝ) < 2 * (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) := hN2 n hn2
  have h3 : (8 : ℝ) ≤ (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) := hN3 n hn3
  have hapos : (0 : ℝ) < (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) := by exact_mod_cast a_pos n
  have h4 : (2 : ℝ) * (b n : ℝ) < (b (n + 1) : ℝ) := by nlinarith
  have h5 : ((2 * b n : ℕ) : ℝ) < ((b (n + 1) : ℕ) : ℝ) := by
    push_cast
    linarith
  exact (Nat.cast_lt.mp h5).le

/-- **(A3) `tail_bound`**: `T n ≤ 2 / b n` for all sufficiently large `n`. -/
theorem tail_bound {b : ℕ → ℕ} (hb : ∀ n, 0 < b n)
    (hs : Summable fun n : ℕ => (1 : ℝ) / (b n : ℝ))
    (h : Tendsto (fun n => (b n : ℝ) / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ)) atTop (𝓝 1)) :
    ∀ᶠ n in atTop, (∑' k : ℕ, (1 : ℝ) / (b (n + k) : ℝ)) ≤ 2 / (b n : ℝ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_double hb h)
  exact eventually_atTop.2 ⟨N, fun n hn => tail_bound_of_growth hb hs N hN hn⟩

/- ### (A5) Transport of `L n / a n → 0` to `L n / b n → 0` -/

/-- **(A5) `lcm_ratio_zero`**: `L n / a n → 0` and `b n / a n → 1` give `L n / b n → 0`,
where `L n = lcm (b 0) … (b (n-1)) = (Finset.range n).lcm b`. -/
theorem lcm_ratio_zero {b : ℕ → ℕ} (hb : ∀ n, 0 < b n)
    (hLa : Tendsto (fun n => (((Finset.range n).lcm b : ℕ) : ℝ) / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ))
      atTop (𝓝 0))
    (h : Tendsto (fun n => (b n : ℝ) / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun n => (((Finset.range n).lcm b : ℕ) : ℝ) / (b n : ℝ)) atTop (𝓝 0) := by
  have ha : ∀ n, (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ) ≠ 0 := fun n => by
    have := a_pos n
    positivity
  have hb' : ∀ n, (b n : ℝ) ≠ 0 := fun n => by
    have := hb n
    positivity
  have hfun : (fun n => (((Finset.range n).lcm b : ℕ) : ℝ) / (b n : ℝ))
      = fun n => ((((Finset.range n).lcm b : ℕ) : ℝ) / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ))
          / ((b n : ℝ) / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ)) := by
    funext n
    have h1 := ha n
    have h2 := hb' n
    field_simp
  rw [hfun]
  have hdiv := hLa.div h (by norm_num : (1 : ℝ) ≠ 0)
  simpa [Pi.div_def] using hdiv

/-- Alias for `lcm_ratio_zero`. -/
theorem ratio_zero {b : ℕ → ℕ} (hb : ∀ n, 0 < b n)
    (hLa : Tendsto (fun n => (((Finset.range n).lcm b : ℕ) : ℝ) / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ))
      atTop (𝓝 0))
    (h : Tendsto (fun n => (b n : ℝ) / (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun n => (((Finset.range n).lcm b : ℕ) : ℝ) / (b n : ℝ)) atTop (𝓝 0) :=
  lcm_ratio_zero hb hLa h

end Erdos263P1Lcm

/-
Integrality half of the lcm branch for Erdős 263 (i), in **def-free** form.

Every statement is generic in `L : ℕ → ℕ` (the running lcm) and `T : ℕ → ℝ` (the tail), so
this text can be pasted into a file whose only `def`s are the problem statements, and
instantiated with `L := fun n => (Finset.range n).lcm b`,
`T := fun n => ∑' k, (1:ℝ)/(b (n + k) : ℝ)`.

Hypotheses used:
* `hdvd : ∀ k n, k < n → b k ∣ L n`   (all that the integrality argument needs from `L`),
* `hLpos : ∀ n, 0 < L n`,
* `hT : ∀ n, T n = (1:ℝ)/(b n) + T (n+1)`,
* `hS : T 0 = (p:ℝ)/(q:ℝ)` with `p : ℤ`, `q : ℕ`, `0 < q`.

Results: `lcm_div`, `L_div_dvd`, `L_mul_inv_eq`, `partial_sum_int`, `tail_telescope`,
`T_eq_tail`, `y_eq`, `y_int`, `y_pos`, `y_tendsto_zero`, `int_tendsto_zero`,
`y_eventually_zero`.
-/

open Filter
open scoped Topology

namespace Erdos263Integrality

variable {b : ℕ → ℕ} {L : ℕ → ℕ} {T : ℕ → ℝ}

/-- **(B1)** If `L` is the running lcm of the `b k`, every earlier `b k` divides `L n`.
(Consequence of the lcm recursion; the final assembly uses the divisibility form `hdvd`
directly, obtained from `Finset.dvd_lcm`.) -/
theorem lcm_div (hLs : ∀ n, L (n + 1) = Nat.lcm (L n) (b n)) {k n : ℕ} (hkn : k < n) :
    b k ∣ L n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [hLs]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkn with h | rfl
    · exact dvd_trans (ih h) (Nat.dvd_lcm_left _ _)
    · exact Nat.dvd_lcm_right _ _

/-- `b n` is nonzero as a real. -/
theorem b_ne_R (hb : ∀ n, 0 < b n) (n : ℕ) : (b n : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hb n))

/-- **(B2, ℕ form)** `L n / b k` really divides `L n`. -/
theorem L_div_dvd (hdvd : ∀ k n, k < n → b k ∣ L n) {k n : ℕ} (hkn : k < n) :
    (L n / b k) * b k = L n :=
  Nat.div_mul_cancel (hdvd k n hkn)

/-- **(B2, ℝ form)** `(L n) * (1 / b k) = (L n / b k : ℕ)`. -/
theorem L_mul_inv_eq (hb : ∀ n, 0 < b n) (hdvd : ∀ k n, k < n → b k ∣ L n)
    {k n : ℕ} (hkn : k < n) :
    (L n : ℝ) * (1 / (b k : ℝ)) = ((L n / b k : ℕ) : ℝ) := by
  rw [mul_one_div, Nat.cast_div (hdvd k n hkn) (b_ne_R hb k)]

/-- **(B3)** `L n` times the partial sum of the first `n` reciprocals is an integer
(explicit witness `∑ k ∈ range n, L n / b k`). -/
theorem partial_sum_int (hb : ∀ n, 0 < b n) (hdvd : ∀ k n, k < n → b k ∣ L n) (n : ℕ) :
    ∃ m : ℤ, (L n : ℝ) * (∑ k ∈ Finset.range n, (1 : ℝ) / (b k : ℝ)) = ((m : ℤ) : ℝ) := by
  have hmain : (L n : ℝ) * (∑ k ∈ Finset.range n, (1 : ℝ) / (b k : ℝ))
      = ((∑ k ∈ Finset.range n, L n / b k : ℕ) : ℝ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun k hk => L_mul_inv_eq hb hdvd (Finset.mem_range.mp hk))
  refine ⟨((∑ k ∈ Finset.range n, L n / b k : ℕ) : ℤ), ?_⟩
  rw [Int.cast_natCast]
  exact hmain

/-- Telescoping: the recurrence alone gives `T 0 = (partial sum) + T n` (no summability
needed, this is a finite induction). -/
theorem tail_telescope (hT : ∀ n, T n = (1 : ℝ) / (b n) + T (n + 1)) (n : ℕ) :
    T 0 = (∑ k ∈ Finset.range n, (1 : ℝ) / (b k : ℝ)) + T n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, hT n, Finset.sum_range_succ]
    ring

/-- If the total value is `p/q`, then `T n` is `p/q` minus the partial sum. -/
theorem T_eq_tail (hT : ∀ n, T n = (1 : ℝ) / (b n) + T (n + 1)) {p : ℤ} {q : ℕ}
    (hS : T 0 = (p : ℝ) / (q : ℝ)) (n : ℕ) :
    T n = (p : ℝ) / (q : ℝ) - ∑ k ∈ Finset.range n, (1 : ℝ) / (b k : ℝ) := by
  have h := tail_telescope hT n
  rw [hS] at h
  linarith

/-- **(B4, algebraic form)** `y n = q * L n * T n` written as `p*L n` minus an
integer-shaped correction. -/
theorem y_eq (hT : ∀ n, T n = (1 : ℝ) / (b n) + T (n + 1)) {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hS : T 0 = (p : ℝ) / (q : ℝ)) (n : ℕ) :
    (q : ℝ) * (L n : ℝ) * T n
      = (p : ℝ) * (L n : ℝ)
        - (q : ℝ) * (L n : ℝ) * (∑ k ∈ Finset.range n, (1 : ℝ) / (b k : ℝ)) := by
  have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hq)
  rw [T_eq_tail hT hS n]
  field_simp

/-- **(B4)** `y n = q * L n * T n` is an integer. Explicit witness:
`p * (L n : ℤ) - q * ∑ k ∈ range n, (L n / b k)`. -/
theorem y_int (hb : ∀ n, 0 < b n) (hdvd : ∀ k n, k < n → b k ∣ L n)
    (hT : ∀ n, T n = (1 : ℝ) / (b n) + T (n + 1)) {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hS : T 0 = (p : ℝ) / (q : ℝ)) (n : ℕ) :
    ∃ z : ℤ, (q : ℝ) * (L n : ℝ) * T n = ((z : ℤ) : ℝ) := by
  obtain ⟨m, hm⟩ := partial_sum_int hb hdvd n
  refine ⟨p * (L n : ℤ) - (q : ℤ) * m, ?_⟩
  rw [y_eq hT hq hS n]
  have hmq : (q : ℝ) * (L n : ℝ) * (∑ k ∈ Finset.range n, (1 : ℝ) / (b k : ℝ))
      = (q : ℝ) * ((m : ℤ) : ℝ) := by
    rw [mul_assoc, hm]
  rw [hmq]
  push_cast
  ring

/-- **(B5)** `y n` is positive whenever `T n` is. -/
theorem y_pos (hLpos : ∀ n, 0 < L n) {q : ℕ} (hq : 0 < q) (n : ℕ) (hTn : 0 < T n) :
    0 < (q : ℝ) * (L n : ℝ) * T n := by
  have h1 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have h2 : (0 : ℝ) < (L n : ℝ) := by
    have := hLpos n
    exact_mod_cast this
  positivity

/-- **(B6)** If `L n / b n → 0` and eventually `T n ≤ 2 / b n` and `0 ≤ T n`, then
`y n = q * L n * T n → 0`. -/
theorem y_tendsto_zero (hb : ∀ n, 0 < b n) {q : ℕ}
    (hx : Tendsto (fun n => (L n : ℝ) / (b n : ℝ)) atTop (𝓝 0))
    (hTle : ∀ᶠ n in atTop, T n ≤ 2 / (b n : ℝ))
    (hTnn : ∀ᶠ n in atTop, 0 ≤ T n) :
    Tendsto (fun n => (q : ℝ) * (L n : ℝ) * T n) atTop (𝓝 0) := by
  have hg : Tendsto (fun n => (q : ℝ) * (L n : ℝ) * (2 / (b n : ℝ))) atTop (𝓝 0) := by
    have hfun : (fun n => (q : ℝ) * (L n : ℝ) * (2 / (b n : ℝ)))
        = fun n => (2 * (q : ℝ)) * ((L n : ℝ) / (b n : ℝ)) := by
      funext n
      have hbne : (b n : ℝ) ≠ 0 := b_ne_R hb n
      field_simp
    rw [hfun]
    simpa using hx.const_mul (2 * (q : ℝ))
  refine squeeze_zero' ?_ ?_ hg
  · filter_upwards [hTnn] with n hn
    exact mul_nonneg (by positivity) hn
  · filter_upwards [hTle] with n hn
    exact mul_le_mul_of_nonneg_left hn (by positivity)

/-- **(B7)** An integer-valued sequence tending to `0` is eventually `0`. -/
theorem int_tendsto_zero (z : ℕ → ℤ) (h : Tendsto (fun n => ((z n : ℤ) : ℝ)) atTop (𝓝 0)) :
    ∃ N, ∀ n ≥ N, z n = 0 := by
  rw [Metric.tendsto_atTop] at h
  obtain ⟨N, hN⟩ := h 1 one_pos
  refine ⟨N, fun n hn => ?_⟩
  have h1 : |((z n : ℤ) : ℝ)| < 1 := by
    have := hN n hn
    simpa [Real.dist_eq] using this
  have h2 : |z n| < (1 : ℤ) := by exact_mod_cast h1
  exact Int.abs_lt_one_iff.mp h2

/-- **Composition of (B4)+(B6)+(B7)**: `y` is eventually `0`. -/
theorem y_eventually_zero {q : ℕ} (Z : ℕ → ℤ)
    (hZ : ∀ n, (q : ℝ) * (L n : ℝ) * T n = ((Z n : ℤ) : ℝ))
    (htend : Tendsto (fun n => (q : ℝ) * (L n : ℝ) * T n) atTop (𝓝 0)) :
    ∃ N, ∀ n ≥ N, (q : ℝ) * (L n : ℝ) * T n = 0 := by
  have hfun : (fun n => ((Z n : ℤ) : ℝ)) = fun n => (q : ℝ) * (L n : ℝ) * T n := by
    funext n
    exact (hZ n).symm
  have h : Tendsto (fun n => ((Z n : ℤ) : ℝ)) atTop (𝓝 0) := by
    rw [hfun]
    exact htend
  obtain ⟨N, hN⟩ := int_tendsto_zero Z h
  refine ⟨N, fun n hn => ?_⟩
  rw [hZ n, hN n hn]
  norm_num

end Erdos263Integrality

namespace OMA.R_Erdos263_erdos_263_parts_i_R3

open Filter Finset
open scoped Topology

theorem lcm_core {b : ℕ → ℕ} (hb : ∀ n : ℕ, 0 < b n)
    (hlim : ∀ c : ℝ, 0 < c → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
        (((Finset.range n).lcm b : ℕ) : ℝ) ≤ c * (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ))
    (hrat : Tendsto (fun n : ℕ => (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ) / (b n : ℝ)) atTop (𝓝 1))
    (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hS : (∑' n : ℕ, (1:ℝ) / (b n : ℝ)) = (p : ℝ) / (q : ℝ)) : False := by
  classical
  have hrat' : Tendsto (fun n : ℕ => (b n : ℝ) / (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h := hrat.inv₀ (by norm_num : (1:ℝ) ≠ 0)
    simpa [Pi.inv_def, inv_div] using h
  have hsum : Summable (fun n : ℕ => (1:ℝ) / (b n : ℝ)) :=
    Erdos263P1Lcm.summable_inv_b hb hrat'
  set L : ℕ → ℕ := fun n => (Finset.range n).lcm b with hL
  set T : ℕ → ℝ := fun n => ∑' k : ℕ, (1:ℝ) / (b (n + k) : ℝ) with hTdef
  have hdvd : ∀ k n : ℕ, k < n → b k ∣ L n := fun k n hkn => Erdos263P1Lcm.b_dvd_L hkn
  have hLpos : ∀ n : ℕ, 0 < L n := by
    intro n
    exact Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun x _ => (hb x).ne'))
  have hTrec : ∀ n : ℕ, T n = (1:ℝ) / (b n) + T (n + 1) := by
    intro n
    have h := Erdos263P1Lcm.tail_eq hsum n
    simpa [T, Nat.add_assoc] using h
  have hTpos : ∀ n : ℕ, 0 < T n := by
    intro n
    have hs : Summable (fun k : ℕ => (1:ℝ) / (b (n + k) : ℝ)) := by
      have h := (summable_nat_add_iff n).mpr hsum
      simpa [Nat.add_comm] using h
    refine hs.tsum_pos (fun k => by positivity) 0 ?_
    simp only [Nat.add_zero]
    exact div_pos one_pos (by exact_mod_cast hb n)
  -- eventual inputs: tail bound for `b`, and the ratio bound a n / b n ≤ 2
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (Erdos263P1Lcm.tail_bound hb hsum hrat')
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    (hrat.eventually (eventually_lt_nhds (show (1:ℝ) < 2 by norm_num)))
  set n₀ := max N₁ N₂ with hn₀
  -- the witness index: large, with a very small lcm
  obtain ⟨n, hn0, hnL⟩ := hlim (1 / (16 * (q:ℝ))) (by positivity) n₀
  have hTle : T n ≤ 2 / (b n : ℝ) := hN₁ n (le_trans (le_max_left _ _) hn0)
  have hratio : (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ) / (b n : ℝ) < 2 := hN₂ n (le_trans (le_max_right _ _) hn0)
  -- integrality at that single index
  have hS0 : T 0 = (p : ℝ) / (q : ℝ) := by
    have h0 : T 0 = ∑' k : ℕ, (1:ℝ) / (b k : ℝ) := by simp [T]
    rw [h0, hS]
  obtain ⟨z, hz⟩ := Erdos263Integrality.y_int (L := L) (T := T) hb hdvd hTrec hq hS0 n
  have hypos : 0 < (q : ℝ) * (L n : ℝ) * T n :=
    Erdos263Integrality.y_pos (L := L) hLpos hq n (hTpos n)
  have hqpos : (0:ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hLposR : (0:ℝ) < (L n : ℝ) := by have := hLpos n; positivity
  have hbn : (0:ℝ) < (b n : ℝ) := by have := hb n; positivity
  -- y = q·L·T ≤ 2q·(L/b) = 2q·(L/a)·(a/b) ≤ 2q·(1/(16q))·2 = 1/4
  have hstep : (q : ℝ) * (L n : ℝ) * (2 / (b n : ℝ))
      = 2 * (q:ℝ) * (((L n : ℝ) / (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ))
          * ((((2:ℕ) ^ 2 ^ n : ℕ) : ℝ) / (b n : ℝ))) := by
    have h1 : (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hybound : (q : ℝ) * (L n : ℝ) * T n ≤ (q : ℝ) * (L n : ℝ) * (2 / (b n : ℝ)) :=
    mul_le_mul_of_nonneg_left hTle (by positivity)
  have hprod : ((L n : ℝ) / (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ))
      * ((((2:ℕ) ^ 2 ^ n : ℕ) : ℝ) / (b n : ℝ)) < (1 / (16 * (q:ℝ))) * 2 := by
    have hnL' : ((L n : ℝ) / (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ)) ≤ 1 / (16 * (q:ℝ)) := by
      rw [div_le_iff₀ (by positivity)]
      simpa only [hL] using hnL
    calc ((L n : ℝ) / (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ))
          * ((((2:ℕ) ^ 2 ^ n : ℕ) : ℝ) / (b n : ℝ))
        ≤ (1 / (16 * (q:ℝ))) * ((((2:ℕ) ^ 2 ^ n : ℕ) : ℝ) / (b n : ℝ)) :=
          mul_le_mul_of_nonneg_right hnL' (le_of_lt (by positivity))
      _ < (1 / (16 * (q:ℝ))) * 2 := mul_lt_mul_of_pos_left hratio (by positivity)
  have hfinal : 2 * (q:ℝ) * ((1 / (16 * (q:ℝ))) * 2) = 1/4 := by field_simp; ring
  have hy1 : (q : ℝ) * (L n : ℝ) * T n < 1 := by
    rw [hstep] at hybound
    have h2q : (0:ℝ) < 2 * (q:ℝ) := by positivity
    have hmono : 2 * (q:ℝ) * (((L n : ℝ) / (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ))
        * ((((2:ℕ) ^ 2 ^ n : ℕ) : ℝ) / (b n : ℝ))) < 2 * (q:ℝ) * ((1 / (16 * (q:ℝ))) * 2) :=
      mul_lt_mul_of_pos_left hprod h2q
    linarith
  have hzpos : (0:ℝ) < (z : ℝ) := by rw [← hz]; exact hypos
  have hzlt : (z : ℝ) < 1 := by rw [← hz]; exact hy1
  have hz1 : (1:ℤ) ≤ z := by exact_mod_cast hzpos
  have hzlt1 : z < 1 := by exact_mod_cast hzlt
  omega

theorem lcm_branch : H2 := by
  intro b hb hlim hrat
  rw [Irrational]
  rintro ⟨r, hr⟩
  have hq : 0 < r.den := r.pos
  have hcast : ((r.num : ℝ) / (r.den : ℝ)) = (r : ℝ) := by
    have h : ((r.num : ℚ) / (r.den : ℚ)) = r := Rat.num_div_den r
    have := congrArg (fun q : ℚ => (q : ℝ)) h
    push_cast at this ⊢
    exact this
  refine lcm_core hb hlim hrat r.num r.den hq ?_
  rw [← hr, ← hcast]

end OMA.R_Erdos263_erdos_263_parts_i_R3

/-  ============================ DISCUSSION AND CREDIT ============================
 # Reduction Erdos263.erdos_263.parts.i.R3: the lcm branch

Erdős Problem 263 (i): is `a n = 2 ^ 2 ^ n` an irrationality sequence, i.e. for every
positive integer sequence `b` with `a n / b n → 1` is `∑ 1/b n` irrational?

This file splits the problem at the size of the LEAST COMMON MULTIPLE
`L n = lcm (b 0) … (b (n-1))` rather than at the ratio product `∏ (b k / a k)` used by the
earlier reduction R2 (`reductions/Erdos263.erdos_263.parts.i.R2.lean`):

* `H2` (**proved in this file**, `lcm_branch`): if `liminf L n / a n = 0` -- for every `c > 0`
  there are arbitrarily large `n` with `L n ≤ c · a n` -- then `∑ 1/b n` is irrational. (The
  limit hypothesis `L n / a n → 0` is strictly stronger, so the liminf form covers more `b`.)
* `H1` (open): the same conclusion when `liminf L n / a n > 0`.

The two splits are INCOMPARABLE: neither proved branch contains the other. `b n = a n` lies in
both (`L n / a n -> 0` and ratio product `= 1`); `b n = a n + 1` lies only in R2's;
the witness below lies only in `H2` of this file:

* `b n = a n + 1` is the Fermat sequence and `L n = a n - 1` exactly, so `L n / a n → 1`:
  it is *not* in `H2`; R2 covers it.
* `b n = a n + 2 ^ (2 ^ n - max 1 ⌊log2 (n+1)⌋)` has `a n < b n ≤ 2 * a n` for every `n` and
  ratio product `∏_{k<n} (b k / a k) = 3/2, 9/4, 27/8, 135/32, 675/128, 3375/512, …`
  unbounded (every factor `b k / a k` exceeds `1` and tends to `1`), so it lies in R2's
  OPEN branch `H1`, while the COMPUTED values of `L n / a n` for `n = 0..11` are
  1/2, 3/4, 3/8, 3/32, 15/1024, 5.7e-5, 8.7e-10, 2.0e-19, 1.7e-38, 4.9e-77, 4.2e-154,
  3.1e-308 (the first five are exact; recomputed in exact rationals) — a super-exponential
  decay, so this family is expected to satisfy
  `L n / a n → 0` and then `H2` proves it. We do not prove that limit here; the point of the
  example is only that the ratio product can be unbounded while `L n / a n` is tiny, i.e. the
  two proved branches are incomparable. So `H2` reaches instances of the open case that R2's
  bounded-product branch does NOT reach, and this is not a reproof of R2's branch; it is not a
  new theorem either (see the credit paragraph below).

Proof of `lcm_branch` (elementary, ~5 steps; the integrality mechanism is the classical
Erdős–Straus denominator rigidity, Erdős–Straus, On the Irrationality of Certain Ahmes
Series, J. Indian Math. Soc. 27 (1963) 129-133):

1. `∑ 1/b n` converges, because `a n ≤ 2 b n` eventually and `∑ 1/a n` does.
2. `T n = ∑_{k ≥ n} 1 / b (n+k)` is the tail; `T n = 1/b n + T (n+1)`, and from
   `2 * b n ≤ b (n+1)` eventually (proved in the file) one gets the tail bound
   `T n ≤ 2 / b n` for large `n`.
3. Suppose `∑ 1/b n = p/q` with `0 < q`. Since every `b k` (`k < n`) divides `L n`,
   `q · L n · T n = p L n - q ∑_{k<n} (L n / b k)` is an INTEGER `z n`, and `T n > 0` gives `z n ≥ 1`.
4. Take a large `n` with `L n ≤ a n / (16 q)` (the liminf hypothesis) and `a n / b n ≤ 2`
   (from `a n / b n → 1`); then `z n = q L n T n ≤ 2 q (L n / a n)(a n / b n) ≤ 1/4`.
5. So the integer `z n` satisfies `0 < z n < 1`: impossible. Only ONE index is used; there is
   no limiting or discreteness argument.

Hence `∑ 1/b n` is irrational, so `H2`.

CREDIT AND STATUS OF THE MATHEMATICS. Provers: swarm run 20261130-143230-qpym, lead
sw-9zq.6.2 with sw-9zq.6.2.1 (summability, tail bound, lcm/bn), sw-9zq.6.2.2 (integrality
lattice), sw-9zq.6.2.3 / sw-9zq.6.5 (assembly, elementary facts), sw-9zq.6.2.5 (Mathlib API).
This is a FORMALISATION OF PUBLISHED MATHEMATICS, not a new theorem: the lcm modulus and the
denominator-rigidity mechanism are the Erdős–Straus Sylvester-rigidity criterion --
P. Erdős, E. G. Straus, "On the irrationality of certain Ahmes series", J. Indian Math.
Soc. (N.S.) 27 (1963) 129-133, DOI 10.18311/jims/1963/16866 (MR 31 #124; dated 1964 in
Erdős's own bibliography) -- in the VERBATIM product form quoted by Koizumi, INTEGERS 26
(2026) #A28, Corollary 4(1): "lim a_n^2/a_{n+1} = 1 and sum 1/a_n in Q and
liminf_n (a_1...a_{n-1}/a_n)(1 - a_n^2/a_{n+1}) >= 0 imply a_{n+1} = a_n^2 - a_n + 1 for
n >> 0"; see also D. Duverney, "Irrationality of fast converging series of rational
numbers", J. Math. Sci. Univ. Tokyo 8 (2001) 275-316, Theorem 2.2 (same criterion) and
Corollary 3.2 (the summable-defect regime, which is R2's bounded-product branch).
CAUTION for reviewers: an older two-sided form -- "limsup (N_k/n_{k+1})(n_k^2/n_{k+1} - 1) <= 0
=> sum 1/n_k irrational except if n_{k+1} = n_k^2 - n_k + 1", N_k the prefix lcm -- circulates in
second-hand quotations of Erdos [Er88c] p.105 and in OCR copies of Duverney Thm 2.2; we do NOT use
it, because it is not the form the verifiable sources state: Corollary 4(1) below carries the
rationality hypothesis sum 1/a_n in Q, the PRODUCT a_1...a_{n-1}/a_n in place of the lcm, and
liminf in place of limsup, and it cannot be verified verbatim against any source we can reach, so
it must not carry our credit. The lcm-liminf form
`liminf L_M/a_M = 0` proved in this file is ours. For the a_{n+1} = a_n^2 boundary see also
Koizumi, INTEGERS 26 (2026) #A28 (Remark 4 = arXiv:2504.05933v1 Remark 22; Question 1 =
arXiv Question 5), and Kovač–Tao, Acta Math. Hungar. 175 (2025) 572-608,
DOI 10.1007/s10474-025-01528-0 (= arXiv:2406.17593v4), where lim a_{n+1}/a_n^2 = 0 is NOT
an irrationality sequence; a_{n+1} = a_n^2 is exactly where the two results meet. What is added here: (i) the Lean formalisation;
(ii) the exception clause is load bearing (the Sylvester sequence itself satisfies the
criterion's hypotheses and has rational sum 1), and for a_{n+1} = a_n^2 the recursion
b_{n+1} = b_n^2 - b_n + 1 is incompatible with b_n/a_n -> 1 (proved in R2,
sylvester_not_tendsto_one), so the branch is stated here with NO exception; (iii) the
lcm-vs-product split, which makes the two proved branches incomparable (each contains
admissible cases the other does not; neither contains the other).
-/
