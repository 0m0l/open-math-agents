import OMAReductions.R_Oppermann_oppermann_conjecture_parts_i_R1
import Mathlib

/-! A divisor hyperbola decomposition on the lower half of a square gap.
For x(x+1) < n < (x+1)^2, every factor pair has exactly one member at most x.
The second sum retains large prime powers only when n is composite. -/

namespace OMA.R_Oppermann_oppermann_conjecture_parts_i_R1_H2_R3

open Finset ArithmeticFunction

private def window (x : ℕ) := Ioo ((x + 1) * x) ((x + 1) ^ 2)

/-- Small prime powers, weighted by their number of multiples. -/
def H1 : Prop :=
  ∀ x : ℕ, 1000 ≤ x →
    (∑ d ∈ Icc 1 x, ∑ n ∈ window x with d ∣ n, vonMangoldt d) ≤
      (window x).card * (Real.log x - 1 / 4)

/-- Mangoldt sums over the dilated intervals for composite multiples. -/
def H2 : Prop :=
  ∀ x : ℕ, 1000 ≤ x →
    (∑ k ∈ Icc 1 x, ∑ n ∈ window x with k ∣ n ∧ ¬ n.Prime, vonMangoldt (n / k)) ≤
      (window x).card * (Real.log x + 1 / 4)

private lemma splitLog {x n : ℕ} (hn : n ∈ window x) (h : ¬ n.Prime) :
    (∑ d ∈ Icc 1 x with d ∣ n, vonMangoldt d) +
    (∑ k ∈ Icc 1 x with k ∣ n ∧ ¬ n.Prime, vonMangoldt (n / k)) = Real.log n := by
  obtain ⟨lo, hi⟩ := mem_Ioo.mp hn
  have low : x^2 < n := by nlinarith
  have pos : 0 < n := Nat.zero_lt_of_lt lo
  have small : (Icc 1 x).filter (fun d => d ∣ n) =
      n.divisors.filter (fun d => d ≤ x) := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    exact ⟨fun a => ⟨⟨a.2, pos.ne'⟩, a.1.2⟩,
      fun a => ⟨⟨Nat.pos_of_dvd_of_pos a.1.1 pos, a.2⟩, a.1.1⟩⟩
  rw [small, ← vonMangoldt_sum,
    ← sum_filter_add_sum_filter_not n.divisors (fun d => d ≤ x) vonMangoldt]
  congr 1
  conv_rhs => rw [sum_filter, ← Nat.sum_div_divisors]
  have clean : (Icc 1 x).filter (fun k => k ∣ n ∧ ¬ n.Prime) =
      (Icc 1 x).filter (fun k => k ∣ n) := by
    ext k
    simp [h]
  rw [clean, small]
  rw [sum_filter]
  refine sum_congr rfl fun k hk => ?_
  have dvd := (Nat.mem_divisors.mp hk).1
  have eq := Nat.mul_div_cancel' dvd
  have iff : k ≤ x ↔ ¬ n / k ≤ x := by
    constructor
    · intro le le'
      have b := Nat.mul_le_mul le le'
      nlinarith
    · intro gt
      by_contra! big
      have b := Nat.mul_le_mul big (show x + 1 ≤ n / k by omega)
      nlinarith
  simp only [iff]

theorem main : H1 → H2 → OMA.R_Oppermann_oppermann_conjecture_parts_i_R1.H2 := by
  intro a b y hy
  obtain ⟨x, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
  have hx : 1000 ≤ x := by omega
  change ∃ p ∈ window x, p.Prime
  by_contra! bad
  have s := a x hx
  have t := b x hx
  simp only [sum_filter] at s t
  rw [sum_comm] at s t
  have bound := add_le_add s t
  rw [← sum_add_distrib] at bound
  have ne : (window x).Nonempty :=
    ⟨(x+1)*x + 1, mem_Ioo.mpr ⟨by omega, by nlinarith only [show 0 < x by omega]⟩⟩
  have strict : (∑ _n ∈ window x, 2 * Real.log x) <
      ∑ n ∈ window x, Real.log n := by
    apply sum_lt_sum_of_nonempty ne
    intro n hn
    have lower := (mem_Ioo.mp hn).1
    have lt : x ^ 2 < n := by nlinarith only [lower, Nat.zero_le x]
    have loglt := Real.log_lt_log (by positivity : (0 : ℝ) < (x : ℝ)^2)
      (show (x : ℝ)^2 < n by exact_mod_cast lt)
    simpa [Real.log_pow] using loglt
  have eq := sum_congr (s₁ := window x) rfl
    (fun n hn => splitLog hn (bad n hn))
  simp only [sum_filter] at eq
  rw [eq] at bound
  rw [sum_const, nsmul_eq_mul] at strict
  linarith

end OMA.R_Oppermann_oppermann_conjecture_parts_i_R1_H2_R3
