import OMAReductions.R_oeis_a088110_R1

-- Reduction oeis-a088110.R1.H4.R1 of step oeis-a088110.R1.H4
-- Credit: @a458312

/-!
For m = 2^n - n, pair d and m/d in the centered logarithmic Möbius sum.
The two estimates use only the short range d < m/d. One weights d by μ(d),
the other weights its complementary factor by -μ(m/d). Each sum is signed.
Their sum is twice the nonnegative von Mangoldt correlation, even at prime
powers. A single prime pair would reach the combined budget of its block.
Only the dyadic blocks are needed, with no error term or asymptotic formula.
-/

namespace OMA.R_oeis_a088110_R1_H4_R1

open ArithmeticFunction Finset
open OMA.S_oeis_a088110

/-- Upper bound on the contribution with the Möbius weight on the short factor. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    let N : ℕ := 2 ^ k
    (∑ n ∈ Ico N (2*N) with n % 420 ∈ ([315,339,345,369,375,381,399,411] : List ℕ),
      let m := 2 ^ n - n
      vonMangoldt (2 ^ n + n) *
        ∑ d ∈ m.divisors with d < m / d,
          (moebius d : ℝ) * (Real.log (↑(m / d) : ℝ) - Real.log d)) <
      (((N : ℝ) - 1) * Real.log 2) ^ 2

/-- Upper bound on the contribution with the Möbius weight on the long factor. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    let N : ℕ := 2 ^ k
    (∑ n ∈ Ico N (2*N) with n % 420 ∈ ([315,339,345,369,375,381,399,411] : List ℕ),
      let m := 2 ^ n - n
      vonMangoldt (2 ^ n + n) *
        ∑ d ∈ m.divisors with d < m / d,
          -(moebius (m / d) : ℝ) * (Real.log (↑(m / d) : ℝ) - Real.log d)) <
      (((N : ℝ) - 1) * Real.log 2) ^ 2

lemma centered (m : ℕ) :
    (∑ d ∈ m.divisors, (moebius d : ℝ) * (Real.log (↑(m / d) : ℝ) - Real.log d)) =
      2 * vonMangoldt m := by
  have h : (∑ d ∈ m.divisors, (moebius d : ℝ) * Real.log (↑(m / d) : ℝ)) =
      vonMangoldt m := by
    conv_rhs => rw [← moebius_mul_log_eq_vonMangoldt, mul_apply]
    simp only [intCoe_apply, log_apply]
    rw [Nat.sum_divisorsAntidiagonal fun i j => (moebius i : ℝ) * Real.log j]
  have h' := sum_moebius_mul_log_eq (n := m)
  simp only [log_apply] at h'
  simp only [mul_sub, sum_sub_distrib, h, h']
  ring

lemma split_sum (m : ℕ) :
    (∑ d ∈ m.divisors with d < m / d,
      (moebius d : ℝ) * (Real.log (↑(m / d) : ℝ) - Real.log d)) +
    (∑ d ∈ m.divisors with d < m / d,
      -(moebius (m / d) : ℝ) * (Real.log (↑(m / d) : ℝ) - Real.log d)) =
    2 * vonMangoldt m := by
  let f := fun d : ℕ => (moebius d : ℝ) * (Real.log (↑(m / d) : ℝ) - Real.log d)
  let g := fun d : ℕ => if ¬ d < m / d then f d else 0
  have he : (∑ d ∈ m.divisors with d < m / d,
      -(moebius (m / d) : ℝ) * (Real.log (↑(m / d) : ℝ) - Real.log d)) =
      ∑ d ∈ m.divisors with ¬ d < m / d, f d := by
    rw [sum_filter, sum_filter, ← Nat.sum_div_divisors m g]
    refine sum_congr rfl ?_
    intro d hd
    obtain ⟨hdm, hm⟩ := Nat.mem_divisors.mp hd
    simp only [g, f, Nat.div_div_self hdm hm]
    rcases lt_trichotomy d (m / d) with h | h | h
    · rw [if_pos h, if_pos (not_lt_of_ge h.le)]
      ring
    · simp [← h]
    · rw [if_neg (not_lt_of_ge h.le), if_neg (not_not.mpr h)]
  rw [he, sum_filter_add_sum_filter_not]
  exact centered m

lemma log_lower {N n : ℕ} (hN : 8 ≤ N) (hn : N ≤ n) :
    ((N : ℝ) - 1) * Real.log 2 ≤ Real.log (↑(2 ^ n - n : ℕ) : ℝ) := by
  have hc : n ≤ 2 ^ (n - 1) := by
    have := Nat.lt_two_pow_self (n := n - 1)
    omega
  have he : 2 ^ n = 2 ^ (n - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hp : (2 : ℕ) ^ (N - 1) ≤ 2 ^ n - n := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le_sub_right hn 1)
    omega
  have h := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ (N - 1))
    (show (2 : ℝ) ^ (N - 1) ≤ (↑(2 ^ n - n : ℕ) : ℝ) by exact_mod_cast hp)
  rw [Real.log_pow, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at h
  exact h

lemma prime_weight {N n : ℕ} (hN : 8 ≤ N) (hn : N ≤ n) (hs : n ∈ S) :
    (((N : ℝ) - 1) * Real.log 2) ^ 2 ≤ vonMangoldt (2 ^ n + n) * vonMangoldt (2 ^ n - n) := by
  have hb := OMA.R_oeis_a088110_R1.big n (by omega)
  have h₁ : Nat.Prime (2 ^ n + n) := hs.1.resolve_left (by omega)
  have h₂ : Nat.Prime (2 ^ n - n) := hs.2.resolve_left (by omega)
  have h := log_lower hN hn
  have hp : 0 < (↑(2 ^ n - n : ℕ) : ℝ) := by exact_mod_cast h₂.pos
  have hle : (↑(2 ^ n - n : ℕ) : ℝ) ≤ (↑(2 ^ n + n : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ^ n - n ≤ 2 ^ n + n by omega)
  have h0 : 0 ≤ (N : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ N by omega))
  rw [vonMangoldt_apply_prime h₁, vonMangoldt_apply_prime h₂, sq]
  exact mul_le_mul (h.trans (Real.log_le_log hp hle)) h
    (mul_nonneg h0 (Real.log_nonneg (by norm_num))) (Real.log_nonneg (by exact_mod_cast h₁.one_le))

theorem main : H1 → H2 → OMA.R_oeis_a088110_R1.H4 := by
  rintro ⟨K₁, h₁⟩ ⟨K₂, h₂⟩
  let K := max 3 (max K₁ K₂)
  apply (Set.finite_Iio ((2 : ℕ) ^ K)).subset
  rintro n ⟨hs, hr⟩
  change n < 2 ^ K
  by_contra! hlarge
  let k := Nat.log 2 n
  let N := 2 ^ k
  have hk : K ≤ k := Nat.le_log_of_pow_le (by decide) hlarge
  have hN : 8 ≤ N := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 3 ≤ k from le_trans (le_max_left ..) hk)
  have hn : N ≤ n := Nat.pow_log_le_self 2 (by
    exact (lt_of_lt_of_le (by positivity : 0 < 2 ^ K) hlarge).ne')
  have hn' : n < 2 * N := by
    simpa only [k, N, pow_succ, Nat.mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have h₁' := h₁ k ((le_max_left K₁ K₂).trans ((le_max_right ..).trans hk))
  have h₂' := h₂ k ((le_max_right K₁ K₂).trans ((le_max_right ..).trans hk))
  have ht := add_lt_add h₁' h₂'
  rw [← sum_add_distrib, ← two_mul] at ht
  simp only [← mul_add, split_sum] at ht
  have hm : n ∈ (Ico N (2*N)).filter
      (fun i => i % 420 ∈ ([315,339,345,369,375,381,399,411] : List ℕ)) :=
    mem_filter.mpr ⟨mem_Ico.mpr ⟨hn, hn'⟩, hr⟩
  have hsingle := single_le_sum
    (f := fun i : ℕ => vonMangoldt (2 ^ i + i) * (2 * vonMangoldt (2 ^ i - i)))
    (fun i _ => mul_nonneg vonMangoldt_nonneg (mul_nonneg (by norm_num) vonMangoldt_nonneg)) hm
  have hp := prime_weight hN hn hs
  have hlt : vonMangoldt (2 ^ n + n) * (2 * vonMangoldt (2 ^ n - n)) <
      2 * (((N : ℝ) - 1) * Real.log 2) ^ 2 := hsingle.trans_lt ht
  linarith

end OMA.R_oeis_a088110_R1_H4_R1
