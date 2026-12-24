import OMAReductions.R_theta_sum_odd_part_positive_for_every_modulus_R2
import Mathlib

/-!
# A short row is nonnegative

For `0 < a` and `0 < n` put `u(m) = ⌊(m n - 1) / a⌋`, with natural subtraction, so that
`u(0) = 0`.
The `j` in `[1, n)` with `⌊a j / n⌋ = m` are those in `(u(m), u(m + 1)]` (`fiber_eq`), so

    row(a) = ∑_{0<j<n} (-1)^⌊a j / n⌋ = ∑_{m<a} (-1)^m (u(m + 1) - u(m))     (`row_fiber`).

For `m ≥ 1` the gap `u(m + 1) - u(m)` is `⌊n / a⌋` or `⌊n / a⌋ + 1` (`gap_bounds`). For odd
`a = 2c + 1`, pairing the gaps `2i + 1` and `2i + 2` (`pair_sum`) gives

    row(a) ≥ u(1) - c = ⌊(n - 1) / a⌋ - c,

and `⌊(n - 1) / a⌋ ≥ c` when `a² < 2n`. The coprimality of `a` and `n` is not used.
-/

open Finset

namespace ShortRows

/-- The `j` in `[1, n)` with `⌊a j / n⌋ = m` are those in `(u m, u (m + 1)]`,
`u m = ⌊(m n - 1) / a⌋`. -/
lemma fiber_eq {n a m : ℕ} (ha : 0 < a) (hn : 0 < n) (hm : m < a) :
    (Ico 1 n).filter (fun j => a * j / n = m)
      = Ioc ((m * n - 1) / a) (((m + 1) * n - 1) / a) := by
  have hsucc : (m + 1) * n = m * n + n := by ring
  ext j
  simp only [mem_filter, mem_Ico, mem_Ioc]
  rw [Nat.div_lt_iff_lt_mul ha, Nat.le_div_iff_mul_le ha, mul_comm j a]
  constructor
  · rintro ⟨⟨hj1, _⟩, hdiv⟩
    have hlo : m * n ≤ a * j := by
      rw [← hdiv]
      exact Nat.div_mul_le_self (a * j) n
    have hhi : a * j < n * (a * j / n + 1) := Nat.lt_mul_div_succ (a * j) hn
    rw [hdiv, mul_comm n (m + 1)] at hhi
    have hpos : 0 < a * j := Nat.mul_pos ha hj1
    omega
  · rintro ⟨hlo, hhi⟩
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · rw [h0, mul_zero] at hlo
        omega
      · exact h0
    have hmn : (m + 1) * n ≤ a * n := Nat.mul_le_mul_right n hm
    have hjn : j < n := Nat.lt_of_mul_lt_mul_left (a := a) (by omega)
    exact ⟨⟨hj1, hjn⟩, Nat.div_eq_of_lt_le (by omega) (by omega)⟩

lemma row_fiber {n a : ℕ} (ha : 0 < a) (hn : 0 < n) :
    ∑ j ∈ Ico 1 n, (-1 : ℤ) ^ (a * j / n)
      = ∑ m ∈ range a, (-1 : ℤ) ^ m
          * (((((m + 1) * n - 1) / a : ℕ) : ℤ) - (((m * n - 1) / a : ℕ) : ℤ)) := by
  have hmaps : ∀ j ∈ Ico 1 n, a * j / n ∈ range a := by
    intro j hj
    rw [mem_Ico] at hj
    rw [mem_range, Nat.div_lt_iff_lt_mul hn]
    exact Nat.mul_lt_mul_of_pos_left hj.2 ha
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [mem_range] at hm
  have hconst : ∀ j ∈ (Ico 1 n).filter (fun j => a * j / n = m),
      (-1 : ℤ) ^ (a * j / n) = (-1 : ℤ) ^ m := by
    intro j hj
    rw [mem_filter] at hj
    rw [hj.2]
  have hsucc : (m + 1) * n = m * n + n := by ring
  have hmono : (m * n - 1) / a ≤ ((m + 1) * n - 1) / a := Nat.div_le_div_right (by omega)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, fiber_eq ha hn hm, Nat.card_Ioc,
    nsmul_eq_mul, Nat.cast_sub hmono, mul_comm]

/-- Consecutive breakpoints differ by `⌊n / a⌋` or `⌊n / a⌋ + 1`. -/
lemma gap_bounds {n a m : ℕ} (ha : 0 < a) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (m * n - 1) / a + n / a ≤ ((m + 1) * n - 1) / a
      ∧ ((m + 1) * n - 1) / a ≤ (m * n - 1) / a + n / a + 1 := by
  have hmn : 1 ≤ m * n := Nat.mul_pos hm hn
  have hsucc : (m + 1) * n = m * n + n := by ring
  have e : (m + 1) * n - 1 = (m * n - 1) + n := by omega
  rw [e, Nat.add_div ha]
  constructor <;> split_ifs <;> omega

lemma pair_sum (G : ℕ → ℤ) (c : ℕ) :
    ∑ m ∈ range (2 * c + 1), (-1 : ℤ) ^ m * G m
      = G 0 + ∑ i ∈ range c, (G (2 * i + 2) - G (2 * i + 1)) := by
  induction c with
  | zero => simp
  | succ c ih =>
    have e : 2 * (c + 1) + 1 = 2 * c + 1 + 1 + 1 := by ring
    have p1 : (-1 : ℤ) ^ (2 * c + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    have p2 : (-1 : ℤ) ^ (2 * c + 1 + 1) = 1 := by
      rw [pow_succ, p1]
      norm_num
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, p1, p2]
    ring

end ShortRows

theorem OMA.solution : OMA.R_theta_sum_odd_part_positive_for_every_modulus_R2.H1 := by
  intro n a hn ha _ haa
  obtain ⟨c, rfl⟩ := ha
  have hn0 : 0 < n := by omega
  have ha0 : 0 < 2 * c + 1 := by omega
  have hsum := ShortRows.pair_sum
    (fun m => ((((m + 1) * n - 1) / (2 * c + 1) : ℕ) : ℤ)
      - (((m * n - 1) / (2 * c + 1) : ℕ) : ℤ)) c
  rw [ShortRows.row_fiber ha0 hn0, hsum]
  have h0 : (c : ℤ) ≤ ((((0 + 1) * n - 1) / (2 * c + 1) : ℕ) : ℤ)
      - (((0 * n - 1) / (2 * c + 1) : ℕ) : ℤ) := by
    have hc : c ≤ ((0 + 1) * n - 1) / (2 * c + 1) := by
      rw [Nat.le_div_iff_mul_le ha0]
      have h2 : c * (2 * c + 1) + 1 ≤ n := by nlinarith
      omega
    have hz : (0 * n - 1) / (2 * c + 1) = 0 := by simp
    rw [hz]
    push_cast
    have hc' : (c : ℤ) ≤ ((((0 + 1) * n - 1) / (2 * c + 1) : ℕ) : ℤ) := by
      exact_mod_cast hc
    linarith
  have hbr : ∀ i ∈ range c, (-1 : ℤ) ≤
      ((((2 * i + 2 + 1) * n - 1) / (2 * c + 1) : ℕ) : ℤ)
        - ((((2 * i + 2) * n - 1) / (2 * c + 1) : ℕ) : ℤ)
      - (((((2 * i + 1 + 1) * n - 1) / (2 * c + 1) : ℕ) : ℤ)
        - ((((2 * i + 1) * n - 1) / (2 * c + 1) : ℕ) : ℤ)) := by
    intro i _
    have g1 := (ShortRows.gap_bounds (n := n) (a := 2 * c + 1) (m := 2 * i + 1) ha0
      (by omega) (by omega)).2
    have g2 := (ShortRows.gap_bounds (n := n) (a := 2 * c + 1) (m := 2 * i + 2) ha0
      (by omega) (by omega)).1
    have g1' : ((((2 * i + 1 + 1) * n - 1) / (2 * c + 1) : ℕ) : ℤ)
        ≤ ((((2 * i + 1) * n - 1) / (2 * c + 1) : ℕ) : ℤ)
          + ((n / (2 * c + 1) : ℕ) : ℤ) + 1 := by
      exact_mod_cast g1
    have g2' : ((((2 * i + 2) * n - 1) / (2 * c + 1) : ℕ) : ℤ)
          + ((n / (2 * c + 1) : ℕ) : ℤ)
        ≤ ((((2 * i + 2 + 1) * n - 1) / (2 * c + 1) : ℕ) : ℤ) := by
      exact_mod_cast g2
    linarith
  have hs : ∑ i ∈ range c, (-1 : ℤ) ≤ ∑ i ∈ range c,
      (((((2 * i + 2 + 1) * n - 1) / (2 * c + 1) : ℕ) : ℤ)
        - ((((2 * i + 2) * n - 1) / (2 * c + 1) : ℕ) : ℤ)
      - (((((2 * i + 1 + 1) * n - 1) / (2 * c + 1) : ℕ) : ℤ)
        - ((((2 * i + 1) * n - 1) / (2 * c + 1) : ℕ) : ℤ))) := Finset.sum_le_sum hbr
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_neg, mul_one] at hs
  linarith
