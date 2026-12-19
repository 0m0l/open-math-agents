import OMAStatements.S_oeis_a068131
import Mathlib

/-!
Amarnath Murthy's conjecture fails at digit sum one. Jon E. Schoenfield recorded the
two exceptional triangular numbers in OEIS A068133. This proof builds on npnelson's
disproof in #46704 and identifies their indices exactly. The companion A068132
proof also uses the fact that a prime power divides one of two coprime factors.
-/

namespace TriDigitProof

/-- The nonzero leading digit exhausts the sum, leaving only zeros below it. -/
private lemma power_of_digit_sum_one (n : ℕ) (h : (Nat.digits 10 n).sum = 1) :
    ∃ k, n = 10 ^ k := by
  have hn : n ≠ 0 := by rintro rfl; simp at h
  have split := List.dropLast_append_getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hn :
    Nat.digits 10 n ≠ [])
  have lead := Nat.getLast_digit_ne_zero 10 hn
  rw [← split, List.sum_append, List.sum_singleton] at h
  have zeros := List.eq_replicate_of_mem (List.sum_eq_zero_iff_forall_eq_nat.mp
    (show (Nat.digits 10 n).dropLast.sum = 0 by omega))
  refine ⟨(Nat.digits 10 n).dropLast.length, ?_⟩
  conv_lhs => rw [← Nat.ofDigits_digits 10 n, ← split, zeros]
  simp [Nat.ofDigits_append, show (Nat.digits 10 n).getLast _ = 1 by omega]

/-- A prime power dividing a positive product of neighbors fits entirely in one factor. -/
private lemma prime_power_bound {q m : ℕ} (hq : IsPrimePow q) (hm : 0 < m)
    (h : q ∣ m * (m + 1)) : (q - 1) * q ≤ m * (m + 1) := by
  have cop : m.Coprime (m + 1) := by simp
  have bound : q ≤ m + 1 := by
    rcases (cop.isPrimePow_dvd_mul hq).mp h with left | right
    · exact (Nat.le_of_dvd hm left).trans (by omega)
    · exact Nat.le_of_dvd (by omega) right
  exact Nat.mul_le_mul (by omega) bound

theorem digit_sum_one_iff (m : ℕ) :
    (Nat.digits 10 (m * (m + 1) / 2)).sum = 1 ↔ m = 1 ∨ m = 4 := by
  constructor
  · intro hs
    obtain ⟨k, hk⟩ := power_of_digit_sum_one _ hs
    have prod : m * (m + 1) = 2 * 2 ^ k * 5 ^ k := by
      rw [← Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self m), hk,
        show (10 : ℕ) = 2 * 5 by decide, mul_pow]
      ring
    have small : k ≤ 1 := by
      by_contra! large
      have hm : 0 < m := by
        by_contra! hz
        simp [show m = 0 by omega] at hs
      have pp : IsPrimePow (5 ^ k) :=
        (isPrimePow_nat_iff _).mpr ⟨5, k, by decide, by omega, rfl⟩
      have dvd : 5 ^ k ∣ m * (m + 1) := by rw [prod]; exact dvd_mul_left _ _
      have bound := prime_power_bound pp hm dvd
      rw [prod] at bound
      -- Cancel 5^k. For k = j + 2, the remaining inequality would force
      -- 25 * 5^j - 1 ≤ 8 * 2^j.
      have le := Nat.le_of_mul_le_mul_right bound (by positivity)
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      have mono : 2 ^ j ≤ 5 ^ j := Nat.pow_le_pow_left (by decide) _
      have pos : 0 < 2 ^ j := by positivity
      simp only [pow_add] at le
      norm_num at le
      omega
    have inc : StrictMono (fun n : ℕ => n * (n + 1)) :=
      strictMono_nat_of_lt_succ fun n => by nlinarith
    interval_cases k
    · exact Or.inl (inc.injective (a₂ := 1) prod)
    · exact Or.inr (inc.injective (a₂ := 4) prod)
  · rintro (rfl | rfl) <;> decide

end TriDigitProof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a068131.main) := by
  intro conjecture
  apply conjecture 1 le_rfl
  apply (Set.toFinite ({1, 4} : Set ℕ)).subset
  intro m hm
  exact (TriDigitProof.digit_sum_one_iff m).mp hm
