import OMAReductions.R_oeis_a400802_R1_H1_R1
import Mathlib

open OMA.S_oeis_a400802

private lemma not_isAPN_two_one : ¬ IsAPN 2 1 := by
  intro hapn
  have h1 := hapn 1
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hset : {x : GaloisField 2 2 | (x + 1) ^ 1 + x ^ 1 = 1} = Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, pow_one]
    have hx : x + x = 0 := by
      have h2 : (2 : GaloisField 2 2) = 0 := CharP.cast_eq_zero (GaloisField 2 2) 2
      calc
        x + x = (2 : GaloisField 2 2) * x := by ring
        _ = 0 * x := by rw [h2]
        _ = 0 := zero_mul x
    calc
      x + 1 + x = (x + x) + 1 := by ring
      _ = 0 + 1 := by rw [hx]
      _ = 1 := zero_add 1
  rw [hset, Set.ncard_univ, GaloisField.card 2 2 (by norm_num)] at h1
  omega

theorem OMA.solution : OMA.R_oeis_a400802_R1_H1_R1.H1 := by
  intro n _ _ hn
  subst hn
  have hrhs : Nat.totient 2 - 1 + (if 5 ∣ 2 then 1 else 0) = 0 := by
    norm_num [Nat.totient_prime Nat.prime_two]
  rw [hrhs]
  unfold a
  have hempty :
      {d : ℕ | 1 ≤ d ∧ d ≤ 2 ^ 2 - 2 ∧ IsAPN 2 d ∧ ∀ k : ℕ, d ≤ d * 2 ^ k % (2 ^ 2 - 1)} = ∅ := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hd1, hd2, hapn, horb⟩
    have hd : d = 1 ∨ d = 2 := by omega
    rcases hd with rfl | rfl
    · exact not_isAPN_two_one hapn
    · have hk := horb 1
      norm_num at hk
  rw [hempty, Set.ncard_empty]
