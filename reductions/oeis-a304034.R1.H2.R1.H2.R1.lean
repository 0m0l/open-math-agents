import OMAReductions.R_oeis_a304034_R1_H2_R1
import Mathlib

/-
Every n with 450 < n <= 470 is a prime plus a positive power of two plus
one or two times a positive power of three, and that power sum is squarefree.
The leftover is every n > 470.
-/

namespace OMA.R_oeis_a304034_R1_H2_R1_H2_R1

private theorem prime_2 : Nat.Prime 2 := by norm_num
private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_13 : Nat.Prime 13 := by norm_num
private theorem prime_17 : Nat.Prime 17 := by norm_num
private theorem prime_31 : Nat.Prime 31 := by norm_num
private theorem prime_83 : Nat.Prime 83 := by norm_num

private theorem squarefree_5 : Squarefree 5 := by
  have h0 : 5 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [5] = 5) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_5
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_7 : Squarefree 7 := by
  have h0 : 7 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [7] = 7) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_7
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_10 : Squarefree 10 := by
  have h0 : 10 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [2, 5] = 10) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_2
    · exact prime_5
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_11 : Squarefree 11 := by
  have h0 : 11 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [11] = 11) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_11
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_13 : Squarefree 13 := by
  have h0 : 13 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [13] = 13) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_13
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_14 : Squarefree 14 := by
  have h0 : 14 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [2, 7] = 14) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_2
    · exact prime_7
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_22 : Squarefree 22 := by
  have h0 : 22 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [2, 11] = 22) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_2
    · exact prime_11
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_26 : Squarefree 26 := by
  have h0 : 26 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [2, 13] = 26) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_2
    · exact prime_13
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_62 : Squarefree 62 := by
  have h0 : 62 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [2, 31] = 62) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_2
    · exact prime_31
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_83 : Squarefree 83 := by
  have h0 : 83 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [83] = 83) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_83
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_85 : Squarefree 85 := by
  have h0 : 85 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [5, 17] = 85) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_5
    · exact prime_17
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem exists_451 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 451 % 2) * 3 ^ m) ∧
      451 = p + 2 ^ k + (1 + 451 % 2) * 3 ^ m := by
  refine ⟨389, 3, 3, by norm_num, by decide, by decide, squarefree_62, by decide⟩
private theorem exists_452 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 452 % 2) * 3 ^ m) ∧
      452 = p + 2 ^ k + (1 + 452 % 2) * 3 ^ m := by
  refine ⟨439, 2, 2, by norm_num, by decide, by decide, squarefree_13, by decide⟩
private theorem exists_453 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 453 % 2) * 3 ^ m) ∧
      453 = p + 2 ^ k + (1 + 453 % 2) * 3 ^ m := by
  refine ⟨443, 2, 1, by norm_num, by decide, by decide, squarefree_10, by decide⟩
private theorem exists_454 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 454 % 2) * 3 ^ m) ∧
      454 = p + 2 ^ k + (1 + 454 % 2) * 3 ^ m := by
  refine ⟨449, 1, 1, by norm_num, by decide, by decide, squarefree_5, by decide⟩
private theorem exists_455 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 455 % 2) * 3 ^ m) ∧
      455 = p + 2 ^ k + (1 + 455 % 2) * 3 ^ m := by
  refine ⟨433, 2, 2, by norm_num, by decide, by decide, squarefree_22, by decide⟩
private theorem exists_456 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 456 % 2) * 3 ^ m) ∧
      456 = p + 2 ^ k + (1 + 456 % 2) * 3 ^ m := by
  refine ⟨373, 1, 4, by norm_num, by decide, by decide, squarefree_83, by decide⟩
private theorem exists_457 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 457 % 2) * 3 ^ m) ∧
      457 = p + 2 ^ k + (1 + 457 % 2) * 3 ^ m := by
  refine ⟨443, 3, 1, by norm_num, by decide, by decide, squarefree_14, by decide⟩
private theorem exists_458 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 458 % 2) * 3 ^ m) ∧
      458 = p + 2 ^ k + (1 + 458 % 2) * 3 ^ m := by
  refine ⟨373, 2, 4, by norm_num, by decide, by decide, squarefree_85, by decide⟩
private theorem exists_459 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 459 % 2) * 3 ^ m) ∧
      459 = p + 2 ^ k + (1 + 459 % 2) * 3 ^ m := by
  refine ⟨449, 2, 1, by norm_num, by decide, by decide, squarefree_10, by decide⟩
private theorem exists_460 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 460 % 2) * 3 ^ m) ∧
      460 = p + 2 ^ k + (1 + 460 % 2) * 3 ^ m := by
  refine ⟨449, 1, 2, by norm_num, by decide, by decide, squarefree_11, by decide⟩
private theorem exists_461 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 461 % 2) * 3 ^ m) ∧
      461 = p + 2 ^ k + (1 + 461 % 2) * 3 ^ m := by
  refine ⟨439, 2, 2, by norm_num, by decide, by decide, squarefree_22, by decide⟩
private theorem exists_462 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 462 % 2) * 3 ^ m) ∧
      462 = p + 2 ^ k + (1 + 462 % 2) * 3 ^ m := by
  refine ⟨457, 1, 1, by norm_num, by decide, by decide, squarefree_5, by decide⟩
private theorem exists_463 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 463 % 2) * 3 ^ m) ∧
      463 = p + 2 ^ k + (1 + 463 % 2) * 3 ^ m := by
  refine ⟨449, 3, 1, by norm_num, by decide, by decide, squarefree_14, by decide⟩
private theorem exists_464 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 464 % 2) * 3 ^ m) ∧
      464 = p + 2 ^ k + (1 + 464 % 2) * 3 ^ m := by
  refine ⟨457, 2, 1, by norm_num, by decide, by decide, squarefree_7, by decide⟩
private theorem exists_465 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 465 % 2) * 3 ^ m) ∧
      465 = p + 2 ^ k + (1 + 465 % 2) * 3 ^ m := by
  refine ⟨443, 2, 2, by norm_num, by decide, by decide, squarefree_22, by decide⟩
private theorem exists_466 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 466 % 2) * 3 ^ m) ∧
      466 = p + 2 ^ k + (1 + 466 % 2) * 3 ^ m := by
  refine ⟨461, 1, 1, by norm_num, by decide, by decide, squarefree_5, by decide⟩
private theorem exists_467 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 467 % 2) * 3 ^ m) ∧
      467 = p + 2 ^ k + (1 + 467 % 2) * 3 ^ m := by
  refine ⟨457, 2, 1, by norm_num, by decide, by decide, squarefree_10, by decide⟩
private theorem exists_468 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 468 % 2) * 3 ^ m) ∧
      468 = p + 2 ^ k + (1 + 468 % 2) * 3 ^ m := by
  refine ⟨463, 1, 1, by norm_num, by decide, by decide, squarefree_5, by decide⟩
private theorem exists_469 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 469 % 2) * 3 ^ m) ∧
      469 = p + 2 ^ k + (1 + 469 % 2) * 3 ^ m := by
  refine ⟨443, 3, 2, by norm_num, by decide, by decide, squarefree_26, by decide⟩
private theorem exists_470 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 470 % 2) * 3 ^ m) ∧
      470 = p + 2 ^ k + (1 + 470 % 2) * 3 ^ m := by
  refine ⟨463, 2, 1, by norm_num, by decide, by decide, squarefree_7, by decide⟩

private theorem exists_of_range (n : ℕ) (hn : 450 < n) (hN : n ≤ 470) :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + n % 2) * 3 ^ m) ∧
      n = p + 2 ^ k + (1 + n % 2) * 3 ^ m := by
  have h0 : 451 ≤ n := Nat.succ_le_of_lt hn
  interval_cases n
  · exact exists_451
  · exact exists_452
  · exact exists_453
  · exact exists_454
  · exact exists_455
  · exact exists_456
  · exact exists_457
  · exact exists_458
  · exact exists_459
  · exact exists_460
  · exact exists_461
  · exact exists_462
  · exact exists_463
  · exact exists_464
  · exact exists_465
  · exact exists_466
  · exact exists_467
  · exact exists_468
  · exact exists_469
  · exact exists_470

def H1 : Prop :=
  ∀ n : ℕ, 450 < n → n ≤ 470 → 11 < n →
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + n % 2) * 3 ^ m) ∧
      n = p + 2 ^ k + (1 + n % 2) * 3 ^ m

def H2 : Prop :=
  ∀ n : ℕ, 470 < n → 11 < n →
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + n % 2) * 3 ^ m) ∧
      n = p + 2 ^ k + (1 + n % 2) * 3 ^ m

theorem H1_holds : H1 := by
  intro n hn hN _h11
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a304034_R1_H2_R1.H2 := by
  intro h1 h2 n hgt h11
  by_cases hle : n ≤ 470
  · exact h1 n hgt hle h11
  · exact h2 n (Nat.lt_of_not_ge hle) h11

end OMA.R_oeis_a304034_R1_H2_R1_H2_R1
