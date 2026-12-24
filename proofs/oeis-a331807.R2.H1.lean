import OMAReductions.R_oeis_a331807_R2
import Mathlib

namespace PalBase

/-- A three-digit base-`n` palindrome `a b a` reads the same backwards. -/
lemma pal3 (n a b : ℕ) (hn : 2 ≤ n) (ha0 : 0 < a) (ha : a < n) (hb : b < n) :
    (Nat.digits n (a + n * (b + n * a))).reverse = Nat.digits n (a + n * (b + n * a)) := by
  rw [Nat.digits_add n (by omega) a (b + n * a) ha (Or.inl (by omega)),
    Nat.digits_add n (by omega) b a hb (Or.inr (by omega)),
    Nat.digits_of_lt n a (by omega) ha]
  simp

lemma pal3' (n a b m : ℕ) (hm : m = a + n * (b + n * a)) (hn : 2 ≤ n) (ha0 : 0 < a) (ha : a < n)
    (hb : b < n) : (Nat.digits n m).reverse = Nat.digits n m := by
  subst hm
  exact pal3 n a b hn ha0 ha hb

theorem case2 : 2 - 1 ≤ ((Finset.range (2 ^ 3)).filter fun p =>
    (Nat.digits 2 p).reverse = Nat.digits 2 p ∧ 2 < p ∧ p.Prime).card := by
  refine le_trans ?_ (Finset.card_le_card (s := ({5} : Finset ℕ)) ?_)
  · first | rfl | decide | simp
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    subst hx
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 2 1 0 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩

theorem case3 : 3 - 1 ≤ ((Finset.range (3 ^ 3)).filter fun p =>
    (Nat.digits 3 p).reverse = Nat.digits 3 p ∧ 3 < p ∧ p.Prime).card := by
  refine le_trans ?_ (Finset.card_le_card (s := ({13, 23} : Finset ℕ)) ?_)
  · first | rfl | decide | simp
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 3 1 1 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 3 2 1 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩

theorem case4 : 4 - 1 ≤ ((Finset.range (4 ^ 3)).filter fun p =>
    (Nat.digits 4 p).reverse = Nat.digits 4 p ∧ 4 < p ∧ p.Prime).card := by
  refine le_trans ?_ (Finset.card_le_card (s := ({17, 29, 59} : Finset ℕ)) ?_)
  · first | rfl | decide | simp
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 4 1 0 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 4 1 3 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 4 3 2 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩

theorem case5 : 5 - 1 ≤ ((Finset.range (5 ^ 3)).filter fun p =>
    (Nat.digits 5 p).reverse = Nat.digits 5 p ∧ 5 < p ∧ p.Prime).card := by
  refine le_trans ?_ (Finset.card_le_card (s := ({31, 41, 67, 83} : Finset ℕ)) ?_)
  · first | rfl | decide | simp
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 5 1 1 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 5 1 3 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 5 2 3 67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 5 3 1 83 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩

theorem case6 : 6 - 1 ≤ ((Finset.range (6 ^ 3)).filter fun p =>
    (Nat.digits 6 p).reverse = Nat.digits 6 p ∧ 6 < p ∧ p.Prime).card := by
  refine le_trans ?_ (Finset.card_le_card (s := ({37, 43, 61, 67, 191} : Finset ℕ)) ?_)
  · first | rfl | decide | simp
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 6 1 0 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 6 1 1 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 6 1 4 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 6 1 5 67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 6 5 1 191 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩

theorem case7 : 7 - 1 ≤ ((Finset.range (7 ^ 3)).filter fun p =>
    (Nat.digits 7 p).reverse = Nat.digits 7 p ∧ 7 < p ∧ p.Prime).card := by
  refine le_trans ?_ (Finset.card_le_card (s := ({71, 107, 157, 257, 271, 307} : Finset ℕ)) ?_)
  · first | rfl | decide | simp
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 7 1 3 71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 7 2 1 107 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 7 3 1 157 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 7 5 1 257 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 7 5 3 271 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 7 6 1 307 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩

theorem case8 : 8 - 1 ≤ ((Finset.range (8 ^ 3)).filter fun p =>
    (Nat.digits 8 p).reverse = Nat.digits 8 p ∧ 8 < p ∧ p.Prime).card := by
  refine le_trans ?_ (Finset.card_le_card (s := ({73, 89, 97, 113, 211, 227, 251} : Finset ℕ)) ?_)
  · first | rfl | decide | simp
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 8 1 1 73 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 8 1 3 89 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 8 1 4 97 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 8 1 6 113 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 8 3 2 211 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 8 3 4 227 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 8 3 7 251 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩

theorem case9 : 9 - 1 ≤ ((Finset.range (9 ^ 3)).filter fun p =>
    (Nat.digits 9 p).reverse = Nat.digits 9 p ∧ 9 < p ∧ p.Prime).card := by
  refine le_trans ?_ (Finset.card_le_card (s := ({109, 127, 173, 191, 227, 337, 373, 419} : Finset ℕ)) ?_)
  · first | rfl | decide | simp
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 9 1 3 109 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 9 1 5 127 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 9 2 1 173 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 9 2 3 191 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 9 2 7 227 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 9 4 1 337 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 9 4 5 373 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 9 5 1 419 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩

theorem case10 : 10 - 1 ≤ ((Finset.range (10 ^ 3)).filter fun p =>
    (Nat.digits 10 p).reverse = Nat.digits 10 p ∧ 10 < p ∧ p.Prime).card := by
  refine le_trans ?_ (Finset.card_le_card (s := ({101, 131, 151, 181, 191, 313, 353, 373, 383} : Finset ℕ)) ?_)
  · first | rfl | decide | simp
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 10 1 0 101 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 10 1 3 131 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 10 1 5 151 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 10 1 8 181 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 10 1 9 191 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 10 3 1 313 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 10 3 5 353 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 10 3 7 373 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 10 3 8 383 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩

theorem case11 : 11 - 1 ≤ ((Finset.range (11 ^ 3)).filter fun p =>
    (Nat.digits 11 p).reverse = Nat.digits 11 p ∧ 11 < p ∧ p.Prime).card := by
  refine le_trans ?_ (Finset.card_le_card (s := ({199, 277, 421, 443, 499, 521, 587, 643, 709, 743} : Finset ℕ)) ?_)
  · first | rfl | decide | simp
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 11 1 7 199 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 11 2 3 277 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 11 3 5 421 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 11 3 7 443 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 11 4 1 499 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 11 4 3 521 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 11 4 9 587 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 11 5 3 643 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 11 5 9 709 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 11 6 1 743 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩

theorem case12 : 12 - 1 ≤ ((Finset.range (12 ^ 3)).filter fun p =>
    (Nat.digits 12 p).reverse = Nat.digits 12 p ∧ 12 < p ∧ p.Prime).card := by
  refine le_trans ?_ (Finset.card_le_card (s := ({157, 181, 193, 229, 241, 277, 761, 773, 797, 809, 821} : Finset ℕ)) ?_)
  · first | rfl | decide | simp
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 12 1 1 157 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 12 1 3 181 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 12 1 4 193 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 12 1 7 229 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 12 1 8 241 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 12 1 11 277 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 12 5 3 761 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 12 5 4 773 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 12 5 6 797 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 12 5 7 809 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 12 5 8 821 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩

theorem case13 : 13 - 1 ≤ ((Finset.range (13 ^ 3)).filter fun p =>
    (Nat.digits 13 p).reverse = Nat.digits 13 p ∧ 13 < p ∧ p.Prime).card := by
  refine le_trans ?_ (Finset.card_le_card (s := ({313, 353, 379, 431, 457, 523, 601, 653, 719, 797, 823, 863} : Finset ℕ)) ?_)
  · first | rfl | decide | simp
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 13 1 11 313 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 13 2 1 353 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 13 2 3 379 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 13 2 7 431 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 13 2 9 457 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 13 3 1 523 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 13 3 7 601 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 13 3 11 653 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 13 4 3 719 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 13 4 9 797 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 13 4 11 823 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 13 5 1 863 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩

theorem case14 : 14 - 1 ≤ ((Finset.range (14 ^ 3)).filter fun p =>
    (Nat.digits 14 p).reverse = Nat.digits 14 p ∧ 14 < p ∧ p.Prime).card := by
  refine le_trans ?_ (Finset.card_le_card (s := ({197, 211, 239, 281, 337, 379, 619, 647, 661, 773, 1013, 1069, 1097} : Finset ℕ)) ?_)
  · first | rfl | decide | simp
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 14 1 0 197 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 14 1 1 211 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 14 1 3 239 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 14 1 6 281 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 14 1 10 337 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 14 1 13 379 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 14 3 2 619 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 14 3 4 647 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 14 3 5 661 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 14 3 13 773 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 14 5 2 1013 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 14 5 6 1069 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 14 5 8 1097 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩

theorem case15 : 15 - 1 ≤ ((Finset.range (15 ^ 3)).filter fun p =>
    (Nat.digits 15 p).reverse = Nat.digits 15 p ∧ 15 < p ∧ p.Prime).card := by
  refine le_trans ?_ (Finset.card_le_card (s := ({241, 271, 331, 421, 467, 557, 587, 617, 647, 919, 1009, 1039, 1069, 1597} : Finset ℕ)) ?_)
  · first | rfl | decide | simp
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 15 1 1 241 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 15 1 3 271 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 15 1 7 331 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 15 1 13 421 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 15 2 1 467 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 15 2 7 557 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 15 2 9 587 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 15 2 11 617 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 15 2 13 647 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 15 4 1 919 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 15 4 7 1009 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 15 4 9 1039 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 15 4 11 1069 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 15 7 1 1597 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩

theorem case16 : 16 - 1 ≤ ((Finset.range (16 ^ 3)).filter fun p =>
    (Nat.digits 16 p).reverse = Nat.digits 16 p ∧ 16 < p ∧ p.Prime).card := by
  refine le_trans ?_ (Finset.card_le_card (s := ({257, 337, 353, 401, 433, 449, 787, 883, 947, 1301, 1381, 1429, 1493, 1831, 1847} : Finset ℕ)) ?_)
  · first | rfl | decide | simp
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 16 1 0 257 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 16 1 5 337 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 16 1 6 353 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 16 1 9 401 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 16 1 11 433 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 16 1 12 449 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 16 3 1 787 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 16 3 7 883 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 16 3 11 947 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 16 5 1 1301 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 16 5 6 1381 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 16 5 9 1429 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 16 5 13 1493 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 16 7 2 1831 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 16 7 3 1847 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩

theorem case17 : 17 - 1 ≤ ((Finset.range (17 ^ 3)).filter fun p =>
    (Nat.digits 17 p).reverse = Nat.digits 17 p ∧ 17 < p ∧ p.Prime).card := by
  refine le_trans ?_ (Finset.card_le_card (s := ({307, 409, 443, 631, 733, 887, 1091, 1279, 1381, 1637, 2081, 2251, 2371, 2473, 2729, 2797} : Finset ℕ)) ?_)
  · first | rfl | decide | simp
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 17 1 1 307 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 17 1 7 409 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 17 1 9 443 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 17 2 3 631 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 17 2 9 733 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 17 3 1 887 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 17 3 13 1091 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 17 4 7 1279 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 17 4 13 1381 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 17 5 11 1637 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 17 7 3 2081 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 17 7 13 2251 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 17 8 3 2371 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 17 8 9 2473 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 17 9 7 2729 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 17 9 11 2797 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩

theorem case18 : 18 - 1 ≤ ((Finset.range (18 ^ 3)).filter fun p =>
    (Nat.digits 18 p).reverse = Nat.digits 18 p ∧ 18 < p ∧ p.Prime).card := by
  refine le_trans ?_ (Finset.card_le_card (s := ({379, 397, 433, 487, 523, 541, 577, 613, 631, 1697, 1733, 1787, 1823, 1877, 1913, 1931, 2293} : Finset ℕ)) ?_)
  · first | rfl | decide | simp
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 18 1 3 379 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 18 1 4 397 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 18 1 6 433 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 18 1 9 487 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 18 1 11 523 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 18 1 12 541 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 18 1 14 577 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 18 1 16 613 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 18 1 17 631 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 18 5 4 1697 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 18 5 6 1733 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 18 5 9 1787 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 18 5 11 1823 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 18 5 14 1877 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 18 5 16 1913 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 18 5 17 1931 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 18 7 1 2293 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩

theorem case19 : 19 - 1 ≤ ((Finset.range (19 ^ 3)).filter fun p =>
    (Nat.digits 19 p).reverse = Nat.digits 19 p ∧ 19 < p ∧ p.Prime).card := by
  refine le_trans ?_ (Finset.card_le_card (s := ({419, 457, 571, 647, 743, 857, 971, 1009, 1181, 1409, 1543, 1619, 1657, 1733, 1867, 2267, 2381, 2591} : Finset ℕ)) ?_)
  · first | rfl | decide | simp
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 19 1 3 419 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 19 1 5 457 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 19 1 11 571 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 19 1 15 647 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 19 2 1 743 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 19 2 7 857 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 19 2 13 971 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 19 2 15 1009 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 19 3 5 1181 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 19 3 17 1409 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 19 4 5 1543 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 19 4 9 1619 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 19 4 11 1657 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 19 4 15 1733 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 19 5 3 1867 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 19 6 5 2267 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 19 6 11 2381 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 19 7 3 2591 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩

theorem case20 : 20 - 1 ≤ ((Finset.range (20 ^ 3)).filter fun p =>
    (Nat.digits 20 p).reverse = Nat.digits 20 p ∧ 20 < p ∧ p.Prime).card := by
  refine le_trans ?_ (Finset.card_le_card (s := ({401, 421, 461, 521, 541, 601, 641, 661, 701, 761, 1223, 1283, 1303, 1423, 1483, 1523, 1543, 1583, 2887} : Finset ℕ)) ?_)
  · first | rfl | decide | simp
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 20 1 0 401 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 20 1 1 421 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 20 1 3 461 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 20 1 6 521 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 20 1 7 541 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 20 1 10 601 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 20 1 12 641 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 20 1 13 661 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 20 1 15 701 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 20 1 18 761 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 20 3 1 1223 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 20 3 4 1283 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 20 3 5 1303 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 20 3 11 1423 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 20 3 14 1483 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 20 3 16 1523 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 20 3 17 1543 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 20 3 19 1583 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 20 7 4 2887 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩

theorem case21 : 21 - 1 ≤ ((Finset.range (21 ^ 3)).filter fun p =>
    (Nat.digits 21 p).reverse = Nat.digits 21 p ∧ 21 < p ∧ p.Prime).card := by
  refine le_trans ?_ (Finset.card_le_card (s := ({463, 547, 631, 673, 757, 947, 1031, 1283, 1789, 1831, 1873, 1999, 2083, 2273, 2357, 2399, 2441, 2609, 3557, 3767} : Finset ℕ)) ?_)
  · first | rfl | decide | simp
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 21 1 1 463 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 21 1 5 547 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 21 1 9 631 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 21 1 11 673 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 21 1 15 757 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 21 2 3 947 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 21 2 7 1031 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 21 2 19 1283 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 21 4 1 1789 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 21 4 3 1831 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 21 4 5 1873 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 21 4 11 1999 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 21 4 15 2083 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 21 5 3 2273 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 21 5 7 2357 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 21 5 9 2399 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 21 5 11 2441 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 21 5 19 2609 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 21 8 1 3557 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 21 8 11 3767 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩

theorem case22 : 22 - 1 ≤ ((Finset.range (22 ^ 3)).filter fun p =>
    (Nat.digits 22 p).reverse = Nat.digits 22 p ∧ 22 < p ∧ p.Prime).card := by
  refine le_trans ?_ (Finset.card_le_card (s := ({617, 661, 683, 727, 859, 881, 947, 1499, 1543, 1609, 1697, 1741, 1873, 2447, 2557, 2579, 2689, 2711, 2777, 2843, 2887} : Finset ℕ)) ?_)
  · first | rfl | decide | simp
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 22 1 6 617 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 22 1 8 661 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 22 1 9 683 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 22 1 11 727 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 22 1 17 859 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 22 1 18 881 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 22 1 21 947 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 22 3 2 1499 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 22 3 4 1543 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 22 3 7 1609 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 22 3 11 1697 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 22 3 13 1741 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 22 3 19 1873 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 22 5 1 2447 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 22 5 6 2557 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 22 5 7 2579 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 22 5 12 2689 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 22 5 13 2711 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 22 5 16 2777 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 22 5 19 2843 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 22 5 21 2887 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩

theorem case23 : 23 - 1 ≤ ((Finset.range (23 ^ 3)).filter fun p =>
    (Nat.digits 23 p).reverse = Nat.digits 23 p ∧ 23 < p ∧ p.Prime).card := by
  refine le_trans ?_ (Finset.card_le_card (s := ({599, 691, 829, 967, 1013, 1129, 1451, 1543, 1613, 1889, 2027, 2143, 2281, 2557, 2719, 2857, 2903, 3041, 3203, 3433, 3571, 3617} : Finset ℕ)) ?_)
  · first | rfl | decide | simp
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 23 1 3 599 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 23 1 7 691 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 23 1 13 829 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 23 1 19 967 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 23 1 21 1013 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 23 2 3 1129 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 23 2 17 1451 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 23 2 21 1543 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 23 3 1 1613 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 23 3 13 1889 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 23 3 19 2027 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 23 4 1 2143 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 23 4 7 2281 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 23 4 19 2557 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 23 5 3 2719 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 23 5 9 2857 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 23 5 11 2903 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 23 5 17 3041 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 23 6 1 3203 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 23 6 11 3433 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 23 6 17 3571 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), PalBase.pal3' 23 6 19 3617 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩

end PalBase

theorem OMA.solution : OMA.R_oeis_a331807_R2.H1 := by
  unfold OMA.R_oeis_a331807_R2.H1
  intro n h2 h24
  interval_cases n
  · exact PalBase.case2
  · exact PalBase.case3
  · exact PalBase.case4
  · exact PalBase.case5
  · exact PalBase.case6
  · exact PalBase.case7
  · exact PalBase.case8
  · exact PalBase.case9
  · exact PalBase.case10
  · exact PalBase.case11
  · exact PalBase.case12
  · exact PalBase.case13
  · exact PalBase.case14
  · exact PalBase.case15
  · exact PalBase.case16
  · exact PalBase.case17
  · exact PalBase.case18
  · exact PalBase.case19
  · exact PalBase.case20
  · exact PalBase.case21
  · exact PalBase.case22
  · exact PalBase.case23
