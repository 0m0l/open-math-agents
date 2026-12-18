import OMAReductions.R_oeis_a308950_R1
import Mathlib

/-
  Every n with 1500 < n ≤ 1650 has 6n ± 1 = p + 2^k 3^m with p prime and k, m ≥ 1.
  The leftover is every n > 1650.
-/

namespace OMA.R_oeis_a308950_R1_H2_R1

private theorem exists_1501 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1501 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9001, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8999, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1502 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1502 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9007, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8849, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1503 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1503 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9013, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9011, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1504 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1504 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9007, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8969, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1505 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1505 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9013, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9011, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1506 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1506 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨4663, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9029, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1507 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1507 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9007, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7583, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1508 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1508 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9043, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9041, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1509 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1509 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9049, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8999, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1510 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1510 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9043, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9041, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1511 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1511 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9049, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9059, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1512 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1512 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9067, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9059, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1513 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1513 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨7621, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9059, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1514 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1514 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9067, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9029, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1515 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1515 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨8929, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8117, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1516 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1516 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9091, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9041, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1517 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1517 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9049, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7643, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1518 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1518 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9103, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7649, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1519 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1519 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9109, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9059, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1520 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1520 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9103, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9011, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1521 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1521 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9109, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8963, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1522 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1522 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9127, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8969, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1523 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1523 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9133, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9029, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1524 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1524 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9127, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9137, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1525 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1525 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9133, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8663, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1526 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1526 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9151, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9137, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1527 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1527 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9157, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8999, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1528 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1528 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9151, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9161, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1529 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1529 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9157, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9011, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1530 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1530 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9127, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9173, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1531 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1531 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9181, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8699, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1532 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1532 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9187, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9173, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1533 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1533 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9181, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9161, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1534 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1534 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9199, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9041, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1535 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1535 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9157, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9203, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1536 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1536 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9199, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9209, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1537 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1537 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨8737, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9203, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1538 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1538 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9067, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9221, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1539 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1539 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9181, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9227, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1540 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1540 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9187, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9221, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1541 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1541 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9241, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9239, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1542 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1542 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9199, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7793, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1543 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1543 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9241, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9239, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1544 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1544 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9103, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9257, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1545 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1545 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9109, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8783, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1546 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1546 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨4903, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9257, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1547 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1547 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9277, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9227, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1548 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1548 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9283, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9281, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1549 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1549 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9277, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9239, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1550 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1550 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9283, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9293, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1551 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1551 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨8821, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8819, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1552 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1552 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9151, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9293, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1553 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1553 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9157, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9311, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1554 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1554 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9319, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9161, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1555 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1555 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9277, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9323, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1556 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1556 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9319, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9281, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1557 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1557 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9337, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9323, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1558 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1558 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9343, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9341, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1559 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1559 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9349, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8867, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1560 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1560 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9343, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9341, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1561 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1561 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9349, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9311, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1562 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1562 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9319, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9209, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1563 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1563 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨8893, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9371, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1564 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1564 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨7927, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9377, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1565 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1565 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9337, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9371, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1566 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1566 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9391, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9377, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1567 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1567 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9397, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9239, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1568 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1568 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9403, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7949, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1569 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1569 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9397, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5039, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1570 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1570 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9403, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9413, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1571 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1571 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9421, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9419, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1572 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1572 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨5059, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9413, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1573 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1573 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9433, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9431, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1574 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1574 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9439, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9437, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1575 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1575 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9433, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9431, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1576 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1576 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9439, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9437, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1577 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1577 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨6547, 2, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5087, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1578 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1578 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9463, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9461, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1579 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1579 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9421, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9467, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1580 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1580 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9463, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9473, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1581 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1581 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9433, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9479, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1582 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1582 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9439, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9473, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1583 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1583 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9337, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9491, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1584 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1584 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9343, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9497, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1585 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1585 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9349, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9491, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1586 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1586 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9511, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9497, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1587 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1587 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9511, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9467, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1588 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1588 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9511, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9521, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1589 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1589 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9049, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9479, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1590 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1590 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨5167, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9533, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1591 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1591 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨8089, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9539, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1592 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1592 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9547, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9533, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1593 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1593 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9397, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9551, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1594 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1594 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9547, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5189, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1595 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1595 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨5197, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9551, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1596 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1596 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9091, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9521, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1597 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1597 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9421, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9419, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1598 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1598 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9103, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9533, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1599 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1599 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9433, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9587, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1600 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1600 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9547, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9437, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1601 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1601 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9601, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9587, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1602 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1602 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9127, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5237, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1603 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1603 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9613, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9293, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1604 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1604 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9619, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9461, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1605 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1605 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9613, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9623, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1606 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1606 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9631, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9629, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1607 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1607 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9157, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9623, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1608 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1608 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9643, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9629, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1609 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1609 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9649, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9491, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1610 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1610 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9643, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9497, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1611 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1611 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9661, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9629, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1612 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1612 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9619, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5297, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1613 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1613 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9661, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9623, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1614 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1614 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9679, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9677, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1615 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1615 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨8233, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9203, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1616 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1616 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9679, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9689, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1617 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1617 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9697, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9539, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1618 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1618 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9547, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9689, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1619 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1619 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9697, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9551, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1620 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1620 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨8263, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8747, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1621 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1621 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9721, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9719, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1622 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1622 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9679, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9677, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1623 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1623 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9733, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9719, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1624 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1624 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9739, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9689, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1625 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1625 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9733, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9743, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1626 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1626 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9739, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9749, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1627 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1627 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9601, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9743, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1628 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1628 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9283, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9749, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1629 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1629 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9769, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9767, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1630 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1630 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9619, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9293, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1631 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1631 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9781, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9767, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1632 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1632 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9787, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9629, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1633 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1633 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9781, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9791, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1634 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1634 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9787, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9749, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1635 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1635 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9649, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9803, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1636 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1636 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9811, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5441, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1637 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1637 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9817, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9803, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1638 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1638 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9811, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9341, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1639 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1639 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9829, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8861, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1640 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1640 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9787, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9833, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1641 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1641 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9829, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9839, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1642 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1642 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨5479, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9833, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1643 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1643 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9697, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9851, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1644 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1644 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9859, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9857, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1645 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1645 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9817, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9851, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1646 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1646 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9871, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9857, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1647 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1647 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9829, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9719, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1648 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1648 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9883, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9833, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1649 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1649 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9733, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9887, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1650 :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * ((1650 : ℕ) : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rintro r (rfl | rfl)
  · exact ⟨9883, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9413, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1501_1520 (n : ℕ) (hlo : 1501 ≤ n) (hhi : n ≤ 1520) :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (n : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  interval_cases n
  · exact exists_1501
  · exact exists_1502
  · exact exists_1503
  · exact exists_1504
  · exact exists_1505
  · exact exists_1506
  · exact exists_1507
  · exact exists_1508
  · exact exists_1509
  · exact exists_1510
  · exact exists_1511
  · exact exists_1512
  · exact exists_1513
  · exact exists_1514
  · exact exists_1515
  · exact exists_1516
  · exact exists_1517
  · exact exists_1518
  · exact exists_1519
  · exact exists_1520
private theorem exists_block_1521_1540 (n : ℕ) (hlo : 1521 ≤ n) (hhi : n ≤ 1540) :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (n : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  interval_cases n
  · exact exists_1521
  · exact exists_1522
  · exact exists_1523
  · exact exists_1524
  · exact exists_1525
  · exact exists_1526
  · exact exists_1527
  · exact exists_1528
  · exact exists_1529
  · exact exists_1530
  · exact exists_1531
  · exact exists_1532
  · exact exists_1533
  · exact exists_1534
  · exact exists_1535
  · exact exists_1536
  · exact exists_1537
  · exact exists_1538
  · exact exists_1539
  · exact exists_1540
private theorem exists_block_1541_1560 (n : ℕ) (hlo : 1541 ≤ n) (hhi : n ≤ 1560) :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (n : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  interval_cases n
  · exact exists_1541
  · exact exists_1542
  · exact exists_1543
  · exact exists_1544
  · exact exists_1545
  · exact exists_1546
  · exact exists_1547
  · exact exists_1548
  · exact exists_1549
  · exact exists_1550
  · exact exists_1551
  · exact exists_1552
  · exact exists_1553
  · exact exists_1554
  · exact exists_1555
  · exact exists_1556
  · exact exists_1557
  · exact exists_1558
  · exact exists_1559
  · exact exists_1560
private theorem exists_block_1561_1580 (n : ℕ) (hlo : 1561 ≤ n) (hhi : n ≤ 1580) :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (n : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  interval_cases n
  · exact exists_1561
  · exact exists_1562
  · exact exists_1563
  · exact exists_1564
  · exact exists_1565
  · exact exists_1566
  · exact exists_1567
  · exact exists_1568
  · exact exists_1569
  · exact exists_1570
  · exact exists_1571
  · exact exists_1572
  · exact exists_1573
  · exact exists_1574
  · exact exists_1575
  · exact exists_1576
  · exact exists_1577
  · exact exists_1578
  · exact exists_1579
  · exact exists_1580
private theorem exists_block_1581_1600 (n : ℕ) (hlo : 1581 ≤ n) (hhi : n ≤ 1600) :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (n : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  interval_cases n
  · exact exists_1581
  · exact exists_1582
  · exact exists_1583
  · exact exists_1584
  · exact exists_1585
  · exact exists_1586
  · exact exists_1587
  · exact exists_1588
  · exact exists_1589
  · exact exists_1590
  · exact exists_1591
  · exact exists_1592
  · exact exists_1593
  · exact exists_1594
  · exact exists_1595
  · exact exists_1596
  · exact exists_1597
  · exact exists_1598
  · exact exists_1599
  · exact exists_1600
private theorem exists_block_1601_1620 (n : ℕ) (hlo : 1601 ≤ n) (hhi : n ≤ 1620) :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (n : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  interval_cases n
  · exact exists_1601
  · exact exists_1602
  · exact exists_1603
  · exact exists_1604
  · exact exists_1605
  · exact exists_1606
  · exact exists_1607
  · exact exists_1608
  · exact exists_1609
  · exact exists_1610
  · exact exists_1611
  · exact exists_1612
  · exact exists_1613
  · exact exists_1614
  · exact exists_1615
  · exact exists_1616
  · exact exists_1617
  · exact exists_1618
  · exact exists_1619
  · exact exists_1620
private theorem exists_block_1621_1640 (n : ℕ) (hlo : 1621 ≤ n) (hhi : n ≤ 1640) :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (n : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  interval_cases n
  · exact exists_1621
  · exact exists_1622
  · exact exists_1623
  · exact exists_1624
  · exact exists_1625
  · exact exists_1626
  · exact exists_1627
  · exact exists_1628
  · exact exists_1629
  · exact exists_1630
  · exact exists_1631
  · exact exists_1632
  · exact exists_1633
  · exact exists_1634
  · exact exists_1635
  · exact exists_1636
  · exact exists_1637
  · exact exists_1638
  · exact exists_1639
  · exact exists_1640
private theorem exists_block_1641_1650 (n : ℕ) (hlo : 1641 ≤ n) (hhi : n ≤ 1650) :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (n : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  interval_cases n
  · exact exists_1641
  · exact exists_1642
  · exact exists_1643
  · exact exists_1644
  · exact exists_1645
  · exact exists_1646
  · exact exists_1647
  · exact exists_1648
  · exact exists_1649
  · exact exists_1650

private theorem exists_of_range (n : ℕ) (hn : 1500 < n) (hN : n ≤ 1650) :
    ∀ r : ℤ, (r = 1 ∨ r = -1) → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (n : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases Nat.lt_or_ge n 1521 with h1521 | h1521
  · exact exists_block_1501_1520 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1521)
  rcases Nat.lt_or_ge n 1541 with h1541 | h1541
  · exact exists_block_1521_1540 n h1521 (Nat.lt_succ_iff.mp h1541)
  rcases Nat.lt_or_ge n 1561 with h1561 | h1561
  · exact exists_block_1541_1560 n h1541 (Nat.lt_succ_iff.mp h1561)
  rcases Nat.lt_or_ge n 1581 with h1581 | h1581
  · exact exists_block_1561_1580 n h1561 (Nat.lt_succ_iff.mp h1581)
  rcases Nat.lt_or_ge n 1601 with h1601 | h1601
  · exact exists_block_1581_1600 n h1581 (Nat.lt_succ_iff.mp h1601)
  rcases Nat.lt_or_ge n 1621 with h1621 | h1621
  · exact exists_block_1601_1620 n h1601 (Nat.lt_succ_iff.mp h1621)
  rcases Nat.lt_or_ge n 1641 with h1641 | h1641
  · exact exists_block_1621_1640 n h1621 (Nat.lt_succ_iff.mp h1641)
  exact exists_block_1641_1650 n h1641 hN

def H1 : Prop :=
  ∀ r : ℤ, (r = 1 ∨ r = -1) → ∀ n : ℕ, 1500 < n → n ≤ 1650 → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (n : ℤ) + r = p + 2 ^ k * 3 ^ m

def H2 : Prop :=
  ∀ r : ℤ, (r = 1 ∨ r = -1) → ∀ n : ℕ, 1650 < n → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (n : ℤ) + r = p + 2 ^ k * 3 ^ m

theorem H1_holds : H1 := by
  intro r hr n hn hN
  exact exists_of_range n hn hN r hr

theorem main : H1 → H2 → OMA.R_oeis_a308950_R1.H2 := by
  intro h1 h2 r hr n hn
  rcases Nat.lt_or_ge 1650 n with h | h
  · exact h2 r hr n h
  · exact h1 r hr n hn h

end OMA.R_oeis_a308950_R1_H2_R1
