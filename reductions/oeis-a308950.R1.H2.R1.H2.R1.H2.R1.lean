import OMAReductions.R_oeis_a308950_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 1670 < n ≤ 1820 satisfies the leftover claim H2 of oeis-a308950.R1.H2.R1.H2.R1, by explicit witnesses.
  The leftover is every n > 1820.
-/

namespace OMA.R_oeis_a308950_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1671 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1671 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10009, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10007, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1672 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1672 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨9871, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8573, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1673 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1673 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨8581, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9551, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1674 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1674 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10039, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10037, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1675 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1675 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10039, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9887, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1676 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1676 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10039, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10037, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1677 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1677 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10009, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10007, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1678 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1678 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨9907, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10061, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1679 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1679 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10069, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10067, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1680 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1680 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨8623, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10061, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1681 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1681 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10069, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10079, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1682 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1682 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10039, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10037, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1683 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1683 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10093, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10091, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1684 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1684 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10099, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9941, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1685 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1685 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10093, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10103, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1686 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1686 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10111, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10061, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1687 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1687 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10069, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10103, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1688 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1688 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10111, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8669, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1689 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1689 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨9973, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10079, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1690 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1690 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨9817, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10133, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1691 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1691 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10141, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10139, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1692 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1692 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10099, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10133, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1693 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1693 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10141, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10151, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1694 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1694 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10159, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9677, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1695 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1695 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10009, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10163, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1696 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1696 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10159, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10169, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1697 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1697 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10177, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10163, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1698 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1698 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨8731, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10181, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1699 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1699 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10177, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10139, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1700 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1700 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10039, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10193, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1701 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1701 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨9721, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10151, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1702 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1702 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10159, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10193, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1703 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1703 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨9733, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10211, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1704 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1704 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨9739, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10169, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1705 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1705 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10177, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10223, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1706 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1706 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨8779, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10181, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1707 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1707 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨5869, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10223, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1708 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1708 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10243, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10193, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1709 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1709 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10093, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10247, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1710 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1710 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10243, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10253, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1711 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1711 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨9781, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10259, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1712 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1712 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10267, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10253, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1713 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1713 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10273, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10271, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1714 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1714 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10267, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10271, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1715 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1715 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10273, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10271, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1716 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1716 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10243, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10289, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1717 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1717 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10141, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10247, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1718 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1718 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10303, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10301, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1719 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1719 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨9829, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10259, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1720 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1720 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10303, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10313, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1721 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1721 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10321, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10271, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1722 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1722 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10321, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10313, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1723 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1723 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10333, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10331, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1724 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1724 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨9859, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10337, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1725 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1725 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10333, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10343, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1726 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1726 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10303, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10337, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1727 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1727 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10357, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10343, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1728 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1728 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨9883, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10313, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1729 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1729 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10369, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10211, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1730 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1730 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨8923, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10343, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1731 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1731 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10369, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10331, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1732 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1732 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨9907, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10337, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1733 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1733 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨8941, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10391, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1734 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1734 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10399, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6029, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1735 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1735 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10357, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10391, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1736 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1736 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10399, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10253, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1737 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1737 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10369, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10259, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1738 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1738 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10267, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9941, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1739 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1739 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10429, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10427, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1740 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1740 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨6067, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10433, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1741 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1741 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10429, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10427, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1742 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1742 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10399, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10433, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1743 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1743 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10453, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8999, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1744 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1744 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10459, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10457, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1745 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1745 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10453, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10463, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1746 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1746 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10459, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10457, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1747 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1747 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10477, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10463, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1748 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1748 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10477, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10433, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1749 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1749 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10477, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10487, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1750 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1750 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨9043, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10337, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1751 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1751 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10501, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10499, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1752 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1752 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10459, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10457, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1753 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1753 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10513, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10499, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1754 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1754 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10039, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10037, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1755 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1755 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10513, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10457, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1756 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1756 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10531, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10529, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1757 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1757 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10531, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10487, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1758 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1758 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10531, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10529, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1759 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1759 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10501, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10499, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1760 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1760 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10399, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9587, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1761 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1761 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10513, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10559, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1762 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1762 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10567, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6197, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1763 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1763 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10093, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10559, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1764 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1764 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10567, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10529, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1765 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1765 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10429, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10427, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1766 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1766 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10111, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10589, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1767 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1767 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10597, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10589, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1768 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1768 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨9151, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10601, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1769 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1769 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10597, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10607, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1770 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1770 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10567, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10613, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1771 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1771 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10141, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10607, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1772 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1772 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10627, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10613, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1773 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1773 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10477, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10631, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1774 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1774 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10639, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10589, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1775 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1775 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10597, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10631, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1776 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1776 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10651, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10601, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1777 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1777 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10657, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10607, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1778 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1778 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10663, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10613, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1779 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1779 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10657, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10667, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1780 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1780 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10663, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10193, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1781 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1781 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10651, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10667, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1782 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1782 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10687, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10529, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1783 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1783 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨9241, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10691, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1784 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1784 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10687, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6329, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1785 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1785 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10657, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10691, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1786 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1786 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10711, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10709, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1787 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1787 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10711, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10667, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1788 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1788 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10723, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10709, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1789 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1789 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10729, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10247, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1790 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1790 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10723, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10733, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1791 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1791 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10729, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10739, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1792 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1792 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10267, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10733, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1793 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1793 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10753, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10739, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1794 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1794 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10711, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10709, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1795 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1795 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10753, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10607, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1796 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1796 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10771, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10613, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1797 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1797 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10729, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9323, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1798 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1798 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10771, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10781, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1799 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1799 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10789, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10739, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1800 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1800 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10639, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10781, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1801 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1801 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10789, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10799, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1802 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1802 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10651, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10799, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1803 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1803 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10657, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10799, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1804 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1804 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10771, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10337, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1805 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1805 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10723, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10667, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1806 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1806 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10831, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10781, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1807 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1807 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10837, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10733, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1808 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1808 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10831, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6473, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1809 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1809 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10837, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10847, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1810 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1810 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨9403, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10853, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1811 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1811 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10861, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10859, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1812 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1812 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10867, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10853, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1813 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1813 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10861, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10859, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1814 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1814 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10867, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10847, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1815 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1815 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10837, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10883, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1816 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1816 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10891, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10889, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1817 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1817 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨6529, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10883, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1818 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1818 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10903, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10889, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1819 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1819 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10909, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10859, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1820 (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (1820 : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases hr with rfl | rfl
  · exact ⟨10903, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10433, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1671_1690 (n : ℕ) (hlo : 1671 ≤ n) (hhi : n ≤ 1690) (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (n : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  interval_cases n
  · exact exists_1671 r hr
  · exact exists_1672 r hr
  · exact exists_1673 r hr
  · exact exists_1674 r hr
  · exact exists_1675 r hr
  · exact exists_1676 r hr
  · exact exists_1677 r hr
  · exact exists_1678 r hr
  · exact exists_1679 r hr
  · exact exists_1680 r hr
  · exact exists_1681 r hr
  · exact exists_1682 r hr
  · exact exists_1683 r hr
  · exact exists_1684 r hr
  · exact exists_1685 r hr
  · exact exists_1686 r hr
  · exact exists_1687 r hr
  · exact exists_1688 r hr
  · exact exists_1689 r hr
  · exact exists_1690 r hr
private theorem exists_block_1691_1710 (n : ℕ) (hlo : 1691 ≤ n) (hhi : n ≤ 1710) (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (n : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  interval_cases n
  · exact exists_1691 r hr
  · exact exists_1692 r hr
  · exact exists_1693 r hr
  · exact exists_1694 r hr
  · exact exists_1695 r hr
  · exact exists_1696 r hr
  · exact exists_1697 r hr
  · exact exists_1698 r hr
  · exact exists_1699 r hr
  · exact exists_1700 r hr
  · exact exists_1701 r hr
  · exact exists_1702 r hr
  · exact exists_1703 r hr
  · exact exists_1704 r hr
  · exact exists_1705 r hr
  · exact exists_1706 r hr
  · exact exists_1707 r hr
  · exact exists_1708 r hr
  · exact exists_1709 r hr
  · exact exists_1710 r hr
private theorem exists_block_1711_1730 (n : ℕ) (hlo : 1711 ≤ n) (hhi : n ≤ 1730) (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (n : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  interval_cases n
  · exact exists_1711 r hr
  · exact exists_1712 r hr
  · exact exists_1713 r hr
  · exact exists_1714 r hr
  · exact exists_1715 r hr
  · exact exists_1716 r hr
  · exact exists_1717 r hr
  · exact exists_1718 r hr
  · exact exists_1719 r hr
  · exact exists_1720 r hr
  · exact exists_1721 r hr
  · exact exists_1722 r hr
  · exact exists_1723 r hr
  · exact exists_1724 r hr
  · exact exists_1725 r hr
  · exact exists_1726 r hr
  · exact exists_1727 r hr
  · exact exists_1728 r hr
  · exact exists_1729 r hr
  · exact exists_1730 r hr
private theorem exists_block_1731_1750 (n : ℕ) (hlo : 1731 ≤ n) (hhi : n ≤ 1750) (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (n : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  interval_cases n
  · exact exists_1731 r hr
  · exact exists_1732 r hr
  · exact exists_1733 r hr
  · exact exists_1734 r hr
  · exact exists_1735 r hr
  · exact exists_1736 r hr
  · exact exists_1737 r hr
  · exact exists_1738 r hr
  · exact exists_1739 r hr
  · exact exists_1740 r hr
  · exact exists_1741 r hr
  · exact exists_1742 r hr
  · exact exists_1743 r hr
  · exact exists_1744 r hr
  · exact exists_1745 r hr
  · exact exists_1746 r hr
  · exact exists_1747 r hr
  · exact exists_1748 r hr
  · exact exists_1749 r hr
  · exact exists_1750 r hr
private theorem exists_block_1751_1770 (n : ℕ) (hlo : 1751 ≤ n) (hhi : n ≤ 1770) (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (n : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  interval_cases n
  · exact exists_1751 r hr
  · exact exists_1752 r hr
  · exact exists_1753 r hr
  · exact exists_1754 r hr
  · exact exists_1755 r hr
  · exact exists_1756 r hr
  · exact exists_1757 r hr
  · exact exists_1758 r hr
  · exact exists_1759 r hr
  · exact exists_1760 r hr
  · exact exists_1761 r hr
  · exact exists_1762 r hr
  · exact exists_1763 r hr
  · exact exists_1764 r hr
  · exact exists_1765 r hr
  · exact exists_1766 r hr
  · exact exists_1767 r hr
  · exact exists_1768 r hr
  · exact exists_1769 r hr
  · exact exists_1770 r hr
private theorem exists_block_1771_1790 (n : ℕ) (hlo : 1771 ≤ n) (hhi : n ≤ 1790) (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (n : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  interval_cases n
  · exact exists_1771 r hr
  · exact exists_1772 r hr
  · exact exists_1773 r hr
  · exact exists_1774 r hr
  · exact exists_1775 r hr
  · exact exists_1776 r hr
  · exact exists_1777 r hr
  · exact exists_1778 r hr
  · exact exists_1779 r hr
  · exact exists_1780 r hr
  · exact exists_1781 r hr
  · exact exists_1782 r hr
  · exact exists_1783 r hr
  · exact exists_1784 r hr
  · exact exists_1785 r hr
  · exact exists_1786 r hr
  · exact exists_1787 r hr
  · exact exists_1788 r hr
  · exact exists_1789 r hr
  · exact exists_1790 r hr
private theorem exists_block_1791_1810 (n : ℕ) (hlo : 1791 ≤ n) (hhi : n ≤ 1810) (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (n : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  interval_cases n
  · exact exists_1791 r hr
  · exact exists_1792 r hr
  · exact exists_1793 r hr
  · exact exists_1794 r hr
  · exact exists_1795 r hr
  · exact exists_1796 r hr
  · exact exists_1797 r hr
  · exact exists_1798 r hr
  · exact exists_1799 r hr
  · exact exists_1800 r hr
  · exact exists_1801 r hr
  · exact exists_1802 r hr
  · exact exists_1803 r hr
  · exact exists_1804 r hr
  · exact exists_1805 r hr
  · exact exists_1806 r hr
  · exact exists_1807 r hr
  · exact exists_1808 r hr
  · exact exists_1809 r hr
  · exact exists_1810 r hr
private theorem exists_block_1811_1820 (n : ℕ) (hlo : 1811 ≤ n) (hhi : n ≤ 1820) (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (n : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  interval_cases n
  · exact exists_1811 r hr
  · exact exists_1812 r hr
  · exact exists_1813 r hr
  · exact exists_1814 r hr
  · exact exists_1815 r hr
  · exact exists_1816 r hr
  · exact exists_1817 r hr
  · exact exists_1818 r hr
  · exact exists_1819 r hr
  · exact exists_1820 r hr

private theorem exists_of_range (n : ℕ) (hn : 1670 < n) (hN : n ≤ 1820) (r : ℤ) (hr : r = 1 ∨ r = -1) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (n : ℤ) + r = p + 2 ^ k * 3 ^ m := by
  rcases Nat.lt_or_ge n 1691 with h1691 | h1691
  · exact exists_block_1671_1690 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1691) r hr
  rcases Nat.lt_or_ge n 1711 with h1711 | h1711
  · exact exists_block_1691_1710 n h1691 (Nat.lt_succ_iff.mp h1711) r hr
  rcases Nat.lt_or_ge n 1731 with h1731 | h1731
  · exact exists_block_1711_1730 n h1711 (Nat.lt_succ_iff.mp h1731) r hr
  rcases Nat.lt_or_ge n 1751 with h1751 | h1751
  · exact exists_block_1731_1750 n h1731 (Nat.lt_succ_iff.mp h1751) r hr
  rcases Nat.lt_or_ge n 1771 with h1771 | h1771
  · exact exists_block_1751_1770 n h1751 (Nat.lt_succ_iff.mp h1771) r hr
  rcases Nat.lt_or_ge n 1791 with h1791 | h1791
  · exact exists_block_1771_1790 n h1771 (Nat.lt_succ_iff.mp h1791) r hr
  rcases Nat.lt_or_ge n 1811 with h1811 | h1811
  · exact exists_block_1791_1810 n h1791 (Nat.lt_succ_iff.mp h1811) r hr
  exact exists_block_1811_1820 n h1811 hN r hr

def H1 : Prop :=
  ∀ r : ℤ, (r = 1 ∨ r = -1) → ∀ n : ℕ, 1670 < n → n ≤ 1820 →
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (n : ℤ) + r = p + 2 ^ k * 3 ^ m

def H2 : Prop :=
  ∀ r : ℤ, (r = 1 ∨ r = -1) → ∀ n : ℕ, 1820 < n →
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (n : ℤ) + r = p + 2 ^ k * 3 ^ m

theorem H1_holds : H1 := by
  intro r hr n hn hN
  exact exists_of_range n hn hN r hr

theorem main : H1 → H2 → OMA.R_oeis_a308950_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 r hr n hn
  rcases Nat.lt_or_ge 1820 n with h | h
  · exact h2 r hr n h
  · exact h1 r hr n hn h

end OMA.R_oeis_a308950_R1_H2_R1_H2_R1_H2_R1
