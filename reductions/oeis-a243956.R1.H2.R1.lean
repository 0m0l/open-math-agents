import OMAReductions.R_oeis_a243956_R1
import Mathlib

/-
  Every n with 1701 < n ≤ 1851 is i + j with 0 < i, 0 < j and both 6i±1 and 6j±1 prime.
  The leftover is the same claim for every n > 1851.
-/

namespace OMA.R_oeis_a243956_R1_H2_R1

private theorem exists_1702 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1702 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨12, 1690, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1703 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1703 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨25, 1678, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1704 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1704 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨147, 1557, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1705 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1705 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨23, 1682, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1706 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1706 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨33, 1673, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1707 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1707 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨17, 1690, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1708 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1708 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨18, 1690, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1709 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1709 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨137, 1572, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1710 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1710 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨32, 1678, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1711 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1711 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨33, 1678, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1712 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1712 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨30, 1682, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1713 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1713 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨1, 1712, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1714 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1714 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨2, 1712, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1715 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1715 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨3, 1712, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1716 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1716 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨38, 1678, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1717 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1717 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨5, 1712, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1718 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1718 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨1, 1717, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1719 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1719 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨2, 1717, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1720 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1720 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨3, 1717, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1721 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1721 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨248, 1473, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1722 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1722 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨5, 1717, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1723 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1723 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨1, 1722, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1724 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1724 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨2, 1722, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1725 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1725 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨3, 1722, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1726 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1726 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨58, 1668, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1727 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1727 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨5, 1722, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1728 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1728 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨38, 1690, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1729 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1729 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨7, 1722, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1730 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1730 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨18, 1712, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1731 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1731 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨58, 1673, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1732 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1732 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨10, 1722, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1733 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1733 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨238, 1495, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1734 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1734 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨12, 1722, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1735 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1735 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨18, 1717, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1736 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1736 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨58, 1678, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1737 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1737 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨25, 1712, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1738 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1738 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨70, 1668, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1739 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1739 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨1, 1738, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1740 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1740 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨2, 1738, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1741 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1741 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨3, 1738, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1742 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1742 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨25, 1717, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1743 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1743 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨5, 1738, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1744 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1744 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨1, 1743, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1745 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1745 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨2, 1743, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1746 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1746 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨3, 1743, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1747 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1747 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨25, 1722, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1748 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1748 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨5, 1743, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1749 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1749 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨32, 1717, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1750 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1750 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨7, 1743, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1751 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1751 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨1, 1750, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1752 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1752 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨2, 1750, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1753 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1753 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨3, 1750, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1754 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1754 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨32, 1722, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1755 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1755 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨5, 1750, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1756 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1756 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨1, 1755, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1757 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1757 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨2, 1755, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1758 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1758 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨3, 1755, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1759 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1759 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨47, 1712, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1760 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1760 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨5, 1755, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1761 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1761 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨18, 1743, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1762 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1762 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨7, 1755, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1763 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1763 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨25, 1738, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1764 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1764 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨47, 1717, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1765 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1765 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨10, 1755, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1766 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1766 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨23, 1743, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1767 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1767 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨12, 1755, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1768 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1768 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨18, 1750, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1769 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1769 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨47, 1722, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1770 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1770 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨32, 1738, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1771 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1771 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨33, 1738, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1772 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1772 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨17, 1755, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1773 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1773 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨18, 1755, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1774 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1774 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨52, 1722, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1775 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1775 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨25, 1750, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1776 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1776 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨33, 1743, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1777 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1777 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨87, 1690, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1778 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1778 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨23, 1755, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1779 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1779 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨397, 1382, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1780 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1780 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨25, 1755, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1781 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1781 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨38, 1743, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1782 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1782 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨32, 1750, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1783 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1783 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨33, 1750, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1784 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1784 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨72, 1712, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1785 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1785 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨30, 1755, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1786 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1786 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨1, 1785, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1787 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1787 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨2, 1785, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1788 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1788 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨3, 1785, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1789 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1789 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨72, 1717, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1790 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1790 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨5, 1785, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1791 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1791 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨443, 1348, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1792 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1792 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨7, 1785, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1793 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1793 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨38, 1755, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1794 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1794 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨72, 1722, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1795 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1795 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨10, 1785, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1796 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1796 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨58, 1738, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1797 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1797 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨12, 1785, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1798 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1798 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨143, 1655, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1799 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1799 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨77, 1722, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1800 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1800 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨45, 1755, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1801 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1801 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨58, 1743, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1802 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1802 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨17, 1785, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1803 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1803 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨18, 1785, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1804 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1804 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨87, 1717, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1805 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1805 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨137, 1668, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1806 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1806 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨138, 1668, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1807 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1807 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨52, 1755, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1808 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1808 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨23, 1785, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1809 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1809 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨87, 1722, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1810 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1810 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨25, 1785, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1811 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1811 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨1, 1810, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1812 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1812 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨2, 1810, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1813 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1813 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨3, 1810, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1814 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1814 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨242, 1572, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1815 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1815 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨5, 1810, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1816 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1816 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨1, 1815, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1817 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1817 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨2, 1815, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1818 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1818 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨3, 1815, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1819 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1819 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨107, 1712, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1820 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1820 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨5, 1815, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1821 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1821 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨143, 1678, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1822 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1822 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨7, 1815, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1823 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1823 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨38, 1785, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1824 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1824 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨1, 1823, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1825 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1825 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨2, 1823, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1826 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1826 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨3, 1823, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1827 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1827 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨12, 1815, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1828 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1828 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨5, 1823, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1829 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1829 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨107, 1722, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1830 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1830 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨7, 1823, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1831 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1831 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨588, 1243, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1832 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1832 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨17, 1815, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1833 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1833 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨10, 1823, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1834 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1834 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨287, 1547, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1835 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1835 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨12, 1823, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1836 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1836 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨543, 1293, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1837 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1837 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨52, 1785, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1838 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1838 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨23, 1815, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1839 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1839 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨467, 1372, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1840 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1840 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨17, 1823, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1841 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1841 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨18, 1823, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1842 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1842 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨32, 1810, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1843 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1843 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨33, 1810, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1844 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1844 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨1, 1843, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1845 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1845 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨2, 1843, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1846 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1846 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨1, 1845, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1847 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1847 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨2, 1845, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1848 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1848 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨3, 1845, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1849 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1849 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨137, 1712, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1850 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1850 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨5, 1845, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1851 :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = 1851 ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  refine ⟨238, 1613, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem exists_block_1702_1721 (n : ℕ) (hlo : 1702 ≤ n) (hhi : n ≤ 1721) (h701 : 701 < n) :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = n ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  interval_cases n
  · exact exists_1702
  · exact exists_1703
  · exact exists_1704
  · exact exists_1705
  · exact exists_1706
  · exact exists_1707
  · exact exists_1708
  · exact exists_1709
  · exact exists_1710
  · exact exists_1711
  · exact exists_1712
  · exact exists_1713
  · exact exists_1714
  · exact exists_1715
  · exact exists_1716
  · exact exists_1717
  · exact exists_1718
  · exact exists_1719
  · exact exists_1720
  · exact exists_1721
private theorem exists_block_1722_1741 (n : ℕ) (hlo : 1722 ≤ n) (hhi : n ≤ 1741) (h701 : 701 < n) :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = n ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  interval_cases n
  · exact exists_1722
  · exact exists_1723
  · exact exists_1724
  · exact exists_1725
  · exact exists_1726
  · exact exists_1727
  · exact exists_1728
  · exact exists_1729
  · exact exists_1730
  · exact exists_1731
  · exact exists_1732
  · exact exists_1733
  · exact exists_1734
  · exact exists_1735
  · exact exists_1736
  · exact exists_1737
  · exact exists_1738
  · exact exists_1739
  · exact exists_1740
  · exact exists_1741
private theorem exists_block_1742_1761 (n : ℕ) (hlo : 1742 ≤ n) (hhi : n ≤ 1761) (h701 : 701 < n) :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = n ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  interval_cases n
  · exact exists_1742
  · exact exists_1743
  · exact exists_1744
  · exact exists_1745
  · exact exists_1746
  · exact exists_1747
  · exact exists_1748
  · exact exists_1749
  · exact exists_1750
  · exact exists_1751
  · exact exists_1752
  · exact exists_1753
  · exact exists_1754
  · exact exists_1755
  · exact exists_1756
  · exact exists_1757
  · exact exists_1758
  · exact exists_1759
  · exact exists_1760
  · exact exists_1761
private theorem exists_block_1762_1781 (n : ℕ) (hlo : 1762 ≤ n) (hhi : n ≤ 1781) (h701 : 701 < n) :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = n ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  interval_cases n
  · exact exists_1762
  · exact exists_1763
  · exact exists_1764
  · exact exists_1765
  · exact exists_1766
  · exact exists_1767
  · exact exists_1768
  · exact exists_1769
  · exact exists_1770
  · exact exists_1771
  · exact exists_1772
  · exact exists_1773
  · exact exists_1774
  · exact exists_1775
  · exact exists_1776
  · exact exists_1777
  · exact exists_1778
  · exact exists_1779
  · exact exists_1780
  · exact exists_1781
private theorem exists_block_1782_1801 (n : ℕ) (hlo : 1782 ≤ n) (hhi : n ≤ 1801) (h701 : 701 < n) :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = n ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  interval_cases n
  · exact exists_1782
  · exact exists_1783
  · exact exists_1784
  · exact exists_1785
  · exact exists_1786
  · exact exists_1787
  · exact exists_1788
  · exact exists_1789
  · exact exists_1790
  · exact exists_1791
  · exact exists_1792
  · exact exists_1793
  · exact exists_1794
  · exact exists_1795
  · exact exists_1796
  · exact exists_1797
  · exact exists_1798
  · exact exists_1799
  · exact exists_1800
  · exact exists_1801
private theorem exists_block_1802_1821 (n : ℕ) (hlo : 1802 ≤ n) (hhi : n ≤ 1821) (h701 : 701 < n) :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = n ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  interval_cases n
  · exact exists_1802
  · exact exists_1803
  · exact exists_1804
  · exact exists_1805
  · exact exists_1806
  · exact exists_1807
  · exact exists_1808
  · exact exists_1809
  · exact exists_1810
  · exact exists_1811
  · exact exists_1812
  · exact exists_1813
  · exact exists_1814
  · exact exists_1815
  · exact exists_1816
  · exact exists_1817
  · exact exists_1818
  · exact exists_1819
  · exact exists_1820
  · exact exists_1821
private theorem exists_block_1822_1841 (n : ℕ) (hlo : 1822 ≤ n) (hhi : n ≤ 1841) (h701 : 701 < n) :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = n ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  interval_cases n
  · exact exists_1822
  · exact exists_1823
  · exact exists_1824
  · exact exists_1825
  · exact exists_1826
  · exact exists_1827
  · exact exists_1828
  · exact exists_1829
  · exact exists_1830
  · exact exists_1831
  · exact exists_1832
  · exact exists_1833
  · exact exists_1834
  · exact exists_1835
  · exact exists_1836
  · exact exists_1837
  · exact exists_1838
  · exact exists_1839
  · exact exists_1840
  · exact exists_1841
private theorem exists_block_1842_1851 (n : ℕ) (hlo : 1842 ≤ n) (hhi : n ≤ 1851) (h701 : 701 < n) :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = n ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  interval_cases n
  · exact exists_1842
  · exact exists_1843
  · exact exists_1844
  · exact exists_1845
  · exact exists_1846
  · exact exists_1847
  · exact exists_1848
  · exact exists_1849
  · exact exists_1850
  · exact exists_1851

private theorem exists_of_range (n : ℕ) (hn : 1701 < n) (hN : n ≤ 1851) (h701 : 701 < n) :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = n ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  have hlo : 1702 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 1851 := hN
  rcases Nat.lt_or_ge n 1722 with hcut1722 | hcut1722
  · exact exists_block_1702_1721 n hlo (Nat.lt_succ_iff.mp hcut1722) h701
  rcases Nat.lt_or_ge n 1742 with hcut1742 | hcut1742
  · exact exists_block_1722_1741 n hcut1722 (Nat.lt_succ_iff.mp hcut1742) h701
  rcases Nat.lt_or_ge n 1762 with hcut1762 | hcut1762
  · exact exists_block_1742_1761 n hcut1742 (Nat.lt_succ_iff.mp hcut1762) h701
  rcases Nat.lt_or_ge n 1782 with hcut1782 | hcut1782
  · exact exists_block_1762_1781 n hcut1762 (Nat.lt_succ_iff.mp hcut1782) h701
  rcases Nat.lt_or_ge n 1802 with hcut1802 | hcut1802
  · exact exists_block_1782_1801 n hcut1782 (Nat.lt_succ_iff.mp hcut1802) h701
  rcases Nat.lt_or_ge n 1822 with hcut1822 | hcut1822
  · exact exists_block_1802_1821 n hcut1802 (Nat.lt_succ_iff.mp hcut1822) h701
  rcases Nat.lt_or_ge n 1842 with hcut1842 | hcut1842
  · exact exists_block_1822_1841 n hcut1822 (Nat.lt_succ_iff.mp hcut1842) h701
  exact exists_block_1842_1851 n hcut1842 hhi h701

def H1 : Prop :=
  ∀ n : ℕ, 701 < n → 1701 < n → n ≤ 1851 →
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = n ∧
      (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 701 < n → 1851 < n →
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = n ∧
      (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime

theorem H1_holds : H1 := by
  intro n h701 hn hN
  exact exists_of_range n hn hN h701

theorem main : H1 → H2 → OMA.R_oeis_a243956_R1.H2 := by
  intro h1 h2 n h701 hn
  rcases Nat.lt_or_ge 1851 n with h | h
  · exact h2 n h701 h
  · exact h1 n h701 hn h

end OMA.R_oeis_a243956_R1_H2_R1
