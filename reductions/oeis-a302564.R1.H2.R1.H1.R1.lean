import OMAReductions.R_oeis_a302564_R1_H2_R1
import Mathlib

/-
  Every m with 1667 ≤ m ≤ 1866 has a + 2*b + 1 = m with 6*a+5 and 6*b+1 prime.
  The leftover is every m > 1866.
-/

namespace OMA.R_oeis_a302564_R1_H2_R1_H1_R1

open OMA.R_oeis_a302564_R1_H2_R1

private theorem exists_1667 : ∃ a b : ℕ, a + 2 * b + 1 = 1667 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1656, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1668 : ∃ a b : ℕ, a + 2 * b + 1 = 1668 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1653, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1669 : ∃ a b : ℕ, a + 2 * b + 1 = 1669 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1656, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1670 : ∃ a b : ℕ, a + 2 * b + 1 = 1670 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1667, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1671 : ∃ a b : ℕ, a + 2 * b + 1 = 1671 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1656, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1672 : ∃ a b : ℕ, a + 2 * b + 1 = 1672 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1667, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1673 : ∃ a b : ℕ, a + 2 * b + 1 = 1673 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1638, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1674 : ∃ a b : ℕ, a + 2 * b + 1 = 1674 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1667, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1675 : ∃ a b : ℕ, a + 2 * b + 1 = 1675 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1672, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1676 : ∃ a b : ℕ, a + 2 * b + 1 = 1676 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1653, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1677 : ∃ a b : ℕ, a + 2 * b + 1 = 1677 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1672, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1678 : ∃ a b : ℕ, a + 2 * b + 1 = 1678 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1667, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1679 : ∃ a b : ℕ, a + 2 * b + 1 = 1679 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1676, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1680 : ∃ a b : ℕ, a + 2 * b + 1 = 1680 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1677, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1681 : ∃ a b : ℕ, a + 2 * b + 1 = 1681 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1676, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1682 : ∃ a b : ℕ, a + 2 * b + 1 = 1682 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1679, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1683 : ∃ a b : ℕ, a + 2 * b + 1 = 1683 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1676, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1684 : ∃ a b : ℕ, a + 2 * b + 1 = 1684 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1681, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1685 : ∃ a b : ℕ, a + 2 * b + 1 = 1685 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1672, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1686 : ∃ a b : ℕ, a + 2 * b + 1 = 1686 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1683, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1687 : ∃ a b : ℕ, a + 2 * b + 1 = 1687 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1676, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1688 : ∃ a b : ℕ, a + 2 * b + 1 = 1688 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1683, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1689 : ∃ a b : ℕ, a + 2 * b + 1 = 1689 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1676, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1690 : ∃ a b : ℕ, a + 2 * b + 1 = 1690 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1683, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1691 : ∃ a b : ℕ, a + 2 * b + 1 = 1691 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1688, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1692 : ∃ a b : ℕ, a + 2 * b + 1 = 1692 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1689, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1693 : ∃ a b : ℕ, a + 2 * b + 1 = 1693 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1688, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1694 : ∃ a b : ℕ, a + 2 * b + 1 = 1694 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1691, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1695 : ∃ a b : ℕ, a + 2 * b + 1 = 1695 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1688, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1696 : ∃ a b : ℕ, a + 2 * b + 1 = 1696 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1693, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1697 : ∃ a b : ℕ, a + 2 * b + 1 = 1697 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1694, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1698 : ∃ a b : ℕ, a + 2 * b + 1 = 1698 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1693, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1699 : ∃ a b : ℕ, a + 2 * b + 1 = 1699 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1696, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1700 : ∃ a b : ℕ, a + 2 * b + 1 = 1700 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1693, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1701 : ∃ a b : ℕ, a + 2 * b + 1 = 1701 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1698, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1702 : ∃ a b : ℕ, a + 2 * b + 1 = 1702 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1691, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1703 : ∃ a b : ℕ, a + 2 * b + 1 = 1703 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1698, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1704 : ∃ a b : ℕ, a + 2 * b + 1 = 1704 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1701, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1705 : ∃ a b : ℕ, a + 2 * b + 1 = 1705 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1698, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1706 : ∃ a b : ℕ, a + 2 * b + 1 = 1706 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1703, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1707 : ∃ a b : ℕ, a + 2 * b + 1 = 1707 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1696, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1708 : ∃ a b : ℕ, a + 2 * b + 1 = 1708 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1703, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1709 : ∃ a b : ℕ, a + 2 * b + 1 = 1709 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1698, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1710 : ∃ a b : ℕ, a + 2 * b + 1 = 1710 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1707, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1711 : ∃ a b : ℕ, a + 2 * b + 1 = 1711 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1708, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1712 : ∃ a b : ℕ, a + 2 * b + 1 = 1712 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1709, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1713 : ∃ a b : ℕ, a + 2 * b + 1 = 1713 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1708, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1714 : ∃ a b : ℕ, a + 2 * b + 1 = 1714 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1711, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1715 : ∃ a b : ℕ, a + 2 * b + 1 = 1715 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1708, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1716 : ∃ a b : ℕ, a + 2 * b + 1 = 1716 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1711, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1717 : ∃ a b : ℕ, a + 2 * b + 1 = 1717 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1714, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1718 : ∃ a b : ℕ, a + 2 * b + 1 = 1718 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1711, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1719 : ∃ a b : ℕ, a + 2 * b + 1 = 1719 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1716, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1720 : ∃ a b : ℕ, a + 2 * b + 1 = 1720 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1709, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1721 : ∃ a b : ℕ, a + 2 * b + 1 = 1721 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1718, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1722 : ∃ a b : ℕ, a + 2 * b + 1 = 1722 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1711, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1723 : ∃ a b : ℕ, a + 2 * b + 1 = 1723 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1718, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1724 : ∃ a b : ℕ, a + 2 * b + 1 = 1724 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1721, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1725 : ∃ a b : ℕ, a + 2 * b + 1 = 1725 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1722, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1726 : ∃ a b : ℕ, a + 2 * b + 1 = 1726 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1723, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1727 : ∃ a b : ℕ, a + 2 * b + 1 = 1727 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1722, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1728 : ∃ a b : ℕ, a + 2 * b + 1 = 1728 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1723, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1729 : ∃ a b : ℕ, a + 2 * b + 1 = 1729 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1722, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1730 : ∃ a b : ℕ, a + 2 * b + 1 = 1730 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1723, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1731 : ∃ a b : ℕ, a + 2 * b + 1 = 1731 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1718, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1732 : ∃ a b : ℕ, a + 2 * b + 1 = 1732 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1721, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1733 : ∃ a b : ℕ, a + 2 * b + 1 = 1733 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1722, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1734 : ∃ a b : ℕ, a + 2 * b + 1 = 1734 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1731, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1735 : ∃ a b : ℕ, a + 2 * b + 1 = 1735 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1722, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1736 : ∃ a b : ℕ, a + 2 * b + 1 = 1736 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1731, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1737 : ∃ a b : ℕ, a + 2 * b + 1 = 1737 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1722, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1738 : ∃ a b : ℕ, a + 2 * b + 1 = 1738 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1731, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1739 : ∃ a b : ℕ, a + 2 * b + 1 = 1739 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1718, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1740 : ∃ a b : ℕ, a + 2 * b + 1 = 1740 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1737, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1741 : ∃ a b : ℕ, a + 2 * b + 1 = 1741 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1738, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1742 : ∃ a b : ℕ, a + 2 * b + 1 = 1742 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1737, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1743 : ∃ a b : ℕ, a + 2 * b + 1 = 1743 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1738, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1744 : ∃ a b : ℕ, a + 2 * b + 1 = 1744 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1737, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1745 : ∃ a b : ℕ, a + 2 * b + 1 = 1745 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1742, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1746 : ∃ a b : ℕ, a + 2 * b + 1 = 1746 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1743, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1747 : ∃ a b : ℕ, a + 2 * b + 1 = 1747 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1742, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1748 : ∃ a b : ℕ, a + 2 * b + 1 = 1748 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1743, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1749 : ∃ a b : ℕ, a + 2 * b + 1 = 1749 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1742, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1750 : ∃ a b : ℕ, a + 2 * b + 1 = 1750 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1747, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1751 : ∃ a b : ℕ, a + 2 * b + 1 = 1751 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1738, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1752 : ∃ a b : ℕ, a + 2 * b + 1 = 1752 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1749, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1753 : ∃ a b : ℕ, a + 2 * b + 1 = 1753 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1742, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1754 : ∃ a b : ℕ, a + 2 * b + 1 = 1754 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1749, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1755 : ∃ a b : ℕ, a + 2 * b + 1 = 1755 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1742, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1756 : ∃ a b : ℕ, a + 2 * b + 1 = 1756 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1749, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1757 : ∃ a b : ℕ, a + 2 * b + 1 = 1757 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1754, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1758 : ∃ a b : ℕ, a + 2 * b + 1 = 1758 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1747, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1759 : ∃ a b : ℕ, a + 2 * b + 1 = 1759 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1754, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1760 : ∃ a b : ℕ, a + 2 * b + 1 = 1760 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1749, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1761 : ∃ a b : ℕ, a + 2 * b + 1 = 1761 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1754, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1762 : ∃ a b : ℕ, a + 2 * b + 1 = 1762 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1759, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1763 : ∃ a b : ℕ, a + 2 * b + 1 = 1763 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1742, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1764 : ∃ a b : ℕ, a + 2 * b + 1 = 1764 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1759, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1765 : ∃ a b : ℕ, a + 2 * b + 1 = 1765 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1754, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1766 : ∃ a b : ℕ, a + 2 * b + 1 = 1766 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1759, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1767 : ∃ a b : ℕ, a + 2 * b + 1 = 1767 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1764, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1768 : ∃ a b : ℕ, a + 2 * b + 1 = 1768 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1747, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1769 : ∃ a b : ℕ, a + 2 * b + 1 = 1769 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1766, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1770 : ∃ a b : ℕ, a + 2 * b + 1 = 1770 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1767, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1771 : ∃ a b : ℕ, a + 2 * b + 1 = 1771 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1768, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1772 : ∃ a b : ℕ, a + 2 * b + 1 = 1772 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1767, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1773 : ∃ a b : ℕ, a + 2 * b + 1 = 1773 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1768, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1774 : ∃ a b : ℕ, a + 2 * b + 1 = 1774 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1771, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1775 : ∃ a b : ℕ, a + 2 * b + 1 = 1775 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1768, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1776 : ∃ a b : ℕ, a + 2 * b + 1 = 1776 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1771, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1777 : ∃ a b : ℕ, a + 2 * b + 1 = 1777 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1766, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1778 : ∃ a b : ℕ, a + 2 * b + 1 = 1778 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1771, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1779 : ∃ a b : ℕ, a + 2 * b + 1 = 1779 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1768, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1780 : ∃ a b : ℕ, a + 2 * b + 1 = 1780 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1777, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1781 : ∃ a b : ℕ, a + 2 * b + 1 = 1781 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1768, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1782 : ∃ a b : ℕ, a + 2 * b + 1 = 1782 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1777, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1783 : ∃ a b : ℕ, a + 2 * b + 1 = 1783 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1768, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1784 : ∃ a b : ℕ, a + 2 * b + 1 = 1784 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1781, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1785 : ∃ a b : ℕ, a + 2 * b + 1 = 1785 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1764, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1786 : ∃ a b : ℕ, a + 2 * b + 1 = 1786 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1781, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1787 : ∃ a b : ℕ, a + 2 * b + 1 = 1787 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1784, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1788 : ∃ a b : ℕ, a + 2 * b + 1 = 1788 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1781, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1789 : ∃ a b : ℕ, a + 2 * b + 1 = 1789 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1784, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1790 : ∃ a b : ℕ, a + 2 * b + 1 = 1790 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1777, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1791 : ∃ a b : ℕ, a + 2 * b + 1 = 1791 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1788, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1792 : ∃ a b : ℕ, a + 2 * b + 1 = 1792 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1789, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1793 : ∃ a b : ℕ, a + 2 * b + 1 = 1793 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1788, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1794 : ∃ a b : ℕ, a + 2 * b + 1 = 1794 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1789, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1795 : ∃ a b : ℕ, a + 2 * b + 1 = 1795 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1788, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1796 : ∃ a b : ℕ, a + 2 * b + 1 = 1796 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1789, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1797 : ∃ a b : ℕ, a + 2 * b + 1 = 1797 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1784, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1798 : ∃ a b : ℕ, a + 2 * b + 1 = 1798 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1777, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1799 : ∃ a b : ℕ, a + 2 * b + 1 = 1799 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1796, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1800 : ∃ a b : ℕ, a + 2 * b + 1 = 1800 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1789, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1801 : ∃ a b : ℕ, a + 2 * b + 1 = 1801 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1796, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1802 : ∃ a b : ℕ, a + 2 * b + 1 = 1802 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1799, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1803 : ∃ a b : ℕ, a + 2 * b + 1 = 1803 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1796, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1804 : ∃ a b : ℕ, a + 2 * b + 1 = 1804 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1799, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1805 : ∃ a b : ℕ, a + 2 * b + 1 = 1805 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1784, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1806 : ∃ a b : ℕ, a + 2 * b + 1 = 1806 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1799, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1807 : ∃ a b : ℕ, a + 2 * b + 1 = 1807 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1796, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1808 : ∃ a b : ℕ, a + 2 * b + 1 = 1808 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1781, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1809 : ∃ a b : ℕ, a + 2 * b + 1 = 1809 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1796, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1810 : ∃ a b : ℕ, a + 2 * b + 1 = 1810 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1807, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1811 : ∃ a b : ℕ, a + 2 * b + 1 = 1811 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1808, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1812 : ∃ a b : ℕ, a + 2 * b + 1 = 1812 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1809, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1813 : ∃ a b : ℕ, a + 2 * b + 1 = 1813 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1808, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1814 : ∃ a b : ℕ, a + 2 * b + 1 = 1814 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1809, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1815 : ∃ a b : ℕ, a + 2 * b + 1 = 1815 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1808, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1816 : ∃ a b : ℕ, a + 2 * b + 1 = 1816 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1813, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1817 : ∃ a b : ℕ, a + 2 * b + 1 = 1817 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1814, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1818 : ∃ a b : ℕ, a + 2 * b + 1 = 1818 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1813, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1819 : ∃ a b : ℕ, a + 2 * b + 1 = 1819 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1814, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1820 : ∃ a b : ℕ, a + 2 * b + 1 = 1820 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1813, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1821 : ∃ a b : ℕ, a + 2 * b + 1 = 1821 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1814, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1822 : ∃ a b : ℕ, a + 2 * b + 1 = 1822 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1809, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1823 : ∃ a b : ℕ, a + 2 * b + 1 = 1823 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1808, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1824 : ∃ a b : ℕ, a + 2 * b + 1 = 1824 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1813, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1825 : ∃ a b : ℕ, a + 2 * b + 1 = 1825 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1822, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1826 : ∃ a b : ℕ, a + 2 * b + 1 = 1826 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1813, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1827 : ∃ a b : ℕ, a + 2 * b + 1 = 1827 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1824, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1828 : ∃ a b : ℕ, a + 2 * b + 1 = 1828 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1813, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1829 : ∃ a b : ℕ, a + 2 * b + 1 = 1829 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1824, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1830 : ∃ a b : ℕ, a + 2 * b + 1 = 1830 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1809, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1831 : ∃ a b : ℕ, a + 2 * b + 1 = 1831 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1828, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1832 : ∃ a b : ℕ, a + 2 * b + 1 = 1832 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1829, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1833 : ∃ a b : ℕ, a + 2 * b + 1 = 1833 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1828, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1834 : ∃ a b : ℕ, a + 2 * b + 1 = 1834 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1829, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1835 : ∃ a b : ℕ, a + 2 * b + 1 = 1835 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1828, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1836 : ∃ a b : ℕ, a + 2 * b + 1 = 1836 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1833, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1837 : ∃ a b : ℕ, a + 2 * b + 1 = 1837 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1824, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1838 : ∃ a b : ℕ, a + 2 * b + 1 = 1838 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1833, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1839 : ∃ a b : ℕ, a + 2 * b + 1 = 1839 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1828, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1840 : ∃ a b : ℕ, a + 2 * b + 1 = 1840 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1837, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1841 : ∃ a b : ℕ, a + 2 * b + 1 = 1841 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1828, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1842 : ∃ a b : ℕ, a + 2 * b + 1 = 1842 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1837, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1843 : ∃ a b : ℕ, a + 2 * b + 1 = 1843 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1828, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1844 : ∃ a b : ℕ, a + 2 * b + 1 = 1844 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1837, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1845 : ∃ a b : ℕ, a + 2 * b + 1 = 1845 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1842, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1846 : ∃ a b : ℕ, a + 2 * b + 1 = 1846 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1833, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1847 : ∃ a b : ℕ, a + 2 * b + 1 = 1847 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1844, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1848 : ∃ a b : ℕ, a + 2 * b + 1 = 1848 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1837, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1849 : ∃ a b : ℕ, a + 2 * b + 1 = 1849 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1844, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1850 : ∃ a b : ℕ, a + 2 * b + 1 = 1850 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1847, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1851 : ∃ a b : ℕ, a + 2 * b + 1 = 1851 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1848, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1852 : ∃ a b : ℕ, a + 2 * b + 1 = 1852 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1847, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1853 : ∃ a b : ℕ, a + 2 * b + 1 = 1853 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1848, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1854 : ∃ a b : ℕ, a + 2 * b + 1 = 1854 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1847, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1855 : ∃ a b : ℕ, a + 2 * b + 1 = 1855 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1852, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1856 : ∃ a b : ℕ, a + 2 * b + 1 = 1856 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1833, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1857 : ∃ a b : ℕ, a + 2 * b + 1 = 1857 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1852, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1858 : ∃ a b : ℕ, a + 2 * b + 1 = 1858 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1847, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1859 : ∃ a b : ℕ, a + 2 * b + 1 = 1859 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1852, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1860 : ∃ a b : ℕ, a + 2 * b + 1 = 1860 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1847, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1861 : ∃ a b : ℕ, a + 2 * b + 1 = 1861 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1848, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1862 : ∃ a b : ℕ, a + 2 * b + 1 = 1862 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1859, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1863 : ∃ a b : ℕ, a + 2 * b + 1 = 1863 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1852, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1864 : ∃ a b : ℕ, a + 2 * b + 1 = 1864 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1861, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1865 : ∃ a b : ℕ, a + 2 * b + 1 = 1865 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1862, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1866 : ∃ a b : ℕ, a + 2 * b + 1 = 1866 ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime :=
  ⟨1861, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1667_1686 (m : ℕ) (hlo : 1667 ≤ m) (hhi : m ≤ 1686) :
    ∃ a b : ℕ, a + 2 * b + 1 = m ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime := by
  interval_cases m
  · exact exists_1667
  · exact exists_1668
  · exact exists_1669
  · exact exists_1670
  · exact exists_1671
  · exact exists_1672
  · exact exists_1673
  · exact exists_1674
  · exact exists_1675
  · exact exists_1676
  · exact exists_1677
  · exact exists_1678
  · exact exists_1679
  · exact exists_1680
  · exact exists_1681
  · exact exists_1682
  · exact exists_1683
  · exact exists_1684
  · exact exists_1685
  · exact exists_1686
private theorem exists_block_1687_1706 (m : ℕ) (hlo : 1687 ≤ m) (hhi : m ≤ 1706) :
    ∃ a b : ℕ, a + 2 * b + 1 = m ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime := by
  interval_cases m
  · exact exists_1687
  · exact exists_1688
  · exact exists_1689
  · exact exists_1690
  · exact exists_1691
  · exact exists_1692
  · exact exists_1693
  · exact exists_1694
  · exact exists_1695
  · exact exists_1696
  · exact exists_1697
  · exact exists_1698
  · exact exists_1699
  · exact exists_1700
  · exact exists_1701
  · exact exists_1702
  · exact exists_1703
  · exact exists_1704
  · exact exists_1705
  · exact exists_1706
private theorem exists_block_1707_1726 (m : ℕ) (hlo : 1707 ≤ m) (hhi : m ≤ 1726) :
    ∃ a b : ℕ, a + 2 * b + 1 = m ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime := by
  interval_cases m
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
  · exact exists_1722
  · exact exists_1723
  · exact exists_1724
  · exact exists_1725
  · exact exists_1726
private theorem exists_block_1727_1746 (m : ℕ) (hlo : 1727 ≤ m) (hhi : m ≤ 1746) :
    ∃ a b : ℕ, a + 2 * b + 1 = m ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime := by
  interval_cases m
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
  · exact exists_1742
  · exact exists_1743
  · exact exists_1744
  · exact exists_1745
  · exact exists_1746
private theorem exists_block_1747_1766 (m : ℕ) (hlo : 1747 ≤ m) (hhi : m ≤ 1766) :
    ∃ a b : ℕ, a + 2 * b + 1 = m ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime := by
  interval_cases m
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
  · exact exists_1762
  · exact exists_1763
  · exact exists_1764
  · exact exists_1765
  · exact exists_1766
private theorem exists_block_1767_1786 (m : ℕ) (hlo : 1767 ≤ m) (hhi : m ≤ 1786) :
    ∃ a b : ℕ, a + 2 * b + 1 = m ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime := by
  interval_cases m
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
  · exact exists_1782
  · exact exists_1783
  · exact exists_1784
  · exact exists_1785
  · exact exists_1786
private theorem exists_block_1787_1806 (m : ℕ) (hlo : 1787 ≤ m) (hhi : m ≤ 1806) :
    ∃ a b : ℕ, a + 2 * b + 1 = m ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime := by
  interval_cases m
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
  · exact exists_1802
  · exact exists_1803
  · exact exists_1804
  · exact exists_1805
  · exact exists_1806
private theorem exists_block_1807_1826 (m : ℕ) (hlo : 1807 ≤ m) (hhi : m ≤ 1826) :
    ∃ a b : ℕ, a + 2 * b + 1 = m ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime := by
  interval_cases m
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
  · exact exists_1822
  · exact exists_1823
  · exact exists_1824
  · exact exists_1825
  · exact exists_1826
private theorem exists_block_1827_1846 (m : ℕ) (hlo : 1827 ≤ m) (hhi : m ≤ 1846) :
    ∃ a b : ℕ, a + 2 * b + 1 = m ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime := by
  interval_cases m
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
  · exact exists_1842
  · exact exists_1843
  · exact exists_1844
  · exact exists_1845
  · exact exists_1846
private theorem exists_block_1847_1866 (m : ℕ) (hlo : 1847 ≤ m) (hhi : m ≤ 1866) :
    ∃ a b : ℕ, a + 2 * b + 1 = m ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime := by
  interval_cases m
  · exact exists_1847
  · exact exists_1848
  · exact exists_1849
  · exact exists_1850
  · exact exists_1851
  · exact exists_1852
  · exact exists_1853
  · exact exists_1854
  · exact exists_1855
  · exact exists_1856
  · exact exists_1857
  · exact exists_1858
  · exact exists_1859
  · exact exists_1860
  · exact exists_1861
  · exact exists_1862
  · exact exists_1863
  · exact exists_1864
  · exact exists_1865
  · exact exists_1866

private theorem exists_of_range (m : ℕ) (hn : 1666 < m) (hN : m ≤ 1866) :
    ∃ a b : ℕ, a + 2 * b + 1 = m ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime := by
  rcases Nat.lt_or_ge m 1687 with h1687 | h1687
  · exact exists_block_1667_1686 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1687)
  rcases Nat.lt_or_ge m 1707 with h1707 | h1707
  · exact exists_block_1687_1706 m h1687 (Nat.lt_succ_iff.mp h1707)
  rcases Nat.lt_or_ge m 1727 with h1727 | h1727
  · exact exists_block_1707_1726 m h1707 (Nat.lt_succ_iff.mp h1727)
  rcases Nat.lt_or_ge m 1747 with h1747 | h1747
  · exact exists_block_1727_1746 m h1727 (Nat.lt_succ_iff.mp h1747)
  rcases Nat.lt_or_ge m 1767 with h1767 | h1767
  · exact exists_block_1747_1766 m h1747 (Nat.lt_succ_iff.mp h1767)
  rcases Nat.lt_or_ge m 1787 with h1787 | h1787
  · exact exists_block_1767_1786 m h1767 (Nat.lt_succ_iff.mp h1787)
  rcases Nat.lt_or_ge m 1807 with h1807 | h1807
  · exact exists_block_1787_1806 m h1787 (Nat.lt_succ_iff.mp h1807)
  rcases Nat.lt_or_ge m 1827 with h1827 | h1827
  · exact exists_block_1807_1826 m h1807 (Nat.lt_succ_iff.mp h1827)
  rcases Nat.lt_or_ge m 1847 with h1847 | h1847
  · exact exists_block_1827_1846 m h1827 (Nat.lt_succ_iff.mp h1847)
  exact exists_block_1847_1866 m h1847 hN

def H1 : Prop :=
  ∀ m : ℕ, 1666 < m → m ≤ 1866 → ∃ a b : ℕ, a + 2 * b + 1 = m ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime

def H2 : Prop :=
  ∀ m : ℕ, 1866 < m → ∃ a b : ℕ, a + 2 * b + 1 = m ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime

theorem H1_holds : H1 := by
  intro m hm hN
  exact exists_of_range m hm hN

theorem main : H1 → H2 → OMA.R_oeis_a302564_R1_H2_R1.H1 := by
  intro h1 h2 m hm _hns
  rcases Nat.lt_or_ge 1866 m with h | h
  · exact h2 m h
  · exact h1 m (by omega) h

end OMA.R_oeis_a302564_R1_H2_R1_H1_R1
