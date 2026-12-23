import OMAReductions.R_oeis_a077028_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 1649 < n ≤ 1799 satisfies the leftover claim of oeis-a077028.R1.H2.R1.H2.R1, by explicit witnesses.
  The witnesses come from the same search used for the parent split (1499 < n ≤ 1649).
  The leftover is every n > 1799.
-/

namespace OMA.R_oeis_a077028_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1650 : ∃ k : ℕ, k ≤ 1650 ∧ Nat.Prime (k * (1650 - k) + 1) :=
  ⟨42, by norm_num, by norm_num⟩
private theorem exists_1651 : ∃ k : ℕ, k ≤ 1651 ∧ Nat.Prime (k * (1651 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1652 : ∃ k : ℕ, k ≤ 1652 ∧ Nat.Prime (k * (1652 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1653 : ∃ k : ℕ, k ≤ 1653 ∧ Nat.Prime (k * (1653 - k) + 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1654 : ∃ k : ℕ, k ≤ 1654 ∧ Nat.Prime (k * (1654 - k) + 1) :=
  ⟨14, by norm_num, by norm_num⟩
private theorem exists_1655 : ∃ k : ℕ, k ≤ 1655 ∧ Nat.Prime (k * (1655 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1656 : ∃ k : ℕ, k ≤ 1656 ∧ Nat.Prime (k * (1656 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1657 : ∃ k : ℕ, k ≤ 1657 ∧ Nat.Prime (k * (1657 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1658 : ∃ k : ℕ, k ≤ 1658 ∧ Nat.Prime (k * (1658 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1659 : ∃ k : ℕ, k ≤ 1659 ∧ Nat.Prime (k * (1659 - k) + 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1660 : ∃ k : ℕ, k ≤ 1660 ∧ Nat.Prime (k * (1660 - k) + 1) :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_1661 : ∃ k : ℕ, k ≤ 1661 ∧ Nat.Prime (k * (1661 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1662 : ∃ k : ℕ, k ≤ 1662 ∧ Nat.Prime (k * (1662 - k) + 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_1663 : ∃ k : ℕ, k ≤ 1663 ∧ Nat.Prime (k * (1663 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1664 : ∃ k : ℕ, k ≤ 1664 ∧ Nat.Prime (k * (1664 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1665 : ∃ k : ℕ, k ≤ 1665 ∧ Nat.Prime (k * (1665 - k) + 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1666 : ∃ k : ℕ, k ≤ 1666 ∧ Nat.Prime (k * (1666 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1667 : ∃ k : ℕ, k ≤ 1667 ∧ Nat.Prime (k * (1667 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1668 : ∃ k : ℕ, k ≤ 1668 ∧ Nat.Prime (k * (1668 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1669 : ∃ k : ℕ, k ≤ 1669 ∧ Nat.Prime (k * (1669 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1670 : ∃ k : ℕ, k ≤ 1670 ∧ Nat.Prime (k * (1670 - k) + 1) :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_1671 : ∃ k : ℕ, k ≤ 1671 ∧ Nat.Prime (k * (1671 - k) + 1) :=
  ⟨15, by norm_num, by norm_num⟩
private theorem exists_1672 : ∃ k : ℕ, k ≤ 1672 ∧ Nat.Prime (k * (1672 - k) + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_1673 : ∃ k : ℕ, k ≤ 1673 ∧ Nat.Prime (k * (1673 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1674 : ∃ k : ℕ, k ≤ 1674 ∧ Nat.Prime (k * (1674 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1675 : ∃ k : ℕ, k ≤ 1675 ∧ Nat.Prime (k * (1675 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1676 : ∃ k : ℕ, k ≤ 1676 ∧ Nat.Prime (k * (1676 - k) + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_1677 : ∃ k : ℕ, k ≤ 1677 ∧ Nat.Prime (k * (1677 - k) + 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1678 : ∃ k : ℕ, k ≤ 1678 ∧ Nat.Prime (k * (1678 - k) + 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_1679 : ∃ k : ℕ, k ≤ 1679 ∧ Nat.Prime (k * (1679 - k) + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_1680 : ∃ k : ℕ, k ≤ 1680 ∧ Nat.Prime (k * (1680 - k) + 1) :=
  ⟨18, by norm_num, by norm_num⟩
private theorem exists_1681 : ∃ k : ℕ, k ≤ 1681 ∧ Nat.Prime (k * (1681 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1682 : ∃ k : ℕ, k ≤ 1682 ∧ Nat.Prime (k * (1682 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1683 : ∃ k : ℕ, k ≤ 1683 ∧ Nat.Prime (k * (1683 - k) + 1) :=
  ⟨51, by norm_num, by norm_num⟩
private theorem exists_1684 : ∃ k : ℕ, k ≤ 1684 ∧ Nat.Prime (k * (1684 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1685 : ∃ k : ℕ, k ≤ 1685 ∧ Nat.Prime (k * (1685 - k) + 1) :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_1686 : ∃ k : ℕ, k ≤ 1686 ∧ Nat.Prime (k * (1686 - k) + 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_1687 : ∃ k : ℕ, k ≤ 1687 ∧ Nat.Prime (k * (1687 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1688 : ∃ k : ℕ, k ≤ 1688 ∧ Nat.Prime (k * (1688 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1689 : ∃ k : ℕ, k ≤ 1689 ∧ Nat.Prime (k * (1689 - k) + 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1690 : ∃ k : ℕ, k ≤ 1690 ∧ Nat.Prime (k * (1690 - k) + 1) :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_1691 : ∃ k : ℕ, k ≤ 1691 ∧ Nat.Prime (k * (1691 - k) + 1) :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1692 : ∃ k : ℕ, k ≤ 1692 ∧ Nat.Prime (k * (1692 - k) + 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_1693 : ∃ k : ℕ, k ≤ 1693 ∧ Nat.Prime (k * (1693 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1694 : ∃ k : ℕ, k ≤ 1694 ∧ Nat.Prime (k * (1694 - k) + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_1695 : ∃ k : ℕ, k ≤ 1695 ∧ Nat.Prime (k * (1695 - k) + 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1696 : ∃ k : ℕ, k ≤ 1696 ∧ Nat.Prime (k * (1696 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1697 : ∃ k : ℕ, k ≤ 1697 ∧ Nat.Prime (k * (1697 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1698 : ∃ k : ℕ, k ≤ 1698 ∧ Nat.Prime (k * (1698 - k) + 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_1699 : ∃ k : ℕ, k ≤ 1699 ∧ Nat.Prime (k * (1699 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1700 : ∃ k : ℕ, k ≤ 1700 ∧ Nat.Prime (k * (1700 - k) + 1) :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_1701 : ∃ k : ℕ, k ≤ 1701 ∧ Nat.Prime (k * (1701 - k) + 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_1702 : ∃ k : ℕ, k ≤ 1702 ∧ Nat.Prime (k * (1702 - k) + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_1703 : ∃ k : ℕ, k ≤ 1703 ∧ Nat.Prime (k * (1703 - k) + 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1704 : ∃ k : ℕ, k ≤ 1704 ∧ Nat.Prime (k * (1704 - k) + 1) :=
  ⟨30, by norm_num, by norm_num⟩
private theorem exists_1705 : ∃ k : ℕ, k ≤ 1705 ∧ Nat.Prime (k * (1705 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1706 : ∃ k : ℕ, k ≤ 1706 ∧ Nat.Prime (k * (1706 - k) + 1) :=
  ⟨14, by norm_num, by norm_num⟩
private theorem exists_1707 : ∃ k : ℕ, k ≤ 1707 ∧ Nat.Prime (k * (1707 - k) + 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1708 : ∃ k : ℕ, k ≤ 1708 ∧ Nat.Prime (k * (1708 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1709 : ∃ k : ℕ, k ≤ 1709 ∧ Nat.Prime (k * (1709 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1710 : ∃ k : ℕ, k ≤ 1710 ∧ Nat.Prime (k * (1710 - k) + 1) :=
  ⟨48, by norm_num, by norm_num⟩
private theorem exists_1711 : ∃ k : ℕ, k ≤ 1711 ∧ Nat.Prime (k * (1711 - k) + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_1712 : ∃ k : ℕ, k ≤ 1712 ∧ Nat.Prime (k * (1712 - k) + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_1713 : ∃ k : ℕ, k ≤ 1713 ∧ Nat.Prime (k * (1713 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1714 : ∃ k : ℕ, k ≤ 1714 ∧ Nat.Prime (k * (1714 - k) + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_1715 : ∃ k : ℕ, k ≤ 1715 ∧ Nat.Prime (k * (1715 - k) + 1) :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1716 : ∃ k : ℕ, k ≤ 1716 ∧ Nat.Prime (k * (1716 - k) + 1) :=
  ⟨24, by norm_num, by norm_num⟩
private theorem exists_1717 : ∃ k : ℕ, k ≤ 1717 ∧ Nat.Prime (k * (1717 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1718 : ∃ k : ℕ, k ≤ 1718 ∧ Nat.Prime (k * (1718 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1719 : ∃ k : ℕ, k ≤ 1719 ∧ Nat.Prime (k * (1719 - k) + 1) :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_1720 : ∃ k : ℕ, k ≤ 1720 ∧ Nat.Prime (k * (1720 - k) + 1) :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_1721 : ∃ k : ℕ, k ≤ 1721 ∧ Nat.Prime (k * (1721 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1722 : ∃ k : ℕ, k ≤ 1722 ∧ Nat.Prime (k * (1722 - k) + 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_1723 : ∃ k : ℕ, k ≤ 1723 ∧ Nat.Prime (k * (1723 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1724 : ∃ k : ℕ, k ≤ 1724 ∧ Nat.Prime (k * (1724 - k) + 1) :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_1725 : ∃ k : ℕ, k ≤ 1725 ∧ Nat.Prime (k * (1725 - k) + 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1726 : ∃ k : ℕ, k ≤ 1726 ∧ Nat.Prime (k * (1726 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1727 : ∃ k : ℕ, k ≤ 1727 ∧ Nat.Prime (k * (1727 - k) + 1) :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1728 : ∃ k : ℕ, k ≤ 1728 ∧ Nat.Prime (k * (1728 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1729 : ∃ k : ℕ, k ≤ 1729 ∧ Nat.Prime (k * (1729 - k) + 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1730 : ∃ k : ℕ, k ≤ 1730 ∧ Nat.Prime (k * (1730 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1731 : ∃ k : ℕ, k ≤ 1731 ∧ Nat.Prime (k * (1731 - k) + 1) :=
  ⟨15, by norm_num, by norm_num⟩
private theorem exists_1732 : ∃ k : ℕ, k ≤ 1732 ∧ Nat.Prime (k * (1732 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1733 : ∃ k : ℕ, k ≤ 1733 ∧ Nat.Prime (k * (1733 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1734 : ∃ k : ℕ, k ≤ 1734 ∧ Nat.Prime (k * (1734 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1735 : ∃ k : ℕ, k ≤ 1735 ∧ Nat.Prime (k * (1735 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1736 : ∃ k : ℕ, k ≤ 1736 ∧ Nat.Prime (k * (1736 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1737 : ∃ k : ℕ, k ≤ 1737 ∧ Nat.Prime (k * (1737 - k) + 1) :=
  ⟨21, by norm_num, by norm_num⟩
private theorem exists_1738 : ∃ k : ℕ, k ≤ 1738 ∧ Nat.Prime (k * (1738 - k) + 1) :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_1739 : ∃ k : ℕ, k ≤ 1739 ∧ Nat.Prime (k * (1739 - k) + 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1740 : ∃ k : ℕ, k ≤ 1740 ∧ Nat.Prime (k * (1740 - k) + 1) :=
  ⟨42, by norm_num, by norm_num⟩
private theorem exists_1741 : ∃ k : ℕ, k ≤ 1741 ∧ Nat.Prime (k * (1741 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1742 : ∃ k : ℕ, k ≤ 1742 ∧ Nat.Prime (k * (1742 - k) + 1) :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_1743 : ∃ k : ℕ, k ≤ 1743 ∧ Nat.Prime (k * (1743 - k) + 1) :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_1744 : ∃ k : ℕ, k ≤ 1744 ∧ Nat.Prime (k * (1744 - k) + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_1745 : ∃ k : ℕ, k ≤ 1745 ∧ Nat.Prime (k * (1745 - k) + 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1746 : ∃ k : ℕ, k ≤ 1746 ∧ Nat.Prime (k * (1746 - k) + 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_1747 : ∃ k : ℕ, k ≤ 1747 ∧ Nat.Prime (k * (1747 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1748 : ∃ k : ℕ, k ≤ 1748 ∧ Nat.Prime (k * (1748 - k) + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_1749 : ∃ k : ℕ, k ≤ 1749 ∧ Nat.Prime (k * (1749 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1750 : ∃ k : ℕ, k ≤ 1750 ∧ Nat.Prime (k * (1750 - k) + 1) :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_1751 : ∃ k : ℕ, k ≤ 1751 ∧ Nat.Prime (k * (1751 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1752 : ∃ k : ℕ, k ≤ 1752 ∧ Nat.Prime (k * (1752 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1753 : ∃ k : ℕ, k ≤ 1753 ∧ Nat.Prime (k * (1753 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1754 : ∃ k : ℕ, k ≤ 1754 ∧ Nat.Prime (k * (1754 - k) + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_1755 : ∃ k : ℕ, k ≤ 1755 ∧ Nat.Prime (k * (1755 - k) + 1) :=
  ⟨18, by norm_num, by norm_num⟩
private theorem exists_1756 : ∃ k : ℕ, k ≤ 1756 ∧ Nat.Prime (k * (1756 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1757 : ∃ k : ℕ, k ≤ 1757 ∧ Nat.Prime (k * (1757 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1758 : ∃ k : ℕ, k ≤ 1758 ∧ Nat.Prime (k * (1758 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1759 : ∃ k : ℕ, k ≤ 1759 ∧ Nat.Prime (k * (1759 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1760 : ∃ k : ℕ, k ≤ 1760 ∧ Nat.Prime (k * (1760 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1761 : ∃ k : ℕ, k ≤ 1761 ∧ Nat.Prime (k * (1761 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1762 : ∃ k : ℕ, k ≤ 1762 ∧ Nat.Prime (k * (1762 - k) + 1) :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_1763 : ∃ k : ℕ, k ≤ 1763 ∧ Nat.Prime (k * (1763 - k) + 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1764 : ∃ k : ℕ, k ≤ 1764 ∧ Nat.Prime (k * (1764 - k) + 1) :=
  ⟨24, by norm_num, by norm_num⟩
private theorem exists_1765 : ∃ k : ℕ, k ≤ 1765 ∧ Nat.Prime (k * (1765 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1766 : ∃ k : ℕ, k ≤ 1766 ∧ Nat.Prime (k * (1766 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1767 : ∃ k : ℕ, k ≤ 1767 ∧ Nat.Prime (k * (1767 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1768 : ∃ k : ℕ, k ≤ 1768 ∧ Nat.Prime (k * (1768 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1769 : ∃ k : ℕ, k ≤ 1769 ∧ Nat.Prime (k * (1769 - k) + 1) :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1770 : ∃ k : ℕ, k ≤ 1770 ∧ Nat.Prime (k * (1770 - k) + 1) :=
  ⟨30, by norm_num, by norm_num⟩
private theorem exists_1771 : ∃ k : ℕ, k ≤ 1771 ∧ Nat.Prime (k * (1771 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1772 : ∃ k : ℕ, k ≤ 1772 ∧ Nat.Prime (k * (1772 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1773 : ∃ k : ℕ, k ≤ 1773 ∧ Nat.Prime (k * (1773 - k) + 1) :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_1774 : ∃ k : ℕ, k ≤ 1774 ∧ Nat.Prime (k * (1774 - k) + 1) :=
  ⟨20, by norm_num, by norm_num⟩
private theorem exists_1775 : ∃ k : ℕ, k ≤ 1775 ∧ Nat.Prime (k * (1775 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1776 : ∃ k : ℕ, k ≤ 1776 ∧ Nat.Prime (k * (1776 - k) + 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_1777 : ∃ k : ℕ, k ≤ 1777 ∧ Nat.Prime (k * (1777 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1778 : ∃ k : ℕ, k ≤ 1778 ∧ Nat.Prime (k * (1778 - k) + 1) :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_1779 : ∃ k : ℕ, k ≤ 1779 ∧ Nat.Prime (k * (1779 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1780 : ∃ k : ℕ, k ≤ 1780 ∧ Nat.Prime (k * (1780 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1781 : ∃ k : ℕ, k ≤ 1781 ∧ Nat.Prime (k * (1781 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1782 : ∃ k : ℕ, k ≤ 1782 ∧ Nat.Prime (k * (1782 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1783 : ∃ k : ℕ, k ≤ 1783 ∧ Nat.Prime (k * (1783 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1784 : ∃ k : ℕ, k ≤ 1784 ∧ Nat.Prime (k * (1784 - k) + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_1785 : ∃ k : ℕ, k ≤ 1785 ∧ Nat.Prime (k * (1785 - k) + 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1786 : ∃ k : ℕ, k ≤ 1786 ∧ Nat.Prime (k * (1786 - k) + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_1787 : ∃ k : ℕ, k ≤ 1787 ∧ Nat.Prime (k * (1787 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1788 : ∃ k : ℕ, k ≤ 1788 ∧ Nat.Prime (k * (1788 - k) + 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_1789 : ∃ k : ℕ, k ≤ 1789 ∧ Nat.Prime (k * (1789 - k) + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_1790 : ∃ k : ℕ, k ≤ 1790 ∧ Nat.Prime (k * (1790 - k) + 1) :=
  ⟨20, by norm_num, by norm_num⟩
private theorem exists_1791 : ∃ k : ℕ, k ≤ 1791 ∧ Nat.Prime (k * (1791 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1792 : ∃ k : ℕ, k ≤ 1792 ∧ Nat.Prime (k * (1792 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1793 : ∃ k : ℕ, k ≤ 1793 ∧ Nat.Prime (k * (1793 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1794 : ∃ k : ℕ, k ≤ 1794 ∧ Nat.Prime (k * (1794 - k) + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_1795 : ∃ k : ℕ, k ≤ 1795 ∧ Nat.Prime (k * (1795 - k) + 1) :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1796 : ∃ k : ℕ, k ≤ 1796 ∧ Nat.Prime (k * (1796 - k) + 1) :=
  ⟨20, by norm_num, by norm_num⟩
private theorem exists_1797 : ∃ k : ℕ, k ≤ 1797 ∧ Nat.Prime (k * (1797 - k) + 1) :=
  ⟨15, by norm_num, by norm_num⟩
private theorem exists_1798 : ∃ k : ℕ, k ≤ 1798 ∧ Nat.Prime (k * (1798 - k) + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_1799 : ∃ k : ℕ, k ≤ 1799 ∧ Nat.Prime (k * (1799 - k) + 1) :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_block_1650_1669 (n : ℕ) (hlo : 1650 ≤ n) (hhi : n ≤ 1669) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * (n - k) + 1) := by
  interval_cases n
  · exact exists_1650
  · exact exists_1651
  · exact exists_1652
  · exact exists_1653
  · exact exists_1654
  · exact exists_1655
  · exact exists_1656
  · exact exists_1657
  · exact exists_1658
  · exact exists_1659
  · exact exists_1660
  · exact exists_1661
  · exact exists_1662
  · exact exists_1663
  · exact exists_1664
  · exact exists_1665
  · exact exists_1666
  · exact exists_1667
  · exact exists_1668
  · exact exists_1669
private theorem exists_block_1670_1689 (n : ℕ) (hlo : 1670 ≤ n) (hhi : n ≤ 1689) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * (n - k) + 1) := by
  interval_cases n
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
  · exact exists_1687
  · exact exists_1688
  · exact exists_1689
private theorem exists_block_1690_1709 (n : ℕ) (hlo : 1690 ≤ n) (hhi : n ≤ 1709) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * (n - k) + 1) := by
  interval_cases n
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
  · exact exists_1707
  · exact exists_1708
  · exact exists_1709
private theorem exists_block_1710_1729 (n : ℕ) (hlo : 1710 ≤ n) (hhi : n ≤ 1729) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * (n - k) + 1) := by
  interval_cases n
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
  · exact exists_1727
  · exact exists_1728
  · exact exists_1729
private theorem exists_block_1730_1749 (n : ℕ) (hlo : 1730 ≤ n) (hhi : n ≤ 1749) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * (n - k) + 1) := by
  interval_cases n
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
  · exact exists_1747
  · exact exists_1748
  · exact exists_1749
private theorem exists_block_1750_1769 (n : ℕ) (hlo : 1750 ≤ n) (hhi : n ≤ 1769) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * (n - k) + 1) := by
  interval_cases n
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
  · exact exists_1767
  · exact exists_1768
  · exact exists_1769
private theorem exists_block_1770_1789 (n : ℕ) (hlo : 1770 ≤ n) (hhi : n ≤ 1789) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * (n - k) + 1) := by
  interval_cases n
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
  · exact exists_1787
  · exact exists_1788
  · exact exists_1789
private theorem exists_block_1790_1799 (n : ℕ) (hlo : 1790 ≤ n) (hhi : n ≤ 1799) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * (n - k) + 1) := by
  interval_cases n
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

private theorem exists_of_range (n : ℕ) (hn : 1649 < n) (hN : n ≤ 1799) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * (n - k) + 1) := by
  rcases Nat.lt_or_ge n 1670 with h1670 | h1670
  · exact exists_block_1650_1669 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1670)
  rcases Nat.lt_or_ge n 1690 with h1690 | h1690
  · exact exists_block_1670_1689 n h1670 (Nat.lt_succ_iff.mp h1690)
  rcases Nat.lt_or_ge n 1710 with h1710 | h1710
  · exact exists_block_1690_1709 n h1690 (Nat.lt_succ_iff.mp h1710)
  rcases Nat.lt_or_ge n 1730 with h1730 | h1730
  · exact exists_block_1710_1729 n h1710 (Nat.lt_succ_iff.mp h1730)
  rcases Nat.lt_or_ge n 1750 with h1750 | h1750
  · exact exists_block_1730_1749 n h1730 (Nat.lt_succ_iff.mp h1750)
  rcases Nat.lt_or_ge n 1770 with h1770 | h1770
  · exact exists_block_1750_1769 n h1750 (Nat.lt_succ_iff.mp h1770)
  rcases Nat.lt_or_ge n 1790 with h1790 | h1790
  · exact exists_block_1770_1789 n h1770 (Nat.lt_succ_iff.mp h1790)
  exact exists_block_1790_1799 n h1790 hN

def H1 : Prop :=
  ∀ n : ℕ, 1649 < n → n ≤ 1799 → ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * (n - k) + 1)

def H2 : Prop :=
  ∀ n : ℕ, 1799 < n → n ≠ 0 → n ≠ 1 → n ≠ 6 → n ≠ 30 → n ≠ 54 → ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * (n - k) + 1)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a077028_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hl hx0 hx1 hx2 hx3 hx4
  rcases Nat.lt_or_ge 1799 n with h | h
  · exact h2 n h hx0 hx1 hx2 hx3 hx4
  · exact h1 n hl h

end OMA.R_oeis_a077028_R1_H2_R1_H2_R1_H2_R1
