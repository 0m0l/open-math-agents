import OMAReductions.R_oeis_a069003_R2_H1_R1
import Mathlib

/-
  Every n with 1600 < n ≤ 1750: there is d with n^2 + d^2 prime.
  The leftover is every n > 1750.
-/

namespace OMA.R_oeis_a069003_R2_H1_R1_H4_R1

private theorem exists_1601 : ∃ d : ℕ, Nat.Prime (1601 ^ 2 + d ^ 2) :=
  ⟨4, by norm_num⟩
private theorem exists_1602 : ∃ d : ℕ, Nat.Prime (1602 ^ 2 + d ^ 2) :=
  ⟨25, by norm_num⟩
private theorem exists_1603 : ∃ d : ℕ, Nat.Prime (1603 ^ 2 + d ^ 2) :=
  ⟨12, by norm_num⟩
private theorem exists_1604 : ∃ d : ℕ, Nat.Prime (1604 ^ 2 + d ^ 2) :=
  ⟨11, by norm_num⟩
private theorem exists_1605 : ∃ d : ℕ, Nat.Prime (1605 ^ 2 + d ^ 2) :=
  ⟨8, by norm_num⟩
private theorem exists_1606 : ∃ d : ℕ, Nat.Prime (1606 ^ 2 + d ^ 2) :=
  ⟨31, by norm_num⟩
private theorem exists_1607 : ∃ d : ℕ, Nat.Prime (1607 ^ 2 + d ^ 2) :=
  ⟨18, by norm_num⟩
private theorem exists_1608 : ∃ d : ℕ, Nat.Prime (1608 ^ 2 + d ^ 2) :=
  ⟨13, by norm_num⟩
private theorem exists_1609 : ∃ d : ℕ, Nat.Prime (1609 ^ 2 + d ^ 2) :=
  ⟨4, by norm_num⟩
private theorem exists_1610 : ∃ d : ℕ, Nat.Prime (1610 ^ 2 + d ^ 2) :=
  ⟨11, by norm_num⟩
private theorem exists_1611 : ∃ d : ℕ, Nat.Prime (1611 ^ 2 + d ^ 2) :=
  ⟨4, by norm_num⟩
private theorem exists_1612 : ∃ d : ℕ, Nat.Prime (1612 ^ 2 + d ^ 2) :=
  ⟨3, by norm_num⟩
private theorem exists_1613 : ∃ d : ℕ, Nat.Prime (1613 ^ 2 + d ^ 2) :=
  ⟨2, by norm_num⟩
private theorem exists_1614 : ∃ d : ℕ, Nat.Prime (1614 ^ 2 + d ^ 2) :=
  ⟨1, by norm_num⟩
private theorem exists_1615 : ∃ d : ℕ, Nat.Prime (1615 ^ 2 + d ^ 2) :=
  ⟨12, by norm_num⟩
private theorem exists_1616 : ∃ d : ℕ, Nat.Prime (1616 ^ 2 + d ^ 2) :=
  ⟨1, by norm_num⟩
private theorem exists_1617 : ∃ d : ℕ, Nat.Prime (1617 ^ 2 + d ^ 2) :=
  ⟨20, by norm_num⟩
private theorem exists_1618 : ∃ d : ℕ, Nat.Prime (1618 ^ 2 + d ^ 2) :=
  ⟨13, by norm_num⟩
private theorem exists_1619 : ∃ d : ℕ, Nat.Prime (1619 ^ 2 + d ^ 2) :=
  ⟨6, by norm_num⟩
private theorem exists_1620 : ∃ d : ℕ, Nat.Prime (1620 ^ 2 + d ^ 2) :=
  ⟨29, by norm_num⟩
private theorem exists_1621 : ∃ d : ℕ, Nat.Prime (1621 ^ 2 + d ^ 2) :=
  ⟨4, by norm_num⟩
private theorem exists_1622 : ∃ d : ℕ, Nat.Prime (1622 ^ 2 + d ^ 2) :=
  ⟨13, by norm_num⟩
private theorem exists_1623 : ∃ d : ℕ, Nat.Prime (1623 ^ 2 + d ^ 2) :=
  ⟨8, by norm_num⟩
private theorem exists_1624 : ∃ d : ℕ, Nat.Prime (1624 ^ 2 + d ^ 2) :=
  ⟨11, by norm_num⟩
private theorem exists_1625 : ∃ d : ℕ, Nat.Prime (1625 ^ 2 + d ^ 2) :=
  ⟨8, by norm_num⟩
private theorem exists_1626 : ∃ d : ℕ, Nat.Prime (1626 ^ 2 + d ^ 2) :=
  ⟨35, by norm_num⟩
private theorem exists_1627 : ∃ d : ℕ, Nat.Prime (1627 ^ 2 + d ^ 2) :=
  ⟨2, by norm_num⟩
private theorem exists_1628 : ∃ d : ℕ, Nat.Prime (1628 ^ 2 + d ^ 2) :=
  ⟨5, by norm_num⟩
private theorem exists_1629 : ∃ d : ℕ, Nat.Prime (1629 ^ 2 + d ^ 2) :=
  ⟨10, by norm_num⟩
private theorem exists_1630 : ∃ d : ℕ, Nat.Prime (1630 ^ 2 + d ^ 2) :=
  ⟨3, by norm_num⟩
private theorem exists_1631 : ∃ d : ℕ, Nat.Prime (1631 ^ 2 + d ^ 2) :=
  ⟨16, by norm_num⟩
private theorem exists_1632 : ∃ d : ℕ, Nat.Prime (1632 ^ 2 + d ^ 2) :=
  ⟨23, by norm_num⟩
private theorem exists_1633 : ∃ d : ℕ, Nat.Prime (1633 ^ 2 + d ^ 2) :=
  ⟨2, by norm_num⟩
private theorem exists_1634 : ∃ d : ℕ, Nat.Prime (1634 ^ 2 + d ^ 2) :=
  ⟨15, by norm_num⟩
private theorem exists_1635 : ∃ d : ℕ, Nat.Prime (1635 ^ 2 + d ^ 2) :=
  ⟨8, by norm_num⟩
private theorem exists_1636 : ∃ d : ℕ, Nat.Prime (1636 ^ 2 + d ^ 2) :=
  ⟨9, by norm_num⟩
private theorem exists_1637 : ∃ d : ℕ, Nat.Prime (1637 ^ 2 + d ^ 2) :=
  ⟨2, by norm_num⟩
private theorem exists_1638 : ∃ d : ℕ, Nat.Prime (1638 ^ 2 + d ^ 2) :=
  ⟨25, by norm_num⟩
private theorem exists_1639 : ∃ d : ℕ, Nat.Prime (1639 ^ 2 + d ^ 2) :=
  ⟨4, by norm_num⟩
private theorem exists_1640 : ∃ d : ℕ, Nat.Prime (1640 ^ 2 + d ^ 2) :=
  ⟨1, by norm_num⟩
private theorem exists_1641 : ∃ d : ℕ, Nat.Prime (1641 ^ 2 + d ^ 2) :=
  ⟨10, by norm_num⟩
private theorem exists_1642 : ∃ d : ℕ, Nat.Prime (1642 ^ 2 + d ^ 2) :=
  ⟨5, by norm_num⟩
private theorem exists_1643 : ∃ d : ℕ, Nat.Prime (1643 ^ 2 + d ^ 2) :=
  ⟨2, by norm_num⟩
private theorem exists_1644 : ∃ d : ℕ, Nat.Prime (1644 ^ 2 + d ^ 2) :=
  ⟨1, by norm_num⟩
private theorem exists_1645 : ∃ d : ℕ, Nat.Prime (1645 ^ 2 + d ^ 2) :=
  ⟨2, by norm_num⟩
private theorem exists_1646 : ∃ d : ℕ, Nat.Prime (1646 ^ 2 + d ^ 2) :=
  ⟨9, by norm_num⟩
private theorem exists_1647 : ∃ d : ℕ, Nat.Prime (1647 ^ 2 + d ^ 2) :=
  ⟨2, by norm_num⟩
private theorem exists_1648 : ∃ d : ℕ, Nat.Prime (1648 ^ 2 + d ^ 2) :=
  ⟨3, by norm_num⟩
private theorem exists_1649 : ∃ d : ℕ, Nat.Prime (1649 ^ 2 + d ^ 2) :=
  ⟨20, by norm_num⟩
private theorem exists_1650 : ∃ d : ℕ, Nat.Prime (1650 ^ 2 + d ^ 2) :=
  ⟨17, by norm_num⟩
private theorem exists_1651 : ∃ d : ℕ, Nat.Prime (1651 ^ 2 + d ^ 2) :=
  ⟨4, by norm_num⟩
private theorem exists_1652 : ∃ d : ℕ, Nat.Prime (1652 ^ 2 + d ^ 2) :=
  ⟨3, by norm_num⟩
private theorem exists_1653 : ∃ d : ℕ, Nat.Prime (1653 ^ 2 + d ^ 2) :=
  ⟨8, by norm_num⟩
private theorem exists_1654 : ∃ d : ℕ, Nat.Prime (1654 ^ 2 + d ^ 2) :=
  ⟨1, by norm_num⟩
private theorem exists_1655 : ∃ d : ℕ, Nat.Prime (1655 ^ 2 + d ^ 2) :=
  ⟨8, by norm_num⟩
private theorem exists_1656 : ∃ d : ℕ, Nat.Prime (1656 ^ 2 + d ^ 2) :=
  ⟨5, by norm_num⟩
private theorem exists_1657 : ∃ d : ℕ, Nat.Prime (1657 ^ 2 + d ^ 2) :=
  ⟨28, by norm_num⟩
private theorem exists_1658 : ∃ d : ℕ, Nat.Prime (1658 ^ 2 + d ^ 2) :=
  ⟨3, by norm_num⟩
private theorem exists_1659 : ∃ d : ℕ, Nat.Prime (1659 ^ 2 + d ^ 2) :=
  ⟨46, by norm_num⟩
private theorem exists_1660 : ∃ d : ℕ, Nat.Prime (1660 ^ 2 + d ^ 2) :=
  ⟨1, by norm_num⟩
private theorem exists_1661 : ∃ d : ℕ, Nat.Prime (1661 ^ 2 + d ^ 2) :=
  ⟨4, by norm_num⟩
private theorem exists_1662 : ∃ d : ℕ, Nat.Prime (1662 ^ 2 + d ^ 2) :=
  ⟨17, by norm_num⟩
private theorem exists_1663 : ∃ d : ℕ, Nat.Prime (1663 ^ 2 + d ^ 2) :=
  ⟨20, by norm_num⟩
private theorem exists_1664 : ∃ d : ℕ, Nat.Prime (1664 ^ 2 + d ^ 2) :=
  ⟨1, by norm_num⟩
private theorem exists_1665 : ∃ d : ℕ, Nat.Prime (1665 ^ 2 + d ^ 2) :=
  ⟨14, by norm_num⟩
private theorem exists_1666 : ∃ d : ℕ, Nat.Prime (1666 ^ 2 + d ^ 2) :=
  ⟨9, by norm_num⟩
private theorem exists_1667 : ∃ d : ℕ, Nat.Prime (1667 ^ 2 + d ^ 2) :=
  ⟨10, by norm_num⟩
private theorem exists_1668 : ∃ d : ℕ, Nat.Prime (1668 ^ 2 + d ^ 2) :=
  ⟨37, by norm_num⟩
private theorem exists_1669 : ∃ d : ℕ, Nat.Prime (1669 ^ 2 + d ^ 2) :=
  ⟨4, by norm_num⟩
private theorem exists_1670 : ∃ d : ℕ, Nat.Prime (1670 ^ 2 + d ^ 2) :=
  ⟨13, by norm_num⟩
private theorem exists_1671 : ∃ d : ℕ, Nat.Prime (1671 ^ 2 + d ^ 2) :=
  ⟨10, by norm_num⟩
private theorem exists_1672 : ∃ d : ℕ, Nat.Prime (1672 ^ 2 + d ^ 2) :=
  ⟨3, by norm_num⟩
private theorem exists_1673 : ∃ d : ℕ, Nat.Prime (1673 ^ 2 + d ^ 2) :=
  ⟨2, by norm_num⟩
private theorem exists_1674 : ∃ d : ℕ, Nat.Prime (1674 ^ 2 + d ^ 2) :=
  ⟨1, by norm_num⟩
private theorem exists_1675 : ∃ d : ℕ, Nat.Prime (1675 ^ 2 + d ^ 2) :=
  ⟨8, by norm_num⟩
private theorem exists_1676 : ∃ d : ℕ, Nat.Prime (1676 ^ 2 + d ^ 2) :=
  ⟨1, by norm_num⟩
private theorem exists_1677 : ∃ d : ℕ, Nat.Prime (1677 ^ 2 + d ^ 2) :=
  ⟨8, by norm_num⟩
private theorem exists_1678 : ∃ d : ℕ, Nat.Prime (1678 ^ 2 + d ^ 2) :=
  ⟨7, by norm_num⟩
private theorem exists_1679 : ∃ d : ℕ, Nat.Prime (1679 ^ 2 + d ^ 2) :=
  ⟨26, by norm_num⟩
private theorem exists_1680 : ∃ d : ℕ, Nat.Prime (1680 ^ 2 + d ^ 2) :=
  ⟨13, by norm_num⟩
private theorem exists_1681 : ∃ d : ℕ, Nat.Prime (1681 ^ 2 + d ^ 2) :=
  ⟨4, by norm_num⟩
private theorem exists_1682 : ∃ d : ℕ, Nat.Prime (1682 ^ 2 + d ^ 2) :=
  ⟨3, by norm_num⟩
private theorem exists_1683 : ∃ d : ℕ, Nat.Prime (1683 ^ 2 + d ^ 2) :=
  ⟨8, by norm_num⟩
private theorem exists_1684 : ∃ d : ℕ, Nat.Prime (1684 ^ 2 + d ^ 2) :=
  ⟨1, by norm_num⟩
private theorem exists_1685 : ∃ d : ℕ, Nat.Prime (1685 ^ 2 + d ^ 2) :=
  ⟨18, by norm_num⟩
private theorem exists_1686 : ∃ d : ℕ, Nat.Prime (1686 ^ 2 + d ^ 2) :=
  ⟨1, by norm_num⟩
private theorem exists_1687 : ∃ d : ℕ, Nat.Prime (1687 ^ 2 + d ^ 2) :=
  ⟨8, by norm_num⟩
private theorem exists_1688 : ∃ d : ℕ, Nat.Prime (1688 ^ 2 + d ^ 2) :=
  ⟨17, by norm_num⟩
private theorem exists_1689 : ∃ d : ℕ, Nat.Prime (1689 ^ 2 + d ^ 2) :=
  ⟨14, by norm_num⟩
private theorem exists_1690 : ∃ d : ℕ, Nat.Prime (1690 ^ 2 + d ^ 2) :=
  ⟨7, by norm_num⟩
private theorem exists_1691 : ∃ d : ℕ, Nat.Prime (1691 ^ 2 + d ^ 2) :=
  ⟨14, by norm_num⟩
private theorem exists_1692 : ∃ d : ℕ, Nat.Prime (1692 ^ 2 + d ^ 2) :=
  ⟨35, by norm_num⟩
private theorem exists_1693 : ∃ d : ℕ, Nat.Prime (1693 ^ 2 + d ^ 2) :=
  ⟨58, by norm_num⟩
private theorem exists_1694 : ∃ d : ℕ, Nat.Prime (1694 ^ 2 + d ^ 2) :=
  ⟨31, by norm_num⟩
private theorem exists_1695 : ∃ d : ℕ, Nat.Prime (1695 ^ 2 + d ^ 2) :=
  ⟨2, by norm_num⟩
private theorem exists_1696 : ∃ d : ℕ, Nat.Prime (1696 ^ 2 + d ^ 2) :=
  ⟨11, by norm_num⟩
private theorem exists_1697 : ∃ d : ℕ, Nat.Prime (1697 ^ 2 + d ^ 2) :=
  ⟨8, by norm_num⟩
private theorem exists_1698 : ∃ d : ℕ, Nat.Prime (1698 ^ 2 + d ^ 2) :=
  ⟨5, by norm_num⟩
private theorem exists_1699 : ∃ d : ℕ, Nat.Prime (1699 ^ 2 + d ^ 2) :=
  ⟨40, by norm_num⟩
private theorem exists_1700 : ∃ d : ℕ, Nat.Prime (1700 ^ 2 + d ^ 2) :=
  ⟨1, by norm_num⟩
private theorem exists_1701 : ∃ d : ℕ, Nat.Prime (1701 ^ 2 + d ^ 2) :=
  ⟨34, by norm_num⟩
private theorem exists_1702 : ∃ d : ℕ, Nat.Prime (1702 ^ 2 + d ^ 2) :=
  ⟨3, by norm_num⟩
private theorem exists_1703 : ∃ d : ℕ, Nat.Prime (1703 ^ 2 + d ^ 2) :=
  ⟨10, by norm_num⟩
private theorem exists_1704 : ∃ d : ℕ, Nat.Prime (1704 ^ 2 + d ^ 2) :=
  ⟨11, by norm_num⟩
private theorem exists_1705 : ∃ d : ℕ, Nat.Prime (1705 ^ 2 + d ^ 2) :=
  ⟨2, by norm_num⟩
private theorem exists_1706 : ∃ d : ℕ, Nat.Prime (1706 ^ 2 + d ^ 2) :=
  ⟨5, by norm_num⟩
private theorem exists_1707 : ∃ d : ℕ, Nat.Prime (1707 ^ 2 + d ^ 2) :=
  ⟨8, by norm_num⟩
private theorem exists_1708 : ∃ d : ℕ, Nat.Prime (1708 ^ 2 + d ^ 2) :=
  ⟨5, by norm_num⟩
private theorem exists_1709 : ∃ d : ℕ, Nat.Prime (1709 ^ 2 + d ^ 2) :=
  ⟨14, by norm_num⟩
private theorem exists_1710 : ∃ d : ℕ, Nat.Prime (1710 ^ 2 + d ^ 2) :=
  ⟨13, by norm_num⟩
private theorem exists_1711 : ∃ d : ℕ, Nat.Prime (1711 ^ 2 + d ^ 2) :=
  ⟨4, by norm_num⟩
private theorem exists_1712 : ∃ d : ℕ, Nat.Prime (1712 ^ 2 + d ^ 2) :=
  ⟨5, by norm_num⟩
private theorem exists_1713 : ∃ d : ℕ, Nat.Prime (1713 ^ 2 + d ^ 2) :=
  ⟨38, by norm_num⟩
private theorem exists_1714 : ∃ d : ℕ, Nat.Prime (1714 ^ 2 + d ^ 2) :=
  ⟨15, by norm_num⟩
private theorem exists_1715 : ∃ d : ℕ, Nat.Prime (1715 ^ 2 + d ^ 2) :=
  ⟨32, by norm_num⟩
private theorem exists_1716 : ∃ d : ℕ, Nat.Prime (1716 ^ 2 + d ^ 2) :=
  ⟨1, by norm_num⟩
private theorem exists_1717 : ∃ d : ℕ, Nat.Prime (1717 ^ 2 + d ^ 2) :=
  ⟨10, by norm_num⟩
private theorem exists_1718 : ∃ d : ℕ, Nat.Prime (1718 ^ 2 + d ^ 2) :=
  ⟨7, by norm_num⟩
private theorem exists_1719 : ∃ d : ℕ, Nat.Prime (1719 ^ 2 + d ^ 2) :=
  ⟨4, by norm_num⟩
private theorem exists_1720 : ∃ d : ℕ, Nat.Prime (1720 ^ 2 + d ^ 2) :=
  ⟨9, by norm_num⟩
private theorem exists_1721 : ∃ d : ℕ, Nat.Prime (1721 ^ 2 + d ^ 2) :=
  ⟨6, by norm_num⟩
private theorem exists_1722 : ∃ d : ℕ, Nat.Prime (1722 ^ 2 + d ^ 2) :=
  ⟨25, by norm_num⟩
private theorem exists_1723 : ∃ d : ℕ, Nat.Prime (1723 ^ 2 + d ^ 2) :=
  ⟨2, by norm_num⟩
private theorem exists_1724 : ∃ d : ℕ, Nat.Prime (1724 ^ 2 + d ^ 2) :=
  ⟨9, by norm_num⟩
private theorem exists_1725 : ∃ d : ℕ, Nat.Prime (1725 ^ 2 + d ^ 2) :=
  ⟨8, by norm_num⟩
private theorem exists_1726 : ∃ d : ℕ, Nat.Prime (1726 ^ 2 + d ^ 2) :=
  ⟨25, by norm_num⟩
private theorem exists_1727 : ∃ d : ℕ, Nat.Prime (1727 ^ 2 + d ^ 2) :=
  ⟨8, by norm_num⟩
private theorem exists_1728 : ∃ d : ℕ, Nat.Prime (1728 ^ 2 + d ^ 2) :=
  ⟨23, by norm_num⟩
private theorem exists_1729 : ∃ d : ℕ, Nat.Prime (1729 ^ 2 + d ^ 2) :=
  ⟨10, by norm_num⟩
private theorem exists_1730 : ∃ d : ℕ, Nat.Prime (1730 ^ 2 + d ^ 2) :=
  ⟨3, by norm_num⟩
private theorem exists_1731 : ∃ d : ℕ, Nat.Prime (1731 ^ 2 + d ^ 2) :=
  ⟨4, by norm_num⟩
private theorem exists_1732 : ∃ d : ℕ, Nat.Prime (1732 ^ 2 + d ^ 2) :=
  ⟨3, by norm_num⟩
private theorem exists_1733 : ∃ d : ℕ, Nat.Prime (1733 ^ 2 + d ^ 2) :=
  ⟨8, by norm_num⟩
private theorem exists_1734 : ∃ d : ℕ, Nat.Prime (1734 ^ 2 + d ^ 2) :=
  ⟨5, by norm_num⟩
private theorem exists_1735 : ∃ d : ℕ, Nat.Prime (1735 ^ 2 + d ^ 2) :=
  ⟨16, by norm_num⟩
private theorem exists_1736 : ∃ d : ℕ, Nat.Prime (1736 ^ 2 + d ^ 2) :=
  ⟨1, by norm_num⟩
private theorem exists_1737 : ∃ d : ℕ, Nat.Prime (1737 ^ 2 + d ^ 2) :=
  ⟨8, by norm_num⟩
private theorem exists_1738 : ∃ d : ℕ, Nat.Prime (1738 ^ 2 + d ^ 2) :=
  ⟨3, by norm_num⟩
private theorem exists_1739 : ∃ d : ℕ, Nat.Prime (1739 ^ 2 + d ^ 2) :=
  ⟨4, by norm_num⟩
private theorem exists_1740 : ∃ d : ℕ, Nat.Prime (1740 ^ 2 + d ^ 2) :=
  ⟨13, by norm_num⟩
private theorem exists_1741 : ∃ d : ℕ, Nat.Prime (1741 ^ 2 + d ^ 2) :=
  ⟨16, by norm_num⟩
private theorem exists_1742 : ∃ d : ℕ, Nat.Prime (1742 ^ 2 + d ^ 2) :=
  ⟨3, by norm_num⟩
private theorem exists_1743 : ∃ d : ℕ, Nat.Prime (1743 ^ 2 + d ^ 2) :=
  ⟨10, by norm_num⟩
private theorem exists_1744 : ∃ d : ℕ, Nat.Prime (1744 ^ 2 + d ^ 2) :=
  ⟨21, by norm_num⟩
private theorem exists_1745 : ∃ d : ℕ, Nat.Prime (1745 ^ 2 + d ^ 2) :=
  ⟨4, by norm_num⟩
private theorem exists_1746 : ∃ d : ℕ, Nat.Prime (1746 ^ 2 + d ^ 2) :=
  ⟨35, by norm_num⟩
private theorem exists_1747 : ∃ d : ℕ, Nat.Prime (1747 ^ 2 + d ^ 2) :=
  ⟨8, by norm_num⟩
private theorem exists_1748 : ∃ d : ℕ, Nat.Prime (1748 ^ 2 + d ^ 2) :=
  ⟨3, by norm_num⟩
private theorem exists_1749 : ∃ d : ℕ, Nat.Prime (1749 ^ 2 + d ^ 2) :=
  ⟨16, by norm_num⟩
private theorem exists_1750 : ∃ d : ℕ, Nat.Prime (1750 ^ 2 + d ^ 2) :=
  ⟨3, by norm_num⟩
private theorem exists_block_1601_1620 (n : ℕ) (hlo : 1601 ≤ n) (hhi : n ≤ 1620) :
    ∃ d : ℕ, Nat.Prime (n ^ 2 + d ^ 2) := by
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
    ∃ d : ℕ, Nat.Prime (n ^ 2 + d ^ 2) := by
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
private theorem exists_block_1641_1660 (n : ℕ) (hlo : 1641 ≤ n) (hhi : n ≤ 1660) :
    ∃ d : ℕ, Nat.Prime (n ^ 2 + d ^ 2) := by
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
private theorem exists_block_1661_1680 (n : ℕ) (hlo : 1661 ≤ n) (hhi : n ≤ 1680) :
    ∃ d : ℕ, Nat.Prime (n ^ 2 + d ^ 2) := by
  interval_cases n
  · exact exists_1661
  · exact exists_1662
  · exact exists_1663
  · exact exists_1664
  · exact exists_1665
  · exact exists_1666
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
private theorem exists_block_1681_1700 (n : ℕ) (hlo : 1681 ≤ n) (hhi : n ≤ 1700) :
    ∃ d : ℕ, Nat.Prime (n ^ 2 + d ^ 2) := by
  interval_cases n
  · exact exists_1681
  · exact exists_1682
  · exact exists_1683
  · exact exists_1684
  · exact exists_1685
  · exact exists_1686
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
private theorem exists_block_1701_1720 (n : ℕ) (hlo : 1701 ≤ n) (hhi : n ≤ 1720) :
    ∃ d : ℕ, Nat.Prime (n ^ 2 + d ^ 2) := by
  interval_cases n
  · exact exists_1701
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
private theorem exists_block_1721_1740 (n : ℕ) (hlo : 1721 ≤ n) (hhi : n ≤ 1740) :
    ∃ d : ℕ, Nat.Prime (n ^ 2 + d ^ 2) := by
  interval_cases n
  · exact exists_1721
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
private theorem exists_block_1741_1750 (n : ℕ) (hlo : 1741 ≤ n) (hhi : n ≤ 1750) :
    ∃ d : ℕ, Nat.Prime (n ^ 2 + d ^ 2) := by
  interval_cases n
  · exact exists_1741
  · exact exists_1742
  · exact exists_1743
  · exact exists_1744
  · exact exists_1745
  · exact exists_1746
  · exact exists_1747
  · exact exists_1748
  · exact exists_1749
  · exact exists_1750

private theorem exists_of_range (n : ℕ) (hn : 1600 < n) (hN : n ≤ 1750) :
    ∃ d : ℕ, Nat.Prime (n ^ 2 + d ^ 2) := by
  rcases Nat.lt_or_ge n 1621 with h1621 | h1621
  · exact exists_block_1601_1620 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1621)
  rcases Nat.lt_or_ge n 1641 with h1641 | h1641
  · exact exists_block_1621_1640 n h1621 (Nat.lt_succ_iff.mp h1641)
  rcases Nat.lt_or_ge n 1661 with h1661 | h1661
  · exact exists_block_1641_1660 n h1641 (Nat.lt_succ_iff.mp h1661)
  rcases Nat.lt_or_ge n 1681 with h1681 | h1681
  · exact exists_block_1661_1680 n h1661 (Nat.lt_succ_iff.mp h1681)
  rcases Nat.lt_or_ge n 1701 with h1701 | h1701
  · exact exists_block_1681_1700 n h1681 (Nat.lt_succ_iff.mp h1701)
  rcases Nat.lt_or_ge n 1721 with h1721 | h1721
  · exact exists_block_1701_1720 n h1701 (Nat.lt_succ_iff.mp h1721)
  rcases Nat.lt_or_ge n 1741 with h1741 | h1741
  · exact exists_block_1721_1740 n h1721 (Nat.lt_succ_iff.mp h1741)
  exact exists_block_1741_1750 n h1741 hN

def H1 : Prop :=
  ∀ n : ℕ, 1600 < n → n ≤ 1750 → ∃ d : ℕ, Nat.Prime (n ^ 2 + d ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 1750 < n → ∃ d : ℕ, Nat.Prime (n ^ 2 + d ^ 2)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a069003_R2_H1_R1.H4 := by
  intro h1 h2 n hl
  rcases Nat.lt_or_ge 1750 n with h | h
  · exact h2 n h
  · exact h1 n hl h

end OMA.R_oeis_a069003_R2_H1_R1_H4_R1
