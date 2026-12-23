import OMAReductions.R_oeis_a219923_R1
import Mathlib

/-
  Every n with 1623 < n ≤ 1773 is x + y with x,y > 0 and x-1, x+1, 2xy+1 all prime.
  The leftover is the same claim for every n > 1773.
-/

namespace OMA.R_oeis_a219923_R1_H2_R1

private theorem exists_1624 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1624 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨6, 1618, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1625 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1625 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨6, 1619, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1626 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1626 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨6, 1620, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1627 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1627 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨72, 1555, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1628 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1628 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨30, 1598, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1629 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1629 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨4, 1625, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1630 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1630 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨4, 1626, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1631 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1631 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨6, 1625, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1632 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1632 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨102, 1530, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1633 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1633 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨4, 1629, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1634 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1634 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨72, 1562, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1635 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1635 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨4, 1631, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1636 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1636 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨12, 1624, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1637 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1637 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨42, 1595, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1638 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1638 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨18, 1620, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1639 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1639 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨6, 1633, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1640 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1640 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨6, 1634, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1641 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1641 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨12, 1629, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1642 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1642 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨42, 1600, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1643 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1643 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨60, 1583, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1644 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1644 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨4, 1640, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1645 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1645 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨18, 1627, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1646 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1646 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨6, 1640, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1647 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1647 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨12, 1635, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1648 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1648 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨30, 1618, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1649 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1649 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨6, 1643, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1650 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1650 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨12, 1638, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1651 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1651 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨4, 1647, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1652 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1652 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨6, 1646, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1653 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1653 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨30, 1623, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1654 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1654 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨6, 1648, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1655 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1655 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨30, 1625, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1656 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1656 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨4, 1652, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1657 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1657 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨6, 1651, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1658 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1658 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨150, 1508, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1659 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1659 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨4, 1655, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1660 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1660 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨4, 1656, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1661 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1661 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨6, 1655, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1662 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1662 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨72, 1590, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1663 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1663 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨18, 1645, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1664 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1664 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨30, 1634, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1665 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1665 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨30, 1635, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1666 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1666 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨4, 1662, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1667 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1667 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨30, 1637, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1668 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1668 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨4, 1664, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1669 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1669 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨12, 1657, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1670 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1670 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨18, 1652, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1671 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1671 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨4, 1667, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1672 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1672 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨6, 1666, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1673 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1673 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨18, 1655, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1674 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1674 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨18, 1656, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1675 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1675 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨6, 1669, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1676 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1676 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨12, 1664, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1677 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1677 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨42, 1635, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1678 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1678 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨108, 1570, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1679 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1679 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨12, 1667, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1680 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1680 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨6, 1674, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1681 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1681 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨4, 1677, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1682 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1682 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨6, 1676, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1683 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1683 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨30, 1653, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1684 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1684 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨4, 1680, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1685 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1685 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨6, 1679, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1686 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1686 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨4, 1682, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1687 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1687 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨6, 1681, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1688 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1688 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨108, 1580, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1689 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1689 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨42, 1647, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1690 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1690 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨42, 1648, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1691 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1691 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨30, 1661, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1692 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1692 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨6, 1686, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1693 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1693 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨4, 1689, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1694 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1694 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨18, 1676, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1695 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1695 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨6, 1689, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1696 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1696 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨4, 1692, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1697 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1697 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨42, 1655, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1698 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1698 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨4, 1694, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1699 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1699 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨60, 1639, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1700 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1700 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨42, 1658, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1701 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1701 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨4, 1697, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1702 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1702 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨6, 1696, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1703 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1703 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨18, 1685, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1704 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1704 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨12, 1692, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1705 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1705 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨6, 1699, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1706 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1706 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨60, 1646, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1707 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1707 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨30, 1677, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1708 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1708 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨4, 1704, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1709 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1709 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨30, 1679, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1710 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1710 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨4, 1706, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1711 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1711 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨42, 1669, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1712 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1712 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨12, 1700, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1713 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1713 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨30, 1683, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1714 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1714 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨4, 1710, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1715 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1715 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨6, 1709, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1716 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1716 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨4, 1712, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1717 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1717 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨6, 1711, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1718 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1718 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨30, 1688, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1719 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1719 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨4, 1715, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1720 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1720 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨4, 1716, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1721 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1721 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨12, 1709, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1722 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1722 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨6, 1716, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1723 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1723 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨18, 1705, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1724 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1724 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨18, 1706, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1725 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1725 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨12, 1713, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1726 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1726 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨6, 1720, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1727 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1727 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨12, 1715, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1728 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1728 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨18, 1710, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1729 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1729 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨42, 1687, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1730 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1730 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨12, 1718, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1731 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1731 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨12, 1719, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1732 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1732 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨12, 1720, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1733 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1733 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨30, 1703, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1734 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1734 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨4, 1730, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1735 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1735 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨6, 1729, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1736 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1736 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨42, 1694, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1737 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1737 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨6, 1731, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1738 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1738 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨4, 1734, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1739 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1739 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨72, 1667, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1740 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1740 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨6, 1734, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1741 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1741 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨180, 1561, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1742 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1742 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨12, 1730, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1743 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1743 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨4, 1739, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1744 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1744 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨4, 1740, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1745 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1745 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨12, 1733, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1746 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1746 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨12, 1734, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1747 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1747 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨12, 1735, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1748 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1748 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨270, 1478, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1749 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1749 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨30, 1719, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1750 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1750 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨6, 1744, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1751 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1751 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨12, 1739, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1752 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1752 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨12, 1740, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1753 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1753 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨108, 1645, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1754 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1754 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨12, 1742, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1755 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1755 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨4, 1751, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1756 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1756 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨6, 1750, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1757 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1757 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨6, 1751, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1758 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1758 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨4, 1754, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1759 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1759 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨180, 1579, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1760 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1760 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨12, 1748, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1761 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1761 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨4, 1757, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1762 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1762 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨42, 1720, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1763 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1763 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨30, 1733, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1764 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1764 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨4, 1760, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1765 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1765 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨12, 1753, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1766 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1766 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨6, 1760, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1767 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1767 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨150, 1617, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1768 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1768 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨30, 1738, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1769 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1769 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨6, 1763, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1770 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1770 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨6, 1764, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1771 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1771 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨102, 1669, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1772 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1772 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨6, 1766, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1773 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1773 = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  refine ⟨4, 1769, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

private theorem exists_block_1624_1643 (n : ℕ) (hlo : 1624 ≤ n) (hhi : n ≤ 1643) (h623 : 623 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  interval_cases n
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
  · exact exists_1641
  · exact exists_1642
  · exact exists_1643
private theorem exists_block_1644_1663 (n : ℕ) (hlo : 1644 ≤ n) (hhi : n ≤ 1663) (h623 : 623 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  interval_cases n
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
  · exact exists_1661
  · exact exists_1662
  · exact exists_1663
private theorem exists_block_1664_1683 (n : ℕ) (hlo : 1664 ≤ n) (hhi : n ≤ 1683) (h623 : 623 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  interval_cases n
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
  · exact exists_1681
  · exact exists_1682
  · exact exists_1683
private theorem exists_block_1684_1703 (n : ℕ) (hlo : 1684 ≤ n) (hhi : n ≤ 1703) (h623 : 623 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  interval_cases n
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
  · exact exists_1701
  · exact exists_1702
  · exact exists_1703
private theorem exists_block_1704_1723 (n : ℕ) (hlo : 1704 ≤ n) (hhi : n ≤ 1723) (h623 : 623 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  interval_cases n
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
  · exact exists_1722
  · exact exists_1723
private theorem exists_block_1724_1743 (n : ℕ) (hlo : 1724 ≤ n) (hhi : n ≤ 1743) (h623 : 623 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  interval_cases n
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
  · exact exists_1742
  · exact exists_1743
private theorem exists_block_1744_1763 (n : ℕ) (hlo : 1744 ≤ n) (hhi : n ≤ 1763) (h623 : 623 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  interval_cases n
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
  · exact exists_1762
  · exact exists_1763
private theorem exists_block_1764_1773 (n : ℕ) (hlo : 1764 ≤ n) (hhi : n ≤ 1773) (h623 : 623 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  interval_cases n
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

private theorem exists_of_range (n : ℕ) (hn : 1623 < n) (hN : n ≤ 1773) (h623 : 623 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime := by
  have hlo : 1624 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 1773 := hN
  rcases Nat.lt_or_ge n 1644 with hcut1644 | hcut1644
  · exact exists_block_1624_1643 n hlo (Nat.lt_succ_iff.mp hcut1644) h623
  rcases Nat.lt_or_ge n 1664 with hcut1664 | hcut1664
  · exact exists_block_1644_1663 n hcut1644 (Nat.lt_succ_iff.mp hcut1664) h623
  rcases Nat.lt_or_ge n 1684 with hcut1684 | hcut1684
  · exact exists_block_1664_1683 n hcut1664 (Nat.lt_succ_iff.mp hcut1684) h623
  rcases Nat.lt_or_ge n 1704 with hcut1704 | hcut1704
  · exact exists_block_1684_1703 n hcut1684 (Nat.lt_succ_iff.mp hcut1704) h623
  rcases Nat.lt_or_ge n 1724 with hcut1724 | hcut1724
  · exact exists_block_1704_1723 n hcut1704 (Nat.lt_succ_iff.mp hcut1724) h623
  rcases Nat.lt_or_ge n 1744 with hcut1744 | hcut1744
  · exact exists_block_1724_1743 n hcut1724 (Nat.lt_succ_iff.mp hcut1744) h623
  rcases Nat.lt_or_ge n 1764 with hcut1764 | hcut1764
  · exact exists_block_1744_1763 n hcut1744 (Nat.lt_succ_iff.mp hcut1764) h623
  exact exists_block_1764_1773 n hcut1764 hhi h623

def H1 : Prop :=
  ∀ n : ℕ, 623 < n → 1623 < n → n ≤ 1773 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧
      (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 623 < n → 1773 < n →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧
      (x - 1).Prime ∧ (x + 1).Prime ∧ (2 * x * y + 1).Prime

theorem H1_holds : H1 := by
  intro n h623 hn hN
  exact exists_of_range n hn hN h623

theorem main : H1 → H2 → OMA.R_oeis_a219923_R1.H2 := by
  intro h1 h2 n h623 hn
  rcases Nat.lt_or_ge 1773 n with h | h
  · exact h2 n h623 h
  · exact h1 n h623 hn h

end OMA.R_oeis_a219923_R1_H2_R1
