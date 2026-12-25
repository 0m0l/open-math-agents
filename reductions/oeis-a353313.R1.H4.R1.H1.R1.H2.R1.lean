import OMAReductions.R_oeis_a353313_R1_H4_R1_H1_R1
import Mathlib

/-! Threshold split for H2 of oeis-a353313.R1.H4.R1.H1.R1 at n = 1750 (cases in [1601, 1750]). -/

namespace OMA.R_oeis_a353313_R1_H4_R1_H1_R1_H2_R1

open OMA.S_oeis_a353313

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private lemma mk_cycle {n t p y : ℕ} (hp : 0 < p) (h3 : 3 ∣ y)
    (ht : step^[t] n = y) (hper : step^[p] y = y) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n :=
  ⟨t, p, hp, ht ▸ h3, by rw [ht, hper]⟩

private theorem exists_1601 (hr : 1601 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1601 ∧ step^[p] (step^[t] 1601) = step^[t] 1601 :=
  absurd hr (by decide)
private theorem exists_1602 (hr : 1602 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1602 ∧ step^[p] (step^[t] 1602) = step^[t] 1602 :=
  absurd hr (by decide)
private theorem exists_1603 (hr : 1603 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1603 ∧ step^[p] (step^[t] 1603) = step^[t] 1603 :=
  absurd hr (by decide)
private theorem exists_1604 (hr : 1604 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1604 ∧ step^[p] (step^[t] 1604) = step^[t] 1604 :=
  absurd hr (by decide)
private theorem exists_1605 (hr : 1605 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1605 ∧ step^[p] (step^[t] 1605) = step^[t] 1605 :=
  absurd hr (by decide)
private theorem exists_1606 (hr : 1606 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1606 ∧ step^[p] (step^[t] 1606) = step^[t] 1606 :=
  absurd hr (by decide)
private theorem exists_1607 (hr : 1607 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1607 ∧ step^[p] (step^[t] 1607) = step^[t] 1607 :=
  absurd hr (by decide)
private theorem exists_1608 (hr : 1608 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1608 ∧ step^[p] (step^[t] 1608) = step^[t] 1608 :=
  absurd hr (by decide)
private theorem exists_1609 (hr : 1609 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1609 ∧ step^[p] (step^[t] 1609) = step^[t] 1609 :=
  absurd hr (by decide)
private theorem exists_1610 (hr : 1610 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1610 ∧ step^[p] (step^[t] 1610) = step^[t] 1610 :=
  absurd hr (by decide)
private theorem exists_1611 (hr : 1611 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1611 ∧ step^[p] (step^[t] 1611) = step^[t] 1611 :=
  absurd hr (by decide)
private theorem exists_1612 (hr : 1612 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1612 ∧ step^[p] (step^[t] 1612) = step^[t] 1612 :=
  absurd hr (by decide)
private theorem exists_1613 (hr : 1613 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1613 ∧ step^[p] (step^[t] 1613) = step^[t] 1613 :=
  absurd hr (by decide)
private theorem exists_1614 (hr : 1614 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1614 ∧ step^[p] (step^[t] 1614) = step^[t] 1614 :=
  absurd hr (by decide)
private theorem exists_1615 (hr : 1615 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1615 ∧ step^[p] (step^[t] 1615) = step^[t] 1615 :=
  absurd hr (by decide)
private theorem exists_1616 (hr : 1616 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1616 ∧ step^[p] (step^[t] 1616) = step^[t] 1616 :=
  absurd hr (by decide)
private theorem exists_1617 (hr : 1617 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1617 ∧ step^[p] (step^[t] 1617) = step^[t] 1617 :=
  absurd hr (by decide)
private theorem exists_1618 (hr : 1618 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1618 ∧ step^[p] (step^[t] 1618) = step^[t] 1618 :=
  absurd hr (by decide)
private theorem exists_1619 (hr : 1619 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1619 ∧ step^[p] (step^[t] 1619) = step^[t] 1619 :=
  absurd hr (by decide)
private theorem exists_1620 (hr : 1620 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1620 ∧ step^[p] (step^[t] 1620) = step^[t] 1620 :=
  absurd hr (by decide)
private theorem exists_1621 (hr : 1621 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1621 ∧ step^[p] (step^[t] 1621) = step^[t] 1621 :=
  absurd hr (by decide)
private theorem exists_1622 (hr : 1622 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1622 ∧ step^[p] (step^[t] 1622) = step^[t] 1622 :=
  absurd hr (by decide)
private theorem exists_1623 (hr : 1623 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1623 ∧ step^[p] (step^[t] 1623) = step^[t] 1623 :=
  absurd hr (by decide)
private theorem exists_1624 (hr : 1624 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1624 ∧ step^[p] (step^[t] 1624) = step^[t] 1624 :=
  absurd hr (by decide)
private theorem exists_1625 (hr : 1625 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1625 ∧ step^[p] (step^[t] 1625) = step^[t] 1625 :=
  absurd hr (by decide)
private theorem exists_1626 (hr : 1626 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1626 ∧ step^[p] (step^[t] 1626) = step^[t] 1626 :=
  absurd hr (by decide)
private theorem exists_1627 (hr : 1627 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1627 ∧ step^[p] (step^[t] 1627) = step^[t] 1627 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 1627 = 222) (by decide : step^[15] 222 = 4034)) (step_trans (by decide : step^[15] 4034 = 2750) (by decide : step^[15] 2750 = 1876))) (by decide : step^[9] 1876 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_1628 (hr : 1628 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1628 ∧ step^[p] (step^[t] 1628) = step^[t] 1628 :=
  absurd hr (by decide)
private theorem exists_1629 (hr : 1629 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1629 ∧ step^[p] (step^[t] 1629) = step^[t] 1629 :=
  absurd hr (by decide)
private theorem exists_1630 (hr : 1630 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1630 ∧ step^[p] (step^[t] 1630) = step^[t] 1630 :=
  absurd hr (by decide)
private theorem exists_1631 (hr : 1631 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1631 ∧ step^[p] (step^[t] 1631) = step^[t] 1631 :=
  absurd hr (by decide)
private theorem exists_1632 (hr : 1632 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1632 ∧ step^[p] (step^[t] 1632) = step^[t] 1632 :=
  absurd hr (by decide)
private theorem exists_1633 (hr : 1633 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1633 ∧ step^[p] (step^[t] 1633) = step^[t] 1633 :=
  absurd hr (by decide)
private theorem exists_1634 (hr : 1634 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1634 ∧ step^[p] (step^[t] 1634) = step^[t] 1634 :=
  absurd hr (by decide)
private theorem exists_1635 (hr : 1635 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1635 ∧ step^[p] (step^[t] 1635) = step^[t] 1635 :=
  absurd hr (by decide)
private theorem exists_1636 (hr : 1636 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1636 ∧ step^[p] (step^[t] 1636) = step^[t] 1636 :=
  absurd hr (by decide)
private theorem exists_1637 (hr : 1637 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1637 ∧ step^[p] (step^[t] 1637) = step^[t] 1637 :=
  absurd hr (by decide)
private theorem exists_1638 (hr : 1638 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1638 ∧ step^[p] (step^[t] 1638) = step^[t] 1638 :=
  absurd hr (by decide)
private theorem exists_1639 (hr : 1639 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1639 ∧ step^[p] (step^[t] 1639) = step^[t] 1639 :=
  absurd hr (by decide)
private theorem exists_1640 (hr : 1640 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1640 ∧ step^[p] (step^[t] 1640) = step^[t] 1640 :=
  absurd hr (by decide)
private theorem exists_1641 (hr : 1641 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1641 ∧ step^[p] (step^[t] 1641) = step^[t] 1641 :=
  absurd hr (by decide)
private theorem exists_1642 (hr : 1642 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1642 ∧ step^[p] (step^[t] 1642) = step^[t] 1642 :=
  absurd hr (by decide)
private theorem exists_1643 (hr : 1643 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1643 ∧ step^[p] (step^[t] 1643) = step^[t] 1643 :=
  absurd hr (by decide)
private theorem exists_1644 (hr : 1644 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1644 ∧ step^[p] (step^[t] 1644) = step^[t] 1644 :=
  absurd hr (by decide)
private theorem exists_1645 (hr : 1645 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1645 ∧ step^[p] (step^[t] 1645) = step^[t] 1645 :=
  absurd hr (by decide)
private theorem exists_1646 (hr : 1646 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1646 ∧ step^[p] (step^[t] 1646) = step^[t] 1646 :=
  absurd hr (by decide)
private theorem exists_1647 (hr : 1647 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1647 ∧ step^[p] (step^[t] 1647) = step^[t] 1647 :=
  absurd hr (by decide)
private theorem exists_1648 (hr : 1648 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1648 ∧ step^[p] (step^[t] 1648) = step^[t] 1648 :=
  absurd hr (by decide)
private theorem exists_1649 (hr : 1649 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1649 ∧ step^[p] (step^[t] 1649) = step^[t] 1649 :=
  absurd hr (by decide)
private theorem exists_1650 (hr : 1650 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1650 ∧ step^[p] (step^[t] 1650) = step^[t] 1650 :=
  absurd hr (by decide)
private theorem exists_1651 (hr : 1651 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1651 ∧ step^[p] (step^[t] 1651) = step^[t] 1651 :=
  absurd hr (by decide)
private theorem exists_1652 (hr : 1652 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1652 ∧ step^[p] (step^[t] 1652) = step^[t] 1652 :=
  absurd hr (by decide)
private theorem exists_1653 (hr : 1653 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1653 ∧ step^[p] (step^[t] 1653) = step^[t] 1653 :=
  absurd hr (by decide)
private theorem exists_1654 (hr : 1654 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1654 ∧ step^[p] (step^[t] 1654) = step^[t] 1654 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 1654 = 5641) (by decide : step^[15] 5641 = 770)) (step_trans (by decide : step^[15] 770 = 534) (by decide : step^[15] 534 = 374))) (step_trans (by decide : step^[15] 374 = 270) (by decide : step^[15] 270 = 6144))) (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (step_trans (by decide : step^[15] 1785900 = 48710) (by decide : step^[15] 48710 = 165775))) (step_trans (step_trans (by decide : step^[15] 165775 = 4519) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144)))
private theorem exists_1655 (hr : 1655 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1655 ∧ step^[p] (step^[t] 1655) = step^[t] 1655 :=
  absurd hr (by decide)
private theorem exists_1656 (hr : 1656 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1656 ∧ step^[p] (step^[t] 1656) = step^[t] 1656 :=
  absurd hr (by decide)
private theorem exists_1657 (hr : 1657 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1657 ∧ step^[p] (step^[t] 1657) = step^[t] 1657 :=
  absurd hr (by decide)
private theorem exists_1658 (hr : 1658 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1658 ∧ step^[p] (step^[t] 1658) = step^[t] 1658 :=
  absurd hr (by decide)
private theorem exists_1659 (hr : 1659 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1659 ∧ step^[p] (step^[t] 1659) = step^[t] 1659 :=
  absurd hr (by decide)
private theorem exists_1660 (hr : 1660 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1660 ∧ step^[p] (step^[t] 1660) = step^[t] 1660 :=
  absurd hr (by decide)
private theorem exists_1661 (hr : 1661 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1661 ∧ step^[p] (step^[t] 1661) = step^[t] 1661 :=
  absurd hr (by decide)
private theorem exists_1662 (hr : 1662 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1662 ∧ step^[p] (step^[t] 1662) = step^[t] 1662 :=
  absurd hr (by decide)
private theorem exists_1663 (hr : 1663 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1663 ∧ step^[p] (step^[t] 1663) = step^[t] 1663 :=
  absurd hr (by decide)
private theorem exists_1664 (hr : 1664 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1664 ∧ step^[p] (step^[t] 1664) = step^[t] 1664 :=
  absurd hr (by decide)
private theorem exists_1665 (hr : 1665 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1665 ∧ step^[p] (step^[t] 1665) = step^[t] 1665 :=
  absurd hr (by decide)
private theorem exists_1666 (hr : 1666 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1666 ∧ step^[p] (step^[t] 1666) = step^[t] 1666 :=
  absurd hr (by decide)
private theorem exists_1667 (hr : 1667 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1667 ∧ step^[p] (step^[t] 1667) = step^[t] 1667 :=
  absurd hr (by decide)
private theorem exists_1668 (hr : 1668 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1668 ∧ step^[p] (step^[t] 1668) = step^[t] 1668 :=
  absurd hr (by decide)
private theorem exists_1669 (hr : 1669 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1669 ∧ step^[p] (step^[t] 1669) = step^[t] 1669 :=
  absurd hr (by decide)
private theorem exists_1670 (hr : 1670 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1670 ∧ step^[p] (step^[t] 1670) = step^[t] 1670 :=
  absurd hr (by decide)
private theorem exists_1671 (hr : 1671 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1671 ∧ step^[p] (step^[t] 1671) = step^[t] 1671 :=
  absurd hr (by decide)
private theorem exists_1672 (hr : 1672 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1672 ∧ step^[p] (step^[t] 1672) = step^[t] 1672 :=
  absurd hr (by decide)
private theorem exists_1673 (hr : 1673 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1673 ∧ step^[p] (step^[t] 1673) = step^[t] 1673 :=
  absurd hr (by decide)
private theorem exists_1674 (hr : 1674 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1674 ∧ step^[p] (step^[t] 1674) = step^[t] 1674 :=
  absurd hr (by decide)
private theorem exists_1675 (hr : 1675 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1675 ∧ step^[p] (step^[t] 1675) = step^[t] 1675 :=
  absurd hr (by decide)
private theorem exists_1676 (hr : 1676 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1676 ∧ step^[p] (step^[t] 1676) = step^[t] 1676 :=
  absurd hr (by decide)
private theorem exists_1677 (hr : 1677 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1677 ∧ step^[p] (step^[t] 1677) = step^[t] 1677 :=
  absurd hr (by decide)
private theorem exists_1678 (hr : 1678 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1678 ∧ step^[p] (step^[t] 1678) = step^[t] 1678 :=
  absurd hr (by decide)
private theorem exists_1679 (hr : 1679 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1679 ∧ step^[p] (step^[t] 1679) = step^[t] 1679 :=
  absurd hr (by decide)
private theorem exists_1680 (hr : 1680 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1680 ∧ step^[p] (step^[t] 1680) = step^[t] 1680 :=
  absurd hr (by decide)
private theorem exists_1681 (hr : 1681 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1681 ∧ step^[p] (step^[t] 1681) = step^[t] 1681 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1681 = 230) (by decide : step^[15] 230 = 174)) (by decide : step^[7] 174 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_1682 (hr : 1682 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1682 ∧ step^[p] (step^[t] 1682) = step^[t] 1682 :=
  absurd hr (by decide)
private theorem exists_1683 (hr : 1683 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1683 ∧ step^[p] (step^[t] 1683) = step^[t] 1683 :=
  absurd hr (by decide)
private theorem exists_1684 (hr : 1684 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1684 ∧ step^[p] (step^[t] 1684) = step^[t] 1684 :=
  absurd hr (by decide)
private theorem exists_1685 (hr : 1685 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1685 ∧ step^[p] (step^[t] 1685) = step^[t] 1685 :=
  absurd hr (by decide)
private theorem exists_1686 (hr : 1686 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1686 ∧ step^[p] (step^[t] 1686) = step^[t] 1686 :=
  absurd hr (by decide)
private theorem exists_1687 (hr : 1687 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1687 ∧ step^[p] (step^[t] 1687) = step^[t] 1687 :=
  absurd hr (by decide)
private theorem exists_1688 (hr : 1688 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1688 ∧ step^[p] (step^[t] 1688) = step^[t] 1688 :=
  absurd hr (by decide)
private theorem exists_1689 (hr : 1689 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1689 ∧ step^[p] (step^[t] 1689) = step^[t] 1689 :=
  absurd hr (by decide)
private theorem exists_1690 (hr : 1690 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1690 ∧ step^[p] (step^[t] 1690) = step^[t] 1690 :=
  absurd hr (by decide)
private theorem exists_1691 (hr : 1691 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1691 ∧ step^[p] (step^[t] 1691) = step^[t] 1691 :=
  absurd hr (by decide)
private theorem exists_1692 (hr : 1692 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1692 ∧ step^[p] (step^[t] 1692) = step^[t] 1692 :=
  absurd hr (by decide)
private theorem exists_1693 (hr : 1693 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1693 ∧ step^[p] (step^[t] 1693) = step^[t] 1693 :=
  absurd hr (by decide)
private theorem exists_1694 (hr : 1694 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1694 ∧ step^[p] (step^[t] 1694) = step^[t] 1694 :=
  absurd hr (by decide)
private theorem exists_1695 (hr : 1695 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1695 ∧ step^[p] (step^[t] 1695) = step^[t] 1695 :=
  absurd hr (by decide)
private theorem exists_1696 (hr : 1696 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1696 ∧ step^[p] (step^[t] 1696) = step^[t] 1696 :=
  absurd hr (by decide)
private theorem exists_1697 (hr : 1697 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1697 ∧ step^[p] (step^[t] 1697) = step^[t] 1697 :=
  absurd hr (by decide)
private theorem exists_1698 (hr : 1698 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1698 ∧ step^[p] (step^[t] 1698) = step^[t] 1698 :=
  absurd hr (by decide)
private theorem exists_1699 (hr : 1699 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1699 ∧ step^[p] (step^[t] 1699) = step^[t] 1699 :=
  absurd hr (by decide)
private theorem exists_1700 (hr : 1700 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1700 ∧ step^[p] (step^[t] 1700) = step^[t] 1700 :=
  absurd hr (by decide)
private theorem exists_1701 (hr : 1701 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1701 ∧ step^[p] (step^[t] 1701) = step^[t] 1701 :=
  absurd hr (by decide)
private theorem exists_1702 (hr : 1702 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1702 ∧ step^[p] (step^[t] 1702) = step^[t] 1702 :=
  absurd hr (by decide)
private theorem exists_1703 (hr : 1703 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1703 ∧ step^[p] (step^[t] 1703) = step^[t] 1703 :=
  absurd hr (by decide)
private theorem exists_1704 (hr : 1704 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1704 ∧ step^[p] (step^[t] 1704) = step^[t] 1704 :=
  absurd hr (by decide)
private theorem exists_1705 (hr : 1705 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1705 ∧ step^[p] (step^[t] 1705) = step^[t] 1705 :=
  absurd hr (by decide)
private theorem exists_1706 (hr : 1706 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1706 ∧ step^[p] (step^[t] 1706) = step^[t] 1706 :=
  absurd hr (by decide)
private theorem exists_1707 (hr : 1707 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1707 ∧ step^[p] (step^[t] 1707) = step^[t] 1707 :=
  absurd hr (by decide)
private theorem exists_1708 (hr : 1708 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1708 ∧ step^[p] (step^[t] 1708) = step^[t] 1708 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1708 = 1170) (by decide : step^[15] 1170 = 173)) (step_trans (by decide : step^[15] 173 = 794) (by decide : step^[4] 794 = 6144))) (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (step_trans (by decide : step^[15] 1785900 = 48710) (by decide : step^[15] 48710 = 165775))) (step_trans (step_trans (by decide : step^[15] 165775 = 4519) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144)))
private theorem exists_1709 (hr : 1709 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1709 ∧ step^[p] (step^[t] 1709) = step^[t] 1709 :=
  absurd hr (by decide)
private theorem exists_1710 (hr : 1710 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1710 ∧ step^[p] (step^[t] 1710) = step^[t] 1710 :=
  absurd hr (by decide)
private theorem exists_1711 (hr : 1711 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1711 ∧ step^[p] (step^[t] 1711) = step^[t] 1711 :=
  absurd hr (by decide)
private theorem exists_1712 (hr : 1712 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1712 ∧ step^[p] (step^[t] 1712) = step^[t] 1712 :=
  absurd hr (by decide)
private theorem exists_1713 (hr : 1713 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1713 ∧ step^[p] (step^[t] 1713) = step^[t] 1713 :=
  absurd hr (by decide)
private theorem exists_1714 (hr : 1714 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1714 ∧ step^[p] (step^[t] 1714) = step^[t] 1714 :=
  absurd hr (by decide)
private theorem exists_1715 (hr : 1715 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1715 ∧ step^[p] (step^[t] 1715) = step^[t] 1715 :=
  absurd hr (by decide)
private theorem exists_1716 (hr : 1716 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1716 ∧ step^[p] (step^[t] 1716) = step^[t] 1716 :=
  absurd hr (by decide)
private theorem exists_1717 (hr : 1717 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1717 ∧ step^[p] (step^[t] 1717) = step^[t] 1717 :=
  absurd hr (by decide)
private theorem exists_1718 (hr : 1718 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1718 ∧ step^[p] (step^[t] 1718) = step^[t] 1718 :=
  absurd hr (by decide)
private theorem exists_1719 (hr : 1719 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1719 ∧ step^[p] (step^[t] 1719) = step^[t] 1719 :=
  absurd hr (by decide)
private theorem exists_1720 (hr : 1720 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1720 ∧ step^[p] (step^[t] 1720) = step^[t] 1720 :=
  absurd hr (by decide)
private theorem exists_1721 (hr : 1721 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1721 ∧ step^[p] (step^[t] 1721) = step^[t] 1721 :=
  absurd hr (by decide)
private theorem exists_1722 (hr : 1722 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1722 ∧ step^[p] (step^[t] 1722) = step^[t] 1722 :=
  absurd hr (by decide)
private theorem exists_1723 (hr : 1723 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1723 ∧ step^[p] (step^[t] 1723) = step^[t] 1723 :=
  absurd hr (by decide)
private theorem exists_1724 (hr : 1724 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1724 ∧ step^[p] (step^[t] 1724) = step^[t] 1724 :=
  absurd hr (by decide)
private theorem exists_1725 (hr : 1725 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1725 ∧ step^[p] (step^[t] 1725) = step^[t] 1725 :=
  absurd hr (by decide)
private theorem exists_1726 (hr : 1726 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1726 ∧ step^[p] (step^[t] 1726) = step^[t] 1726 :=
  absurd hr (by decide)
private theorem exists_1727 (hr : 1727 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1727 ∧ step^[p] (step^[t] 1727) = step^[t] 1727 :=
  absurd hr (by decide)
private theorem exists_1728 (hr : 1728 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1728 ∧ step^[p] (step^[t] 1728) = step^[t] 1728 :=
  absurd hr (by decide)
private theorem exists_1729 (hr : 1729 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1729 ∧ step^[p] (step^[t] 1729) = step^[t] 1729 :=
  absurd hr (by decide)
private theorem exists_1730 (hr : 1730 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1730 ∧ step^[p] (step^[t] 1730) = step^[t] 1730 :=
  absurd hr (by decide)
private theorem exists_1731 (hr : 1731 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1731 ∧ step^[p] (step^[t] 1731) = step^[t] 1731 :=
  absurd hr (by decide)
private theorem exists_1732 (hr : 1732 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1732 ∧ step^[p] (step^[t] 1732) = step^[t] 1732 :=
  absurd hr (by decide)
private theorem exists_1733 (hr : 1733 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1733 ∧ step^[p] (step^[t] 1733) = step^[t] 1733 :=
  absurd hr (by decide)
private theorem exists_1734 (hr : 1734 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1734 ∧ step^[p] (step^[t] 1734) = step^[t] 1734 :=
  absurd hr (by decide)
private theorem exists_1735 (hr : 1735 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1735 ∧ step^[p] (step^[t] 1735) = step^[t] 1735 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 1735 = 5924) (by decide : step^[15] 5924 = 504319)) (step_trans (by decide : step^[15] 504319 = 2748) (by decide : step^[15] 2748 = 1894))) (by decide : step^[9] 1894 = 15)) (step_trans (step_trans (step_trans (by decide : step^[15] 15 = 2048) (by decide : step^[15] 2048 = 174935)) (step_trans (by decide : step^[15] 174935 = 595300) (by decide : step^[15] 595300 = 81185))) (step_trans (step_trans (by decide : step^[15] 81185 = 276294) (by decide : step^[15] 276294 = 7534)) (by decide : step^[13] 7534 = 15)))
private theorem exists_1736 (hr : 1736 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1736 ∧ step^[p] (step^[t] 1736) = step^[t] 1736 :=
  absurd hr (by decide)
private theorem exists_1737 (hr : 1737 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1737 ∧ step^[p] (step^[t] 1737) = step^[t] 1737 :=
  absurd hr (by decide)
private theorem exists_1738 (hr : 1738 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1738 ∧ step^[p] (step^[t] 1738) = step^[t] 1738 :=
  absurd hr (by decide)
private theorem exists_1739 (hr : 1739 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1739 ∧ step^[p] (step^[t] 1739) = step^[t] 1739 :=
  absurd hr (by decide)
private theorem exists_1740 (hr : 1740 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1740 ∧ step^[p] (step^[t] 1740) = step^[t] 1740 :=
  absurd hr (by decide)
private theorem exists_1741 (hr : 1741 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1741 ∧ step^[p] (step^[t] 1741) = step^[t] 1741 :=
  absurd hr (by decide)
private theorem exists_1742 (hr : 1742 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1742 ∧ step^[p] (step^[t] 1742) = step^[t] 1742 :=
  absurd hr (by decide)
private theorem exists_1743 (hr : 1743 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1743 ∧ step^[p] (step^[t] 1743) = step^[t] 1743 :=
  absurd hr (by decide)
private theorem exists_1744 (hr : 1744 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1744 ∧ step^[p] (step^[t] 1744) = step^[t] 1744 :=
  absurd hr (by decide)
private theorem exists_1745 (hr : 1745 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1745 ∧ step^[p] (step^[t] 1745) = step^[t] 1745 :=
  absurd hr (by decide)
private theorem exists_1746 (hr : 1746 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1746 ∧ step^[p] (step^[t] 1746) = step^[t] 1746 :=
  absurd hr (by decide)
private theorem exists_1747 (hr : 1747 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1747 ∧ step^[p] (step^[t] 1747) = step^[t] 1747 :=
  absurd hr (by decide)
private theorem exists_1748 (hr : 1748 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1748 ∧ step^[p] (step^[t] 1748) = step^[t] 1748 :=
  absurd hr (by decide)
private theorem exists_1749 (hr : 1749 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1749 ∧ step^[p] (step^[t] 1749) = step^[t] 1749 :=
  absurd hr (by decide)
private theorem exists_1750 (hr : 1750 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1750 ∧ step^[p] (step^[t] 1750) = step^[t] 1750 :=
  absurd hr (by decide)

private theorem block_1601_1625 (n : ℕ) (hlo : 1601 ≤ n) (hhi : n ≤ 1625) (h0 : n % 27 = 7) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1601 h0
  · exact exists_1602 h0
  · exact exists_1603 h0
  · exact exists_1604 h0
  · exact exists_1605 h0
  · exact exists_1606 h0
  · exact exists_1607 h0
  · exact exists_1608 h0
  · exact exists_1609 h0
  · exact exists_1610 h0
  · exact exists_1611 h0
  · exact exists_1612 h0
  · exact exists_1613 h0
  · exact exists_1614 h0
  · exact exists_1615 h0
  · exact exists_1616 h0
  · exact exists_1617 h0
  · exact exists_1618 h0
  · exact exists_1619 h0
  · exact exists_1620 h0
  · exact exists_1621 h0
  · exact exists_1622 h0
  · exact exists_1623 h0
  · exact exists_1624 h0
  · exact exists_1625 h0
private theorem block_1626_1650 (n : ℕ) (hlo : 1626 ≤ n) (hhi : n ≤ 1650) (h0 : n % 27 = 7) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1626 h0
  · exact exists_1627 h0
  · exact exists_1628 h0
  · exact exists_1629 h0
  · exact exists_1630 h0
  · exact exists_1631 h0
  · exact exists_1632 h0
  · exact exists_1633 h0
  · exact exists_1634 h0
  · exact exists_1635 h0
  · exact exists_1636 h0
  · exact exists_1637 h0
  · exact exists_1638 h0
  · exact exists_1639 h0
  · exact exists_1640 h0
  · exact exists_1641 h0
  · exact exists_1642 h0
  · exact exists_1643 h0
  · exact exists_1644 h0
  · exact exists_1645 h0
  · exact exists_1646 h0
  · exact exists_1647 h0
  · exact exists_1648 h0
  · exact exists_1649 h0
  · exact exists_1650 h0
private theorem block_1651_1675 (n : ℕ) (hlo : 1651 ≤ n) (hhi : n ≤ 1675) (h0 : n % 27 = 7) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1651 h0
  · exact exists_1652 h0
  · exact exists_1653 h0
  · exact exists_1654 h0
  · exact exists_1655 h0
  · exact exists_1656 h0
  · exact exists_1657 h0
  · exact exists_1658 h0
  · exact exists_1659 h0
  · exact exists_1660 h0
  · exact exists_1661 h0
  · exact exists_1662 h0
  · exact exists_1663 h0
  · exact exists_1664 h0
  · exact exists_1665 h0
  · exact exists_1666 h0
  · exact exists_1667 h0
  · exact exists_1668 h0
  · exact exists_1669 h0
  · exact exists_1670 h0
  · exact exists_1671 h0
  · exact exists_1672 h0
  · exact exists_1673 h0
  · exact exists_1674 h0
  · exact exists_1675 h0
private theorem block_1676_1700 (n : ℕ) (hlo : 1676 ≤ n) (hhi : n ≤ 1700) (h0 : n % 27 = 7) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1676 h0
  · exact exists_1677 h0
  · exact exists_1678 h0
  · exact exists_1679 h0
  · exact exists_1680 h0
  · exact exists_1681 h0
  · exact exists_1682 h0
  · exact exists_1683 h0
  · exact exists_1684 h0
  · exact exists_1685 h0
  · exact exists_1686 h0
  · exact exists_1687 h0
  · exact exists_1688 h0
  · exact exists_1689 h0
  · exact exists_1690 h0
  · exact exists_1691 h0
  · exact exists_1692 h0
  · exact exists_1693 h0
  · exact exists_1694 h0
  · exact exists_1695 h0
  · exact exists_1696 h0
  · exact exists_1697 h0
  · exact exists_1698 h0
  · exact exists_1699 h0
  · exact exists_1700 h0
private theorem block_1701_1725 (n : ℕ) (hlo : 1701 ≤ n) (hhi : n ≤ 1725) (h0 : n % 27 = 7) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1701 h0
  · exact exists_1702 h0
  · exact exists_1703 h0
  · exact exists_1704 h0
  · exact exists_1705 h0
  · exact exists_1706 h0
  · exact exists_1707 h0
  · exact exists_1708 h0
  · exact exists_1709 h0
  · exact exists_1710 h0
  · exact exists_1711 h0
  · exact exists_1712 h0
  · exact exists_1713 h0
  · exact exists_1714 h0
  · exact exists_1715 h0
  · exact exists_1716 h0
  · exact exists_1717 h0
  · exact exists_1718 h0
  · exact exists_1719 h0
  · exact exists_1720 h0
  · exact exists_1721 h0
  · exact exists_1722 h0
  · exact exists_1723 h0
  · exact exists_1724 h0
  · exact exists_1725 h0
private theorem block_1726_1750 (n : ℕ) (hlo : 1726 ≤ n) (hhi : n ≤ 1750) (h0 : n % 27 = 7) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1726 h0
  · exact exists_1727 h0
  · exact exists_1728 h0
  · exact exists_1729 h0
  · exact exists_1730 h0
  · exact exists_1731 h0
  · exact exists_1732 h0
  · exact exists_1733 h0
  · exact exists_1734 h0
  · exact exists_1735 h0
  · exact exists_1736 h0
  · exact exists_1737 h0
  · exact exists_1738 h0
  · exact exists_1739 h0
  · exact exists_1740 h0
  · exact exists_1741 h0
  · exact exists_1742 h0
  · exact exists_1743 h0
  · exact exists_1744 h0
  · exact exists_1745 h0
  · exact exists_1746 h0
  · exact exists_1747 h0
  · exact exists_1748 h0
  · exact exists_1749 h0
  · exact exists_1750 h0

private theorem of_range (n : ℕ) (hlo : 1601 ≤ n) (hN : n ≤ 1750) (h0 : n % 27 = 7) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  rcases Nat.lt_or_ge n 1626 with h1626 | h1626
  · exact block_1601_1625 n hlo (Nat.lt_succ_iff.mp h1626) h0
  rcases Nat.lt_or_ge n 1651 with h1651 | h1651
  · exact block_1626_1650 n h1626 (Nat.lt_succ_iff.mp h1651) h0
  rcases Nat.lt_or_ge n 1676 with h1676 | h1676
  · exact block_1651_1675 n h1651 (Nat.lt_succ_iff.mp h1676) h0
  rcases Nat.lt_or_ge n 1701 with h1701 | h1701
  · exact block_1676_1700 n h1676 (Nat.lt_succ_iff.mp h1701) h0
  rcases Nat.lt_or_ge n 1726 with h1726 | h1726
  · exact block_1701_1725 n h1701 (Nat.lt_succ_iff.mp h1726) h0
  exact block_1726_1750 n h1726 hN h0

def H1 : Prop := ∀ n : ℕ, 1600 < n → n ≤ 1750 → n % 27 = 7 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

def H2 : Prop := ∀ n : ℕ, 1750 < n → n % 27 = 7 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1601 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a353313_R1_H4_R1_H1_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1750
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a353313_R1_H4_R1_H1_R1_H2_R1
