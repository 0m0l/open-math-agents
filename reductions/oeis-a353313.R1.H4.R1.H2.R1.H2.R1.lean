import OMAReductions.R_oeis_a353313_R1_H4_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a353313.R1.H4.R1.H2.R1 at n = 1732 (cases in [1583, 1732]). -/

namespace OMA.R_oeis_a353313_R1_H4_R1_H2_R1_H2_R1

open OMA.S_oeis_a353313

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private lemma mk_cycle {n t p y : ℕ} (hp : 0 < p) (h3 : 3 ∣ y)
    (ht : step^[t] n = y) (hper : step^[p] y = y) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n :=
  ⟨t, p, hp, ht ▸ h3, by rw [ht, hper]⟩

private theorem exists_1583 (hr : 1583 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1583 ∧ step^[p] (step^[t] 1583) = step^[t] 1583 :=
  absurd hr (by decide)
private theorem exists_1584 (hr : 1584 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1584 ∧ step^[p] (step^[t] 1584) = step^[t] 1584 :=
  absurd hr (by decide)
private theorem exists_1585 (hr : 1585 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1585 ∧ step^[p] (step^[t] 1585) = step^[t] 1585 :=
  absurd hr (by decide)
private theorem exists_1586 (hr : 1586 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1586 ∧ step^[p] (step^[t] 1586) = step^[t] 1586 :=
  absurd hr (by decide)
private theorem exists_1587 (hr : 1587 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1587 ∧ step^[p] (step^[t] 1587) = step^[t] 1587 :=
  absurd hr (by decide)
private theorem exists_1588 (hr : 1588 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1588 ∧ step^[p] (step^[t] 1588) = step^[t] 1588 :=
  absurd hr (by decide)
private theorem exists_1589 (hr : 1589 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1589 ∧ step^[p] (step^[t] 1589) = step^[t] 1589 :=
  absurd hr (by decide)
private theorem exists_1590 (hr : 1590 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1590 ∧ step^[p] (step^[t] 1590) = step^[t] 1590 :=
  absurd hr (by decide)
private theorem exists_1591 (hr : 1591 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1591 ∧ step^[p] (step^[t] 1591) = step^[t] 1591 :=
  absurd hr (by decide)
private theorem exists_1592 (hr : 1592 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1592 ∧ step^[p] (step^[t] 1592) = step^[t] 1592 :=
  absurd hr (by decide)
private theorem exists_1593 (hr : 1593 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1593 ∧ step^[p] (step^[t] 1593) = step^[t] 1593 :=
  absurd hr (by decide)
private theorem exists_1594 (hr : 1594 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1594 ∧ step^[p] (step^[t] 1594) = step^[t] 1594 :=
  absurd hr (by decide)
private theorem exists_1595 (hr : 1595 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1595 ∧ step^[p] (step^[t] 1595) = step^[t] 1595 :=
  absurd hr (by decide)
private theorem exists_1596 (hr : 1596 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1596 ∧ step^[p] (step^[t] 1596) = step^[t] 1596 :=
  absurd hr (by decide)
private theorem exists_1597 (hr : 1597 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1597 ∧ step^[p] (step^[t] 1597) = step^[t] 1597 :=
  absurd hr (by decide)
private theorem exists_1598 (hr : 1598 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1598 ∧ step^[p] (step^[t] 1598) = step^[t] 1598 :=
  absurd hr (by decide)
private theorem exists_1599 (hr : 1599 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1599 ∧ step^[p] (step^[t] 1599) = step^[t] 1599 :=
  absurd hr (by decide)
private theorem exists_1600 (hr : 1600 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1600 ∧ step^[p] (step^[t] 1600) = step^[t] 1600 :=
  absurd hr (by decide)
private theorem exists_1601 (hr : 1601 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1601 ∧ step^[p] (step^[t] 1601) = step^[t] 1601 :=
  absurd hr (by decide)
private theorem exists_1602 (hr : 1602 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1602 ∧ step^[p] (step^[t] 1602) = step^[t] 1602 :=
  absurd hr (by decide)
private theorem exists_1603 (hr : 1603 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1603 ∧ step^[p] (step^[t] 1603) = step^[t] 1603 :=
  absurd hr (by decide)
private theorem exists_1604 (hr : 1604 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1604 ∧ step^[p] (step^[t] 1604) = step^[t] 1604 :=
  absurd hr (by decide)
private theorem exists_1605 (hr : 1605 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1605 ∧ step^[p] (step^[t] 1605) = step^[t] 1605 :=
  absurd hr (by decide)
private theorem exists_1606 (hr : 1606 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1606 ∧ step^[p] (step^[t] 1606) = step^[t] 1606 :=
  absurd hr (by decide)
private theorem exists_1607 (hr : 1607 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1607 ∧ step^[p] (step^[t] 1607) = step^[t] 1607 :=
  absurd hr (by decide)
private theorem exists_1608 (hr : 1608 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1608 ∧ step^[p] (step^[t] 1608) = step^[t] 1608 :=
  absurd hr (by decide)
private theorem exists_1609 (hr : 1609 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1609 ∧ step^[p] (step^[t] 1609) = step^[t] 1609 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1609 = 5494) (by decide : step^[15] 5494 = 93644)) (step_trans (by decide : step^[15] 93644 = 7967419) (by decide : step^[15] 7967419 = 27112470))) (step_trans (step_trans (by decide : step^[15] 27112470 = 92261519) (by decide : step^[15] 92261519 = 7848955500)) (step_trans (by decide : step^[15] 7848955500 = 5341867250) (by decide : step^[15] 5341867250 = 727117025)))) (step_trans (step_trans (step_trans (by decide : step^[15] 727117025 = 2474318174) (by decide : step^[15] 2474318174 = 8419896919)) (step_trans (by decide : step^[15] 8419896919 = 229217615) (by decide : step^[15] 229217615 = 780008320))) (step_trans (step_trans (by decide : step^[15] 780008320 = 2654302803) (by decide : step^[15] 2654302803 = 1806473895)) (step_trans (by decide : step^[15] 1806473895 = 1229455795) (by decide : step^[15] 1229455795 = 20918674085))))) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 20918674085 = 14236898095) (by decide : step^[15] 14236898095 = 48446968148)) (step_trans (by decide : step^[15] 48446968148 = 164860962419) (by decide : step^[15] 164860962419 = 112201600873))) (step_trans (step_trans (by decide : step^[15] 112201600873 = 15272504860) (by decide : step^[15] 15272504860 = 51971050985)) (step_trans (by decide : step^[15] 51971050985 = 282965000) (by decide : step^[15] 282965000 = 120363266534)))) (step_trans (step_trans (step_trans (by decide : step^[15] 120363266534 = 409586083809) (by decide : step^[15] 409586083809 = 6968935159935)) (step_trans (by decide : step^[15] 6968935159935 = 189717606845) (by decide : step^[15] 189717606845 = 5164744617))) (step_trans (step_trans (by decide : step^[15] 5164744617 = 17575192098) (by decide : step^[15] 17575192098 = 478455220)) (step_trans (by decide : step^[15] 478455220 = 8140714684) (by decide : step^[15] 8140714684 = 1108086735)))))) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1108086735 = 30165825) (by decide : step^[15] 30165825 = 102651810)) (step_trans (by decide : step^[15] 102651810 = 13972625) (by decide : step^[15] 13972625 = 47547710))) (step_trans (step_trans (by decide : step^[15] 47547710 = 258885) (by decide : step^[15] 258885 = 176215)) (step_trans (by decide : step^[15] 176215 = 960) (by decide : step^[15] 960 = 684)))) (step_trans (step_trans (by decide : step^[15] 684 = 520) (by decide : step^[15] 520 = 8904)) (step_trans (by decide : step^[15] 8904 = 6076) (by decide : step^[13] 6076 = 60))))) (by decide : step^[3] 60 = 60)
private theorem exists_1610 (hr : 1610 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1610 ∧ step^[p] (step^[t] 1610) = step^[t] 1610 :=
  absurd hr (by decide)
private theorem exists_1611 (hr : 1611 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1611 ∧ step^[p] (step^[t] 1611) = step^[t] 1611 :=
  absurd hr (by decide)
private theorem exists_1612 (hr : 1612 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1612 ∧ step^[p] (step^[t] 1612) = step^[t] 1612 :=
  absurd hr (by decide)
private theorem exists_1613 (hr : 1613 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1613 ∧ step^[p] (step^[t] 1613) = step^[t] 1613 :=
  absurd hr (by decide)
private theorem exists_1614 (hr : 1614 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1614 ∧ step^[p] (step^[t] 1614) = step^[t] 1614 :=
  absurd hr (by decide)
private theorem exists_1615 (hr : 1615 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1615 ∧ step^[p] (step^[t] 1615) = step^[t] 1615 :=
  absurd hr (by decide)
private theorem exists_1616 (hr : 1616 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1616 ∧ step^[p] (step^[t] 1616) = step^[t] 1616 :=
  absurd hr (by decide)
private theorem exists_1617 (hr : 1617 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1617 ∧ step^[p] (step^[t] 1617) = step^[t] 1617 :=
  absurd hr (by decide)
private theorem exists_1618 (hr : 1618 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1618 ∧ step^[p] (step^[t] 1618) = step^[t] 1618 :=
  absurd hr (by decide)
private theorem exists_1619 (hr : 1619 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1619 ∧ step^[p] (step^[t] 1619) = step^[t] 1619 :=
  absurd hr (by decide)
private theorem exists_1620 (hr : 1620 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1620 ∧ step^[p] (step^[t] 1620) = step^[t] 1620 :=
  absurd hr (by decide)
private theorem exists_1621 (hr : 1621 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1621 ∧ step^[p] (step^[t] 1621) = step^[t] 1621 :=
  absurd hr (by decide)
private theorem exists_1622 (hr : 1622 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1622 ∧ step^[p] (step^[t] 1622) = step^[t] 1622 :=
  absurd hr (by decide)
private theorem exists_1623 (hr : 1623 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1623 ∧ step^[p] (step^[t] 1623) = step^[t] 1623 :=
  absurd hr (by decide)
private theorem exists_1624 (hr : 1624 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1624 ∧ step^[p] (step^[t] 1624) = step^[t] 1624 :=
  absurd hr (by decide)
private theorem exists_1625 (hr : 1625 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1625 ∧ step^[p] (step^[t] 1625) = step^[t] 1625 :=
  absurd hr (by decide)
private theorem exists_1626 (hr : 1626 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1626 ∧ step^[p] (step^[t] 1626) = step^[t] 1626 :=
  absurd hr (by decide)
private theorem exists_1627 (hr : 1627 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1627 ∧ step^[p] (step^[t] 1627) = step^[t] 1627 :=
  absurd hr (by decide)
private theorem exists_1628 (hr : 1628 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1628 ∧ step^[p] (step^[t] 1628) = step^[t] 1628 :=
  absurd hr (by decide)
private theorem exists_1629 (hr : 1629 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1629 ∧ step^[p] (step^[t] 1629) = step^[t] 1629 :=
  absurd hr (by decide)
private theorem exists_1630 (hr : 1630 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1630 ∧ step^[p] (step^[t] 1630) = step^[t] 1630 :=
  absurd hr (by decide)
private theorem exists_1631 (hr : 1631 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1631 ∧ step^[p] (step^[t] 1631) = step^[t] 1631 :=
  absurd hr (by decide)
private theorem exists_1632 (hr : 1632 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1632 ∧ step^[p] (step^[t] 1632) = step^[t] 1632 :=
  absurd hr (by decide)
private theorem exists_1633 (hr : 1633 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1633 ∧ step^[p] (step^[t] 1633) = step^[t] 1633 :=
  absurd hr (by decide)
private theorem exists_1634 (hr : 1634 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1634 ∧ step^[p] (step^[t] 1634) = step^[t] 1634 :=
  absurd hr (by decide)
private theorem exists_1635 (hr : 1635 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1635 ∧ step^[p] (step^[t] 1635) = step^[t] 1635 :=
  absurd hr (by decide)
private theorem exists_1636 (hr : 1636 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1636 ∧ step^[p] (step^[t] 1636) = step^[t] 1636 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1636 = 1116) (by decide : step^[15] 1116 = 810)) (step_trans (by decide : step^[15] 810 = 3685) (by decide : step^[1] 3685 = 6144))) (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (step_trans (by decide : step^[15] 1785900 = 48710) (by decide : step^[15] 48710 = 165775))) (step_trans (step_trans (by decide : step^[15] 165775 = 4519) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144)))
private theorem exists_1637 (hr : 1637 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1637 ∧ step^[p] (step^[t] 1637) = step^[t] 1637 :=
  absurd hr (by decide)
private theorem exists_1638 (hr : 1638 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1638 ∧ step^[p] (step^[t] 1638) = step^[t] 1638 :=
  absurd hr (by decide)
private theorem exists_1639 (hr : 1639 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1639 ∧ step^[p] (step^[t] 1639) = step^[t] 1639 :=
  absurd hr (by decide)
private theorem exists_1640 (hr : 1640 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1640 ∧ step^[p] (step^[t] 1640) = step^[t] 1640 :=
  absurd hr (by decide)
private theorem exists_1641 (hr : 1641 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1641 ∧ step^[p] (step^[t] 1641) = step^[t] 1641 :=
  absurd hr (by decide)
private theorem exists_1642 (hr : 1642 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1642 ∧ step^[p] (step^[t] 1642) = step^[t] 1642 :=
  absurd hr (by decide)
private theorem exists_1643 (hr : 1643 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1643 ∧ step^[p] (step^[t] 1643) = step^[t] 1643 :=
  absurd hr (by decide)
private theorem exists_1644 (hr : 1644 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1644 ∧ step^[p] (step^[t] 1644) = step^[t] 1644 :=
  absurd hr (by decide)
private theorem exists_1645 (hr : 1645 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1645 ∧ step^[p] (step^[t] 1645) = step^[t] 1645 :=
  absurd hr (by decide)
private theorem exists_1646 (hr : 1646 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1646 ∧ step^[p] (step^[t] 1646) = step^[t] 1646 :=
  absurd hr (by decide)
private theorem exists_1647 (hr : 1647 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1647 ∧ step^[p] (step^[t] 1647) = step^[t] 1647 :=
  absurd hr (by decide)
private theorem exists_1648 (hr : 1648 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1648 ∧ step^[p] (step^[t] 1648) = step^[t] 1648 :=
  absurd hr (by decide)
private theorem exists_1649 (hr : 1649 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1649 ∧ step^[p] (step^[t] 1649) = step^[t] 1649 :=
  absurd hr (by decide)
private theorem exists_1650 (hr : 1650 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1650 ∧ step^[p] (step^[t] 1650) = step^[t] 1650 :=
  absurd hr (by decide)
private theorem exists_1651 (hr : 1651 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1651 ∧ step^[p] (step^[t] 1651) = step^[t] 1651 :=
  absurd hr (by decide)
private theorem exists_1652 (hr : 1652 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1652 ∧ step^[p] (step^[t] 1652) = step^[t] 1652 :=
  absurd hr (by decide)
private theorem exists_1653 (hr : 1653 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1653 ∧ step^[p] (step^[t] 1653) = step^[t] 1653 :=
  absurd hr (by decide)
private theorem exists_1654 (hr : 1654 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1654 ∧ step^[p] (step^[t] 1654) = step^[t] 1654 :=
  absurd hr (by decide)
private theorem exists_1655 (hr : 1655 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1655 ∧ step^[p] (step^[t] 1655) = step^[t] 1655 :=
  absurd hr (by decide)
private theorem exists_1656 (hr : 1656 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1656 ∧ step^[p] (step^[t] 1656) = step^[t] 1656 :=
  absurd hr (by decide)
private theorem exists_1657 (hr : 1657 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1657 ∧ step^[p] (step^[t] 1657) = step^[t] 1657 :=
  absurd hr (by decide)
private theorem exists_1658 (hr : 1658 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1658 ∧ step^[p] (step^[t] 1658) = step^[t] 1658 :=
  absurd hr (by decide)
private theorem exists_1659 (hr : 1659 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1659 ∧ step^[p] (step^[t] 1659) = step^[t] 1659 :=
  absurd hr (by decide)
private theorem exists_1660 (hr : 1660 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1660 ∧ step^[p] (step^[t] 1660) = step^[t] 1660 :=
  absurd hr (by decide)
private theorem exists_1661 (hr : 1661 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1661 ∧ step^[p] (step^[t] 1661) = step^[t] 1661 :=
  absurd hr (by decide)
private theorem exists_1662 (hr : 1662 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1662 ∧ step^[p] (step^[t] 1662) = step^[t] 1662 :=
  absurd hr (by decide)
private theorem exists_1663 (hr : 1663 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1663 ∧ step^[p] (step^[t] 1663) = step^[t] 1663 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1663 = 141840) (by decide : step^[15] 141840 = 96570)) (step_trans (by decide : step^[15] 96570 = 65744) (by decide : step^[15] 65744 = 223825))) (step_trans (step_trans (by decide : step^[15] 223825 = 6095) (by decide : step^[15] 6095 = 4159)) (step_trans (by decide : step^[15] 4159 = 354450) (by decide : step^[15] 354450 = 1206309)))) (step_trans (step_trans (step_trans (by decide : step^[15] 1206309 = 20525169) (by decide : step^[15] 20525169 = 13969119)) (step_trans (by decide : step^[15] 13969119 = 237678919) (by decide : step^[15] 237678919 = 4044007159))) (step_trans (step_trans (by decide : step^[15] 4044007159 = 550456678) (by decide : step^[15] 550456678 = 46828946075)) (step_trans (by decide : step^[15] 46828946075 = 19919371147185) (by decide : step^[15] 19919371147185 = 2711357859660))))) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2711357859660 = 73812184020) (by decide : step^[15] 73812184020 = 251176661019)) (step_trans (by decide : step^[15] 251176661019 = 170946615035) (by decide : step^[15] 170946615035 = 2908584844619))) (step_trans (step_trans (by decide : step^[15] 2908584844619 = 395906794480) (by decide : step^[15] 395906794480 = 168404694948200)) (step_trans (by decide : step^[15] 168404694948200 = 573067028416723) (by decide : step^[15] 573067028416723 = 78003958062900)))) (step_trans (step_trans (step_trans (by decide : step^[15] 78003958062900 = 1327204578993850) (by decide : step^[15] 1327204578993850 = 564545709680920934)) (step_trans (by decide : step^[15] 564545709680920934 = 76844064793266059) (by decide : step^[15] 76844064793266059 = 261493896450349478))) (step_trans (step_trans (by decide : step^[15] 261493896450349478 = 111230220031870029674) (by decide : step^[15] 111230220031870029674 = 15140283751211583695)) (step_trans (by decide : step^[15] 15140283751211583695 = 1288027839924720590654) (by decide : step^[15] 1288027839924720590654 = 876610105164445592844)))))) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 876610105164445592844 = 596606107924912956310) (by decide : step^[15] 596606107924912956310 = 10151002307535040977644)) (step_trans (by decide : step^[15] 10151002307535040977644 = 34543008017796019079159) (by decide : step^[15] 34543008017796019079159 = 940375633276567333869))) (step_trans (step_trans (by decide : step^[15] 940375633276567333869 = 5120030839264051470) (by decide : step^[15] 5120030839264051470 = 3484606957497738710)) (step_trans (by decide : step^[15] 3484606957497738710 = 2371564943539870660) (by decide : step^[15] 2371564943539870660 = 1614047251247537500)))) (step_trans (step_trans (step_trans (by decide : step^[15] 1614047251247537500 = 1098493438417590534) (by decide : step^[15] 1098493438417590534 = 18690404405971100560)) (step_trans (by decide : step^[15] 18690404405971100560 = 1590046898058694722673) (by decide : step^[15] 1590046898058694722673 = 27053980032859716512159))) (step_trans (step_trans (by decide : step^[15] 27053980032859716512159 = 92062421116254941600834) (by decide : step^[15] 92062421116254941600834 = 501249095119747957985)) (step_trans (by decide : step^[15] 501249095119747957985 = 13645668466674956229) (by decide : step^[15] 13645668466674956229 = 232175316767807853853))))) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 232175316767807853853 = 3950365483953975680585) (by decide : step^[15] 3950365483953975680585 = 2688552370521186300535)) (step_trans (by decide : step^[15] 2688552370521186300535 = 1829783567721984675659) (by decide : step^[15] 1829783567721984675659 = 1992511920640088519))) (step_trans (step_trans (by decide : step^[15] 1992511920640088519 = 2169712212923359) (by decide : step^[15] 2169712212923359 = 59066786980585)) (step_trans (by decide : step^[15] 59066786980585 = 200999313608808) (by decide : step^[15] 200999313608808 = 1094374043669)))) (step_trans (step_trans (step_trans (by decide : step^[15] 1094374043669 = 18620314634973) (by decide : step^[15] 18620314634973 = 1584084158006534)) (step_trans (by decide : step^[15] 1584084158006534 = 5390505303133075) (by decide : step^[15] 5390505303133075 = 18343436664168558))) (step_trans (step_trans (by decide : step^[15] 18343436664168558 = 3994955126239) (by decide : step^[15] 3994955126239 = 67972483296075)) (step_trans (by decide : step^[15] 67972483296075 = 231304649959894) (by decide : step^[15] 231304649959894 = 3935551453962070))))))) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3935551453962070 = 535694038125675) (by decide : step^[15] 535694038125675 = 72916872219910)) (step_trans (by decide : step^[15] 72916872219910 = 248129990065665) (by decide : step^[15] 248129990065665 = 168873101918861))) (step_trans (step_trans (by decide : step^[15] 168873101918861 = 574660977984744) (by decide : step^[15] 574660977984744 = 625767368972)) (step_trans (by decide : step^[15] 625767368972 = 85177351319) (by decide : step^[15] 85177351319 = 11594054816)))) (step_trans (step_trans (step_trans (by decide : step^[15] 11594054816 = 197267972450) (by decide : step^[15] 197267972450 = 134257267366)) (step_trans (by decide : step^[15] 134257267366 = 18274648069) (by decide : step^[15] 18274648069 = 1554677301284))) (step_trans (step_trans (by decide : step^[15] 1554677301284 = 132260906008435) (by decide : step^[15] 132260906008435 = 3600582010159)) (step_trans (by decide : step^[15] 3600582010159 = 19603964928) (by decide : step^[15] 19603964928 = 533685166))))) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 533685166 = 9080428994) (by decide : step^[15] 9080428994 = 6179987410)) (step_trans (by decide : step^[15] 6179987410 = 105149889780) (by decide : step^[15] 105149889780 = 1789081204034))) (step_trans (step_trans (by decide : step^[15] 1789081204034 = 30440465139934) (by decide : step^[15] 30440465139934 = 2589658635516645)) (step_trans (by decide : step^[15] 2589658635516645 = 352495630677210) (by decide : step^[15] 352495630677210 = 5997565081668334)))) (step_trans (step_trans (step_trans (by decide : step^[15] 5997565081668334 = 510230252212481185) (by decide : step^[15] 510230252212481185 = 43406767034263581934)) (step_trans (by decide : step^[15] 43406767034263581934 = 738547907026960820960) (by decide : step^[15] 738547907026960820960 = 2513216478634980443895))) (step_trans (step_trans (by decide : step^[15] 2513216478634980443895 = 213806613233413274069544) (by decide : step^[15] 213806613233413274069544 = 727565941906777814012423)) (step_trans (by decide : step^[15] 727565941906777814012423 = 495169154795788772619769) (by decide : step^[15] 495169154795788772619769 = 67400761288683866061950)))))) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 67400761288683866061950 = 45871825600361294383710) (by decide : step^[15] 45871825600361294383710 = 49951349953389845290)) (step_trans (by decide : step^[15] 49951349953389845290 = 169980247237149389835) (by decide : step^[15] 169980247237149389835 = 185097120155595073))) (step_trans (step_trans (by decide : step^[15] 185097120155595073 = 78733743623272279935) (by decide : step^[15] 78733743623272279935 = 2143394517982500995)) (step_trans (by decide : step^[15] 2143394517982500995 = 36468957338828771769) (by decide : step^[15] 36468957338828771769 = 4964031915629528100)))) (step_trans (step_trans (step_trans (by decide : step^[15] 4964031915629528100 = 16892183556583651473) (by decide : step^[15] 16892183556583651473 = 11496536289820696585)) (step_trans (by decide : step^[15] 11496536289820696585 = 39121747114703663684) (by decide : step^[15] 39121747114703663684 = 665640093121775696494))) (step_trans (step_trans (by decide : step^[15] 665640093121775696494 = 11325586566266581813794) (by decide : step^[15] 11325586566266581813794 = 61664031308417895835)) (step_trans (by decide : step^[15] 61664031308417895835 = 8393500713974500144) (by decide : step^[15] 8393500713974500144 = 142811888755546377200))))) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 142811888755546377200 = 19439074364735691575) (by decide : step^[15] 19439074364735691575 = 330747684463217282185)) (step_trans (by decide : step^[15] 330747684463217282185 = 1125506582517437136994) (by decide : step^[15] 1125506582517437136994 = 3830004341061255411723))) (step_trans (step_trans (by decide : step^[15] 3830004341061255411723 = 521327319818524468530) (by decide : step^[15] 521327319818524468530 = 14192264560925171560)) (step_trans (by decide : step^[15] 14192264560925171560 = 241475419700582209116) (by decide : step^[15] 241475419700582209116 = 164344113144889581934)))) (step_trans (step_trans (step_trans (by decide : step^[15] 164344113144889581934 = 559249209689129047815) (by decide : step^[15] 559249209689129047815 = 3044924920550618034)) (step_trans (by decide : step^[15] 3044924920550618034 = 10361623685780432575) (by decide : step^[15] 10361623685780432575 = 7051946974529107825))) (step_trans (step_trans (by decide : step^[15] 7051946974529107825 = 23997183086187616466) (by decide : step^[15] 23997183086187616466 = 16332079584601875400)) (step_trans (by decide : step^[15] 16332079584601875400 = 2223067787579607145) (by decide : step^[15] 2223067787579607145 = 189122822761710186848)))))))) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 189122822761710186848 = 5148552613888503270) (by decide : step^[15] 5148552613888503270 = 28032147184453795)) (step_trans (by decide : step^[15] 28032147184453795 = 476955208762907249) (by decide : step^[15] 476955208762907249 = 64921540164352124))) (step_trans (step_trans (by decide : step^[15] 64921540164352124 = 220922546807049923) (by decide : step^[15] 220922546807049923 = 6014246928111241)) (step_trans (by decide : step^[15] 6014246928111241 = 102329885052109519) (by decide : step^[15] 102329885052109519 = 69644000320861173)))) (step_trans (step_trans (step_trans (by decide : step^[15] 69644000320861173 = 236992681962957178) (by decide : step^[15] 236992681962957178 = 806466185819764475)) (step_trans (by decide : step^[15] 806466185819764475 = 68608416880604019944) (by decide : step^[15] 68608416880604019944 = 1167343392600650057044))) (step_trans (step_trans (by decide : step^[15] 1167343392600650057044 = 158894859634475618435) (by decide : step^[15] 158894859634475618435 = 108141171562260871951)) (step_trans (by decide : step^[15] 108141171562260871951 = 73599064272819095409) (by decide : step^[15] 73599064272819095409 = 10018057292297580290))))) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10018057292297580290 = 170453036501479794894) (by decide : step^[15] 170453036501479794894 = 23201494505257628669)) (step_trans (by decide : step^[15] 23201494505257628669 = 15790547306349294085) (by decide : step^[15] 15790547306349294085 = 10746781168667921909))) (step_trans (step_trans (by decide : step^[15] 10746781168667921909 = 1462815737118829680) (by decide : step^[15] 1462815737118829680 = 39822712441584784)) (step_trans (by decide : step^[15] 39822712441584784 = 135513344740247969) (by decide : step^[15] 135513344740247969 = 461140527020275520)))) (step_trans (step_trans (step_trans (by decide : step^[15] 461140527020275520 = 2510755953290335) (by decide : step^[15] 2510755953290335 = 8543891568309350)) (step_trans (by decide : step^[15] 8543891568309350 = 29074145193348553) (by decide : step^[15] 29074145193348553 = 61835545895977149710))) (step_trans (step_trans (by decide : step^[15] 61835545895977149710 = 8416846703242300655) (by decide : step^[15] 8416846703242300655 = 143209110955891261195)) (step_trans (by decide : step^[15] 143209110955891261195 = 487328572893609805150) (by decide : step^[15] 487328572893609805150 = 331667638145829382928)))))) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 331667638145829382928 = 28215927690240318197185) (by decide : step^[15] 28215927690240318197185 = 480082156867423956741845)) (step_trans (by decide : step^[15] 480082156867423956741845 = 65347169831938238606710) (by decide : step^[15] 65347169831938238606710 = 222370928806640764134085))) (step_trans (step_trans (by decide : step^[15] 222370928806640764134085 = 3783547941364717208507519) (by decide : step^[15] 3783547941364717208507519 = 103000766162578979679319)) (step_trans (by decide : step^[15] 103000766162578979679319 = 14020118146370805085448) (by decide : step^[15] 14020118146370805085448 = 15266970929356767700)))) (step_trans (step_trans (step_trans (by decide : step^[15] 15266970929356767700 = 10390443884122998680) (by decide : step^[15] 10390443884122998680 = 1414312303451247685)) (step_trans (by decide : step^[15] 1414312303451247685 = 4812785945435109010) (by decide : step^[15] 4812785945435109010 = 131020049815333644))) (step_trans (step_trans (by decide : step^[15] 131020049815333644 = 89170044378841394) (by decide : step^[15] 89170044378841394 = 97100214212790)) (step_trans (by decide : step^[15] 97100214212790 = 528678193775) (by decide : step^[15] 528678193775 = 359809495335))))) (step_trans (step_trans (step_trans (by decide : step^[15] 359809495335 = 391808485) (by decide : step^[15] 391808485 = 1333291400)) (step_trans (by decide : step^[15] 1333291400 = 181483153) (by decide : step^[15] 181483153 = 123514409))) (step_trans (step_trans (by decide : step^[15] 123514409 = 134499) (by decide : step^[15] 134499 = 3665)) (by decide : step^[14] 3665 = 60)))))) (by decide : step^[3] 60 = 60)
private theorem exists_1664 (hr : 1664 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1664 ∧ step^[p] (step^[t] 1664) = step^[t] 1664 :=
  absurd hr (by decide)
private theorem exists_1665 (hr : 1665 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1665 ∧ step^[p] (step^[t] 1665) = step^[t] 1665 :=
  absurd hr (by decide)
private theorem exists_1666 (hr : 1666 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1666 ∧ step^[p] (step^[t] 1666) = step^[t] 1666 :=
  absurd hr (by decide)
private theorem exists_1667 (hr : 1667 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1667 ∧ step^[p] (step^[t] 1667) = step^[t] 1667 :=
  absurd hr (by decide)
private theorem exists_1668 (hr : 1668 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1668 ∧ step^[p] (step^[t] 1668) = step^[t] 1668 :=
  absurd hr (by decide)
private theorem exists_1669 (hr : 1669 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1669 ∧ step^[p] (step^[t] 1669) = step^[t] 1669 :=
  absurd hr (by decide)
private theorem exists_1670 (hr : 1670 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1670 ∧ step^[p] (step^[t] 1670) = step^[t] 1670 :=
  absurd hr (by decide)
private theorem exists_1671 (hr : 1671 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1671 ∧ step^[p] (step^[t] 1671) = step^[t] 1671 :=
  absurd hr (by decide)
private theorem exists_1672 (hr : 1672 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1672 ∧ step^[p] (step^[t] 1672) = step^[t] 1672 :=
  absurd hr (by decide)
private theorem exists_1673 (hr : 1673 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1673 ∧ step^[p] (step^[t] 1673) = step^[t] 1673 :=
  absurd hr (by decide)
private theorem exists_1674 (hr : 1674 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1674 ∧ step^[p] (step^[t] 1674) = step^[t] 1674 :=
  absurd hr (by decide)
private theorem exists_1675 (hr : 1675 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1675 ∧ step^[p] (step^[t] 1675) = step^[t] 1675 :=
  absurd hr (by decide)
private theorem exists_1676 (hr : 1676 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1676 ∧ step^[p] (step^[t] 1676) = step^[t] 1676 :=
  absurd hr (by decide)
private theorem exists_1677 (hr : 1677 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1677 ∧ step^[p] (step^[t] 1677) = step^[t] 1677 :=
  absurd hr (by decide)
private theorem exists_1678 (hr : 1678 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1678 ∧ step^[p] (step^[t] 1678) = step^[t] 1678 :=
  absurd hr (by decide)
private theorem exists_1679 (hr : 1679 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1679 ∧ step^[p] (step^[t] 1679) = step^[t] 1679 :=
  absurd hr (by decide)
private theorem exists_1680 (hr : 1680 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1680 ∧ step^[p] (step^[t] 1680) = step^[t] 1680 :=
  absurd hr (by decide)
private theorem exists_1681 (hr : 1681 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1681 ∧ step^[p] (step^[t] 1681) = step^[t] 1681 :=
  absurd hr (by decide)
private theorem exists_1682 (hr : 1682 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1682 ∧ step^[p] (step^[t] 1682) = step^[t] 1682 :=
  absurd hr (by decide)
private theorem exists_1683 (hr : 1683 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1683 ∧ step^[p] (step^[t] 1683) = step^[t] 1683 :=
  absurd hr (by decide)
private theorem exists_1684 (hr : 1684 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1684 ∧ step^[p] (step^[t] 1684) = step^[t] 1684 :=
  absurd hr (by decide)
private theorem exists_1685 (hr : 1685 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1685 ∧ step^[p] (step^[t] 1685) = step^[t] 1685 :=
  absurd hr (by decide)
private theorem exists_1686 (hr : 1686 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1686 ∧ step^[p] (step^[t] 1686) = step^[t] 1686 :=
  absurd hr (by decide)
private theorem exists_1687 (hr : 1687 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1687 ∧ step^[p] (step^[t] 1687) = step^[t] 1687 :=
  absurd hr (by decide)
private theorem exists_1688 (hr : 1688 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1688 ∧ step^[p] (step^[t] 1688) = step^[t] 1688 :=
  absurd hr (by decide)
private theorem exists_1689 (hr : 1689 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1689 ∧ step^[p] (step^[t] 1689) = step^[t] 1689 :=
  absurd hr (by decide)
private theorem exists_1690 (hr : 1690 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1690 ∧ step^[p] (step^[t] 1690) = step^[t] 1690 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1690 = 28808) (by decide : step^[15] 28808 = 490450)) (step_trans (by decide : step^[15] 490450 = 66769) (by decide : step^[15] 66769 = 45475))) (step_trans (step_trans (by decide : step^[15] 45475 = 3869034) (by decide : step^[15] 3869034 = 526645)) (step_trans (by decide : step^[15] 526645 = 1792150) (by decide : step^[15] 1792150 = 30492784)))) (step_trans (step_trans (step_trans (by decide : step^[15] 30492784 = 20752894) (by decide : step^[15] 20752894 = 2824825)) (step_trans (by decide : step^[15] 2824825 = 15394) (by decide : step^[15] 15394 = 52445))) (step_trans (step_trans (by decide : step^[15] 52445 = 892435) (by decide : step^[15] 892435 = 4860)) (by decide : step^[4] 4860 = 60)))) (by decide : step^[3] 60 = 60)
private theorem exists_1691 (hr : 1691 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1691 ∧ step^[p] (step^[t] 1691) = step^[t] 1691 :=
  absurd hr (by decide)
private theorem exists_1692 (hr : 1692 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1692 ∧ step^[p] (step^[t] 1692) = step^[t] 1692 :=
  absurd hr (by decide)
private theorem exists_1693 (hr : 1693 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1693 ∧ step^[p] (step^[t] 1693) = step^[t] 1693 :=
  absurd hr (by decide)
private theorem exists_1694 (hr : 1694 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1694 ∧ step^[p] (step^[t] 1694) = step^[t] 1694 :=
  absurd hr (by decide)
private theorem exists_1695 (hr : 1695 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1695 ∧ step^[p] (step^[t] 1695) = step^[t] 1695 :=
  absurd hr (by decide)
private theorem exists_1696 (hr : 1696 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1696 ∧ step^[p] (step^[t] 1696) = step^[t] 1696 :=
  absurd hr (by decide)
private theorem exists_1697 (hr : 1697 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1697 ∧ step^[p] (step^[t] 1697) = step^[t] 1697 :=
  absurd hr (by decide)
private theorem exists_1698 (hr : 1698 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1698 ∧ step^[p] (step^[t] 1698) = step^[t] 1698 :=
  absurd hr (by decide)
private theorem exists_1699 (hr : 1699 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1699 ∧ step^[p] (step^[t] 1699) = step^[t] 1699 :=
  absurd hr (by decide)
private theorem exists_1700 (hr : 1700 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1700 ∧ step^[p] (step^[t] 1700) = step^[t] 1700 :=
  absurd hr (by decide)
private theorem exists_1701 (hr : 1701 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1701 ∧ step^[p] (step^[t] 1701) = step^[t] 1701 :=
  absurd hr (by decide)
private theorem exists_1702 (hr : 1702 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1702 ∧ step^[p] (step^[t] 1702) = step^[t] 1702 :=
  absurd hr (by decide)
private theorem exists_1703 (hr : 1703 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1703 ∧ step^[p] (step^[t] 1703) = step^[t] 1703 :=
  absurd hr (by decide)
private theorem exists_1704 (hr : 1704 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1704 ∧ step^[p] (step^[t] 1704) = step^[t] 1704 :=
  absurd hr (by decide)
private theorem exists_1705 (hr : 1705 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1705 ∧ step^[p] (step^[t] 1705) = step^[t] 1705 :=
  absurd hr (by decide)
private theorem exists_1706 (hr : 1706 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1706 ∧ step^[p] (step^[t] 1706) = step^[t] 1706 :=
  absurd hr (by decide)
private theorem exists_1707 (hr : 1707 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1707 ∧ step^[p] (step^[t] 1707) = step^[t] 1707 :=
  absurd hr (by decide)
private theorem exists_1708 (hr : 1708 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1708 ∧ step^[p] (step^[t] 1708) = step^[t] 1708 :=
  absurd hr (by decide)
private theorem exists_1709 (hr : 1709 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1709 ∧ step^[p] (step^[t] 1709) = step^[t] 1709 :=
  absurd hr (by decide)
private theorem exists_1710 (hr : 1710 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1710 ∧ step^[p] (step^[t] 1710) = step^[t] 1710 :=
  absurd hr (by decide)
private theorem exists_1711 (hr : 1711 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1711 ∧ step^[p] (step^[t] 1711) = step^[t] 1711 :=
  absurd hr (by decide)
private theorem exists_1712 (hr : 1712 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1712 ∧ step^[p] (step^[t] 1712) = step^[t] 1712 :=
  absurd hr (by decide)
private theorem exists_1713 (hr : 1713 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1713 ∧ step^[p] (step^[t] 1713) = step^[t] 1713 :=
  absurd hr (by decide)
private theorem exists_1714 (hr : 1714 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1714 ∧ step^[p] (step^[t] 1714) = step^[t] 1714 :=
  absurd hr (by decide)
private theorem exists_1715 (hr : 1715 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1715 ∧ step^[p] (step^[t] 1715) = step^[t] 1715 :=
  absurd hr (by decide)
private theorem exists_1716 (hr : 1716 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1716 ∧ step^[p] (step^[t] 1716) = step^[t] 1716 :=
  absurd hr (by decide)
private theorem exists_1717 (hr : 1717 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1717 ∧ step^[p] (step^[t] 1717) = step^[t] 1717 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1717 = 29335) (by decide : step^[15] 29335 = 99894)) (step_trans (by decide : step^[15] 99894 = 67998) (by decide : step^[15] 67998 = 46298))) (step_trans (step_trans (by decide : step^[15] 46298 = 787950) (by decide : step^[15] 787950 = 2681423)) (step_trans (by decide : step^[15] 2681423 = 9124894) (by decide : step^[15] 9124894 = 6210260)))) (step_trans (step_trans (step_trans (by decide : step^[15] 6210260 = 169070) (by decide : step^[15] 169070 = 23019)) (step_trans (by decide : step^[15] 23019 = 391819) (by decide : step^[15] 391819 = 2144))) (step_trans (step_trans (by decide : step^[15] 2144 = 299) (by decide : step^[15] 299 = 1044)) (step_trans (by decide : step^[15] 1044 = 30) (by decide : step^[13] 30 = 6144))))) (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (step_trans (by decide : step^[15] 1785900 = 48710) (by decide : step^[15] 48710 = 165775))) (step_trans (step_trans (by decide : step^[15] 165775 = 4519) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144)))
private theorem exists_1718 (hr : 1718 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1718 ∧ step^[p] (step^[t] 1718) = step^[t] 1718 :=
  absurd hr (by decide)
private theorem exists_1719 (hr : 1719 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1719 ∧ step^[p] (step^[t] 1719) = step^[t] 1719 :=
  absurd hr (by decide)
private theorem exists_1720 (hr : 1720 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1720 ∧ step^[p] (step^[t] 1720) = step^[t] 1720 :=
  absurd hr (by decide)
private theorem exists_1721 (hr : 1721 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1721 ∧ step^[p] (step^[t] 1721) = step^[t] 1721 :=
  absurd hr (by decide)
private theorem exists_1722 (hr : 1722 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1722 ∧ step^[p] (step^[t] 1722) = step^[t] 1722 :=
  absurd hr (by decide)
private theorem exists_1723 (hr : 1723 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1723 ∧ step^[p] (step^[t] 1723) = step^[t] 1723 :=
  absurd hr (by decide)
private theorem exists_1724 (hr : 1724 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1724 ∧ step^[p] (step^[t] 1724) = step^[t] 1724 :=
  absurd hr (by decide)
private theorem exists_1725 (hr : 1725 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1725 ∧ step^[p] (step^[t] 1725) = step^[t] 1725 :=
  absurd hr (by decide)
private theorem exists_1726 (hr : 1726 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1726 ∧ step^[p] (step^[t] 1726) = step^[t] 1726 :=
  absurd hr (by decide)
private theorem exists_1727 (hr : 1727 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1727 ∧ step^[p] (step^[t] 1727) = step^[t] 1727 :=
  absurd hr (by decide)
private theorem exists_1728 (hr : 1728 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1728 ∧ step^[p] (step^[t] 1728) = step^[t] 1728 :=
  absurd hr (by decide)
private theorem exists_1729 (hr : 1729 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1729 ∧ step^[p] (step^[t] 1729) = step^[t] 1729 :=
  absurd hr (by decide)
private theorem exists_1730 (hr : 1730 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1730 ∧ step^[p] (step^[t] 1730) = step^[t] 1730 :=
  absurd hr (by decide)
private theorem exists_1731 (hr : 1731 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1731 ∧ step^[p] (step^[t] 1731) = step^[t] 1731 :=
  absurd hr (by decide)
private theorem exists_1732 (hr : 1732 % 27 = 16) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1732 ∧ step^[p] (step^[t] 1732) = step^[t] 1732 :=
  absurd hr (by decide)

private theorem block_1583_1607 (n : ℕ) (hlo : 1583 ≤ n) (hhi : n ≤ 1607) (h0 : n % 27 = 16) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1583 h0
  · exact exists_1584 h0
  · exact exists_1585 h0
  · exact exists_1586 h0
  · exact exists_1587 h0
  · exact exists_1588 h0
  · exact exists_1589 h0
  · exact exists_1590 h0
  · exact exists_1591 h0
  · exact exists_1592 h0
  · exact exists_1593 h0
  · exact exists_1594 h0
  · exact exists_1595 h0
  · exact exists_1596 h0
  · exact exists_1597 h0
  · exact exists_1598 h0
  · exact exists_1599 h0
  · exact exists_1600 h0
  · exact exists_1601 h0
  · exact exists_1602 h0
  · exact exists_1603 h0
  · exact exists_1604 h0
  · exact exists_1605 h0
  · exact exists_1606 h0
  · exact exists_1607 h0
private theorem block_1608_1632 (n : ℕ) (hlo : 1608 ≤ n) (hhi : n ≤ 1632) (h0 : n % 27 = 16) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_1626 h0
  · exact exists_1627 h0
  · exact exists_1628 h0
  · exact exists_1629 h0
  · exact exists_1630 h0
  · exact exists_1631 h0
  · exact exists_1632 h0
private theorem block_1633_1657 (n : ℕ) (hlo : 1633 ≤ n) (hhi : n ≤ 1657) (h0 : n % 27 = 16) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_1651 h0
  · exact exists_1652 h0
  · exact exists_1653 h0
  · exact exists_1654 h0
  · exact exists_1655 h0
  · exact exists_1656 h0
  · exact exists_1657 h0
private theorem block_1658_1682 (n : ℕ) (hlo : 1658 ≤ n) (hhi : n ≤ 1682) (h0 : n % 27 = 16) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_1676 h0
  · exact exists_1677 h0
  · exact exists_1678 h0
  · exact exists_1679 h0
  · exact exists_1680 h0
  · exact exists_1681 h0
  · exact exists_1682 h0
private theorem block_1683_1707 (n : ℕ) (hlo : 1683 ≤ n) (hhi : n ≤ 1707) (h0 : n % 27 = 16) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_1701 h0
  · exact exists_1702 h0
  · exact exists_1703 h0
  · exact exists_1704 h0
  · exact exists_1705 h0
  · exact exists_1706 h0
  · exact exists_1707 h0
private theorem block_1708_1732 (n : ℕ) (hlo : 1708 ≤ n) (hhi : n ≤ 1732) (h0 : n % 27 = 16) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_1726 h0
  · exact exists_1727 h0
  · exact exists_1728 h0
  · exact exists_1729 h0
  · exact exists_1730 h0
  · exact exists_1731 h0
  · exact exists_1732 h0

private theorem of_range (n : ℕ) (hlo : 1583 ≤ n) (hN : n ≤ 1732) (h0 : n % 27 = 16) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  rcases Nat.lt_or_ge n 1608 with h1608 | h1608
  · exact block_1583_1607 n hlo (Nat.lt_succ_iff.mp h1608) h0
  rcases Nat.lt_or_ge n 1633 with h1633 | h1633
  · exact block_1608_1632 n h1608 (Nat.lt_succ_iff.mp h1633) h0
  rcases Nat.lt_or_ge n 1658 with h1658 | h1658
  · exact block_1633_1657 n h1633 (Nat.lt_succ_iff.mp h1658) h0
  rcases Nat.lt_or_ge n 1683 with h1683 | h1683
  · exact block_1658_1682 n h1658 (Nat.lt_succ_iff.mp h1683) h0
  rcases Nat.lt_or_ge n 1708 with h1708 | h1708
  · exact block_1683_1707 n h1683 (Nat.lt_succ_iff.mp h1708) h0
  exact block_1708_1732 n h1708 hN h0

def H1 : Prop := ∀ n : ℕ, 1582 < n → n ≤ 1732 → n % 27 = 16 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

def H2 : Prop := ∀ n : ℕ, 1732 < n → n % 27 = 16 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1583 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a353313_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1732
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a353313_R1_H4_R1_H2_R1_H2_R1
