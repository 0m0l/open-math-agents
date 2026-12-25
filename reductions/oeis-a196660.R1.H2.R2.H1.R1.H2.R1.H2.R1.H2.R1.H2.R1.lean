import OMAReductions.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a196660.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1 at n = 1771 (cases in [1622, 1771]). -/

namespace OMA.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

private lemma pow_bits (p a n : ℕ) :
    ((n.bits.foldr (fun b v => (if b then v * v * a else v * v) % p) 1 : ℕ) : ZMod p) = (a : ZMod p) ^ n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

private lemma lucas_prime (p a : ℕ) (factors : List ℕ) (h1 : 1 < p) (hf : factors.prod = p - 1)
    (hp : ∀ q ∈ factors, q.Prime)
    (hc : let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
      v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true) : p.Prime := by
  let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
  change v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true at hc
  have hpow (n : ℕ) : (v n : ZMod p) = (a : ZMod p) ^ n := pow_bits p a n
  have hlt (n : ℕ) : v n < p := by
    cases hb : n.bits with
    | nil => dsimp only [v]; rw [hb]; exact h1
    | cons b bs =>
      dsimp only [v]; rw [hb, List.foldr_cons]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow, hc.1, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hp b hb)) (hf ▸ hd)
    have hv : v ((p - 1) / q) ≠ 1 := of_decide_eq_true (List.all_eq_true.mp hc.2 q hmem)
    rw [← hpow]
    intro heq
    haveI : Fact (1 < p) := ⟨h1⟩
    have := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hlt _), ZMod.val_one] at this
    exact hv this

private theorem exists_1622 (ho : Odd 1622) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1622) ∣ p + 1 ∧ p < 1622 * 1622 :=
  by exact absurd ho (by decide)
private theorem exists_1623 (ho : Odd 1623) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1623) ∣ p + 1 ∧ p < 1623 * 1623 :=
  ⟨6491, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1624 (ho : Odd 1624) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1624) ∣ p + 1 ∧ p < 1624 * 1624 :=
  by exact absurd ho (by decide)
private theorem exists_1625 (ho : Odd 1625) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1625) ∣ p + 1 ∧ p < 1625 * 1625 :=
  ⟨9749, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1626 (ho : Odd 1626) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1626) ∣ p + 1 ∧ p < 1626 * 1626 :=
  by exact absurd ho (by decide)
private theorem exists_1627 (ho : Odd 1627) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1627) ∣ p + 1 ∧ p < 1627 * 1627 :=
  ⟨3253, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1628 (ho : Odd 1628) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1628) ∣ p + 1 ∧ p < 1628 * 1628 :=
  by exact absurd ho (by decide)
private theorem exists_1629 (ho : Odd 1629) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1629) ∣ p + 1 ∧ p < 1629 * 1629 :=
  ⟨3257, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1630 (ho : Odd 1630) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1630) ∣ p + 1 ∧ p < 1630 * 1630 :=
  by exact absurd ho (by decide)
private theorem exists_1631 (ho : Odd 1631) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1631) ∣ p + 1 ∧ p < 1631 * 1631 :=
  ⟨19571, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1632 (ho : Odd 1632) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1632) ∣ p + 1 ∧ p < 1632 * 1632 :=
  by exact absurd ho (by decide)
private theorem exists_1633 (ho : Odd 1633) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1633) ∣ p + 1 ∧ p < 1633 * 1633 :=
  ⟨13063, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1634 (ho : Odd 1634) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1634) ∣ p + 1 ∧ p < 1634 * 1634 :=
  by exact absurd ho (by decide)
private theorem exists_1635 (ho : Odd 1635) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1635) ∣ p + 1 ∧ p < 1635 * 1635 :=
  ⟨16349, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1636 (ho : Odd 1636) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1636) ∣ p + 1 ∧ p < 1636 * 1636 :=
  by exact absurd ho (by decide)
private theorem exists_1637 (ho : Odd 1637) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1637) ∣ p + 1 ∧ p < 1637 * 1637 :=
  ⟨6547, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1638 (ho : Odd 1638) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1638) ∣ p + 1 ∧ p < 1638 * 1638 :=
  by exact absurd ho (by decide)
private theorem exists_1639 (ho : Odd 1639) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1639) ∣ p + 1 ∧ p < 1639 * 1639 :=
  ⟨9833, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1640 (ho : Odd 1640) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1640) ∣ p + 1 ∧ p < 1640 * 1640 :=
  by exact absurd ho (by decide)
private theorem exists_1641 (ho : Odd 1641) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1641) ∣ p + 1 ∧ p < 1641 * 1641 :=
  ⟨6563, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1642 (ho : Odd 1642) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1642) ∣ p + 1 ∧ p < 1642 * 1642 :=
  by exact absurd ho (by decide)
private theorem exists_1643 (ho : Odd 1643) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1643) ∣ p + 1 ∧ p < 1643 * 1643 :=
  ⟨6571, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1644 (ho : Odd 1644) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1644) ∣ p + 1 ∧ p < 1644 * 1644 :=
  by exact absurd ho (by decide)
private theorem exists_1645 (ho : Odd 1645) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1645) ∣ p + 1 ∧ p < 1645 * 1645 :=
  ⟨13159, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1646 (ho : Odd 1646) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1646) ∣ p + 1 ∧ p < 1646 * 1646 :=
  by exact absurd ho (by decide)
private theorem exists_1647 (ho : Odd 1647) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1647) ∣ p + 1 ∧ p < 1647 * 1647 :=
  ⟨19763, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1648 (ho : Odd 1648) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1648) ∣ p + 1 ∧ p < 1648 * 1648 :=
  by exact absurd ho (by decide)
private theorem exists_1649 (ho : Odd 1649) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1649) ∣ p + 1 ∧ p < 1649 * 1649 :=
  ⟨36277, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1650 (ho : Odd 1650) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1650) ∣ p + 1 ∧ p < 1650 * 1650 :=
  by exact absurd ho (by decide)
private theorem exists_1651 (ho : Odd 1651) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1651) ∣ p + 1 ∧ p < 1651 * 1651 :=
  ⟨3301, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1652 (ho : Odd 1652) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1652) ∣ p + 1 ∧ p < 1652 * 1652 :=
  by exact absurd ho (by decide)
private theorem exists_1653 (ho : Odd 1653) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1653) ∣ p + 1 ∧ p < 1653 * 1653 :=
  ⟨16529, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1654 (ho : Odd 1654) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1654) ∣ p + 1 ∧ p < 1654 * 1654 :=
  by exact absurd ho (by decide)
private theorem exists_1655 (ho : Odd 1655) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1655) ∣ p + 1 ∧ p < 1655 * 1655 :=
  ⟨6619, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1656 (ho : Odd 1656) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1656) ∣ p + 1 ∧ p < 1656 * 1656 :=
  by exact absurd ho (by decide)
private theorem exists_1657 (ho : Odd 1657) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1657) ∣ p + 1 ∧ p < 1657 * 1657 :=
  ⟨3313, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1658 (ho : Odd 1658) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1658) ∣ p + 1 ∧ p < 1658 * 1658 :=
  by exact absurd ho (by decide)
private theorem exists_1659 (ho : Odd 1659) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1659) ∣ p + 1 ∧ p < 1659 * 1659 :=
  ⟨33179, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1660 (ho : Odd 1660) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1660) ∣ p + 1 ∧ p < 1660 * 1660 :=
  by exact absurd ho (by decide)
private theorem exists_1661 (ho : Odd 1661) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1661) ∣ p + 1 ∧ p < 1661 * 1661 :=
  ⟨36541, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1662 (ho : Odd 1662) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1662) ∣ p + 1 ∧ p < 1662 * 1662 :=
  by exact absurd ho (by decide)
private theorem exists_1663 (ho : Odd 1663) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1663) ∣ p + 1 ∧ p < 1663 * 1663 :=
  ⟨43237, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1664 (ho : Odd 1664) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1664) ∣ p + 1 ∧ p < 1664 * 1664 :=
  by exact absurd ho (by decide)
private theorem exists_1665 (ho : Odd 1665) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1665) ∣ p + 1 ∧ p < 1665 * 1665 :=
  ⟨3329, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1666 (ho : Odd 1666) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1666) ∣ p + 1 ∧ p < 1666 * 1666 :=
  by exact absurd ho (by decide)
private theorem exists_1667 (ho : Odd 1667) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1667) ∣ p + 1 ∧ p < 1667 * 1667 :=
  ⟨90017, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1668 (ho : Odd 1668) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1668) ∣ p + 1 ∧ p < 1668 * 1668 :=
  by exact absurd ho (by decide)
private theorem exists_1669 (ho : Odd 1669) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1669) ∣ p + 1 ∧ p < 1669 * 1669 :=
  ⟨50069, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1670 (ho : Odd 1670) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1670) ∣ p + 1 ∧ p < 1670 * 1670 :=
  by exact absurd ho (by decide)
private theorem exists_1671 (ho : Odd 1671) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1671) ∣ p + 1 ∧ p < 1671 * 1671 :=
  ⟨13367, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1672 (ho : Odd 1672) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1672) ∣ p + 1 ∧ p < 1672 * 1672 :=
  by exact absurd ho (by decide)
private theorem exists_1673 (ho : Odd 1673) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1673) ∣ p + 1 ∧ p < 1673 * 1673 :=
  ⟨6691, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1674 (ho : Odd 1674) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1674) ∣ p + 1 ∧ p < 1674 * 1674 :=
  by exact absurd ho (by decide)
private theorem exists_1675 (ho : Odd 1675) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1675) ∣ p + 1 ∧ p < 1675 * 1675 :=
  ⟨13399, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1676 (ho : Odd 1676) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1676) ∣ p + 1 ∧ p < 1676 * 1676 :=
  by exact absurd ho (by decide)
private theorem exists_1677 (ho : Odd 1677) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1677) ∣ p + 1 ∧ p < 1677 * 1677 :=
  ⟨10061, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1678 (ho : Odd 1678) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1678) ∣ p + 1 ∧ p < 1678 * 1678 :=
  by exact absurd ho (by decide)
private theorem exists_1679 (ho : Odd 1679) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1679) ∣ p + 1 ∧ p < 1679 * 1679 :=
  ⟨20147, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1680 (ho : Odd 1680) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1680) ∣ p + 1 ∧ p < 1680 * 1680 :=
  by exact absurd ho (by decide)
private theorem exists_1681 (ho : Odd 1681) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1681) ∣ p + 1 ∧ p < 1681 * 1681 :=
  ⟨3361, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1682 (ho : Odd 1682) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1682) ∣ p + 1 ∧ p < 1682 * 1682 :=
  by exact absurd ho (by decide)
private theorem exists_1683 (ho : Odd 1683) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1683) ∣ p + 1 ∧ p < 1683 * 1683 :=
  ⟨13463, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1684 (ho : Odd 1684) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1684) ∣ p + 1 ∧ p < 1684 * 1684 :=
  by exact absurd ho (by decide)
private theorem exists_1685 (ho : Odd 1685) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1685) ∣ p + 1 ∧ p < 1685 * 1685 :=
  ⟨20219, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1686 (ho : Odd 1686) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1686) ∣ p + 1 ∧ p < 1686 * 1686 :=
  by exact absurd ho (by decide)
private theorem exists_1687 (ho : Odd 1687) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1687) ∣ p + 1 ∧ p < 1687 * 1687 :=
  ⟨3373, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1688 (ho : Odd 1688) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1688) ∣ p + 1 ∧ p < 1688 * 1688 :=
  by exact absurd ho (by decide)
private theorem exists_1689 (ho : Odd 1689) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1689) ∣ p + 1 ∧ p < 1689 * 1689 :=
  ⟨10133, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1690 (ho : Odd 1690) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1690) ∣ p + 1 ∧ p < 1690 * 1690 :=
  by exact absurd ho (by decide)
private theorem exists_1691 (ho : Odd 1691) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1691) ∣ p + 1 ∧ p < 1691 * 1691 :=
  ⟨6763, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1692 (ho : Odd 1692) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1692) ∣ p + 1 ∧ p < 1692 * 1692 :=
  by exact absurd ho (by decide)
private theorem exists_1693 (ho : Odd 1693) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1693) ∣ p + 1 ∧ p < 1693 * 1693 :=
  ⟨44017, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1694 (ho : Odd 1694) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1694) ∣ p + 1 ∧ p < 1694 * 1694 :=
  by exact absurd ho (by decide)
private theorem exists_1695 (ho : Odd 1695) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1695) ∣ p + 1 ∧ p < 1695 * 1695 :=
  ⟨3389, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1696 (ho : Odd 1696) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1696) ∣ p + 1 ∧ p < 1696 * 1696 :=
  by exact absurd ho (by decide)
private theorem exists_1697 (ho : Odd 1697) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1697) ∣ p + 1 ∧ p < 1697 * 1697 :=
  ⟨10181, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1698 (ho : Odd 1698) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1698) ∣ p + 1 ∧ p < 1698 * 1698 :=
  by exact absurd ho (by decide)
private theorem exists_1699 (ho : Odd 1699) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1699) ∣ p + 1 ∧ p < 1699 * 1699 :=
  ⟨10193, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1700 (ho : Odd 1700) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1700) ∣ p + 1 ∧ p < 1700 * 1700 :=
  by exact absurd ho (by decide)
private theorem exists_1701 (ho : Odd 1701) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1701) ∣ p + 1 ∧ p < 1701 * 1701 :=
  ⟨6803, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1702 (ho : Odd 1702) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1702) ∣ p + 1 ∧ p < 1702 * 1702 :=
  by exact absurd ho (by decide)
private theorem exists_1703 (ho : Odd 1703) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1703) ∣ p + 1 ∧ p < 1703 * 1703 :=
  ⟨17029, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1704 (ho : Odd 1704) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1704) ∣ p + 1 ∧ p < 1704 * 1704 :=
  by exact absurd ho (by decide)
private theorem exists_1705 (ho : Odd 1705) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1705) ∣ p + 1 ∧ p < 1705 * 1705 :=
  ⟨23869, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1706 (ho : Odd 1706) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1706) ∣ p + 1 ∧ p < 1706 * 1706 :=
  by exact absurd ho (by decide)
private theorem exists_1707 (ho : Odd 1707) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1707) ∣ p + 1 ∧ p < 1707 * 1707 :=
  ⟨3413, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1708 (ho : Odd 1708) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1708) ∣ p + 1 ∧ p < 1708 * 1708 :=
  by exact absurd ho (by decide)
private theorem exists_1709 (ho : Odd 1709) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1709) ∣ p + 1 ∧ p < 1709 * 1709 :=
  ⟨10253, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1710 (ho : Odd 1710) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1710) ∣ p + 1 ∧ p < 1710 * 1710 :=
  by exact absurd ho (by decide)
private theorem exists_1711 (ho : Odd 1711) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1711) ∣ p + 1 ∧ p < 1711 * 1711 :=
  ⟨13687, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1712 (ho : Odd 1712) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1712) ∣ p + 1 ∧ p < 1712 * 1712 :=
  by exact absurd ho (by decide)
private theorem exists_1713 (ho : Odd 1713) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1713) ∣ p + 1 ∧ p < 1713 * 1713 :=
  ⟨23981, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1714 (ho : Odd 1714) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1714) ∣ p + 1 ∧ p < 1714 * 1714 :=
  by exact absurd ho (by decide)
private theorem exists_1715 (ho : Odd 1715) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1715) ∣ p + 1 ∧ p < 1715 * 1715 :=
  ⟨10289, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1716 (ho : Odd 1716) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1716) ∣ p + 1 ∧ p < 1716 * 1716 :=
  by exact absurd ho (by decide)
private theorem exists_1717 (ho : Odd 1717) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1717) ∣ p + 1 ∧ p < 1717 * 1717 :=
  ⟨3433, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1718 (ho : Odd 1718) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1718) ∣ p + 1 ∧ p < 1718 * 1718 :=
  by exact absurd ho (by decide)
private theorem exists_1719 (ho : Odd 1719) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1719) ∣ p + 1 ∧ p < 1719 * 1719 :=
  ⟨10313, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1720 (ho : Odd 1720) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1720) ∣ p + 1 ∧ p < 1720 * 1720 :=
  by exact absurd ho (by decide)
private theorem exists_1721 (ho : Odd 1721) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1721) ∣ p + 1 ∧ p < 1721 * 1721 :=
  ⟨6883, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1722 (ho : Odd 1722) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1722) ∣ p + 1 ∧ p < 1722 * 1722 :=
  by exact absurd ho (by decide)
private theorem exists_1723 (ho : Odd 1723) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1723) ∣ p + 1 ∧ p < 1723 * 1723 :=
  ⟨10337, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1724 (ho : Odd 1724) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1724) ∣ p + 1 ∧ p < 1724 * 1724 :=
  by exact absurd ho (by decide)
private theorem exists_1725 (ho : Odd 1725) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1725) ∣ p + 1 ∧ p < 1725 * 1725 :=
  ⟨3449, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1726 (ho : Odd 1726) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1726) ∣ p + 1 ∧ p < 1726 * 1726 :=
  by exact absurd ho (by decide)
private theorem exists_1727 (ho : Odd 1727) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1727) ∣ p + 1 ∧ p < 1727 * 1727 :=
  ⟨6907, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1728 (ho : Odd 1728) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1728) ∣ p + 1 ∧ p < 1728 * 1728 :=
  by exact absurd ho (by decide)
private theorem exists_1729 (ho : Odd 1729) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1729) ∣ p + 1 ∧ p < 1729 * 1729 :=
  ⟨3457, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1730 (ho : Odd 1730) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1730) ∣ p + 1 ∧ p < 1730 * 1730 :=
  by exact absurd ho (by decide)
private theorem exists_1731 (ho : Odd 1731) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1731) ∣ p + 1 ∧ p < 1731 * 1731 :=
  ⟨3461, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1732 (ho : Odd 1732) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1732) ∣ p + 1 ∧ p < 1732 * 1732 :=
  by exact absurd ho (by decide)
private theorem exists_1733 (ho : Odd 1733) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1733) ∣ p + 1 ∧ p < 1733 * 1733 :=
  ⟨31193, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1734 (ho : Odd 1734) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1734) ∣ p + 1 ∧ p < 1734 * 1734 :=
  by exact absurd ho (by decide)
private theorem exists_1735 (ho : Odd 1735) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1735) ∣ p + 1 ∧ p < 1735 * 1735 :=
  ⟨3469, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1736 (ho : Odd 1736) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1736) ∣ p + 1 ∧ p < 1736 * 1736 :=
  by exact absurd ho (by decide)
private theorem exists_1737 (ho : Odd 1737) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1737) ∣ p + 1 ∧ p < 1737 * 1737 :=
  ⟨6947, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1738 (ho : Odd 1738) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1738) ∣ p + 1 ∧ p < 1738 * 1738 :=
  by exact absurd ho (by decide)
private theorem exists_1739 (ho : Odd 1739) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1739) ∣ p + 1 ∧ p < 1739 * 1739 :=
  ⟨10433, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1740 (ho : Odd 1740) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1740) ∣ p + 1 ∧ p < 1740 * 1740 :=
  by exact absurd ho (by decide)
private theorem exists_1741 (ho : Odd 1741) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1741) ∣ p + 1 ∧ p < 1741 * 1741 :=
  ⟨24373, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1742 (ho : Odd 1742) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1742) ∣ p + 1 ∧ p < 1742 * 1742 :=
  by exact absurd ho (by decide)
private theorem exists_1743 (ho : Odd 1743) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1743) ∣ p + 1 ∧ p < 1743 * 1743 :=
  ⟨6971, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1744 (ho : Odd 1744) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1744) ∣ p + 1 ∧ p < 1744 * 1744 :=
  by exact absurd ho (by decide)
private theorem exists_1745 (ho : Odd 1745) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1745) ∣ p + 1 ∧ p < 1745 * 1745 :=
  ⟨17449, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1746 (ho : Odd 1746) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1746) ∣ p + 1 ∧ p < 1746 * 1746 :=
  by exact absurd ho (by decide)
private theorem exists_1747 (ho : Odd 1747) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1747) ∣ p + 1 ∧ p < 1747 * 1747 :=
  ⟨20963, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1748 (ho : Odd 1748) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1748) ∣ p + 1 ∧ p < 1748 * 1748 :=
  by exact absurd ho (by decide)
private theorem exists_1749 (ho : Odd 1749) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1749) ∣ p + 1 ∧ p < 1749 * 1749 :=
  ⟨17489, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1750 (ho : Odd 1750) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1750) ∣ p + 1 ∧ p < 1750 * 1750 :=
  by exact absurd ho (by decide)
private theorem exists_1751 (ho : Odd 1751) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1751) ∣ p + 1 ∧ p < 1751 * 1751 :=
  ⟨17509, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1752 (ho : Odd 1752) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1752) ∣ p + 1 ∧ p < 1752 * 1752 :=
  by exact absurd ho (by decide)
private theorem exists_1753 (ho : Odd 1753) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1753) ∣ p + 1 ∧ p < 1753 * 1753 :=
  ⟨35059, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1754 (ho : Odd 1754) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1754) ∣ p + 1 ∧ p < 1754 * 1754 :=
  by exact absurd ho (by decide)
private theorem exists_1755 (ho : Odd 1755) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1755) ∣ p + 1 ∧ p < 1755 * 1755 :=
  ⟨7019, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1756 (ho : Odd 1756) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1756) ∣ p + 1 ∧ p < 1756 * 1756 :=
  by exact absurd ho (by decide)
private theorem exists_1757 (ho : Odd 1757) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1757) ∣ p + 1 ∧ p < 1757 * 1757 :=
  ⟨7027, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1758 (ho : Odd 1758) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1758) ∣ p + 1 ∧ p < 1758 * 1758 :=
  by exact absurd ho (by decide)
private theorem exists_1759 (ho : Odd 1759) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1759) ∣ p + 1 ∧ p < 1759 * 1759 :=
  ⟨3517, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1760 (ho : Odd 1760) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1760) ∣ p + 1 ∧ p < 1760 * 1760 :=
  by exact absurd ho (by decide)
private theorem exists_1761 (ho : Odd 1761) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1761) ∣ p + 1 ∧ p < 1761 * 1761 :=
  ⟨7043, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1762 (ho : Odd 1762) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1762) ∣ p + 1 ∧ p < 1762 * 1762 :=
  by exact absurd ho (by decide)
private theorem exists_1763 (ho : Odd 1763) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1763) ∣ p + 1 ∧ p < 1763 * 1763 :=
  ⟨49363, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1764 (ho : Odd 1764) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1764) ∣ p + 1 ∧ p < 1764 * 1764 :=
  by exact absurd ho (by decide)
private theorem exists_1765 (ho : Odd 1765) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1765) ∣ p + 1 ∧ p < 1765 * 1765 :=
  ⟨3529, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1766 (ho : Odd 1766) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1766) ∣ p + 1 ∧ p < 1766 * 1766 :=
  by exact absurd ho (by decide)
private theorem exists_1767 (ho : Odd 1767) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1767) ∣ p + 1 ∧ p < 1767 * 1767 :=
  ⟨3533, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1768 (ho : Odd 1768) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1768) ∣ p + 1 ∧ p < 1768 * 1768 :=
  by exact absurd ho (by decide)
private theorem exists_1769 (ho : Odd 1769) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1769) ∣ p + 1 ∧ p < 1769 * 1769 :=
  ⟨10613, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1770 (ho : Odd 1770) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1770) ∣ p + 1 ∧ p < 1770 * 1770 :=
  by exact absurd ho (by decide)
private theorem exists_1771 (ho : Odd 1771) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1771) ∣ p + 1 ∧ p < 1771 * 1771 :=
  ⟨3541, (by norm_num), by norm_num, by norm_num⟩

private theorem block_1622_1646 (n : ℕ) (hlo : 1622 ≤ n) (hhi : n ≤ 1646) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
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
private theorem block_1647_1671 (n : ℕ) (hlo : 1647 ≤ n) (hhi : n ≤ 1671) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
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
private theorem block_1672_1696 (n : ℕ) (hlo : 1672 ≤ n) (hhi : n ≤ 1696) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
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
private theorem block_1697_1721 (n : ℕ) (hlo : 1697 ≤ n) (hhi : n ≤ 1721) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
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
private theorem block_1722_1746 (n : ℕ) (hlo : 1722 ≤ n) (hhi : n ≤ 1746) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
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
private theorem block_1747_1771 (n : ℕ) (hlo : 1747 ≤ n) (hhi : n ≤ 1771) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_1747 h0
  · exact exists_1748 h0
  · exact exists_1749 h0
  · exact exists_1750 h0
  · exact exists_1751 h0
  · exact exists_1752 h0
  · exact exists_1753 h0
  · exact exists_1754 h0
  · exact exists_1755 h0
  · exact exists_1756 h0
  · exact exists_1757 h0
  · exact exists_1758 h0
  · exact exists_1759 h0
  · exact exists_1760 h0
  · exact exists_1761 h0
  · exact exists_1762 h0
  · exact exists_1763 h0
  · exact exists_1764 h0
  · exact exists_1765 h0
  · exact exists_1766 h0
  · exact exists_1767 h0
  · exact exists_1768 h0
  · exact exists_1769 h0
  · exact exists_1770 h0
  · exact exists_1771 h0

private theorem of_range (n : ℕ) (hlo : 1622 ≤ n) (hN : n ≤ 1771) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  rcases Nat.lt_or_ge n 1647 with h1647 | h1647
  · exact block_1622_1646 n hlo (Nat.lt_succ_iff.mp h1647) h0
  rcases Nat.lt_or_ge n 1672 with h1672 | h1672
  · exact block_1647_1671 n h1647 (Nat.lt_succ_iff.mp h1672) h0
  rcases Nat.lt_or_ge n 1697 with h1697 | h1697
  · exact block_1672_1696 n h1672 (Nat.lt_succ_iff.mp h1697) h0
  rcases Nat.lt_or_ge n 1722 with h1722 | h1722
  · exact block_1697_1721 n h1697 (Nat.lt_succ_iff.mp h1722) h0
  rcases Nat.lt_or_ge n 1747 with h1747 | h1747
  · exact block_1722_1746 n h1722 (Nat.lt_succ_iff.mp h1747) h0
  exact block_1747_1771 n h1747 hN h0

def H1 : Prop := ∀ n : ℕ, 1621 < n → n ≤ 1771 → Odd n → ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n

def H2 : Prop := ∀ n : ℕ, 1771 < n → Odd n → ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1622 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1771
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
