import OMAReductions.R_oeis_a236968_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a236968.R1.H2.R1.H2.R1 at n = 1801 (cases in [1652, 1801]). -/

namespace OMA.R_oeis_a236968_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1652 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1652 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1635, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1653 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1653 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1648, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1654 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1654 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1655 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1655 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1654, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1656 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1656 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1655, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1657 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1657 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨3, 1654, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1658 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1658 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1659 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1659 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1658, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1660 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1660 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1661 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1661 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨77, 1584, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1662 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1662 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1655, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1663 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1663 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨3, 1660, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1664 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1664 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1663, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1665 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1665 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1664, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1666 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1666 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1667 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1667 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1666, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1668 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1668 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1667, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1669 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1669 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1664, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1670 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1670 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1671 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1671 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1666, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1672 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1672 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨23, 1649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1673 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1673 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1668, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1674 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1674 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1675 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1675 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1674, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1676 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1676 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1675, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1677 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1677 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1660, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1678 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1678 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1677, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1679 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1679 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1678, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1680 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1680 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨103, 1577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1681 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1681 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1674, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1682 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1682 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1677, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1683 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1683 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨25, 1658, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1684 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1684 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨23, 1661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1685 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1685 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1680, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1686 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1686 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨95, 1591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1687 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1687 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨25, 1662, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1688 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1688 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1689 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1689 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨3, 1686, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1690 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1690 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1691 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1691 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1674, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1692 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1692 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨47, 1645, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1693 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1693 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1676, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1694 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1694 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1695 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1695 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1694, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1696 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1696 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1679, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1697 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1697 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1692, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1698 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1698 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1699 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1699 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1682, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1700 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1700 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1699, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1701 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1701 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1700, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1702 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1702 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1685, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1703 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1703 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨3, 1700, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1704 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1704 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨23, 1681, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1705 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1705 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1698, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1706 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1706 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1705, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1707 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1707 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1706, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1708 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1708 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1709 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1709 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1692, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1710 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1710 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1711 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1711 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1710, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1712 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1712 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨47, 1665, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1713 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1713 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1706, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1714 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1714 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨3, 1711, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1715 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1715 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1714, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1716 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1716 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨25, 1691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1717 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1717 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨3, 1714, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1718 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1718 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1717, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1719 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1719 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1718, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1720 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1720 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1715, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1721 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1721 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1720, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1722 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1722 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1721, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1723 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1723 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1718, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1724 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1724 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1723, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1725 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1725 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1720, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1726 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1726 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1725, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1727 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1727 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1726, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1728 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1728 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨3, 1725, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1729 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1729 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1728, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1730 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1730 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1731 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1731 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨23, 1708, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1732 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1732 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1731, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1733 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1733 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨3, 1730, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1734 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1734 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1735 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1735 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨25, 1710, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1736 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1736 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1737 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1737 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨3, 1734, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1738 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1738 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1739 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1739 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨23, 1716, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1740 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1740 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1739, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1741 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1741 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1740, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1742 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1742 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1743 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1743 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1736, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1744 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1744 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨33, 1711, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1745 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1745 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1738, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1746 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1746 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1739, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1747 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1747 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1746, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1748 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1748 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1747, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1749 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1749 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1732, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1750 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1750 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1743, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1751 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1751 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1750, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1752 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1752 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1745, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1753 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1753 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1752, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1754 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1754 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1753, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1755 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1755 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1754, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1756 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1756 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1757 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1757 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1756, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1758 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1758 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨103, 1655, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1759 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1759 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1754, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1760 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1760 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1759, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1761 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1761 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1760, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1762 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1762 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1745, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1763 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1763 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1762, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1764 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1764 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨175, 1589, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1765 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1765 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨3, 1762, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1766 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1766 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1765, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1767 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1767 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1766, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1768 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1768 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨25, 1743, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1769 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1769 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1768, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1770 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1770 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨205, 1565, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1771 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1771 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1766, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1772 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1772 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1771, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1773 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1773 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨3, 1770, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1774 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1774 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1775 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1775 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1774, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1776 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1776 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨25, 1751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1777 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1777 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1776, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1778 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1778 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1779 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1779 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1778, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1780 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1780 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1781 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1781 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1764, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1782 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1782 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨3, 1779, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1783 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1783 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1782, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1784 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1784 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1783, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1785 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1785 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1780, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1786 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1786 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1785, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1787 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1787 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1786, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1788 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1788 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1787, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1789 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1789 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1788, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1790 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1790 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1789, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1791 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1791 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨25, 1766, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1792 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1792 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨47, 1745, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1793 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1793 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1792, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1794 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1794 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1795 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1795 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1788, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1796 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1796 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1795, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1797 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1797 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1792, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1798 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1798 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨23, 1775, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1799 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1799 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1782, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1800 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1800 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1801 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1801 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨25, 1776, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩

private theorem block_1652_1676 (n : ℕ) (hlo : 1652 ≤ n) (hhi : n ≤ 1676) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime := by
  interval_cases n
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
  · exact exists_1670
  · exact exists_1671
  · exact exists_1672
  · exact exists_1673
  · exact exists_1674
  · exact exists_1675
  · exact exists_1676
private theorem block_1677_1701 (n : ℕ) (hlo : 1677 ≤ n) (hhi : n ≤ 1701) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime := by
  interval_cases n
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
private theorem block_1702_1726 (n : ℕ) (hlo : 1702 ≤ n) (hhi : n ≤ 1726) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime := by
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
  · exact exists_1722
  · exact exists_1723
  · exact exists_1724
  · exact exists_1725
  · exact exists_1726
private theorem block_1727_1751 (n : ℕ) (hlo : 1727 ≤ n) (hhi : n ≤ 1751) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime := by
  interval_cases n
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
  · exact exists_1747
  · exact exists_1748
  · exact exists_1749
  · exact exists_1750
  · exact exists_1751
private theorem block_1752_1776 (n : ℕ) (hlo : 1752 ≤ n) (hhi : n ≤ 1776) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime := by
  interval_cases n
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
  · exact exists_1770
  · exact exists_1771
  · exact exists_1772
  · exact exists_1773
  · exact exists_1774
  · exact exists_1775
  · exact exists_1776
private theorem block_1777_1801 (n : ℕ) (hlo : 1777 ≤ n) (hhi : n ≤ 1801) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime := by
  interval_cases n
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

private theorem of_range (n : ℕ) (hlo : 1652 ≤ n) (hN : n ≤ 1801) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime := by
  rcases Nat.lt_or_ge n 1677 with h1677 | h1677
  · exact block_1652_1676 n hlo (Nat.lt_succ_iff.mp h1677)
  rcases Nat.lt_or_ge n 1702 with h1702 | h1702
  · exact block_1677_1701 n h1677 (Nat.lt_succ_iff.mp h1702)
  rcases Nat.lt_or_ge n 1727 with h1727 | h1727
  · exact block_1702_1726 n h1702 (Nat.lt_succ_iff.mp h1727)
  rcases Nat.lt_or_ge n 1752 with h1752 | h1752
  · exact block_1727_1751 n h1727 (Nat.lt_succ_iff.mp h1752)
  rcases Nat.lt_or_ge n 1777 with h1777 | h1777
  · exact block_1752_1776 n h1752 (Nat.lt_succ_iff.mp h1777)
  exact block_1777_1801 n h1777 hN

def H1 : Prop := ∀ n : ℕ, 1651 < n → n ≤ 1801 → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime

def H2 : Prop := ∀ n : ℕ, 1801 < n → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1652 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a236968_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1801
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a236968_R1_H2_R1_H2_R1_H2_R1
