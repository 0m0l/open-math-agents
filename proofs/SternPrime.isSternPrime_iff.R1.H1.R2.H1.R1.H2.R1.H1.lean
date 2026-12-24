import OMAReductions.R_SternPrime_isSternPrime_iff_R1_H1_R2_H1_R1_H2_R1

-- The residue restriction and primality of the difference are both checked.
private abbrev Row (i : ℕ) : Prop :=
  i.Prime → i % 3 = 1 → ∃ b : ℕ, 0 < b ∧ (2*b^2)%5 ≠ i%5 ∧ (i-2*b^2).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1644 (i : ℕ) (lo : 1644 ≤ i) (hi : i ≤ 1658) : Row i := by
  interval_cases i
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun _ _ => ⟨5, by norm_num⟩
  · exact fun h _ => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1659 (i : ℕ) (lo : 1659 ≤ i) (hi : i ≤ 1673) : Row i := by
  interval_cases i
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun _ _ => ⟨5, by norm_num⟩
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun _ h => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun _ _ => ⟨1, by norm_num⟩
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1674 (i : ℕ) (lo : 1674 ≤ i) (hi : i ≤ 1688) : Row i := by
  interval_cases i
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1689 (i : ℕ) (lo : 1689 ≤ i) (hi : i ≤ 1703) : Row i := by
  interval_cases i
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun _ _ => ⟨6, by norm_num⟩
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun _ h => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun _ _ => ⟨1, by norm_num⟩
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1704 (i : ℕ) (lo : 1704 ≤ i) (hi : i ≤ 1718) : Row i := by
  interval_cases i
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun _ h => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1719 (i : ℕ) (lo : 1719 ≤ i) (hi : i ≤ 1733) : Row i := by
  interval_cases i
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun _ h => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun _ _ => ⟨1, by norm_num⟩
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun _ h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1734 (i : ℕ) (lo : 1734 ≤ i) (hi : i ≤ 1748) : Row i := by
  interval_cases i
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun _ _ => ⟨2, by norm_num⟩
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun _ _ => ⟨5, by norm_num⟩
  · exact fun h _ => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1749 (i : ℕ) (lo : 1749 ≤ i) (hi : i ≤ 1763) : Row i := by
  interval_cases i
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun _ _ => ⟨4, by norm_num⟩
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun _ _ => ⟨3, by norm_num⟩
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1764 (i : ℕ) (lo : 1764 ≤ i) (hi : i ≤ 1778) : Row i := by
  interval_cases i
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun _ _ => ⟨3, by norm_num⟩
  · exact fun h _ => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1779 (i : ℕ) (lo : 1779 ≤ i) (hi : i ≤ 1793) : Row i := by
  interval_cases i
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun _ _ => ⟨5, by norm_num⟩
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun _ h => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun _ _ => ⟨1, by norm_num⟩
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1794 (i : ℕ) (lo : 1794 ≤ i) (hi : i ≤ 1808) : Row i := by
  interval_cases i
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun _ _ => ⟨3, by norm_num⟩
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1809 (i : ℕ) (lo : 1809 ≤ i) (hi : i ≤ 1823) : Row i := by
  interval_cases i
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun _ h => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun _ h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1824 (i : ℕ) (lo : 1824 ≤ i) (hi : i ≤ 1838) : Row i := by
  interval_cases i
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun _ _ => ⟨2, by norm_num⟩
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1839 (i : ℕ) (lo : 1839 ≤ i) (hi : i ≤ 1853) : Row i := by
  interval_cases i
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun _ h => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1854 (i : ℕ) (lo : 1854 ≤ i) (hi : i ≤ 1868) : Row i := by
  interval_cases i
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun _ _ => ⟨5, by norm_num⟩
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun _ _ => ⟨10, by norm_num⟩
  · exact fun h _ => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1869 (i : ℕ) (lo : 1869 ≤ i) (hi : i ≤ 1883) : Row i := by
  interval_cases i
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun _ h => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun _ _ => ⟨1, by norm_num⟩
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun _ h => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun _ _ => ⟨1, by norm_num⟩
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1884 (i : ℕ) (lo : 1884 ≤ i) (hi : i ≤ 1898) : Row i := by
  interval_cases i
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun _ h => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1899 (i : ℕ) (lo : 1899 ≤ i) (hi : i ≤ 1913) : Row i := by
  interval_cases i
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun _ h => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun _ h => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun _ h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1914 (i : ℕ) (lo : 1914 ≤ i) (hi : i ≤ 1928) : Row i := by
  interval_cases i
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1929 (i : ℕ) (lo : 1929 ≤ i) (hi : i ≤ 1943) : Row i := by
  interval_cases i
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun _ h => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun _ _ => ⟨1, by norm_num⟩
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)
  · exact fun h _ => absurd h (by norm_num)

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 1644 ≤ i) (hi : i ≤ 1943) : Row i := by
  by_cases hb1644 : i ≤ 1658
  · exact cases1644 i (by omega) hb1644
  by_cases hb1659 : i ≤ 1673
  · exact cases1659 i (by omega) hb1659
  by_cases hb1674 : i ≤ 1688
  · exact cases1674 i (by omega) hb1674
  by_cases hb1689 : i ≤ 1703
  · exact cases1689 i (by omega) hb1689
  by_cases hb1704 : i ≤ 1718
  · exact cases1704 i (by omega) hb1704
  by_cases hb1719 : i ≤ 1733
  · exact cases1719 i (by omega) hb1719
  by_cases hb1734 : i ≤ 1748
  · exact cases1734 i (by omega) hb1734
  by_cases hb1749 : i ≤ 1763
  · exact cases1749 i (by omega) hb1749
  by_cases hb1764 : i ≤ 1778
  · exact cases1764 i (by omega) hb1764
  by_cases hb1779 : i ≤ 1793
  · exact cases1779 i (by omega) hb1779
  by_cases hb1794 : i ≤ 1808
  · exact cases1794 i (by omega) hb1794
  by_cases hb1809 : i ≤ 1823
  · exact cases1809 i (by omega) hb1809
  by_cases hb1824 : i ≤ 1838
  · exact cases1824 i (by omega) hb1824
  by_cases hb1839 : i ≤ 1853
  · exact cases1839 i (by omega) hb1839
  by_cases hb1854 : i ≤ 1868
  · exact cases1854 i (by omega) hb1854
  by_cases hb1869 : i ≤ 1883
  · exact cases1869 i (by omega) hb1869
  by_cases hb1884 : i ≤ 1898
  · exact cases1884 i (by omega) hb1884
  by_cases hb1899 : i ≤ 1913
  · exact cases1899 i (by omega) hb1899
  by_cases hb1914 : i ≤ 1928
  · exact cases1914 i (by omega) hb1914
  exact cases1929 i (by omega) hi

theorem OMA.solution : OMA.R_SternPrime_isSternPrime_iff_R1_H1_R2_H1_R1_H2_R1.H1 := by
  intro q hl hh hq hr _
  exact allCases q (by omega) hh hq hr
