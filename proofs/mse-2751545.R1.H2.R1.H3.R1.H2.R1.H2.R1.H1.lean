import OMAReductions.R_mse_2751545_R1_H2_R1_H3_R1_H2_R1_H2_R1

-- A prime value exists throughout the interval.
private abbrev Row (i : ℕ) : Prop :=
  ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (i : ℤ) + 11 - 18 * t ^ 2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1501 (i : ℕ) (lo : 1501 ≤ i) (hi : i ≤ 1512) : Row i := by
  interval_cases i
  · exact ⟨5, 17573, by norm_num⟩
  · exact ⟨4, 17747, by norm_num⟩
  · exact ⟨0, 18047, by norm_num⟩
  · exact ⟨0, 18059, by norm_num⟩
  · exact ⟨3, 17909, by norm_num⟩
  · exact ⟨3, 17921, by norm_num⟩
  · exact ⟨1, 18077, by norm_num⟩
  · exact ⟨1, 18089, by norm_num⟩
  · exact ⟨0, 18119, by norm_num⟩
  · exact ⟨0, 18131, by norm_num⟩
  · exact ⟨0, 18143, by norm_num⟩
  · exact ⟨14, 14627, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1513 (i : ℕ) (lo : 1513 ≤ i) (hi : i ≤ 1524) : Row i := by
  interval_cases i
  · exact ⟨1, 18149, by norm_num⟩
  · exact ⟨4, 17891, by norm_num⟩
  · exact ⟨0, 18191, by norm_num⟩
  · exact ⟨2, 18131, by norm_num⟩
  · exact ⟨2, 18143, by norm_num⟩
  · exact ⟨4, 17939, by norm_num⟩
  · exact ⟨3, 18077, by norm_num⟩
  · exact ⟨0, 18251, by norm_num⟩
  · exact ⟨2, 18191, by norm_num⟩
  · exact ⟨1, 18257, by norm_num⟩
  · exact ⟨0, 18287, by norm_num⟩
  · exact ⟨7, 17417, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1525 (i : ℕ) (lo : 1525 ≤ i) (hi : i ≤ 1536) : Row i := by
  interval_cases i
  · exact ⟨0, 18311, by norm_num⟩
  · exact ⟨2, 18251, by norm_num⟩
  · exact ⟨4, 18047, by norm_num⟩
  · exact ⟨1, 18329, by norm_num⟩
  · exact ⟨1, 18341, by norm_num⟩
  · exact ⟨0, 18371, by norm_num⟩
  · exact ⟨2, 18311, by norm_num⟩
  · exact ⟨3, 18233, by norm_num⟩
  · exact ⟨4, 18119, by norm_num⟩
  · exact ⟨1, 18401, by norm_num⟩
  · exact ⟨1, 18413, by norm_num⟩
  · exact ⟨0, 18443, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1537 (i : ℕ) (lo : 1537 ≤ i) (hi : i ≤ 1548) : Row i := by
  interval_cases i
  · exact ⟨6, 17807, by norm_num⟩
  · exact ⟨14, 14939, by norm_num⟩
  · exact ⟨1, 18461, by norm_num⟩
  · exact ⟨3, 18329, by norm_num⟩
  · exact ⟨0, 18503, by norm_num⟩
  · exact ⟨2, 18443, by norm_num⟩
  · exact ⟨5, 18077, by norm_num⟩
  · exact ⟨0, 18539, by norm_num⟩
  · exact ⟨6, 17903, by norm_num⟩
  · exact ⟨3, 18401, by norm_num⟩
  · exact ⟨2, 18503, by norm_num⟩
  · exact ⟨0, 18587, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1549 (i : ℕ) (lo : 1549 ≤ i) (hi : i ≤ 1560) : Row i := by
  interval_cases i
  · exact ⟨4, 18311, by norm_num⟩
  · exact ⟨1, 18593, by norm_num⟩
  · exact ⟨3, 18461, by norm_num⟩
  · exact ⟨1, 18617, by norm_num⟩
  · exact ⟨9, 17189, by norm_num⟩
  · exact ⟨2, 18587, by norm_num⟩
  · exact ⟨0, 18671, by norm_num⟩
  · exact ⟨3, 18521, by norm_num⟩
  · exact ⟨6, 18047, by norm_num⟩
  · exact ⟨5, 18257, by norm_num⟩
  · exact ⟨0, 18719, by norm_num⟩
  · exact ⟨0, 18731, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1561 (i : ℕ) (lo : 1561 ≤ i) (hi : i ≤ 1572) : Row i := by
  interval_cases i
  · exact ⟨0, 18743, by norm_num⟩
  · exact ⟨3, 18593, by norm_num⟩
  · exact ⟨1, 18749, by norm_num⟩
  · exact ⟨3, 18617, by norm_num⟩
  · exact ⟨1, 18773, by norm_num⟩
  · exact ⟨0, 18803, by norm_num⟩
  · exact ⟨1, 18797, by norm_num⟩
  · exact ⟨4, 18539, by norm_num⟩
  · exact ⟨0, 18839, by norm_num⟩
  · exact ⟨5, 18401, by norm_num⟩
  · exact ⟨3, 18701, by norm_num⟩
  · exact ⟨2, 18803, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1573 (i : ℕ) (lo : 1573 ≤ i) (hi : i ≤ 1584) : Row i := by
  interval_cases i
  · exact ⟨1, 18869, by norm_num⟩
  · exact ⟨0, 18899, by norm_num⟩
  · exact ⟨0, 18911, by norm_num⟩
  · exact ⟨7, 18041, by norm_num⟩
  · exact ⟨1, 18917, by norm_num⟩
  · exact ⟨0, 18947, by norm_num⟩
  · exact ⟨0, 18959, by norm_num⟩
  · exact ⟨2, 18899, by norm_num⟩
  · exact ⟨2, 18911, by norm_num⟩
  · exact ⟨14, 15467, by norm_num⟩
  · exact ⟨4, 18719, by norm_num⟩
  · exact ⟨1, 19001, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1585 (i : ℕ) (lo : 1585 ≤ i) (hi : i ≤ 1596) : Row i := by
  interval_cases i
  · exact ⟨0, 19031, by norm_num⟩
  · exact ⟨5, 18593, by norm_num⟩
  · exact ⟨1, 19037, by norm_num⟩
  · exact ⟨5, 18617, by norm_num⟩
  · exact ⟨0, 19079, by norm_num⟩
  · exact ⟨1, 19073, by norm_num⟩
  · exact ⟨2, 19031, by norm_num⟩
  · exact ⟨7, 18233, by norm_num⟩
  · exact ⟨4, 18839, by norm_num⟩
  · exact ⟨0, 19139, by norm_num⟩
  · exact ⟨2, 19079, by norm_num⟩
  · exact ⟨0, 19163, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1597 (i : ℕ) (lo : 1597 ≤ i) (hi : i ≤ 1608) : Row i := by
  interval_cases i
  · exact ⟨1, 19157, by norm_num⟩
  · exact ⟨4, 18899, by norm_num⟩
  · exact ⟨1, 19181, by norm_num⟩
  · exact ⟨0, 19211, by norm_num⟩
  · exact ⟨5, 18773, by norm_num⟩
  · exact ⟨2, 19163, by norm_num⟩
  · exact ⟨4, 18959, by norm_num⟩
  · exact ⟨0, 19259, by norm_num⟩
  · exact ⟨8, 18119, by norm_num⟩
  · exact ⟨2, 19211, by norm_num⟩
  · exact ⟨7, 18413, by norm_num⟩
  · exact ⟨1, 19289, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1609 (i : ℕ) (lo : 1609 ≤ i) (hi : i ≤ 1620) : Row i := by
  interval_cases i
  · exact ⟨0, 19319, by norm_num⟩
  · exact ⟨2, 19259, by norm_num⟩
  · exact ⟨3, 19181, by norm_num⟩
  · exact ⟨12, 16763, by norm_num⟩
  · exact ⟨4, 19079, by norm_num⟩
  · exact ⟨0, 19379, by norm_num⟩
  · exact ⟨0, 19391, by norm_num⟩
  · exact ⟨0, 19403, by norm_num⟩
  · exact ⟨9, 17957, by norm_num⟩
  · exact ⟨0, 19427, by norm_num⟩
  · exact ⟨1, 19421, by norm_num⟩
  · exact ⟨1, 19433, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1621 (i : ℕ) (lo : 1621 ≤ i) (hi : i ≤ 1632) : Row i := by
  interval_cases i
  · exact ⟨0, 19463, by norm_num⟩
  · exact ⟨1, 19457, by norm_num⟩
  · exact ⟨1, 19469, by norm_num⟩
  · exact ⟨2, 19427, by norm_num⟩
  · exact ⟨11, 17333, by norm_num⟩
  · exact ⟨5, 19073, by norm_num⟩
  · exact ⟨2, 19463, by norm_num⟩
  · exact ⟨4, 19259, by norm_num⟩
  · exact ⟨0, 19559, by norm_num⟩
  · exact ⟨0, 19571, by norm_num⟩
  · exact ⟨0, 19583, by norm_num⟩
  · exact ⟨1, 19577, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1633 (i : ℕ) (lo : 1633 ≤ i) (hi : i ≤ 1644) : Row i := by
  interval_cases i
  · exact ⟨4, 19319, by norm_num⟩
  · exact ⟨3, 19457, by norm_num⟩
  · exact ⟨2, 19559, by norm_num⟩
  · exact ⟨2, 19571, by norm_num⟩
  · exact ⟨2, 19583, by norm_num⟩
  · exact ⟨4, 19379, by norm_num⟩
  · exact ⟨1, 19661, by norm_num⟩
  · exact ⟨4, 19403, by norm_num⟩
  · exact ⟨3, 19541, by norm_num⟩
  · exact ⟨1, 19697, by norm_num⟩
  · exact ⟨0, 19727, by norm_num⟩
  · exact ⟨0, 19739, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1645 (i : ℕ) (lo : 1645 ≤ i) (hi : i ≤ 1656) : Row i := by
  interval_cases i
  · exact ⟨0, 19751, by norm_num⟩
  · exact ⟨0, 19763, by norm_num⟩
  · exact ⟨11, 17597, by norm_num⟩
  · exact ⟨6, 19139, by norm_num⟩
  · exact ⟨2, 19727, by norm_num⟩
  · exact ⟨1, 19793, by norm_num⟩
  · exact ⟨2, 19751, by norm_num⟩
  · exact ⟨2, 19763, by norm_num⟩
  · exact ⟨4, 19559, by norm_num⟩
  · exact ⟨1, 19841, by norm_num⟩
  · exact ⟨1, 19853, by norm_num⟩
  · exact ⟨5, 19433, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1657 (i : ℕ) (lo : 1657 ≤ i) (hi : i ≤ 1668) : Row i := by
  interval_cases i
  · exact ⟨7, 19013, by norm_num⟩
  · exact ⟨1, 19889, by norm_num⟩
  · exact ⟨0, 19919, by norm_num⟩
  · exact ⟨1, 19913, by norm_num⟩
  · exact ⟨10, 18143, by norm_num⟩
  · exact ⟨1, 19937, by norm_num⟩
  · exact ⟨1, 19949, by norm_num⟩
  · exact ⟨0, 19979, by norm_num⟩
  · exact ⟨0, 19991, by norm_num⟩
  · exact ⟨3, 19841, by norm_num⟩
  · exact ⟨1, 19997, by norm_num⟩
  · exact ⟨4, 19739, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1669 (i : ℕ) (lo : 1669 ≤ i) (hi : i ≤ 1680) : Row i := by
  interval_cases i
  · exact ⟨1, 20021, by norm_num⟩
  · exact ⟨0, 20051, by norm_num⟩
  · exact ⟨0, 20063, by norm_num⟩
  · exact ⟨3, 19913, by norm_num⟩
  · exact ⟨10, 18287, by norm_num⟩
  · exact ⟨3, 19937, by norm_num⟩
  · exact ⟨3, 19949, by norm_num⟩
  · exact ⟨0, 20123, by norm_num⟩
  · exact ⟨1, 20117, by norm_num⟩
  · exact ⟨0, 20147, by norm_num⟩
  · exact ⟨3, 19997, by norm_num⟩
  · exact ⟨7, 19289, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1681 (i : ℕ) (lo : 1681 ≤ i) (hi : i ≤ 1692) : Row i := by
  interval_cases i
  · exact ⟨0, 20183, by norm_num⟩
  · exact ⟨1, 20177, by norm_num⟩
  · exact ⟨4, 19919, by norm_num⟩
  · exact ⟨0, 20219, by norm_num⟩
  · exact ⟨0, 20231, by norm_num⟩
  · exact ⟨5, 19793, by norm_num⟩
  · exact ⟨2, 20183, by norm_num⟩
  · exact ⟨1, 20249, by norm_num⟩
  · exact ⟨1, 20261, by norm_num⟩
  · exact ⟨2, 20219, by norm_num⟩
  · exact ⟨2, 20231, by norm_num⟩
  · exact ⟨1, 20297, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1693 (i : ℕ) (lo : 1693 ≤ i) (hi : i ≤ 1704) : Row i := by
  interval_cases i
  · exact ⟨0, 20327, by norm_num⟩
  · exact ⟨3, 20177, by norm_num⟩
  · exact ⟨1, 20333, by norm_num⟩
  · exact ⟨3, 20201, by norm_num⟩
  · exact ⟨1, 20357, by norm_num⟩
  · exact ⟨1, 20369, by norm_num⟩
  · exact ⟨0, 20399, by norm_num⟩
  · exact ⟨0, 20411, by norm_num⟩
  · exact ⟨3, 20261, by norm_num⟩
  · exact ⟨4, 20147, by norm_num⟩
  · exact ⟨5, 19997, by norm_num⟩
  · exact ⟨1, 20441, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1705 (i : ℕ) (lo : 1705 ≤ i) (hi : i ≤ 1716) : Row i := by
  interval_cases i
  · exact ⟨2, 20399, by norm_num⟩
  · exact ⟨0, 20483, by norm_num⟩
  · exact ⟨1, 20477, by norm_num⟩
  · exact ⟨0, 20507, by norm_num⟩
  · exact ⟨3, 20357, by norm_num⟩
  · exact ⟨3, 20369, by norm_num⟩
  · exact ⟨0, 20543, by norm_num⟩
  · exact ⟨2, 20483, by norm_num⟩
  · exact ⟨1, 20549, by norm_num⟩
  · exact ⟨2, 20507, by norm_num⟩
  · exact ⟨7, 19709, by norm_num⟩
  · exact ⟨3, 20441, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1717 (i : ℕ) (lo : 1717 ≤ i) (hi : i ≤ 1728) : Row i := by
  interval_cases i
  · exact ⟨2, 20543, by norm_num⟩
  · exact ⟨0, 20627, by norm_num⟩
  · exact ⟨0, 20639, by norm_num⟩
  · exact ⟨5, 20201, by norm_num⟩
  · exact ⟨0, 20663, by norm_num⟩
  · exact ⟨7, 19793, by norm_num⟩
  · exact ⟨4, 20399, by norm_num⟩
  · exact ⟨1, 20681, by norm_num⟩
  · exact ⟨1, 20693, by norm_num⟩
  · exact ⟨7, 19841, by norm_num⟩
  · exact ⟨1, 20717, by norm_num⟩
  · exact ⟨0, 20747, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1729 (i : ℕ) (lo : 1729 ≤ i) (hi : i ≤ 1740) : Row i := by
  interval_cases i
  · exact ⟨0, 20759, by norm_num⟩
  · exact ⟨0, 20771, by norm_num⟩
  · exact ⟨5, 20333, by norm_num⟩
  · exact ⟨4, 20507, by norm_num⟩
  · exact ⟨0, 20807, by norm_num⟩
  · exact ⟨2, 20747, by norm_num⟩
  · exact ⟨2, 20759, by norm_num⟩
  · exact ⟨2, 20771, by norm_num⟩
  · exact ⟨3, 20693, by norm_num⟩
  · exact ⟨1, 20849, by norm_num⟩
  · exact ⟨0, 20879, by norm_num⟩
  · exact ⟨1, 20873, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1741 (i : ℕ) (lo : 1741 ≤ i) (hi : i ≤ 1752) : Row i := by
  interval_cases i
  · exact ⟨0, 20903, by norm_num⟩
  · exact ⟨1, 20897, by norm_num⟩
  · exact ⟨4, 20639, by norm_num⟩
  · exact ⟨0, 20939, by norm_num⟩
  · exact ⟨2, 20879, by norm_num⟩
  · exact ⟨0, 20963, by norm_num⟩
  · exact ⟨2, 20903, by norm_num⟩
  · exact ⟨15, 16937, by norm_num⟩
  · exact ⟨1, 20981, by norm_num⟩
  · exact ⟨0, 21011, by norm_num⟩
  · exact ⟨0, 21023, by norm_num⟩
  · exact ⟨1, 21017, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1753 (i : ℕ) (lo : 1753 ≤ i) (hi : i ≤ 1764) : Row i := by
  interval_cases i
  · exact ⟨4, 20759, by norm_num⟩
  · exact ⟨0, 21059, by norm_num⟩
  · exact ⟨8, 19919, by norm_num⟩
  · exact ⟨2, 21011, by norm_num⟩
  · exact ⟨2, 21023, by norm_num⟩
  · exact ⟨0, 21107, by norm_num⟩
  · exact ⟨1, 21101, by norm_num⟩
  · exact ⟨2, 21059, by norm_num⟩
  · exact ⟨0, 21143, by norm_num⟩
  · exact ⟨6, 20507, by norm_num⟩
  · exact ⟨1, 21149, by norm_num⟩
  · exact ⟨0, 21179, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1765 (i : ℕ) (lo : 1765 ≤ i) (hi : i ≤ 1776) : Row i := by
  interval_cases i
  · exact ⟨0, 21191, by norm_num⟩
  · exact ⟨5, 20753, by norm_num⟩
  · exact ⟨2, 21143, by norm_num⟩
  · exact ⟨0, 21227, by norm_num⟩
  · exact ⟨1, 21221, by norm_num⟩
  · exact ⟨2, 21179, by norm_num⟩
  · exact ⟨2, 21191, by norm_num⟩
  · exact ⟨6, 20627, by norm_num⟩
  · exact ⟨1, 21269, by norm_num⟩
  · exact ⟨2, 21227, by norm_num⟩
  · exact ⟨3, 21149, by norm_num⟩
  · exact ⟨0, 21323, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1777 (i : ℕ) (lo : 1777 ≤ i) (hi : i ≤ 1788) : Row i := by
  interval_cases i
  · exact ⟨1, 21317, by norm_num⟩
  · exact ⟨0, 21347, by norm_num⟩
  · exact ⟨1, 21341, by norm_num⟩
  · exact ⟨5, 20921, by norm_num⟩
  · exact ⟨0, 21383, by norm_num⟩
  · exact ⟨1, 21377, by norm_num⟩
  · exact ⟨0, 21407, by norm_num⟩
  · exact ⟨0, 21419, by norm_num⟩
  · exact ⟨3, 21269, by norm_num⟩
  · exact ⟨13, 18401, by norm_num⟩
  · exact ⟨2, 21383, by norm_num⟩
  · exact ⟨0, 21467, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1789 (i : ℕ) (lo : 1789 ≤ i) (hi : i ≤ 1800) : Row i := by
  interval_cases i
  · exact ⟨2, 21407, by norm_num⟩
  · exact ⟨0, 21491, by norm_num⟩
  · exact ⟨0, 21503, by norm_num⟩
  · exact ⟨4, 21227, by norm_num⟩
  · exact ⟨6, 20879, by norm_num⟩
  · exact ⟨1, 21521, by norm_num⟩
  · exact ⟨5, 21101, by norm_num⟩
  · exact ⟨0, 21563, by norm_num⟩
  · exact ⟨1, 21557, by norm_num⟩
  · exact ⟨0, 21587, by norm_num⟩
  · exact ⟨0, 21599, by norm_num⟩
  · exact ⟨0, 21611, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 1501 ≤ i) (hi : i ≤ 1800) : Row i := by
  by_cases hb1501 : i ≤ 1512
  · exact cases1501 i (by omega) hb1501
  by_cases hb1513 : i ≤ 1524
  · exact cases1513 i (by omega) hb1513
  by_cases hb1525 : i ≤ 1536
  · exact cases1525 i (by omega) hb1525
  by_cases hb1537 : i ≤ 1548
  · exact cases1537 i (by omega) hb1537
  by_cases hb1549 : i ≤ 1560
  · exact cases1549 i (by omega) hb1549
  by_cases hb1561 : i ≤ 1572
  · exact cases1561 i (by omega) hb1561
  by_cases hb1573 : i ≤ 1584
  · exact cases1573 i (by omega) hb1573
  by_cases hb1585 : i ≤ 1596
  · exact cases1585 i (by omega) hb1585
  by_cases hb1597 : i ≤ 1608
  · exact cases1597 i (by omega) hb1597
  by_cases hb1609 : i ≤ 1620
  · exact cases1609 i (by omega) hb1609
  by_cases hb1621 : i ≤ 1632
  · exact cases1621 i (by omega) hb1621
  by_cases hb1633 : i ≤ 1644
  · exact cases1633 i (by omega) hb1633
  by_cases hb1645 : i ≤ 1656
  · exact cases1645 i (by omega) hb1645
  by_cases hb1657 : i ≤ 1668
  · exact cases1657 i (by omega) hb1657
  by_cases hb1669 : i ≤ 1680
  · exact cases1669 i (by omega) hb1669
  by_cases hb1681 : i ≤ 1692
  · exact cases1681 i (by omega) hb1681
  by_cases hb1693 : i ≤ 1704
  · exact cases1693 i (by omega) hb1693
  by_cases hb1705 : i ≤ 1716
  · exact cases1705 i (by omega) hb1705
  by_cases hb1717 : i ≤ 1728
  · exact cases1717 i (by omega) hb1717
  by_cases hb1729 : i ≤ 1740
  · exact cases1729 i (by omega) hb1729
  by_cases hb1741 : i ≤ 1752
  · exact cases1741 i (by omega) hb1741
  by_cases hb1753 : i ≤ 1764
  · exact cases1753 i (by omega) hb1753
  by_cases hb1765 : i ≤ 1776
  · exact cases1765 i (by omega) hb1765
  by_cases hb1777 : i ≤ 1788
  · exact cases1777 i (by omega) hb1777
  exact cases1789 i (by omega) hi

theorem OMA.solution : OMA.R_mse_2751545_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro k hl hu _
  exact allCases k (by omega) hu
