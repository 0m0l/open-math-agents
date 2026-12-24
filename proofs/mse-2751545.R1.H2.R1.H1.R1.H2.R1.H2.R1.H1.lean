import OMAReductions.R_mse_2751545_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- A prime value exists throughout the interval.
private abbrev Row (i : ℕ) : Prop :=
  ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (i : ℤ) + 3 - 2 * (3 * t + 1) ^ 2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1501 (i : ℕ) (lo : 1501 ≤ i) (hi : i ≤ 1512) : Row i := by
  interval_cases i
  · exact ⟨0, 18013, by norm_num⟩
  · exact ⟨2, 17929, by norm_num⟩
  · exact ⟨-2, 17989, by norm_num⟩
  · exact ⟨0, 18049, by norm_num⟩
  · exact ⟨0, 18061, by norm_num⟩
  · exact ⟨1, 18043, by norm_num⟩
  · exact ⟨2, 17989, by norm_num⟩
  · exact ⟨0, 18097, by norm_num⟩
  · exact ⟨2, 18013, by norm_num⟩
  · exact ⟨0, 18121, by norm_num⟩
  · exact ⟨0, 18133, by norm_num⟩
  · exact ⟨2, 18049, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1513 (i : ℕ) (lo : 1513 ≤ i) (hi : i ≤ 1524) : Row i := by
  interval_cases i
  · exact ⟨1, 18127, by norm_num⟩
  · exact ⟨0, 18169, by norm_num⟩
  · exact ⟨0, 18181, by norm_num⟩
  · exact ⟨2, 18097, by norm_num⟩
  · exact ⟨-1, 18199, by norm_num⟩
  · exact ⟨0, 18217, by norm_num⟩
  · exact ⟨0, 18229, by norm_num⟩
  · exact ⟨1, 18211, by norm_num⟩
  · exact ⟨0, 18253, by norm_num⟩
  · exact ⟨2, 18169, by norm_num⟩
  · exact ⟨2, 18181, by norm_num⟩
  · exact ⟨0, 18289, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1525 (i : ℕ) (lo : 1525 ≤ i) (hi : i ≤ 1536) : Row i := by
  interval_cases i
  · exact ⟨0, 18301, by norm_num⟩
  · exact ⟨0, 18313, by norm_num⟩
  · exact ⟨2, 18229, by norm_num⟩
  · exact ⟨1, 18307, by norm_num⟩
  · exact ⟨2, 18253, by norm_num⟩
  · exact ⟨-2, 18313, by norm_num⟩
  · exact ⟨-1, 18367, by norm_num⟩
  · exact ⟨-1, 18379, by norm_num⟩
  · exact ⟨0, 18397, by norm_num⟩
  · exact ⟨1, 18379, by norm_num⟩
  · exact ⟨3, 18223, by norm_num⟩
  · exact ⟨0, 18433, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1537 (i : ℕ) (lo : 1537 ≤ i) (hi : i ≤ 1548) : Row i := by
  interval_cases i
  · exact ⟨-1, 18439, by norm_num⟩
  · exact ⟨0, 18457, by norm_num⟩
  · exact ⟨1, 18439, by norm_num⟩
  · exact ⟨0, 18481, by norm_num⟩
  · exact ⟨0, 18493, by norm_num⟩
  · exact ⟨-2, 18457, by norm_num⟩
  · exact ⟨0, 18517, by norm_num⟩
  · exact ⟨-1, 18523, by norm_num⟩
  · exact ⟨0, 18541, by norm_num⟩
  · exact ⟨0, 18553, by norm_num⟩
  · exact ⟨-2, 18517, by norm_num⟩
  · exact ⟨2, 18481, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1549 (i : ℕ) (lo : 1549 ≤ i) (hi : i ≤ 1560) : Row i := by
  interval_cases i
  · exact ⟨-1, 18583, by norm_num⟩
  · exact ⟨-2, 18553, by norm_num⟩
  · exact ⟨1, 18583, by norm_num⟩
  · exact ⟨3, 18427, by norm_num⟩
  · exact ⟨0, 18637, by norm_num⟩
  · exact ⟨2, 18553, by norm_num⟩
  · exact ⟨0, 18661, by norm_num⟩
  · exact ⟨-4, 18433, by norm_num⟩
  · exact ⟨-1, 18679, by norm_num⟩
  · exact ⟨-1, 18691, by norm_num⟩
  · exact ⟨1, 18679, by norm_num⟩
  · exact ⟨1, 18691, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1561 (i : ℕ) (lo : 1561 ≤ i) (hi : i ≤ 1572) : Row i := by
  interval_cases i
  · exact ⟨2, 18637, by norm_num⟩
  · exact ⟨-6, 18169, by norm_num⟩
  · exact ⟨0, 18757, by norm_num⟩
  · exact ⟨4, 18433, by norm_num⟩
  · exact ⟨3, 18583, by norm_num⟩
  · exact ⟨0, 18793, by norm_num⟩
  · exact ⟨-2, 18757, by norm_num⟩
  · exact ⟨1, 18787, by norm_num⟩
  · exact ⟨4, 18493, by norm_num⟩
  · exact ⟨-2, 18793, by norm_num⟩
  · exact ⟨2, 18757, by norm_num⟩
  · exact ⟨-1, 18859, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1573 (i : ℕ) (lo : 1573 ≤ i) (hi : i ≤ 1584) : Row i := by
  interval_cases i
  · exact ⟨3, 18679, by norm_num⟩
  · exact ⟨1, 18859, by norm_num⟩
  · exact ⟨-4, 18661, by norm_num⟩
  · exact ⟨0, 18913, by norm_num⟩
  · exact ⟨-1, 18919, by norm_num⟩
  · exact ⟨5, 18427, by norm_num⟩
  · exact ⟨1, 18919, by norm_num⟩
  · exact ⟨-2, 18913, by norm_num⟩
  · exact ⟨0, 18973, by norm_num⟩
  · exact ⟨-1, 18979, by norm_num⟩
  · exact ⟨4, 18661, by norm_num⟩
  · exact ⟨0, 19009, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1585 (i : ℕ) (lo : 1585 ≤ i) (hi : i ≤ 1596) : Row i := by
  interval_cases i
  · exact ⟨-2, 18973, by norm_num⟩
  · exact ⟨-4, 18793, by norm_num⟩
  · exact ⟨-3, 18919, by norm_num⟩
  · exact ⟨-1, 19051, by norm_num⟩
  · exact ⟨0, 19069, by norm_num⟩
  · exact ⟨0, 19081, by norm_num⟩
  · exact ⟨-1, 19087, by norm_num⟩
  · exact ⟨2, 19009, by norm_num⟩
  · exact ⟨1, 19087, by norm_num⟩
  · exact ⟨-2, 19081, by norm_num⟩
  · exact ⟨0, 19141, by norm_num⟩
  · exact ⟨-4, 18913, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1597 (i : ℕ) (lo : 1597 ≤ i) (hi : i ≤ 1608) : Row i := by
  interval_cases i
  · exact ⟨2, 19069, by norm_num⟩
  · exact ⟨2, 19081, by norm_num⟩
  · exact ⟨-1, 19183, by norm_num⟩
  · exact ⟨5, 18691, by norm_num⟩
  · exact ⟨0, 19213, by norm_num⟩
  · exact ⟨-1, 19219, by norm_num⟩
  · exact ⟨0, 19237, by norm_num⟩
  · exact ⟨0, 19249, by norm_num⟩
  · exact ⟨1, 19231, by norm_num⟩
  · exact ⟨0, 19273, by norm_num⟩
  · exact ⟨-2, 19237, by norm_num⟩
  · exact ⟨1, 19267, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1609 (i : ℕ) (lo : 1609 ≤ i) (hi : i ≤ 1620) : Row i := by
  interval_cases i
  · exact ⟨0, 19309, by norm_num⟩
  · exact ⟨-2, 19273, by norm_num⟩
  · exact ⟨0, 19333, by norm_num⟩
  · exact ⟨2, 19249, by norm_num⟩
  · exact ⟨-2, 19309, by norm_num⟩
  · exact ⟨2, 19273, by norm_num⟩
  · exact ⟨0, 19381, by norm_num⟩
  · exact ⟨-1, 19387, by norm_num⟩
  · exact ⟨2, 19309, by norm_num⟩
  · exact ⟨0, 19417, by norm_num⟩
  · exact ⟨0, 19429, by norm_num⟩
  · exact ⟨0, 19441, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1621 (i : ℕ) (lo : 1621 ≤ i) (hi : i ≤ 1632) : Row i := by
  interval_cases i
  · exact ⟨1, 19423, by norm_num⟩
  · exact ⟨-2, 19417, by norm_num⟩
  · exact ⟨0, 19477, by norm_num⟩
  · exact ⟨0, 19489, by norm_num⟩
  · exact ⟨0, 19501, by norm_num⟩
  · exact ⟨1, 19483, by norm_num⟩
  · exact ⟨2, 19429, by norm_num⟩
  · exact ⟨1, 19507, by norm_num⟩
  · exact ⟨-1, 19543, by norm_num⟩
  · exact ⟨1, 19531, by norm_num⟩
  · exact ⟨1, 19543, by norm_num⟩
  · exact ⟨2, 19489, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1633 (i : ℕ) (lo : 1633 ≤ i) (hi : i ≤ 1644) : Row i := by
  interval_cases i
  · exact ⟨0, 19597, by norm_num⟩
  · exact ⟨0, 19609, by norm_num⟩
  · exact ⟨3, 19423, by norm_num⟩
  · exact ⟨1, 19603, by norm_num⟩
  · exact ⟨-2, 19597, by norm_num⟩
  · exact ⟨-2, 19609, by norm_num⟩
  · exact ⟨3, 19471, by norm_num⟩
  · exact ⟨0, 19681, by norm_num⟩
  · exact ⟨-1, 19687, by norm_num⟩
  · exact ⟨-1, 19699, by norm_num⟩
  · exact ⟨0, 19717, by norm_num⟩
  · exact ⟨1, 19699, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1645 (i : ℕ) (lo : 1645 ≤ i) (hi : i ≤ 1656) : Row i := by
  interval_cases i
  · exact ⟨3, 19543, by norm_num⟩
  · exact ⟨0, 19753, by norm_num⟩
  · exact ⟨-1, 19759, by norm_num⟩
  · exact ⟨0, 19777, by norm_num⟩
  · exact ⟨1, 19759, by norm_num⟩
  · exact ⟨0, 19801, by norm_num⟩
  · exact ⟨0, 19813, by norm_num⟩
  · exact ⟨-1, 19819, by norm_num⟩
  · exact ⟨4, 19501, by norm_num⟩
  · exact ⟨1, 19819, by norm_num⟩
  · exact ⟨0, 19861, by norm_num⟩
  · exact ⟨1, 19843, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1657 (i : ℕ) (lo : 1657 ≤ i) (hi : i ≤ 1668) : Row i := by
  interval_cases i
  · exact ⟨3, 19687, by norm_num⟩
  · exact ⟨1, 19867, by norm_num⟩
  · exact ⟨2, 19813, by norm_num⟩
  · exact ⟨1, 19891, by norm_num⟩
  · exact ⟨-1, 19927, by norm_num⟩
  · exact ⟨-3, 19819, by norm_num⟩
  · exact ⟨1, 19927, by norm_num⟩
  · exact ⟨-1, 19963, by norm_num⟩
  · exact ⟨5, 19471, by norm_num⟩
  · exact ⟨0, 19993, by norm_num⟩
  · exact ⟨-6, 19429, by norm_num⟩
  · exact ⟨-1, 20011, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1669 (i : ℕ) (lo : 1669 ≤ i) (hi : i ≤ 1680) : Row i := by
  interval_cases i
  · exact ⟨0, 20029, by norm_num⟩
  · exact ⟨1, 20011, by norm_num⟩
  · exact ⟨1, 20023, by norm_num⟩
  · exact ⟨3, 19867, by norm_num⟩
  · exact ⟨1, 20047, by norm_num⟩
  · exact ⟨0, 20089, by norm_num⟩
  · exact ⟨0, 20101, by norm_num⟩
  · exact ⟨0, 20113, by norm_num⟩
  · exact ⟨2, 20029, by norm_num⟩
  · exact ⟨1, 20107, by norm_num⟩
  · exact ⟨0, 20149, by norm_num⟩
  · exact ⟨0, 20161, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1681 (i : ℕ) (lo : 1681 ≤ i) (hi : i ≤ 1692) : Row i := by
  interval_cases i
  · exact ⟨0, 20173, by norm_num⟩
  · exact ⟨2, 20089, by norm_num⟩
  · exact ⟨2, 20101, by norm_num⟩
  · exact ⟨2, 20113, by norm_num⟩
  · exact ⟨-2, 20173, by norm_num⟩
  · exact ⟨0, 20233, by norm_num⟩
  · exact ⟨2, 20149, by norm_num⟩
  · exact ⟨2, 20161, by norm_num⟩
  · exact ⟨0, 20269, by norm_num⟩
  · exact ⟨-2, 20233, by norm_num⟩
  · exact ⟨-1, 20287, by norm_num⟩
  · exact ⟨3, 20107, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1693 (i : ℕ) (lo : 1693 ≤ i) (hi : i ≤ 1704) : Row i := by
  interval_cases i
  · exact ⟨1, 20287, by norm_num⟩
  · exact ⟨-1, 20323, by norm_num⟩
  · exact ⟨0, 20341, by norm_num⟩
  · exact ⟨0, 20353, by norm_num⟩
  · exact ⟨-1, 20359, by norm_num⟩
  · exact ⟨1, 20347, by norm_num⟩
  · exact ⟨0, 20389, by norm_num⟩
  · exact ⟨-2, 20353, by norm_num⟩
  · exact ⟨-1, 20407, by norm_num⟩
  · exact ⟨4, 20089, by norm_num⟩
  · exact ⟨1, 20407, by norm_num⟩
  · exact ⟨-1, 20443, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1705 (i : ℕ) (lo : 1705 ≤ i) (hi : i ≤ 1716) : Row i := by
  interval_cases i
  · exact ⟨1, 20431, by norm_num⟩
  · exact ⟨1, 20443, by norm_num⟩
  · exact ⟨-1, 20479, by norm_num⟩
  · exact ⟨4, 20161, by norm_num⟩
  · exact ⟨0, 20509, by norm_num⟩
  · exact ⟨0, 20521, by norm_num⟩
  · exact ⟨0, 20533, by norm_num⟩
  · exact ⟨3, 20347, by norm_num⟩
  · exact ⟨-1, 20551, by norm_num⟩
  · exact ⟨-1, 20563, by norm_num⟩
  · exact ⟨1, 20551, by norm_num⟩
  · exact ⟨0, 20593, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1717 (i : ℕ) (lo : 1717 ≤ i) (hi : i ≤ 1728) : Row i := by
  interval_cases i
  · exact ⟨-1, 20599, by norm_num⟩
  · exact ⟨-1, 20611, by norm_num⟩
  · exact ⟨1, 20599, by norm_num⟩
  · exact ⟨0, 20641, by norm_num⟩
  · exact ⟨5, 20143, by norm_num⟩
  · exact ⟨-6, 20089, by norm_num⟩
  · exact ⟨3, 20479, by norm_num⟩
  · exact ⟨2, 20593, by norm_num⟩
  · exact ⟨-12, 18253, by norm_num⟩
  · exact ⟨-1, 20707, by norm_num⟩
  · exact ⟨-1, 20719, by norm_num⟩
  · exact ⟨1, 20707, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1729 (i : ℕ) (lo : 1729 ≤ i) (hi : i ≤ 1740) : Row i := by
  interval_cases i
  · exact ⟨0, 20749, by norm_num⟩
  · exact ⟨1, 20731, by norm_num⟩
  · exact ⟨0, 20773, by norm_num⟩
  · exact ⟨7, 19819, by norm_num⟩
  · exact ⟨-2, 20749, by norm_num⟩
  · exact ⟨0, 20809, by norm_num⟩
  · exact ⟨-2, 20773, by norm_num⟩
  · exact ⟨-3, 20707, by norm_num⟩
  · exact ⟨2, 20749, by norm_num⟩
  · exact ⟨0, 20857, by norm_num⟩
  · exact ⟨2, 20773, by norm_num⟩
  · exact ⟨-4, 20641, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1741 (i : ℕ) (lo : 1741 ≤ i) (hi : i ≤ 1752) : Row i := by
  interval_cases i
  · exact ⟨-1, 20887, by norm_num⟩
  · exact ⟨-1, 20899, by norm_num⟩
  · exact ⟨1, 20887, by norm_num⟩
  · exact ⟨0, 20929, by norm_num⟩
  · exact ⟨3, 20743, by norm_num⟩
  · exact ⟨-1, 20947, by norm_num⟩
  · exact ⟨-1, 20959, by norm_num⟩
  · exact ⟨1, 20947, by norm_num⟩
  · exact ⟨1, 20959, by norm_num⟩
  · exact ⟨0, 21001, by norm_num⟩
  · exact ⟨0, 21013, by norm_num⟩
  · exact ⟨-1, 21019, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1753 (i : ℕ) (lo : 1753 ≤ i) (hi : i ≤ 1764) : Row i := by
  interval_cases i
  · exact ⟨-1, 21031, by norm_num⟩
  · exact ⟨1, 21019, by norm_num⟩
  · exact ⟨0, 21061, by norm_num⟩
  · exact ⟨-1, 21067, by norm_num⟩
  · exact ⟨3, 20887, by norm_num⟩
  · exact ⟨1, 21067, by norm_num⟩
  · exact ⟨2, 21013, by norm_num⟩
  · exact ⟨0, 21121, by norm_num⟩
  · exact ⟨-5, 20743, by norm_num⟩
  · exact ⟨-1, 21139, by norm_num⟩
  · exact ⟨0, 21157, by norm_num⟩
  · exact ⟨0, 21169, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1765 (i : ℕ) (lo : 1765 ≤ i) (hi : i ≤ 1776) : Row i := by
  interval_cases i
  · exact ⟨3, 20983, by norm_num⟩
  · exact ⟨0, 21193, by norm_num⟩
  · exact ⟨-2, 21157, by norm_num⟩
  · exact ⟨1, 21187, by norm_num⟩
  · exact ⟨3, 21031, by norm_num⟩
  · exact ⟨1, 21211, by norm_num⟩
  · exact ⟨-1, 21247, by norm_num⟩
  · exact ⟨2, 21169, by norm_num⟩
  · exact ⟨0, 21277, by norm_num⟩
  · exact ⟨-1, 21283, by norm_num⟩
  · exact ⟨-4, 21061, by norm_num⟩
  · exact ⟨0, 21313, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1777 (i : ℕ) (lo : 1777 ≤ i) (hi : i ≤ 1788) : Row i := by
  interval_cases i
  · exact ⟨-1, 21319, by norm_num⟩
  · exact ⟨3, 21139, by norm_num⟩
  · exact ⟨1, 21319, by norm_num⟩
  · exact ⟨-2, 21313, by norm_num⟩
  · exact ⟨2, 21277, by norm_num⟩
  · exact ⟨-1, 21379, by norm_num⟩
  · exact ⟨0, 21397, by norm_num⟩
  · exact ⟨1, 21379, by norm_num⟩
  · exact ⟨1, 21391, by norm_num⟩
  · exact ⟨0, 21433, by norm_num⟩
  · exact ⟨-2, 21397, by norm_num⟩
  · exact ⟨4, 21121, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1789 (i : ℕ) (lo : 1789 ≤ i) (hi : i ≤ 1800) : Row i := by
  interval_cases i
  · exact ⟨5, 20959, by norm_num⟩
  · exact ⟨0, 21481, by norm_num⟩
  · exact ⟨0, 21493, by norm_num⟩
  · exact ⟨-1, 21499, by norm_num⟩
  · exact ⟨0, 21517, by norm_num⟩
  · exact ⟨0, 21529, by norm_num⟩
  · exact ⟨-2, 21493, by norm_num⟩
  · exact ⟨1, 21523, by norm_num⟩
  · exact ⟨-1, 21559, by norm_num⟩
  · exact ⟨0, 21577, by norm_num⟩
  · exact ⟨0, 21589, by norm_num⟩
  · exact ⟨0, 21601, by norm_num⟩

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

theorem OMA.solution : OMA.R_mse_2751545_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro k hl hu _
  exact allCases k (by omega) hu
