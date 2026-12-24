import OMAReductions.R_oeis_a037020_R1_H2_R1_H2_R1_H2_R1

-- Index the even targets by their half and take unequal summands.
private abbrev Row (i : ℕ) : Prop :=
  ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 2 * i = q + r

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases651 (i : ℕ) (lo : 651 ≤ i) (hi : i ≤ 665) : Row i := by
  interval_cases i
  · exact ⟨5, 1297, by norm_num⟩
  · exact ⟨3, 1301, by norm_num⟩
  · exact ⟨3, 1303, by norm_num⟩
  · exact ⟨5, 1303, by norm_num⟩
  · exact ⟨3, 1307, by norm_num⟩
  · exact ⟨5, 1307, by norm_num⟩
  · exact ⟨7, 1307, by norm_num⟩
  · exact ⟨13, 1303, by norm_num⟩
  · exact ⟨11, 1307, by norm_num⟩
  · exact ⟨13, 1307, by norm_num⟩
  · exact ⟨3, 1319, by norm_num⟩
  · exact ⟨3, 1321, by norm_num⟩
  · exact ⟨5, 1321, by norm_num⟩
  · exact ⟨7, 1321, by norm_num⟩
  · exact ⟨3, 1327, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases666 (i : ℕ) (lo : 666 ≤ i) (hi : i ≤ 680) : Row i := by
  interval_cases i
  · exact ⟨5, 1327, by norm_num⟩
  · exact ⟨7, 1327, by norm_num⟩
  · exact ⟨17, 1319, by norm_num⟩
  · exact ⟨11, 1327, by norm_num⟩
  · exact ⟨13, 1327, by norm_num⟩
  · exact ⟨23, 1319, by norm_num⟩
  · exact ⟨17, 1327, by norm_num⟩
  · exact ⟨19, 1327, by norm_num⟩
  · exact ⟨29, 1319, by norm_num⟩
  · exact ⟨23, 1327, by norm_num⟩
  · exact ⟨31, 1321, by norm_num⟩
  · exact ⟨47, 1307, by norm_num⟩
  · exact ⟨29, 1327, by norm_num⟩
  · exact ⟨31, 1327, by norm_num⟩
  · exact ⟨41, 1319, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases681 (i : ℕ) (lo : 681 ≤ i) (hi : i ≤ 695) : Row i := by
  interval_cases i
  · exact ⟨41, 1321, by norm_num⟩
  · exact ⟨3, 1361, by norm_num⟩
  · exact ⟨5, 1361, by norm_num⟩
  · exact ⟨7, 1361, by norm_num⟩
  · exact ⟨3, 1367, by norm_num⟩
  · exact ⟨5, 1367, by norm_num⟩
  · exact ⟨7, 1367, by norm_num⟩
  · exact ⟨3, 1373, by norm_num⟩
  · exact ⟨5, 1373, by norm_num⟩
  · exact ⟨7, 1373, by norm_num⟩
  · exact ⟨61, 1321, by norm_num⟩
  · exact ⟨3, 1381, by norm_num⟩
  · exact ⟨5, 1381, by norm_num⟩
  · exact ⟨7, 1381, by norm_num⟩
  · exact ⟨17, 1373, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases696 (i : ℕ) (lo : 696 ≤ i) (hi : i ≤ 710) : Row i := by
  interval_cases i
  · exact ⟨11, 1381, by norm_num⟩
  · exact ⟨13, 1381, by norm_num⟩
  · exact ⟨23, 1373, by norm_num⟩
  · exact ⟨17, 1381, by norm_num⟩
  · exact ⟨19, 1381, by norm_num⟩
  · exact ⟨3, 1399, by norm_num⟩
  · exact ⟨5, 1399, by norm_num⟩
  · exact ⟨7, 1399, by norm_num⟩
  · exact ⟨41, 1367, by norm_num⟩
  · exact ⟨11, 1399, by norm_num⟩
  · exact ⟨3, 1409, by norm_num⟩
  · exact ⟨5, 1409, by norm_num⟩
  · exact ⟨7, 1409, by norm_num⟩
  · exact ⟨19, 1399, by norm_num⟩
  · exact ⟨11, 1409, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases711 (i : ℕ) (lo : 711 ≤ i) (hi : i ≤ 725) : Row i := by
  interval_cases i
  · exact ⟨13, 1409, by norm_num⟩
  · exact ⟨43, 1381, by norm_num⟩
  · exact ⟨3, 1423, by norm_num⟩
  · exact ⟨5, 1423, by norm_num⟩
  · exact ⟨3, 1427, by norm_num⟩
  · exact ⟨3, 1429, by norm_num⟩
  · exact ⟨5, 1429, by norm_num⟩
  · exact ⟨3, 1433, by norm_num⟩
  · exact ⟨5, 1433, by norm_num⟩
  · exact ⟨7, 1433, by norm_num⟩
  · exact ⟨3, 1439, by norm_num⟩
  · exact ⟨5, 1439, by norm_num⟩
  · exact ⟨7, 1439, by norm_num⟩
  · exact ⟨19, 1429, by norm_num⟩
  · exact ⟨3, 1447, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases726 (i : ℕ) (lo : 726 ≤ i) (hi : i ≤ 740) : Row i := by
  interval_cases i
  · exact ⟨5, 1447, by norm_num⟩
  · exact ⟨3, 1451, by norm_num⟩
  · exact ⟨3, 1453, by norm_num⟩
  · exact ⟨5, 1453, by norm_num⟩
  · exact ⟨7, 1453, by norm_num⟩
  · exact ⟨3, 1459, by norm_num⟩
  · exact ⟨5, 1459, by norm_num⟩
  · exact ⟨7, 1459, by norm_num⟩
  · exact ⟨17, 1451, by norm_num⟩
  · exact ⟨11, 1459, by norm_num⟩
  · exact ⟨13, 1459, by norm_num⟩
  · exact ⟨3, 1471, by norm_num⟩
  · exact ⟨5, 1471, by norm_num⟩
  · exact ⟨7, 1471, by norm_num⟩
  · exact ⟨29, 1451, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases741 (i : ℕ) (lo : 741 ≤ i) (hi : i ≤ 755) : Row i := by
  interval_cases i
  · exact ⟨11, 1471, by norm_num⟩
  · exact ⟨3, 1481, by norm_num⟩
  · exact ⟨3, 1483, by norm_num⟩
  · exact ⟨5, 1483, by norm_num⟩
  · exact ⟨3, 1487, by norm_num⟩
  · exact ⟨3, 1489, by norm_num⟩
  · exact ⟨5, 1489, by norm_num⟩
  · exact ⟨3, 1493, by norm_num⟩
  · exact ⟨5, 1493, by norm_num⟩
  · exact ⟨7, 1493, by norm_num⟩
  · exact ⟨3, 1499, by norm_num⟩
  · exact ⟨5, 1499, by norm_num⟩
  · exact ⟨7, 1499, by norm_num⟩
  · exact ⟨19, 1489, by norm_num⟩
  · exact ⟨11, 1499, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases756 (i : ℕ) (lo : 756 ≤ i) (hi : i ≤ 770) : Row i := by
  interval_cases i
  · exact ⟨13, 1499, by norm_num⟩
  · exact ⟨3, 1511, by norm_num⟩
  · exact ⟨5, 1511, by norm_num⟩
  · exact ⟨7, 1511, by norm_num⟩
  · exact ⟨31, 1489, by norm_num⟩
  · exact ⟨11, 1511, by norm_num⟩
  · exact ⟨13, 1511, by norm_num⟩
  · exact ⟨3, 1523, by norm_num⟩
  · exact ⟨5, 1523, by norm_num⟩
  · exact ⟨7, 1523, by norm_num⟩
  · exact ⟨43, 1489, by norm_num⟩
  · exact ⟨3, 1531, by norm_num⟩
  · exact ⟨5, 1531, by norm_num⟩
  · exact ⟨7, 1531, by norm_num⟩
  · exact ⟨17, 1523, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases771 (i : ℕ) (lo : 771 ≤ i) (hi : i ≤ 785) : Row i := by
  interval_cases i
  · exact ⟨11, 1531, by norm_num⟩
  · exact ⟨13, 1531, by norm_num⟩
  · exact ⟨3, 1543, by norm_num⟩
  · exact ⟨5, 1543, by norm_num⟩
  · exact ⟨7, 1543, by norm_num⟩
  · exact ⟨3, 1549, by norm_num⟩
  · exact ⟨5, 1549, by norm_num⟩
  · exact ⟨3, 1553, by norm_num⟩
  · exact ⟨5, 1553, by norm_num⟩
  · exact ⟨7, 1553, by norm_num⟩
  · exact ⟨3, 1559, by norm_num⟩
  · exact ⟨5, 1559, by norm_num⟩
  · exact ⟨7, 1559, by norm_num⟩
  · exact ⟨19, 1549, by norm_num⟩
  · exact ⟨3, 1567, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases786 (i : ℕ) (lo : 786 ≤ i) (hi : i ≤ 800) : Row i := by
  interval_cases i
  · exact ⟨5, 1567, by norm_num⟩
  · exact ⟨3, 1571, by norm_num⟩
  · exact ⟨5, 1571, by norm_num⟩
  · exact ⟨7, 1571, by norm_num⟩
  · exact ⟨13, 1567, by norm_num⟩
  · exact ⟨3, 1579, by norm_num⟩
  · exact ⟨5, 1579, by norm_num⟩
  · exact ⟨3, 1583, by norm_num⟩
  · exact ⟨5, 1583, by norm_num⟩
  · exact ⟨7, 1583, by norm_num⟩
  · exact ⟨13, 1579, by norm_num⟩
  · exact ⟨11, 1583, by norm_num⟩
  · exact ⟨13, 1583, by norm_num⟩
  · exact ⟨19, 1579, by norm_num⟩
  · exact ⟨3, 1597, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 651 ≤ i) (hi : i ≤ 800) : Row i := by
  by_cases hb651 : i ≤ 665
  · exact cases651 i (by omega) hb651
  by_cases hb666 : i ≤ 680
  · exact cases666 i (by omega) hb666
  by_cases hb681 : i ≤ 695
  · exact cases681 i (by omega) hb681
  by_cases hb696 : i ≤ 710
  · exact cases696 i (by omega) hb696
  by_cases hb711 : i ≤ 725
  · exact cases711 i (by omega) hb711
  by_cases hb726 : i ≤ 740
  · exact cases726 i (by omega) hb726
  by_cases hb741 : i ≤ 755
  · exact cases741 i (by omega) hb741
  by_cases hb756 : i ≤ 770
  · exact cases756 i (by omega) hb756
  by_cases hb771 : i ≤ 785
  · exact cases771 i (by omega) hb771
  exact cases786 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a037020_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi h
  obtain ⟨i, rfl⟩ := h
  rw [← two_mul]
  exact allCases i (by omega) (by omega)
