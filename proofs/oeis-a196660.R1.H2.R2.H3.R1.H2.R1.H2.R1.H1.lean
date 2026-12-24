import OMAReductions.R_oeis_a196660_R1_H2_R2_H3_R1_H2_R1_H2_R1

-- The number n − 1 must be odd, so n = 2i. Both primes are −1 modulo n.
private abbrev Row (i : ℕ) : Prop :=
  let n := 2 * i
  (n - 1).Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n ∣ p + 1 ∧ n ∣ q + 1 ∧ p < q ∧ q < n * n

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases651 (i : ℕ) (lo : 651 ≤ i) (hi : i ≤ 665) : Row i := by
  interval_cases i
  · exact fun _ => ⟨1301, 11717, by norm_num⟩
  · exact fun _ => ⟨1303, 3911, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1307, 3923, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1319, 5279, by norm_num⟩
  · exact fun _ => ⟨1321, 11897, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1327, 19919, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases666 (i : ℕ) (lo : 666 ≤ i) (hi : i ≤ 680) : Row i := by
  interval_cases i
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases681 (i : ℕ) (lo : 681 ≤ i) (hi : i ≤ 695) : Row i := by
  interval_cases i
  · exact fun _ => ⟨1361, 8171, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1367, 5471, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1373, 6869, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1381, 5527, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases696 (i : ℕ) (lo : 696 ≤ i) (hi : i ≤ 710) : Row i := by
  interval_cases i
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1399, 13999, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1409, 2819, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases711 (i : ℕ) (lo : 711 ≤ i) (hi : i ≤ 725) : Row i := by
  interval_cases i
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1423, 4271, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1427, 4283, by norm_num⟩
  · exact fun _ => ⟨1429, 4289, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1433, 10037, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1439, 2879, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1447, 5791, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases726 (i : ℕ) (lo : 726 ≤ i) (hi : i ≤ 740) : Row i := by
  interval_cases i
  · exact fun _ => ⟨1451, 2903, by norm_num⟩
  · exact fun _ => ⟨1453, 10177, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1459, 5839, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1471, 8831, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases741 (i : ℕ) (lo : 741 ≤ i) (hi : i ≤ 755) : Row i := by
  interval_cases i
  · exact fun _ => ⟨1481, 2963, by norm_num⟩
  · exact fun _ => ⟨1483, 4451, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1487, 4463, by norm_num⟩
  · exact fun _ => ⟨1489, 10429, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1493, 4481, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1499, 2999, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases756 (i : ℕ) (lo : 756 ≤ i) (hi : i ≤ 770) : Row i := by
  interval_cases i
  · exact fun _ => ⟨1511, 3023, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1523, 10667, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1531, 10723, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases771 (i : ℕ) (lo : 771 ≤ i) (hi : i ≤ 785) : Row i := by
  interval_cases i
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1543, 15439, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1549, 4649, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1553, 9323, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1559, 3119, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1567, 4703, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases786 (i : ℕ) (lo : 786 ≤ i) (hi : i ≤ 800) : Row i := by
  interval_cases i
  · exact fun _ => ⟨1571, 6287, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1579, 9479, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1583, 3167, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1597, 4793, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)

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

theorem OMA.solution : OMA.R_oeis_a196660_R1_H2_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hp
  obtain ⟨j, hj⟩ := hp.odd_of_ne_two (by omega)
  have he : n = 2 * (j + 1) := by omega
  rw [he] at hp ⊢
  exact allCases (j + 1) (by omega) (by omega) hp
