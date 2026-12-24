import OMAReductions.R_oeis_a067126_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Only odd prime inputs occur. Each admissible row gives a prime in the open interval.
private abbrev Row (i : ℕ) : Prop :=
  let p := 2 * i + 1
  p.Prime → ∃ q : ℕ, q.Prime ∧ p * (p - 1) + 1 < q ∧ q < p ^ 2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases575 (i : ℕ) (lo : 575 ≤ i) (hi : i ≤ 589) : Row i := by
  interval_cases i
  · exact fun _ => ⟨1323659, by norm_num⟩
  · exact fun _ => ⟨1328269, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1351417, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1370077, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases590 (i : ℕ) (lo : 590 ≤ i) (hi : i ≤ 604) : Row i := by
  interval_cases i
  · exact fun _ => ⟨1393589, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1407793, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1422061, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1441217, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases605 (i : ℕ) (lo : 605 ≤ i) (hi : i ≤ 619) : Row i := by
  interval_cases i
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1470173, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1479883, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1494509, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1509229, by norm_num⟩
  · exact fun _ => ⟨1514147, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1528937, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases620 (i : ℕ) (lo : 620 ≤ i) (hi : i ≤ 634) : Row i := by
  interval_cases i
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1558757, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1583833, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases635 (i : ℕ) (lo : 635 ≤ i) (hi : i ≤ 649) : Row i := by
  interval_cases i
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1629457, by norm_num⟩
  · exact fun _ => ⟨1634569, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1644817, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1660247, by norm_num⟩
  · exact fun _ => ⟨1665421, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1680919, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases650 (i : ℕ) (lo : 650 ≤ i) (hi : i ≤ 664) : Row i := by
  interval_cases i
  · exact fun _ => ⟨1691303, by norm_num⟩
  · exact fun _ => ⟨1696511, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1706951, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1738459, by norm_num⟩
  · exact fun _ => ⟨1743727, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1759607, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases665 (i : ℕ) (lo : 665 ≤ i) (hi : i ≤ 679) : Row i := by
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
private theorem cases680 (i : ℕ) (lo : 680 ≤ i) (hi : i ≤ 694) : Row i := by
  interval_cases i
  · exact fun _ => ⟨1850969, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1867337, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1883759, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1905791, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases695 (i : ℕ) (lo : 695 ≤ i) (hi : i ≤ 709) : Row i := by
  interval_cases i
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1955809, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨1983881, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases710 (i : ℕ) (lo : 710 ≤ i) (hi : i ≤ 724) : Row i := by
  interval_cases i
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨2023529, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨2034913, by norm_num⟩
  · exact fun _ => ⟨2040641, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨2052059, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨2069329, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun hp => absurd hp (by norm_num)
  · exact fun _ => ⟨2092369, by norm_num⟩
  · exact fun hp => absurd hp (by norm_num)

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 575 ≤ i) (hi : i ≤ 724) : Row i := by
  by_cases hb575 : i ≤ 589
  · exact cases575 i (by omega) hb575
  by_cases hb590 : i ≤ 604
  · exact cases590 i (by omega) hb590
  by_cases hb605 : i ≤ 619
  · exact cases605 i (by omega) hb605
  by_cases hb620 : i ≤ 634
  · exact cases620 i (by omega) hb620
  by_cases hb635 : i ≤ 649
  · exact cases635 i (by omega) hb635
  by_cases hb650 : i ≤ 664
  · exact cases650 i (by omega) hb650
  by_cases hb665 : i ≤ 679
  · exact cases665 i (by omega) hb665
  by_cases hb680 : i ≤ 694
  · exact cases680 i (by omega) hb680
  by_cases hb695 : i ≤ 709
  · exact cases695 i (by omega) hb695
  exact cases710 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a067126_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hhi hp _
  obtain ⟨i, rfl⟩ := hp.odd_of_ne_two (by omega)
  exact allCases i (by omega) (by omega) hp
