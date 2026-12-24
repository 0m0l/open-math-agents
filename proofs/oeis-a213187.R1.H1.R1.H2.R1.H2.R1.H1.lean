import OMAReductions.R_oeis_a213187_R1_H1_R1_H2_R1_H2_R1

-- Explicit witnesses for oeis-a213187.R1.H1.R1.H2.R1.H2.R1.H1.
private abbrev Row (i : ℕ) : Prop :=
  let n := i
  ∃ q : ℕ, n < q ∧ q.Prime ∧ (2 * (n + 1) - q).Prime ∧ (4 ∣ q + 1 → q < 2 * n - 1)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases455 (i : ℕ) (lo : 455 ≤ i) (hi : i ≤ 469) : Row i := by
  interval_cases i
  · exact ⟨463, by norm_num⟩
  · exact ⟨457, by norm_num⟩
  · exact ⟨467, by norm_num⟩
  · exact ⟨461, by norm_num⟩
  · exact ⟨463, by norm_num⟩
  · exact ⟨461, by norm_num⟩
  · exact ⟨463, by norm_num⟩
  · exact ⟨463, by norm_num⟩
  · exact ⟨467, by norm_num⟩
  · exact ⟨467, by norm_num⟩
  · exact ⟨499, by norm_num⟩
  · exact ⟨467, by norm_num⟩
  · exact ⟨479, by norm_num⟩
  · exact ⟨499, by norm_num⟩
  · exact ⟨479, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases470 (i : ℕ) (lo : 470 ≤ i) (hi : i ≤ 484) : Row i := by
  interval_cases i
  · exact ⟨479, by norm_num⟩
  · exact ⟨487, by norm_num⟩
  · exact ⟨479, by norm_num⟩
  · exact ⟨487, by norm_num⟩
  · exact ⟨487, by norm_num⟩
  · exact ⟨491, by norm_num⟩
  · exact ⟨487, by norm_num⟩
  · exact ⟨499, by norm_num⟩
  · exact ⟨479, by norm_num⟩
  · exact ⟨499, by norm_num⟩
  · exact ⟨499, by norm_num⟩
  · exact ⟨503, by norm_num⟩
  · exact ⟨487, by norm_num⟩
  · exact ⟨547, by norm_num⟩
  · exact ⟨491, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases485 (i : ℕ) (lo : 485 ≤ i) (hi : i ≤ 499) : Row i := by
  interval_cases i
  · exact ⟨509, by norm_num⟩
  · exact ⟨487, by norm_num⟩
  · exact ⟨509, by norm_num⟩
  · exact ⟨491, by norm_num⟩
  · exact ⟨523, by norm_num⟩
  · exact ⟨491, by norm_num⟩
  · exact ⟨521, by norm_num⟩
  · exact ⟨499, by norm_num⟩
  · exact ⟨509, by norm_num⟩
  · exact ⟨499, by norm_num⟩
  · exact ⟨571, by norm_num⟩
  · exact ⟨503, by norm_num⟩
  · exact ⟨509, by norm_num⟩
  · exact ⟨499, by norm_num⟩
  · exact ⟨509, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500 (i : ℕ) (lo : 500 ≤ i) (hi : i ≤ 514) : Row i := by
  interval_cases i
  · exact ⟨503, by norm_num⟩
  · exact ⟨541, by norm_num⟩
  · exact ⟨503, by norm_num⟩
  · exact ⟨509, by norm_num⟩
  · exact ⟨523, by norm_num⟩
  · exact ⟨509, by norm_num⟩
  · exact ⟨523, by norm_num⟩
  · exact ⟨577, by norm_num⟩
  · exact ⟨509, by norm_num⟩
  · exact ⟨521, by norm_num⟩
  · exact ⟨523, by norm_num⟩
  · exact ⟨521, by norm_num⟩
  · exact ⟨523, by norm_num⟩
  · exact ⟨541, by norm_num⟩
  · exact ⟨521, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases515 (i : ℕ) (lo : 515 ≤ i) (hi : i ≤ 529) : Row i := by
  interval_cases i
  · exact ⟨523, by norm_num⟩
  · exact ⟨547, by norm_num⟩
  · exact ⟨557, by norm_num⟩
  · exact ⟨547, by norm_num⟩
  · exact ⟨541, by norm_num⟩
  · exact ⟨521, by norm_num⟩
  · exact ⟨523, by norm_num⟩
  · exact ⟨523, by norm_num⟩
  · exact ⟨557, by norm_num⟩
  · exact ⟨541, by norm_num⟩
  · exact ⟨613, by norm_num⟩
  · exact ⟨563, by norm_num⟩
  · exact ⟨547, by norm_num⟩
  · exact ⟨571, by norm_num⟩
  · exact ⟨557, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases530 (i : ℕ) (lo : 530 ≤ i) (hi : i ≤ 544) : Row i := by
  interval_cases i
  · exact ⟨541, by norm_num⟩
  · exact ⟨541, by norm_num⟩
  · exact ⟨557, by norm_num⟩
  · exact ⟨547, by norm_num⟩
  · exact ⟨547, by norm_num⟩
  · exact ⟨563, by norm_num⟩
  · exact ⟨571, by norm_num⟩
  · exact ⟨577, by norm_num⟩
  · exact ⟨557, by norm_num⟩
  · exact ⟨557, by norm_num⟩
  · exact ⟨541, by norm_num⟩
  · exact ⟨563, by norm_num⟩
  · exact ⟨563, by norm_num⟩
  · exact ⟨547, by norm_num⟩
  · exact ⟨569, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases545 (i : ℕ) (lo : 545 ≤ i) (hi : i ≤ 559) : Row i := by
  interval_cases i
  · exact ⟨569, by norm_num⟩
  · exact ⟨547, by norm_num⟩
  · exact ⟨587, by norm_num⟩
  · exact ⟨557, by norm_num⟩
  · exact ⟨577, by norm_num⟩
  · exact ⟨593, by norm_num⟩
  · exact ⟨557, by norm_num⟩
  · exact ⟨607, by norm_num⟩
  · exact ⟨587, by norm_num⟩
  · exact ⟨563, by norm_num⟩
  · exact ⟨571, by norm_num⟩
  · exact ⟨557, by norm_num⟩
  · exact ⟨569, by norm_num⟩
  · exact ⟨571, by norm_num⟩
  · exact ⟨563, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases560 (i : ℕ) (lo : 560 ≤ i) (hi : i ≤ 574) : Row i := by
  interval_cases i
  · exact ⟨599, by norm_num⟩
  · exact ⟨577, by norm_num⟩
  · exact ⟨563, by norm_num⟩
  · exact ⟨571, by norm_num⟩
  · exact ⟨607, by norm_num⟩
  · exact ⟨569, by norm_num⟩
  · exact ⟨571, by norm_num⟩
  · exact ⟨613, by norm_num⟩
  · exact ⟨569, by norm_num⟩
  · exact ⟨571, by norm_num⟩
  · exact ⟨571, by norm_num⟩
  · exact ⟨587, by norm_num⟩
  · exact ⟨577, by norm_num⟩
  · exact ⟨577, by norm_num⟩
  · exact ⟨587, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases575 (i : ℕ) (lo : 575 ≤ i) (hi : i ≤ 589) : Row i := by
  interval_cases i
  · exact ⟨631, by norm_num⟩
  · exact ⟨577, by norm_num⟩
  · exact ⟨587, by norm_num⟩
  · exact ⟨587, by norm_num⟩
  · exact ⟨613, by norm_num⟩
  · exact ⟨593, by norm_num⟩
  · exact ⟨587, by norm_num⟩
  · exact ⟨619, by norm_num⟩
  · exact ⟨599, by norm_num⟩
  · exact ⟨593, by norm_num⟩
  · exact ⟨601, by norm_num⟩
  · exact ⟨587, by norm_num⟩
  · exact ⟨599, by norm_num⟩
  · exact ⟨601, by norm_num⟩
  · exact ⟨593, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases590 (i : ℕ) (lo : 590 ≤ i) (hi : i ≤ 604) : Row i := by
  interval_cases i
  · exact ⟨613, by norm_num⟩
  · exact ⟨607, by norm_num⟩
  · exact ⟨593, by norm_num⟩
  · exact ⟨601, by norm_num⟩
  · exact ⟨613, by norm_num⟩
  · exact ⟨599, by norm_num⟩
  · exact ⟨601, by norm_num⟩
  · exact ⟨619, by norm_num⟩
  · exact ⟨599, by norm_num⟩
  · exact ⟨601, by norm_num⟩
  · exact ⟨601, by norm_num⟩
  · exact ⟨617, by norm_num⟩
  · exact ⟨607, by norm_num⟩
  · exact ⟨607, by norm_num⟩
  · exact ⟨617, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases605 (i : ℕ) (lo : 605 ≤ i) (hi : i ≤ 619) : Row i := by
  interval_cases i
  · exact ⟨613, by norm_num⟩
  · exact ⟨607, by norm_num⟩
  · exact ⟨617, by norm_num⟩
  · exact ⟨617, by norm_num⟩
  · exact ⟨613, by norm_num⟩
  · exact ⟨653, by norm_num⟩
  · exact ⟨617, by norm_num⟩
  · exact ⟨613, by norm_num⟩
  · exact ⟨641, by norm_num⟩
  · exact ⟨617, by norm_num⟩
  · exact ⟨619, by norm_num⟩
  · exact ⟨617, by norm_num⟩
  · exact ⟨619, by norm_num⟩
  · exact ⟨619, by norm_num⟩
  · exact ⟨641, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases620 (i : ℕ) (lo : 620 ≤ i) (hi : i ≤ 634) : Row i := by
  interval_cases i
  · exact ⟨641, by norm_num⟩
  · exact ⟨631, by norm_num⟩
  · exact ⟨647, by norm_num⟩
  · exact ⟨631, by norm_num⟩
  · exact ⟨631, by norm_num⟩
  · exact ⟨653, by norm_num⟩
  · exact ⟨641, by norm_num⟩
  · exact ⟨643, by norm_num⟩
  · exact ⟨641, by norm_num⟩
  · exact ⟨641, by norm_num⟩
  · exact ⟨631, by norm_num⟩
  · exact ⟨647, by norm_num⟩
  · exact ⟨647, by norm_num⟩
  · exact ⟨661, by norm_num⟩
  · exact ⟨653, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases635 (i : ℕ) (lo : 635 ≤ i) (hi : i ≤ 649) : Row i := by
  interval_cases i
  · exact ⟨641, by norm_num⟩
  · exact ⟨643, by norm_num⟩
  · exact ⟨659, by norm_num⟩
  · exact ⟨647, by norm_num⟩
  · exact ⟨661, by norm_num⟩
  · exact ⟨641, by norm_num⟩
  · exact ⟨643, by norm_num⟩
  · exact ⟨643, by norm_num⟩
  · exact ⟨647, by norm_num⟩
  · exact ⟨647, by norm_num⟩
  · exact ⟨661, by norm_num⟩
  · exact ⟨647, by norm_num⟩
  · exact ⟨653, by norm_num⟩
  · exact ⟨691, by norm_num⟩
  · exact ⟨653, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases650 (i : ℕ) (lo : 650 ≤ i) (hi : i ≤ 664) : Row i := by
  interval_cases i
  · exact ⟨659, by norm_num⟩
  · exact ⟨661, by norm_num⟩
  · exact ⟨653, by norm_num⟩
  · exact ⟨661, by norm_num⟩
  · exact ⟨691, by norm_num⟩
  · exact ⟨659, by norm_num⟩
  · exact ⟨661, by norm_num⟩
  · exact ⟨673, by norm_num⟩
  · exact ⟨659, by norm_num⟩
  · exact ⟨661, by norm_num⟩
  · exact ⟨661, by norm_num⟩
  · exact ⟨677, by norm_num⟩
  · exact ⟨673, by norm_num⟩
  · exact ⟨709, by norm_num⟩
  · exact ⟨677, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases665 (i : ℕ) (lo : 665 ≤ i) (hi : i ≤ 679) : Row i := by
  interval_cases i
  · exact ⟨673, by norm_num⟩
  · exact ⟨673, by norm_num⟩
  · exact ⟨677, by norm_num⟩
  · exact ⟨677, by norm_num⟩
  · exact ⟨709, by norm_num⟩
  · exact ⟨683, by norm_num⟩
  · exact ⟨683, by norm_num⟩
  · exact ⟨673, by norm_num⟩
  · exact ⟨701, by norm_num⟩
  · exact ⟨677, by norm_num⟩
  · exact ⟨691, by norm_num⟩
  · exact ⟨677, by norm_num⟩
  · exact ⟨683, by norm_num⟩
  · exact ⟨727, by norm_num⟩
  · exact ⟨683, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases680 (i : ℕ) (lo : 680 ≤ i) (hi : i ≤ 694) : Row i := by
  interval_cases i
  · exact ⟨701, by norm_num⟩
  · exact ⟨691, by norm_num⟩
  · exact ⟨683, by norm_num⟩
  · exact ⟨691, by norm_num⟩
  · exact ⟨709, by norm_num⟩
  · exact ⟨719, by norm_num⟩
  · exact ⟨691, by norm_num⟩
  · exact ⟨733, by norm_num⟩
  · exact ⟨701, by norm_num⟩
  · exact ⟨719, by norm_num⟩
  · exact ⟨691, by norm_num⟩
  · exact ⟨701, by norm_num⟩
  · exact ⟨709, by norm_num⟩
  · exact ⟨727, by norm_num⟩
  · exact ⟨743, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases695 (i : ℕ) (lo : 695 ≤ i) (hi : i ≤ 709) : Row i := by
  interval_cases i
  · exact ⟨701, by norm_num⟩
  · exact ⟨733, by norm_num⟩
  · exact ⟨719, by norm_num⟩
  · exact ⟨739, by norm_num⟩
  · exact ⟨709, by norm_num⟩
  · exact ⟨701, by norm_num⟩
  · exact ⟨727, by norm_num⟩
  · exact ⟨733, by norm_num⟩
  · exact ⟨761, by norm_num⟩
  · exact ⟨709, by norm_num⟩
  · exact ⟨739, by norm_num⟩
  · exact ⟨761, by norm_num⟩
  · exact ⟨733, by norm_num⟩
  · exact ⟨709, by norm_num⟩
  · exact ⟨719, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases710 (i : ℕ) (lo : 710 ≤ i) (hi : i ≤ 724) : Row i := by
  interval_cases i
  · exact ⟨739, by norm_num⟩
  · exact ⟨733, by norm_num⟩
  · exact ⟨743, by norm_num⟩
  · exact ⟨719, by norm_num⟩
  · exact ⟨739, by norm_num⟩
  · exact ⟨773, by norm_num⟩
  · exact ⟨733, by norm_num⟩
  · exact ⟨727, by norm_num⟩
  · exact ⟨719, by norm_num⟩
  · exact ⟨739, by norm_num⟩
  · exact ⟨733, by norm_num⟩
  · exact ⟨743, by norm_num⟩
  · exact ⟨727, by norm_num⟩
  · exact ⟨739, by norm_num⟩
  · exact ⟨773, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases725 (i : ℕ) (lo : 725 ≤ i) (hi : i ≤ 739) : Row i := by
  interval_cases i
  · exact ⟨733, by norm_num⟩
  · exact ⟨727, by norm_num⟩
  · exact ⟨773, by norm_num⟩
  · exact ⟨739, by norm_num⟩
  · exact ⟨733, by norm_num⟩
  · exact ⟨743, by norm_num⟩
  · exact ⟨773, by norm_num⟩
  · exact ⟨733, by norm_num⟩
  · exact ⟨809, by norm_num⟩
  · exact ⟨743, by norm_num⟩
  · exact ⟨739, by norm_num⟩
  · exact ⟨773, by norm_num⟩
  · exact ⟨743, by norm_num⟩
  · exact ⟨739, by norm_num⟩
  · exact ⟨761, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases740 (i : ℕ) (lo : 740 ≤ i) (hi : i ≤ 754) : Row i := by
  interval_cases i
  · exact ⟨743, by norm_num⟩
  · exact ⟨751, by norm_num⟩
  · exact ⟨743, by norm_num⟩
  · exact ⟨761, by norm_num⟩
  · exact ⟨751, by norm_num⟩
  · exact ⟨773, by norm_num⟩
  · exact ⟨751, by norm_num⟩
  · exact ⟨757, by norm_num⟩
  · exact ⟨797, by norm_num⟩
  · exact ⟨757, by norm_num⟩
  · exact ⟨751, by norm_num⟩
  · exact ⟨761, by norm_num⟩
  · exact ⟨773, by norm_num⟩
  · exact ⟨757, by norm_num⟩
  · exact ⟨809, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 455 ≤ i) (hi : i ≤ 754) : Row i := by
  by_cases hb455 : i ≤ 469
  · exact cases455 i (by omega) hb455
  by_cases hb470 : i ≤ 484
  · exact cases470 i (by omega) hb470
  by_cases hb485 : i ≤ 499
  · exact cases485 i (by omega) hb485
  by_cases hb500 : i ≤ 514
  · exact cases500 i (by omega) hb500
  by_cases hb515 : i ≤ 529
  · exact cases515 i (by omega) hb515
  by_cases hb530 : i ≤ 544
  · exact cases530 i (by omega) hb530
  by_cases hb545 : i ≤ 559
  · exact cases545 i (by omega) hb545
  by_cases hb560 : i ≤ 574
  · exact cases560 i (by omega) hb560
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
  by_cases hb710 : i ≤ 724
  · exact cases710 i (by omega) hb710
  by_cases hb725 : i ≤ 739
  · exact cases725 i (by omega) hb725
  exact cases740 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a213187_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu
  exact allCases n (by omega) hu
