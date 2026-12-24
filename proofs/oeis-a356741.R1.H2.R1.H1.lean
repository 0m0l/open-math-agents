import OMAReductions.R_oeis_a356741_R1_H2_R1

-- The three primorials needed once the smaller ones are excluded.
private theorem pr7 : primorial 7 = 210 := by decide +kernel
private theorem pr11 : primorial 11 = 2310 := by decide +kernel
private theorem pr13 : primorial 13 = 30030 := by decide +kernel

private abbrev Row (i : ℕ) : Prop :=
  let q := 2*i+1
  q.Prime → ¬ (q+2).Prime → ¬ (q+6).Prime → ¬ (q+30).Prime →
    ∃ p : ℕ, p.Prime ∧ (q + primorial p).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases500 (i : ℕ) (lo : 500 ≤ i) (hi : i ≤ 509) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h (by norm_num)).elim

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases510 (i : ℕ) (lo : 510 ≤ i) (hi : i ≤ 519) : Row i := by
  interval_cases i
  · exact fun _ _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ _ h => (h (by norm_num)).elim

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases520 (i : ℕ) (lo : 520 ≤ i) (hi : i ≤ 529) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun _ _ _ _ => ⟨11, by norm_num, by rw [pr11]; norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases530 (i : ℕ) (lo : 530 ≤ i) (hi : i ≤ 539) : Row i := by
  interval_cases i
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ _ _ => ⟨7, by norm_num, by rw [pr7]; norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases540 (i : ℕ) (lo : 540 ≤ i) (hi : i ≤ 549) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun _ _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases550 (i : ℕ) (lo : 550 ≤ i) (hi : i ≤ 559) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ _ _ => ⟨7, by norm_num, by rw [pr7]; norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases560 (i : ℕ) (lo : 560 ≤ i) (hi : i ≤ 569) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ _ _ => ⟨13, by norm_num, by rw [pr13]; norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases570 (i : ℕ) (lo : 570 ≤ i) (hi : i ≤ 579) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun _ _ _ _ => ⟨11, by norm_num, by rw [pr11]; norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases580 (i : ℕ) (lo : 580 ≤ i) (hi : i ≤ 589) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases590 (i : ℕ) (lo : 590 ≤ i) (hi : i ≤ 599) : Row i := by
  interval_cases i
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases600 (i : ℕ) (lo : 600 ≤ i) (hi : i ≤ 609) : Row i := by
  interval_cases i
  · exact fun _ _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ _ _ => ⟨7, by norm_num, by rw [pr7]; norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases610 (i : ℕ) (lo : 610 ≤ i) (hi : i ≤ 619) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ _ _ => ⟨7, by norm_num, by rw [pr7]; norm_num⟩
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases620 (i : ℕ) (lo : 620 ≤ i) (hi : i ≤ 629) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ _ h => (h (by norm_num)).elim

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases630 (i : ℕ) (lo : 630 ≤ i) (hi : i ≤ 639) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun _ _ _ _ => ⟨7, by norm_num, by rw [pr7]; norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases640 (i : ℕ) (lo : 640 ≤ i) (hi : i ≤ 649) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ h => (h (by norm_num)).elim
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ _ h => (h (by norm_num)).elim
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 500 ≤ i) (hi : i ≤ 649) : Row i := by
  by_cases hb500 : i ≤ 509
  · exact cases500 i (by omega) hb500
  by_cases hb510 : i ≤ 519
  · exact cases510 i (by omega) hb510
  by_cases hb520 : i ≤ 529
  · exact cases520 i (by omega) hb520
  by_cases hb530 : i ≤ 539
  · exact cases530 i (by omega) hb530
  by_cases hb540 : i ≤ 549
  · exact cases540 i (by omega) hb540
  by_cases hb550 : i ≤ 559
  · exact cases550 i (by omega) hb550
  by_cases hb560 : i ≤ 569
  · exact cases560 i (by omega) hb560
  by_cases hb570 : i ≤ 579
  · exact cases570 i (by omega) hb570
  by_cases hb580 : i ≤ 589
  · exact cases580 i (by omega) hb580
  by_cases hb590 : i ≤ 599
  · exact cases590 i (by omega) hb590
  by_cases hb600 : i ≤ 609
  · exact cases600 i (by omega) hb600
  by_cases hb610 : i ≤ 619
  · exact cases610 i (by omega) hb610
  by_cases hb620 : i ≤ 629
  · exact cases620 i (by omega) hb620
  by_cases hb630 : i ≤ 639
  · exact cases630 i (by omega) hb630
  exact cases640 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a356741_R1_H2_R1.H1 := by
  intro q hl hu hp hne
  obtain ⟨i,hi⟩ := hp.odd_of_ne_two hne
  subst q
  exact allCases i (by omega) (by omega) hp
