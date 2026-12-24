import OMAReductions.R_oeis_a399669_R1_H2_R1_H1_R1_H2_R1

-- Choose odd primes with sum 2n + 2.
private abbrev Row (i : ℕ) : Prop :=
  let n := 3 * i + 1
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 < p ∧ 5 < q ∧ p + q = 2*n + 2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2717 (i : ℕ) (lo : 2717 ≤ i) (hi : i ≤ 2731) : Row i := by
  interval_cases i
  · exact ⟨5, 16301, by norm_num⟩
  · exact ⟨11, 16301, by norm_num⟩
  · exact ⟨17, 16301, by norm_num⟩
  · exact ⟨5, 16319, by norm_num⟩
  · exact ⟨11, 16319, by norm_num⟩
  · exact ⟨17, 16319, by norm_num⟩
  · exact ⟨23, 16319, by norm_num⟩
  · exact ⟨29, 16319, by norm_num⟩
  · exact ⟨5, 16349, by norm_num⟩
  · exact ⟨11, 16349, by norm_num⟩
  · exact ⟨5, 16361, by norm_num⟩
  · exact ⟨11, 16361, by norm_num⟩
  · exact ⟨17, 16361, by norm_num⟩
  · exact ⟨23, 16361, by norm_num⟩
  · exact ⟨29, 16361, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2732 (i : ℕ) (lo : 2732 ≤ i) (hi : i ≤ 2746) : Row i := by
  interval_cases i
  · exact ⟨47, 16349, by norm_num⟩
  · exact ⟨41, 16361, by norm_num⟩
  · exact ⟨47, 16361, by norm_num⟩
  · exact ⟨53, 16361, by norm_num⟩
  · exact ⟨59, 16361, by norm_num⟩
  · exact ⟨5, 16421, by norm_num⟩
  · exact ⟨5, 16427, by norm_num⟩
  · exact ⟨5, 16433, by norm_num⟩
  · exact ⟨11, 16433, by norm_num⟩
  · exact ⟨17, 16433, by norm_num⟩
  · exact ⟨5, 16451, by norm_num⟩
  · exact ⟨11, 16451, by norm_num⟩
  · exact ⟨17, 16451, by norm_num⟩
  · exact ⟨23, 16451, by norm_num⟩
  · exact ⟨29, 16451, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2747 (i : ℕ) (lo : 2747 ≤ i) (hi : i ≤ 2761) : Row i := by
  interval_cases i
  · exact ⟨5, 16481, by norm_num⟩
  · exact ⟨5, 16487, by norm_num⟩
  · exact ⟨5, 16493, by norm_num⟩
  · exact ⟨11, 16493, by norm_num⟩
  · exact ⟨17, 16493, by norm_num⟩
  · exact ⟨23, 16493, by norm_num⟩
  · exact ⟨29, 16493, by norm_num⟩
  · exact ⟨41, 16487, by norm_num⟩
  · exact ⟨5, 16529, by norm_num⟩
  · exact ⟨11, 16529, by norm_num⟩
  · exact ⟨17, 16529, by norm_num⟩
  · exact ⟨5, 16547, by norm_num⟩
  · exact ⟨5, 16553, by norm_num⟩
  · exact ⟨11, 16553, by norm_num⟩
  · exact ⟨17, 16553, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2762 (i : ℕ) (lo : 2762 ≤ i) (hi : i ≤ 2776) : Row i := by
  interval_cases i
  · exact ⟨23, 16553, by norm_num⟩
  · exact ⟨29, 16553, by norm_num⟩
  · exact ⟨41, 16547, by norm_num⟩
  · exact ⟨41, 16553, by norm_num⟩
  · exact ⟨47, 16553, by norm_num⟩
  · exact ⟨53, 16553, by norm_num⟩
  · exact ⟨5, 16607, by norm_num⟩
  · exact ⟨11, 16607, by norm_num⟩
  · exact ⟨5, 16619, by norm_num⟩
  · exact ⟨11, 16619, by norm_num⟩
  · exact ⟨5, 16631, by norm_num⟩
  · exact ⟨11, 16631, by norm_num⟩
  · exact ⟨17, 16631, by norm_num⟩
  · exact ⟨5, 16649, by norm_num⟩
  · exact ⟨11, 16649, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2777 (i : ℕ) (lo : 2777 ≤ i) (hi : i ≤ 2791) : Row i := by
  interval_cases i
  · exact ⟨5, 16661, by norm_num⟩
  · exact ⟨11, 16661, by norm_num⟩
  · exact ⟨5, 16673, by norm_num⟩
  · exact ⟨11, 16673, by norm_num⟩
  · exact ⟨17, 16673, by norm_num⟩
  · exact ⟨5, 16691, by norm_num⟩
  · exact ⟨11, 16691, by norm_num⟩
  · exact ⟨5, 16703, by norm_num⟩
  · exact ⟨11, 16703, by norm_num⟩
  · exact ⟨17, 16703, by norm_num⟩
  · exact ⟨23, 16703, by norm_num⟩
  · exact ⟨29, 16703, by norm_num⟩
  · exact ⟨47, 16691, by norm_num⟩
  · exact ⟨41, 16703, by norm_num⟩
  · exact ⟨47, 16703, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2792 (i : ℕ) (lo : 2792 ≤ i) (hi : i ≤ 2806) : Row i := by
  interval_cases i
  · exact ⟨53, 16703, by norm_num⟩
  · exact ⟨59, 16703, by norm_num⟩
  · exact ⟨5, 16763, by norm_num⟩
  · exact ⟨11, 16763, by norm_num⟩
  · exact ⟨17, 16763, by norm_num⟩
  · exact ⟨23, 16763, by norm_num⟩
  · exact ⟨5, 16787, by norm_num⟩
  · exact ⟨11, 16787, by norm_num⟩
  · exact ⟨17, 16787, by norm_num⟩
  · exact ⟨23, 16787, by norm_num⟩
  · exact ⟨5, 16811, by norm_num⟩
  · exact ⟨11, 16811, by norm_num⟩
  · exact ⟨5, 16823, by norm_num⟩
  · exact ⟨5, 16829, by norm_num⟩
  · exact ⟨11, 16829, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2807 (i : ℕ) (lo : 2807 ≤ i) (hi : i ≤ 2816) : Row i := by
  interval_cases i
  · exact ⟨17, 16829, by norm_num⟩
  · exact ⟨23, 16829, by norm_num⟩
  · exact ⟨29, 16829, by norm_num⟩
  · exact ⟨41, 16823, by norm_num⟩
  · exact ⟨41, 16829, by norm_num⟩
  · exact ⟨5, 16871, by norm_num⟩
  · exact ⟨11, 16871, by norm_num⟩
  · exact ⟨5, 16883, by norm_num⟩
  · exact ⟨5, 16889, by norm_num⟩
  · exact ⟨11, 16889, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 2717 ≤ i) (hi : i ≤ 2816) : Row i := by
  by_cases hb2717 : i ≤ 2731
  · exact cases2717 i (by omega) hb2717
  by_cases hb2732 : i ≤ 2746
  · exact cases2732 i (by omega) hb2732
  by_cases hb2747 : i ≤ 2761
  · exact cases2747 i (by omega) hb2747
  by_cases hb2762 : i ≤ 2776
  · exact cases2762 i (by omega) hb2762
  by_cases hb2777 : i ≤ 2791
  · exact cases2777 i (by omega) hb2777
  by_cases hb2792 : i ≤ 2806
  · exact cases2792 i (by omega) hb2792
  exact cases2807 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a399669_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi hm
  have he : n = 3 * (n / 3) + 1 := by omega
  have h := allCases (n / 3) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h
