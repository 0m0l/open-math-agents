import OMAReductions.R_oeis_a185046_R1_H2_R1_H2_R1

-- The i-th odd number in the interval is 307 + 2i. The excluded case is 7 cubed.
private abbrev Row (i : ℕ) : Prop :=
  let m := 307 + 2 * i
  (¬ ∃ c : ℕ, m = c ^ 3) → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m + 2 * q = p ^ 3

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases0 (i : ℕ) (lo : 0 ≤ i) (hi : i ≤ 9) : Row i := by
  interval_cases i
  · exact fun _ => ⟨29, 12041, by norm_num⟩
  · exact fun _ => ⟨7, 17, by norm_num⟩
  · exact fun _ => ⟨37, 25171, by norm_num⟩
  · exact fun _ => ⟨11, 509, by norm_num⟩
  · exact fun _ => ⟨13, 941, by norm_num⟩
  · exact fun _ => ⟨7, 13, by norm_num⟩
  · exact fun _ => ⟨17, 2297, by norm_num⟩
  · exact fun _ => ⟨7, 11, by norm_num⟩
  · exact fun _ => ⟨13, 937, by norm_num⟩
  · exact fun _ => ⟨11, 503, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases10 (i : ℕ) (lo : 10 ≤ i) (hi : i ≤ 19) : Row i := by
  interval_cases i
  · exact fun _ => ⟨17, 2293, by norm_num⟩
  · exact fun _ => ⟨7, 7, by norm_num⟩
  · exact fun _ => ⟨113, 721283, by norm_num⟩
  · exact fun _ => ⟨7, 5, by norm_num⟩
  · exact fun _ => ⟨337, 19136209, by norm_num⟩
  · exact fun _ => ⟨7, 3, by norm_num⟩
  · exact fun _ => ⟨7, 2, by norm_num⟩
  · exact fun _ => ⟨19, 3259, by norm_num⟩
  · exact fun h => (h ⟨7, rfl⟩).elim
  · exact fun _ => ⟨19, 3257, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases20 (i : ℕ) (lo : 20 ≤ i) (hi : i ≤ 29) : Row i := by
  interval_cases i
  · exact fun _ => ⟨37, 25153, by norm_num⟩
  · exact fun _ => ⟨11, 491, by norm_num⟩
  · exact fun _ => ⟨17, 2281, by norm_num⟩
  · exact fun _ => ⟨19, 3253, by norm_num⟩
  · exact fun _ => ⟨41, 34283, by norm_num⟩
  · exact fun _ => ⟨11, 487, by norm_num⟩
  · exact fun _ => ⟨13, 919, by norm_num⟩
  · exact fun _ => ⟨23, 5903, by norm_num⟩
  · exact fun _ => ⟨53, 74257, by norm_num⟩
  · exact fun _ => ⟨31, 14713, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases30 (i : ℕ) (lo : 30 ≤ i) (hi : i ≤ 39) : Row i := by
  interval_cases i
  · exact fun _ => ⟨17, 2273, by norm_num⟩
  · exact fun _ => ⟨43, 39569, by norm_num⟩
  · exact fun _ => ⟨73, 194323, by norm_num⟩
  · exact fun _ => ⟨11, 479, by norm_num⟩
  · exact fun _ => ⟨13, 911, by norm_num⟩
  · exact fun _ => ⟨67, 150193, by norm_num⟩
  · exact fun _ => ⟨17, 2267, by norm_num⟩
  · exact fun _ => ⟨43, 39563, by norm_num⟩
  · exact fun _ => ⟨13, 907, by norm_num⟩
  · exact fun _ => ⟨47, 51719, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases40 (i : ℕ) (lo : 40 ≤ i) (hi : i ≤ 49) : Row i := by
  interval_cases i
  · exact fun _ => ⟨41, 34267, by norm_num⟩
  · exact fun _ => ⟨367, 24715237, by norm_num⟩
  · exact fun _ => ⟨137, 1285481, by norm_num⟩
  · exact fun _ => ⟨31, 14699, by norm_num⟩
  · exact fun _ => ⟨337, 19136179, by norm_num⟩
  · exact fun _ => ⟨11, 467, by norm_num⟩
  · exact fun _ => ⟨37, 25127, by norm_num⟩
  · exact fun _ => ⟨19, 3229, by norm_num⟩
  · exact fun _ => ⟨41, 34259, by norm_num⟩
  · exact fun _ => ⟨11, 463, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases50 (i : ℕ) (lo : 50 ≤ i) (hi : i ≤ 59) : Row i := by
  interval_cases i
  · exact fun _ => ⟨61, 113287, by norm_num⟩
  · exact fun _ => ⟨11, 461, by norm_num⟩
  · exact fun _ => ⟨17, 2251, by norm_num⟩
  · exact fun _ => ⟨223, 5544577, by norm_num⟩
  · exact fun _ => ⟨29, 11987, by norm_num⟩
  · exact fun _ => ⟨11, 457, by norm_num⟩
  · exact fun _ => ⟨37, 25117, by norm_num⟩
  · exact fun _ => ⟨419, 36779819, by norm_num⟩
  · exact fun _ => ⟨13, 887, by norm_num⟩
  · exact fun _ => ⟨19, 3217, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases60 (i : ℕ) (lo : 60 ≤ i) (hi : i ≤ 69) : Row i := by
  interval_cases i
  · exact fun _ => ⟨17, 2243, by norm_num⟩
  · exact fun _ => ⟨23, 5869, by norm_num⟩
  · exact fun _ => ⟨13, 883, by norm_num⟩
  · exact fun _ => ⟨11, 449, by norm_num⟩
  · exact fun _ => ⟨13, 881, by norm_num⟩
  · exact fun _ => ⟨127, 1023973, by norm_num⟩
  · exact fun _ => ⟨17, 2237, by norm_num⟩
  · exact fun _ => ⟨19, 3209, by norm_num⟩
  · exact fun _ => ⟨13, 877, by norm_num⟩
  · exact fun _ => ⟨11, 443, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases70 (i : ℕ) (lo : 70 ≤ i) (hi : i ≤ 79) : Row i := by
  interval_cases i
  · exact fun _ => ⟨29, 11971, by norm_num⟩
  · exact fun _ => ⟨223, 5544559, by norm_num⟩
  · exact fun _ => ⟨29, 11969, by norm_num⟩
  · exact fun _ => ⟨11, 439, by norm_num⟩
  · exact fun _ => ⟨97, 456109, by norm_num⟩
  · exact fun _ => ⟨47, 51683, by norm_num⟩
  · exact fun _ => ⟨37, 25097, by norm_num⟩
  · exact fun _ => ⟨67, 150151, by norm_num⟩
  · exact fun _ => ⟨269, 9732323, by norm_num⟩
  · exact fun _ => ⟨11, 433, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases80 (i : ℕ) (lo : 80 ≤ i) (hi : i ≤ 89) : Row i := by
  interval_cases i
  · exact fun _ => ⟨349, 21254041, by norm_num⟩
  · exact fun _ => ⟨11, 431, by norm_num⟩
  · exact fun _ => ⟨13, 863, by norm_num⟩
  · exact fun _ => ⟨139, 1342573, by norm_num⟩
  · exact fun _ => ⟨53, 74201, by norm_num⟩
  · exact fun _ => ⟨19, 3191, by norm_num⟩
  · exact fun _ => ⟨13, 859, by norm_num⟩
  · exact fun _ => ⟨23, 5843, by norm_num⟩
  · exact fun _ => ⟨13, 857, by norm_num⟩
  · exact fun _ => ⟨19, 3187, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases90 (i : ℕ) (lo : 90 ≤ i) (hi : i ≤ 99) : Row i := by
  interval_cases i
  · exact fun _ => ⟨17, 2213, by norm_num⟩
  · exact fun _ => ⟨11, 421, by norm_num⟩
  · exact fun _ => ⟨13, 853, by norm_num⟩
  · exact fun _ => ⟨11, 419, by norm_num⟩
  · exact fun _ => ⟨41, 34213, by norm_num⟩
  · exact fun _ => ⟨19, 3181, by norm_num⟩
  · exact fun _ => ⟨17, 2207, by norm_num⟩
  · exact fun _ => ⟨43, 39503, by norm_num⟩
  · exact fun _ => ⟨109, 647263, by norm_num⟩
  · exact fun _ => ⟨47, 51659, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases100 (i : ℕ) (lo : 100 ≤ i) (hi : i ≤ 109) : Row i := by
  interval_cases i
  · exact fun _ => ⟨17, 2203, by norm_num⟩
  · exact fun _ => ⟨43, 39499, by norm_num⟩
  · exact fun _ => ⟨29, 11939, by norm_num⟩
  · exact fun _ => ⟨11, 409, by norm_num⟩
  · exact fun _ => ⟨61, 113233, by norm_num⟩
  · exact fun _ => ⟨71, 178697, by norm_num⟩
  · exact fun _ => ⟨13, 839, by norm_num⟩
  · exact fun _ => ⟨19, 3169, by norm_num⟩
  · exact fun _ => ⟨29, 11933, by norm_num⟩
  · exact fun _ => ⟨19, 3167, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases110 (i : ℕ) (lo : 110 ≤ i) (hi : i ≤ 119) : Row i := by
  interval_cases i
  · exact fun _ => ⟨61, 113227, by norm_num⟩
  · exact fun _ => ⟨11, 401, by norm_num⟩
  · exact fun _ => ⟨137, 1285411, by norm_num⟩
  · exact fun _ => ⟨19, 3163, by norm_num⟩
  · exact fun _ => ⟨29, 11927, by norm_num⟩
  · exact fun _ => ⟨11, 397, by norm_num⟩
  · exact fun _ => ⟨13, 829, by norm_num⟩
  · exact fun _ => ⟨23, 5813, by norm_num⟩
  · exact fun _ => ⟨13, 827, by norm_num⟩
  · exact fun _ => ⟨79, 246247, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases120 (i : ℕ) (lo : 120 ≤ i) (hi : i ≤ 129) : Row i := by
  interval_cases i
  · exact fun _ => ⟨797, 253130513, by norm_num⟩
  · exact fun _ => ⟨31, 14621, by norm_num⟩
  · exact fun _ => ⟨13, 823, by norm_num⟩
  · exact fun _ => ⟨11, 389, by norm_num⟩
  · exact fun _ => ⟨13, 821, by norm_num⟩
  · exact fun _ => ⟨79, 246241, by norm_num⟩
  · exact fun _ => ⟨53, 74159, by norm_num⟩
  · exact fun _ => ⟨47, 51631, by norm_num⟩
  · exact fun _ => ⟨61, 113209, by norm_num⟩
  · exact fun _ => ⟨11, 383, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases130 (i : ℕ) (lo : 130 ≤ i) (hi : i ≤ 139) : Row i := by
  interval_cases i
  · exact fun _ => ⟨89, 352201, by norm_num⟩
  · exact fun _ => ⟨67, 150097, by norm_num⟩
  · exact fun _ => ⟨29, 11909, by norm_num⟩
  · exact fun _ => ⟨11, 379, by norm_num⟩
  · exact fun _ => ⟨13, 811, by norm_num⟩
  · exact fun _ => ⟨347, 20890673, by norm_num⟩
  · exact fun _ => ⟨13, 809, by norm_num⟩
  · exact fun _ => ⟨67, 150091, by norm_num⟩
  · exact fun _ => ⟨29, 11903, by norm_num⟩
  · exact fun _ => ⟨11, 373, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases140 (i : ℕ) (lo : 140 ≤ i) (hi : i ≤ 149) : Row i := by
  interval_cases i
  · exact fun _ => ⟨37, 25033, by norm_num⟩
  · exact fun _ => ⟨83, 285599, by norm_num⟩
  · exact fun _ => ⟨17, 2161, by norm_num⟩
  · exact fun _ => ⟨79, 246223, by norm_num⟩
  · exact fun _ => ⟨29, 11897, by norm_num⟩
  · exact fun _ => ⟨11, 367, by norm_num⟩
  · exact fun _ => ⟨97, 456037, by norm_num⟩
  · exact fun _ => ⟨23, 5783, by norm_num⟩
  · exact fun _ => ⟨13, 797, by norm_num⟩
  · exact fun _ => ⟨31, 14593, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 0 ≤ i) (hi : i ≤ 149) : Row i := by
  by_cases hb0 : i ≤ 9
  · exact cases0 i (by omega) hb0
  by_cases hb10 : i ≤ 19
  · exact cases10 i (by omega) hb10
  by_cases hb20 : i ≤ 29
  · exact cases20 i (by omega) hb20
  by_cases hb30 : i ≤ 39
  · exact cases30 i (by omega) hb30
  by_cases hb40 : i ≤ 49
  · exact cases40 i (by omega) hb40
  by_cases hb50 : i ≤ 59
  · exact cases50 i (by omega) hb50
  by_cases hb60 : i ≤ 69
  · exact cases60 i (by omega) hb60
  by_cases hb70 : i ≤ 79
  · exact cases70 i (by omega) hb70
  by_cases hb80 : i ≤ 89
  · exact cases80 i (by omega) hb80
  by_cases hb90 : i ≤ 99
  · exact cases90 i (by omega) hb90
  by_cases hb100 : i ≤ 109
  · exact cases100 i (by omega) hb100
  by_cases hb110 : i ≤ 119
  · exact cases110 i (by omega) hb110
  by_cases hb120 : i ≤ 129
  · exact cases120 i (by omega) hb120
  by_cases hb130 : i ≤ 139
  · exact cases130 i (by omega) hb130
  exact cases140 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a185046_R1_H2_R1_H2_R1.H1 := by
  intro m hlo hhi hodd
  obtain ⟨j, hj⟩ := hodd
  rw [show m = 307 + 2 * (j - 153) by omega]
  exact allCases (j - 153) (Nat.zero_le _) (by omega)
