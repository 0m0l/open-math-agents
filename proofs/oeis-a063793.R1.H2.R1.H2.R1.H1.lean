import OMAReductions.R_oeis_a063793_R1_H2_R1_H2_R1

-- A list of proper divisors certifies the odd numbers inside a gap.
private def checkOdd : ℕ → List ℕ → Bool
  | _, [] => true
  | n, d :: ds => decide (1 < d ∧ d < n ∧ n % d = 0) && checkOdd (n + 2) ds

private theorem soundOdd (n : ℕ) (ds : List ℕ) (ok : checkOdd n ds = true)
    (i : ℕ) (hi : i < ds.length) : ¬ Nat.Prime (n + 2*i) := by
  induction ds generalizing n i with
  | nil => simp at hi
  | cons d ds ih =>
    simp only [checkOdd, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases ok with ⟨⟨lo, lt, eq⟩, tail⟩
    simp only [List.length_cons] at hi
    cases i with
    | zero =>
      rw [Nat.mul_zero, Nat.add_zero]
      exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero eq) lo lt
    | succ j =>
      rw [show n + 2 * (j + 1) = n + 2 + 2*j by omega]
      exact ih (n + 2) tail j (by omega)

private def Gap (p : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ (q + p + 1).Prime ∧
    ∀ r : ℕ, q < r → r < q + p + 1 → ¬ r.Prime

private theorem gapOfList (p q : ℕ) (ds : List ℕ) (hq : q.Prime)
    (hend : (q + p + 1).Prime) (gt : 2 < q) (len : p = 2*ds.length + 1)
    (ok : checkOdd (q + 2) ds = true) : Gap p := by
  refine ⟨q,hq,hend,?_⟩
  intro r lo hi hr
  obtain ⟨a,ha⟩ := hq.odd_of_ne_two (by omega)
  obtain ⟨b,hb⟩ := hr.odd_of_ne_two (by omega)
  have he : r = q + 2 + 2 * (b - a - 1) := by omega
  exact (soundOdd _ _ ok (b - a - 1) (by omega)) (he ▸ hr)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem gap173 : Gap 173 := by
  exact gapOfList 173 52721113
    [3, 149, 11, 3, 7, 5, 3, 23, 17, 3, 5, 7, 3, 11, 19,
     3, 107, 13, 3, 271, 5, 3, 29, 59, 3, 5, 53, 3, 139, 31,
     3, 4001, 7, 3, 6871, 5, 3, 37, 5683, 3, 5, 89, 3, 13, 41,
     3, 7, 163, 3, 431, 5, 3, 19, 7, 3, 5, 13, 3, 173, 17,
     3, 257, 983, 3, 263, 5, 3, 7, 11, 3, 5, 19, 3, 653, 7,
     3, 17, 199, 3, 11, 5, 3, 13, 883, 3, 5]
    (by norm_num) (by norm_num) (by decide) rfl (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem gap179 : Gap 179 := by
  exact gapOfList 179 17051707
    [3, 3433, 7, 3, 23, 179, 3, 13, 5, 3, 101, 17, 3, 5, 823,
     3, 7, 53, 3, 317, 11, 3, 103, 5, 3, 19, 2741, 3, 5, 31,
     3, 11, 571, 3, 41, 43, 3, 7, 5, 3, 653, 349, 3, 5, 7,
     3, 13, 2351, 3, 691, 23, 3, 113, 5, 3, 311, 613, 3, 5, 13,
     3, 2851, 17, 3, 11, 7, 3, 277, 5, 3, 53, 73, 3, 5, 37,
     3, 941, 337, 3, 7, 167, 3, 19, 5, 3, 13, 7, 3, 5]
    (by norm_num) (by norm_num) (by decide) rfl (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem gap181 : Gap 181 := by
  exact gapOfList 181 36271601
    [109, 3, 59, 11, 3, 7, 5, 3, 223, 23, 3, 5, 7, 3, 11,
     139, 3, 61, 47, 3, 31, 5, 3, 227, 13, 3, 5, 3943, 3, 43,
     29, 3, 23, 7, 3, 131, 5, 3, 3833, 3221, 3, 5, 1609, 3, 269,
     17, 3, 7, 71, 3, 13, 5, 3, 137, 7, 3, 5, 983, 3, 29,
     67, 3, 17, 13, 3, 47, 5, 3, 7, 11, 3, 5, 43, 3, 2131,
     7, 3, 41, 23, 3, 11, 5, 3, 53, 2039, 3, 5, 1123, 3, 7]
    (by norm_num) (by norm_num) (by decide) rfl (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem gap191 : Gap 191 := by
  exact gapOfList 191 123454691
    [397, 3, 17, 317, 3, 173, 5, 3, 7, 29, 3, 5, 647, 3, 13,
     7, 3, 11, 71, 3, 163, 5, 3, 863, 31, 3, 5, 13, 3, 7,
     73, 3, 8221, 47, 3, 43, 5, 3, 29, 11, 3, 5, 23, 3, 83,
     463, 3, 4201, 61, 3, 7, 5, 3, 13, 79, 3, 5, 7, 3, 503,
     41, 3, 109, 3187, 3, 23, 5, 3, 37, 307, 3, 5, 11, 3, 2749,
     5849, 3, 8581, 7, 3, 47, 5, 3, 11, 53, 3, 5, 17, 3, 71,
     103, 3, 7, 883, 3]
    (by norm_num) (by norm_num) (by decide) rfl (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem gap193 : Gap 193 := by
  exact gapOfList 193 166726367
    [337, 3, 11, 5, 3, 23, 149, 3, 5, 19, 3, 13, 53, 3, 137,
     7, 3, 37, 5, 3, 103, 383, 3, 5, 11, 3, 359, 29, 3, 7,
     17, 3, 4241, 5, 3, 11, 7, 3, 5, 683, 3, 131, 2617, 3, 101,
     41, 3, 17, 5, 3, 7, 23, 3, 5, 37, 3, 29, 7, 3, 11621,
     127, 3, 439, 5, 3, 53, 19, 3, 5, 59, 3, 7, 509, 3, 23,
     5399, 3, 43, 5, 3, 739, 17, 3, 5, 1481, 3, 41, 3331, 3, 13,
     11, 3, 7, 5, 3, 3191]
    (by norm_num) (by norm_num) (by decide) rfl (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem gap197 : Gap 197 := by
  exact gapOfList 197 46006769
    [19, 3, 5, 17, 3, 2579, 239, 3, 229, 29, 3, 7, 5, 3, 37,
     269, 3, 5, 7, 3, 17, 101, 3, 83, 2027, 3, 67, 5, 3, 11,
     13, 3, 5, 827, 3, 631, 47, 3, 19, 7, 3, 263, 5, 3, 89,
     43, 3, 5, 929, 3, 61, 11, 3, 7, 17, 3, 13, 5, 3, 677,
     7, 3, 5, 107, 3, 2549, 337, 3, 103, 13, 3, 17, 5, 3, 7,
     463, 3, 5, 359, 3, 313, 7, 3, 47, 11, 3, 5689, 5, 3, 883,
     971, 3, 5, 67, 3, 7, 29, 3]
    (by norm_num) (by norm_num) (by decide) rfl (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem gap199 : Gap 199 := by
  exact gapOfList 199 378043979
    [7, 3, 5, 1031, 3, 13, 79, 3, 7699, 139, 3, 43, 5, 3, 7,
     17, 3, 5, 13, 3, 181, 7, 3, 691, 11, 3, 7753, 5, 3, 31,
     647, 3, 5, 911, 3, 7, 151, 3, 3319, 37, 3, 12799, 5, 3, 13,
     53, 3, 5, 23, 3, 199, 19, 3, 29, 43, 3, 7, 5, 3, 113,
     31, 3, 5, 7, 3, 101, 17, 3, 11, 17599, 3, 23, 5, 3, 293,
     233, 3, 5, 2731, 3, 149, 89, 3, 13, 7, 3, 773, 5, 3, 19,
     11, 3, 5, 83, 3, 47, 13, 3, 7]
    (by norm_num) (by norm_num) (by decide) rfl (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem gap211 : Gap 211 := by
  exact gapOfList 211 215949407
    [13, 3, 101, 5, 3, 7, 19, 3, 5, 37, 3, 857, 7, 3, 11,
     131, 3, 47, 5, 3, 5903, 97, 3, 5, 29, 3, 7, 3203, 3, 14143,
     373, 3, 967, 5, 3, 151, 11, 3, 5, 13, 3, 103, 719, 3, 19,
     59, 3, 7, 5, 3, 67, 89, 3, 5, 7, 3, 17, 1931, 3, 6037,
     13789, 3, 431, 5, 3, 13, 797, 3, 5, 11, 3, 347, 23, 3, 2381,
     7, 3, 263, 5, 3, 11, 383, 3, 5, 61, 3, 79, 41, 3, 7,
     17, 3, 317, 5, 3, 23, 7, 3, 5, 251, 3, 19, 11, 3, 13]
    (by norm_num) (by norm_num) (by decide) rfl (by decide +kernel)

theorem OMA.solution : OMA.R_oeis_a063793_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hhi hp _
  change Gap p
  interval_cases p
  · exact gap173
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact gap179
  · exact absurd hp (by norm_num)
  · exact gap181
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact gap191
  · exact absurd hp (by norm_num)
  · exact gap193
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact gap197
  · exact absurd hp (by norm_num)
  · exact gap199
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact gap211
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
