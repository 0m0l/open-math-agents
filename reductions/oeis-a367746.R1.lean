import OMAStatements.S_oeis_a367746
-- Reduction oeis-a367746.R1 of A367746: every natural number occurs in the sequence.
-- Credit: @vmancier
-- The kernel computes seqList 503 once (it equals an explicit list of 505 terms) and checks that every
-- k < 50 occurs in it; since seqList m is a prefix of seqList m' for m <= m', an occurrence at
-- position i gives a (i + 1) = k. H1 is the finite range 50 <= k <= 1000000 and H2 the tail.

namespace OMA.R_oeis_a367746_R1

open OMA.S_oeis_a367746

private def lit : List ℕ := [0, 1, 2, 2, 0, 3, 4, 2, 3, 2, 1, 8, 8, 0, 8, 1, 4, 9, 6, 2, 9, 2, 1, 6, 4, 7, 4, 1, 4, 1, 1, 0, 17, 18, 2, 12, 11, 0, 5, 6, 15, 10, 4, 13, 10, 2, 10, 1, 16, 16, 0, 12, 15, 11, 16, 4, 12, 4, 1, 10, 12, 3, 52, 50, 1, 5, 26, 22, 3, 6, 29, 24, 4, 14, 11, 20, 10, 16, 22, 10, 2, 34, 33, 0, 32, 33, 2, 5, 21, 17, 56, 40, 15, 39, 25, 13, 51, 39, 3, 29, 28, 0, 17, 12, 42, 31, 10, 26, 40, 16, 31, 4, 38, 35, 2, 27, 26, 8, 102, 95, 6, 50, 57, 8, 5, 36, 32, 41, 10, 21, 40, 21, 1, 67, 67, 0, 33, 50, 15, 45, 31, 29, 41, 14, 69, 56, 54, 1, 14, 4, 37, 34, 69, 7, 127, 121, 5, 31, 16, 48, 33, 23, 9, 141, 133, 7, 11, 91, 81, 9, 6, 49, 44, 4, 23, 12, 71, 60, 10, 49, 7, 14, 32, 55, 24, 112, 89, 22, 108, 87, 20, 114, 95, 72, 22, 6, 24, 11, 30, 20, 8, 76, 69, 49, 23, 29, 63, 35, 93, 59, 33, 49, 7, 31, 55, 30, 16, 57, 94, 38, 106, 69, 18, 188, 171, 16, 8, 25, 132, 108, 40, 99, 60, 54, 86, 33, 24, 39, 139, 101, 37, 89, 54, 8, 16, 18, 22, 51, 150, 100, 49, 38, 31, 38, 1, 106, 34, 104, 71, 81, 90, 10, 82, 73, 8, 20, 65, 46, 18, 22, 22, 0, 135, 136, 2, 159, 158, 0, 5, 121, 123, 3, 182, 180, 1, 29, 79, 51, 39, 50, 151, 102, 172, 71, 34, 37, 54, 53, 0, 20, 33, 64, 32, 119, 88, 30, 89, 64, 5, 29, 23, 105, 83, 21, 181, 161, 19, 141, 153, 13, 223, 211, 11, 124, 114, 132, 96, 35, 119, 24, 92, 69, 109, 41, 190, 150, 86, 101, 97, 3, 57, 122, 66, 55, 128, 74, 53, 48, 187, 140, 46, 82, 88, 47, 40, 123, 74, 10, 95, 165, 71, 66, 18, 93, 154, 62, 91, 198, 108, 138, 31, 117, 87, 182, 90, 113, 24, 46, 26, 261, 236, 24, 4, 208, 205, 2, 110, 109, 54, 91, 22, 119, 62, 26, 14, 212, 199, 12, 221, 210, 10, 42, 296, 255, 40, 49, 154, 41, 73, 144, 72, 216, 145, 70, 74, 57, 74, 1, 132, 92, 88, 67, 286, 220, 65, 157, 93, 62, 34, 133, 264, 132, 12, 34, 4, 51, 147, 97, 98, 2, 53, 93, 14, 47, 89, 137, 49, 40, 42, 46, 71, 89, 6, 256, 251, 4, 20, 156, 137, 12, 26, 66, 99, 230, 132, 32, 162, 131, 30, 162, 2, 30, 2, 1, 55, 130, 76, 274, 199, 81, 219, 139, 242, 104, 225, 122, 143, 22, 96, 161, 173, 13, 171, 267, 97, 56, 349, 294, 54, 109, 111, 3, 161, 12, 43]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
private theorem steps : (List.range 503).all
    (fun k => step (lit.take (k + 2)) == lit.getD (k + 2) 0) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem hlen : lit.length = 505 := by decide +kernel

private theorem pref : ∀ k, k ≤ 503 → seqList k = lit.take (k + 2) := by
  intro k
  induction k with
  | zero => intro _; decide
  | succ k ih =>
    intro hk
    have hc := beq_iff_eq.mp (List.all_eq_true.mp steps k (List.mem_range.mpr (by omega)))
    have h2 : k + 2 < lit.length := by rw [hlen]; omega
    rw [seqList, ih (by omega), hc]
    conv_rhs => rw [show k + 1 + 2 = k + 2 + 1 by omega, List.take_add_one]
    rw [List.getElem?_eq_getElem h2, List.getD_eq_getElem _ _ h2]
    rfl

private theorem hL : seqList 503 = lit := by
  rw [pref 503 le_rfl]
  exact List.take_of_length_le (by rw [hlen])

set_option maxRecDepth 100000 in
private theorem hmem : (List.range 50).all (fun k => decide (k ∈ lit)) = true := by
  decide +kernel

private theorem len (m : ℕ) : (seqList m).length = m + 2 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [seqList, List.length_append, ih]; rfl

private theorem pre (m d : ℕ) : seqList m <+: seqList (m + d) := by
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih =>
    rw [← Nat.add_assoc, seqList]
    exact ih.trans (List.prefix_append _ _)

private theorem getD_eq (m m' i : ℕ) (h : i < m + 2) (h' : i < m' + 2) :
    (seqList m).getD i 0 = (seqList m').getD i 0 := by
  rcases le_total m m' with hm | hm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨t, ht⟩ := pre m d
    rw [← ht, List.getD_append _ _ _ _ (by rw [len]; exact h)]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨t, ht⟩ := pre m' d
    rw [← ht, List.getD_append _ _ _ _ (by rw [len]; exact h')]

private theorem occurs (k : ℕ) (hk : k < 50) : ∃ n : ℕ, 1 ≤ n ∧ a n = k := by
  have h := List.all_eq_true.mp hmem k (List.mem_range.mpr hk)
  rw [decide_eq_true_eq, ← hL] at h
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem h
  refine ⟨i + 1, by omega, ?_⟩
  have hi' : i < 503 + 2 := by rw [len] at hi; exact hi
  rw [a, Nat.add_sub_cancel, getD_eq (i + 1) 503 i (by omega) hi', List.getD_eq_getElem _ _ hi, he]

/-- The finite range 50 <= k <= 1000000. -/
def H1 : Prop :=
  ∀ k : ℕ, 50 ≤ k → k ≤ 1000000 → ∃ n : ℕ, 1 ≤ n ∧ a n = k

/-- The tail k > 1000000. -/
def H2 : Prop :=
  ∀ k : ℕ, 1000000 < k → ∃ n : ℕ, 1 ≤ n ∧ a n = k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a367746.main := by
  intro h1 h2 k
  by_cases hbig : 50 ≤ k
  · by_cases htail : 1000000 < k
    · exact h2 k htail
    · exact h1 k hbig (by omega)
  · exact occurs k (by omega)

end OMA.R_oeis_a367746_R1
