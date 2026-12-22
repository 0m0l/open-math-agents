import OMAReductions.R_oeis_a329545_R1

-- Credit: @RGerhardt-Pressmind
-- The indices and values can also be compared with the OEIS A329545 b-file.
-- Each transition is checked against every smaller positive integer.

namespace A329545Certificate
open OMA.S_oeis_a329545

private def fits (used : List ℕ) (t : ℤ) (v : ℕ) : Prop :=
  0 < v ∧ v ∉ used ∧ 0 ≤ t + signed v ∧ Pal (t + signed v).toNat

private instance (used : List ℕ) (t : ℤ) (v : ℕ) : Decidable (fits used t v) := by
  unfold fits Pal
  infer_instance

private def valid (used : List ℕ) (t : ℤ) : List ℕ → Bool
  | [] => true
  | v :: more =>
    decide (fits used t v) &&
      ((List.range v).all fun j => !decide (fits used t j)) &&
      valid (v :: used) (t + signed v) more

private theorem next_of_valid {l : List ℕ} {t : ℤ} {v : ℕ}
    (ht : total l = t) (hv : fits l t v)
    (small : ∀ j < v, ¬ fits l t j) : next l = v := by
  unfold next
  rw [ht]
  change sInf {j | fits l t j} = v
  apply le_antisymm (Nat.sInf_le hv)
  by_contra! h
  exact small _ h (Nat.sInf_mem (show ({j | fits l t j} : Set ℕ).Nonempty from ⟨v,hv⟩))

private theorem occurs {xs : List ℕ} {l : List ℕ} {i : ℕ} {t : ℤ}
    (hi : terms i = l) (ht : total l = t) (hne : l ≠ []) (ok : valid l t xs = true) :
    ∀ m ∈ xs, ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  induction xs generalizing i l t with
  | nil => simp
  | cons v xs ih =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨hv, hs⟩, rest⟩ := ok
    have minimal : ∀ j < v, ¬ fits l t j := by
      intro j hj
      have hh := List.all_eq_true.mp hs j (List.mem_range.mpr hj)
      simpa using hh
    have hnext : next l = v := next_of_valid ht hv minimal
    have hterms : terms (i+1) = v::l := by rw [terms, hi, hnext]
    have htotal : total (v::l) = t + signed v := by
      rw [OMA.R_oeis_a329545_R1.total_cons _ hne, ht]
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · refine ⟨i+2, by omega, ?_⟩
      rw [a, show i+2-1 = i+1 by omega, hterms]
      rfl
    · exact ih hterms htotal (by simp) rest m hm

private def trace : List ℕ := [2, 3, 4, 18, 11, 5, 16, 13, 7, 6, 14, 15, 26, 22, 33, 17, 28, 25, 36, 35, 9, 8, 58, 55, 44, 46, 10, 20, 30, 73, 77, 66, 24, 40, 50, 103, 79, 68, 34, 23, 81, 48, 47, 80, 83, 72, 54, 43, 85, 52, 49, 38, 37, 70, 64, 53, 87, 32, 27, 60, 57, 90, 12, 45, 59, 92, 42, 75, 61, 94, 62, 95, 63, 74, 69, 194, 21, 93, 114, 31, 105, 65, 76, 71, 82, 124, 41, 127, 39, 96, 97, 84, 134, 51, 132, 91, 101, 67, 158, 125, 104, 115, 136, 147, 56, 89, 19, 98, 99, 86, 144, 111, 113, 204, 135, 226, 202, 212, 192, 213, 112, 223, 121, 131, 172, 222, 182, 233, 141, 232, 142, 243, 151, 242, 152, 253, 162, 263, 273, 122, 252, 283, 161, 157, 106, 117, 168, 179, 29, 198, 169, 78, 107, 208, 201, 88, 214, 225, 154, 143, 224, 235, 164, 153, 234, 245, 174, 163, 244, 255, 184, 171, 262, 275, 316, 272, 293, 181, 191, 100]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem result : OMA.R_oeis_a329545_R1.H1 := by
  intro m hm hbound
  have hc : ∀ j : Fin 101, j.val = 0 ∨ j.val = 1 ∨ j.val ∈ trace := by decide +kernel
  have covers : m = 0 ∨ m = 1 ∨ m ∈ trace := hc ⟨m, by omega⟩
  obtain h | h | h := covers
  · omega
  · exact ⟨1, by decide, by rw [h]; rfl⟩
  · exact occurs (i:=0) (t:=1) (l:=[1]) rfl (by rfl) (by decide)
      (by decide +kernel : valid [1] 1 trace = true) m h

end A329545Certificate

theorem OMA.solution : OMA.R_oeis_a329545_R1.H1 := A329545Certificate.result
