import OMAReductions.R_oeis_a357595_R1

/-! A finite certificate for A357595: each listed term is admissible and
every smaller natural number is ruled out. The index zero contains one. -/
namespace A357595Certificate

open OMA.S_oeis_a357595

private def fits (used : List ℕ) (j k : ℕ) : Prop :=
  0 < k ∧ k ∉ used ∧ k ≠ j ∧ 1 < k.gcd j

private instance (used : List ℕ) (j k : ℕ) : Decidable (fits used j k) := by
  unfold fits
  infer_instance

private def fastFits (mask j k : ℕ) : Bool :=
  decide (0 < k ∧ k ≠ j ∧ 1 < k.gcd j) && ! mask.testBit k

private def represents (mask : ℕ) (used : List ℕ) : Prop :=
  ∀ k, mask.testBit k = true ↔ k ∈ used

private theorem fast_iff {mask j k : ℕ} {used : List ℕ} (rep : represents mask used) :
    fastFits mask j k = true ↔ fits used j k := by
  simp [fastFits, fits, Bool.eq_false_iff, rep k, and_left_comm, and_comm]

private theorem represents_add {mask k : ℕ} {used : List ℕ} (rep : represents mask used) :
    represents (mask ||| 2^k) (used ++ [k]) := by
  intro j
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, rep j, List.mem_append, List.mem_singleton]
  tauto

private def valid (mask i last : ℕ) : List ℕ → Bool
  | [] => true
  | k :: more =>
    fastFits mask (i+last) k &&
    ((List.range k).all fun j => !fastFits mask (i+last) j) &&
    valid (mask ||| 2^k) (i+1) k more

private theorem next_of_valid {used : List ℕ} {i last k : ℕ} (hne : used ≠ [])
    (hi : used.length = i) (hlast : used.getLastD 0 = last)
    (hk : fits used (i+last) k) (hm : ∀ j < k, ¬ fits used (i+last) j) :
    next used = k := by
  unfold next
  rw [if_neg hne, hi, hlast]
  change sInf {j | fits used (i+last) j} = k
  apply le_antisymm (Nat.sInf_le hk)
  by_contra! h
  exact hm _ h (Nat.sInf_mem (show ({j | fits used (i+last) j} : Set ℕ).Nonempty from ⟨k,hk⟩))

private theorem occurs {trace used : List ℕ} {i last mask : ℕ}
    (hi : pre i = used) (hlen : used.length = i)
    (hlast : used.getLastD 0 = last) (hne : used ≠ [])
    (rep : represents mask used) (ok : valid mask i last trace = true) :
    ∀ m ∈ trace, ∃ n : ℕ, a n = m := by
  induction trace generalizing i used last mask with
  | nil => simp
  | cons k ks ih =>
    simp only [valid, Bool.and_eq_true] at ok
    obtain ⟨⟨hk, hs⟩, rest⟩ := ok
    have minimal : ∀ j < k, ¬ fits used (i+last) j := by
      intro j hj E
      have U := List.all_eq_true.mp hs j (List.mem_range.mpr hj)
      simp [(fast_iff rep).mpr E] at U
    have hnext := next_of_valid hne hlen hlast ((fast_iff rep).mp hk) minimal
    have hp : pre (i+1) = used ++ [k] := by rw [pre, hi, hnext]
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨i, by rwa [a, hi]⟩
    · apply ih hp (by simp [hlen]) (by simp) (by simp) (represents_add rep) rest m hm

private def trace : List ℕ := [4, 2, 10, 6, 22, 7, 8, 12, 3, 26, 74, 14, 9, 46, 122, 15, 16, 17, 18, 19, 5, 21, 11, 20, 24, 25, 13, 82, 27, 30, 183, 35, 28, 31, 32, 34, 142, 33, 36, 38, 158, 40, 166, 39, 42, 44, 49, 194, 45, 50, 202, 48, 303, 51, 52, 54, 37, 55, 56, 29, 57, 63, 58, 60, 65, 262, 47, 23, 62, 64, 66, 68, 69, 77, 70, 72, 298, 76, 75, 80, 84, 78, 91, 85, 86, 43, 88, 90, 358, 92, 61, 81, 87, 362, 914, 94, 382, 93, 96, 98, 398, 95, 99, 105, 100, 102, 110, 104, 71, 543, 106, 108, 117, 111, 112, 114, 119, 79, 116, 59, 115, 120, 123, 130, 125, 502, 136, 118, 133, 526, 73, 41, 124, 126, 129, 53, 128, 132, 542, 121, 131, 135, 134, 138, 566, 89, 140, 141, 144, 146, 143, 145, 148, 150, 155, 622, 152, 154, 626, 147, 156, 153, 160, 159, 162, 164, 662, 83, 161, 993, 97, 538, 165, 113, 168, 170, 694, 109, 171, 169, 172, 174, 175, 718, 177, 176, 180, 178, 734, 182, 746, 67]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem result : OMA.R_oeis_a357595_R1.H1 := by
  intro m hm hb
  have covers : ∀ j : Fin 101, j.val = 0 ∨ j.val = 1 ∨ j.val ∈ trace := by decide +kernel
  have hits : m=0 ∨ m=1 ∨ m∈trace := covers ⟨m, by omega⟩
  obtain h | h | h := hits
  · omega
  · exact ⟨0, by rw [h]; rfl⟩
  · exact occurs (i:=1) (last:=1) (used:=[1]) (by rfl) rfl rfl (by decide)
      (show represents (2^1) [1] from by intro k; simp only [Nat.testBit_two_pow, decide_eq_true_eq, List.mem_singleton]; exact eq_comm)
      (by decide +kernel : valid (2^1) 1 1 trace = true) m h

end A357595Certificate

theorem OMA.solution : OMA.R_oeis_a357595_R1.H1 := A357595Certificate.result
