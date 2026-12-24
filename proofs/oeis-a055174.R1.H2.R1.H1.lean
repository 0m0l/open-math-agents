import OMAReductions.R_oeis_a055174_R1_H2_R1

/-!
Count the two coordinates separately in a list of pairs. For distinct
first coordinates the first sum is an indicator and the second is a
fiber cardinality. The second coordinates need not be distinct.
-/

open Finset OMA.S_oeis_a055174

private lemma unique_entries (l : List ℕ) : l.eraseDups.Nodup := by
  match l with
  | [] => simp
  | x :: xs =>
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨by simp, unique_entries _⟩
termination_by l.length
decreasing_by
  simp only [List.length_cons]
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private lemma pair_count (f : ℕ → ℕ) (v : ℕ) (l : List ℕ) (h : l.Nodup) :
    (l.flatMap (fun x => [x, f x])).count v = (if v ∈ l then 1 else 0) +
      (l.toFinset.filter (fun x => f x = v)).card := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨na,nd⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons, List.count_append, ih nd, List.toFinset_cons,
      Finset.card_filter, Finset.card_filter, Finset.sum_insert (by simpa using na)]
    simp only [List.count_cons, List.count_nil, beq_iff_eq, List.mem_cons]
    by_cases av : a = v
    · subst v
      simp [na]
      omega
    · simp [av, Ne.symm av]
      omega

theorem OMA.solution : OMA.R_oeis_a055174_R1_H2_R1.H1 := by
  intro xs v
  have he : xs.eraseDups.toFinset = xs.toFinset := by ext; simp
  unfold nextSegment
  rw [pair_count (fun x => xs.count x) v _ (unique_entries xs), he]
  simp only [List.mem_eraseDups, List.count_pos_iff]
