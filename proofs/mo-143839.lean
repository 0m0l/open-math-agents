import OMAStatements.S_mo_143839

/-!
Source: https://mathoverflow.net/questions/143839
Credit: @Kay0k1

Exact strip count reduction for a finite indexed zero list up to height T (multiplicities allowed), assuming reflection of real parts about 6. Counts twice the left half plus central zeros, not an asymptotic for tau.
-/

open OMA.S_mo_143839

theorem OMA.solution : type_of% @OMA.S_mo_143839.main := by
  intro ι _ r e _ he
  have h := Equiv.sum_comp e (fun i => if r i < 6 then (1:ℕ) else 0)
  rw [two_mul]
  have k : (∑ _i : ι, (1:ℕ)) = (∑ i, if r (e i) < 6 then 1 else 0) +
      (∑ i, if r i < 6 then 1 else 0) + (∑ i, if r i = 6 then 1 else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [he]
    rcases lt_trichotomy (r i) 6 with hlt | heq | hgt <;> split_ifs <;> first | rfl | contradiction | linarith
  rw [h] at k
  simpa using k
