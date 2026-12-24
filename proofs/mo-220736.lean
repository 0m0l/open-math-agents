import OMAStatements.S_mo_220736
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_220736 in
theorem bounded_220736 {v e t : ℕ} (s d : Fin e → Fin v) (n : Fin t → Fin e → ℕ)
    (m : Trace e t → ℕ) (h : Explains s d n m) (r : Trace e t) : m r ≤ bound n := by
  by_cases h0 : m r = 0
  · omega
  obtain ⟨⟨i, hi⟩, -, -⟩ := h.1 r h0
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hi
  have h1 : m r ≤ n i a := by
    rw [← h.2 i a]
    have := Finset.single_le_sum (f := fun r' : Trace e t => if r' i = some a then m r' else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    simpa [ha] using this
  have h2 : n i a ≤ bound n := by
    unfold bound
    calc n i a ≤ ∑ b, n i b := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
      _ ≤ ∑ j, ∑ b, n j b :=
        Finset.single_le_sum (f := fun j => ∑ b, n j b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

theorem OMA.solution : type_of% @OMA.S_mo_220736.main := by
  intro v e t s d n m
  unfold OMA.S_mo_220736.generate
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rw [Finset.mem_image]
    refine ⟨fun r => ⟨m r, Nat.lt_succ_of_le (bounded_220736 s d n m h r)⟩, Finset.mem_univ _, rfl⟩
