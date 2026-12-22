import OMAReductions.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R1

/-!
Following shakayami's proof, the supplied witness bounds the minimum for k
factors. For k−1 factors, apply the exclusion directly to the minimum: it is
itself admissible, since the interval starting at n! supplies a witness.
-/

open Finset Erdos394
open scoped Nat

theorem OMA.solution : OMA.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R1.H1 := by
  intro h
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨n, hn, H⟩ := h (N + 1)
  refine ⟨n, ?_, hn⟩
  intro k hk hkn
  obtain ⟨m, hm, hd, he⟩ := H k hk hkn
  have upper : t k (n !) ≤ m := Nat.sInf_le ⟨hm, hd⟩
  let S := {u : ℕ | 0 < u ∧ n ! ∣ ∏ i ∈ range (k - 1), (u + i)}
  have mem := Nat.sInf_mem (s := S) ⟨n !, Nat.factorial_pos _, by
    simpa using dvd_prod_of_mem (fun i => n ! + i) (show 0 ∈ range (k - 1) by simp; omega)⟩
  change t k (n !) < sInf S - 1
  by_contra! hsmall
  exact he _ mem.1 (by omega) mem.2
