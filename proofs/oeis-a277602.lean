import OMAStatements.S_oeis_a277602

-- RESEARCH ATTEMPT (local): shorter proof of the same theorem.
-- Uses the original monotonicity argument of @SulkBash; no new mathematical result.
open OMA.S_oeis_a277602 in
theorem OMA.solution : type_of% @OMA.S_oeis_a277602.main := by
  have sq (n : ℕ) : IsSquare (n + A068527 n) :=
    Nat.sInf_mem (s := {m : ℕ | IsSquare (n + m)}) ⟨n*n-n, n, Nat.add_sub_cancel' (Nat.le_mul_self n)⟩
  let P (n k : ℕ) := ∃ S : Finset ℕ, S ⊆ Finset.Icc n (n+k) ∧ S.Nonempty ∧ IsSquare (∏ i ∈ S, i)
  have w (n : ℕ) : P n (A068527 n) :=
    ⟨{n + A068527 n}, by simp, by simp, by simpa using sq n⟩
  refine ⟨fun n _ => Nat.sInf_le (s := {k | P n k}) (w n), ?_⟩
  intro k m hk hm hmk hnot hin
  set n := k^2+m with hn
  apply hnot
  refine ⟨by omega, ?_⟩
  have h := sq n
  have h0 : A068527 n ≠ 0 := by
    intro e
    rw [e, add_zero] at h
    obtain ⟨r, hr⟩ := h
    exact Nat.not_exists_sq (m := k) (by rw [hn]; nlinarith) (by rw [hn]; nlinarith)
      ⟨r, hr.symm⟩
  have hd : A068527 (n+1) ≤ A068527 n-1 := by
    apply Nat.sInf_le
    change IsSquare (n+1+(A068527 n-1))
    rwa [show n+1+(A068527 n-1)=n+A068527 n by omega]
  obtain ⟨S, hs, he, hp⟩ : P (n+1) (A092488 (n+1)) :=
    Nat.sInf_mem (s := {k | P (n+1) k}) ⟨_, w _⟩
  have := hin.2
  suffices A092488 n ≤ A092488 (n+1)+1 by omega
  exact Nat.sInf_le (s := {k | P n k})
    ⟨S, hs.trans (Finset.Icc_subset_Icc (by omega) (by omega)), he, hp⟩
