import OMAReductions.R_oeis_a290251_R1

-- Step oeis-a290251.R1.H3: shortened from the projection of the merged root proof
-- proofs/oeis-a290251.lean (credit to its authors as stated in its header). Only the row claim
-- is proved: for N + M + 1 = 2^(m+1) with M < N, the 0's of N match the 1's of M, by one
-- induction on m that strips the last binary digit of both.

section
open OMA.S_oeis_a290251

lemma q6 (m N M : ℕ) (h : N + M + 1 = 2 ^ m * 2) (h' : M < N) : a N = b (M + 1) := by
  induction m generalizing N M with
  | zero => obtain ⟨rfl, rfl⟩ : N = 1 ∧ M = 0 := by omega
            rfl
  | succ m ih =>
    rw [pow_succ] at h
    have := ih (N / 2) (M / 2) (by omega) (by omega)
    cases N <;> cases M <;> simp [a, b, List.count_cons] at * <;> grind

theorem OMA.solution : OMA.R_oeis_a290251_R1.H3 :=
  fun n hn k _ _ => by
    rw [T, rowStart, if_neg hn.ne']
    apply q6 (n - 1) <;> omega

end
