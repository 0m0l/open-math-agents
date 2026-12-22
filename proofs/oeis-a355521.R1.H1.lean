import OMAReductions.R_oeis_a355521_R1

-- Step oeis-a355521.R1.H1: hypothesis H1 of reduction oeis-a355521.R1
-- Credit: @derek1403

/-!
Finite check of the primes up to `271`. A representable prime gets an explicit witness
`(p, q, r)`; for each of the ten listed primes `n`, every `p` with `2 * p ≤ n` is ruled out
(`q = n - 2 * p` is forced, and `r = (2 * p ^ 2 + q ^ 2) / 3`).
-/

namespace OMA.Sol_oeis_a355521_R1_H1

open OMA.S_oeis_a355521

theorem notRep_of (n N : ℕ) (hN : n < 2 * N)
    (h : ∀ p, p < N → ¬ (p.Prime ∧ (n - 2 * p).Prime ∧ (2 * p ^ 2 + (n - 2 * p) ^ 2) % 3 = 0 ∧
      ((2 * p ^ 2 + (n - 2 * p) ^ 2) / 3).Prime)) :
    ¬ IsRepresentable n := by
  rintro ⟨p, q, r, hp, hq, hr, hn, he⟩
  have hq' : q = n - 2 * p := by omega
  subst hq'
  refine h p (by omega) ⟨hp, hq, by omega, ?_⟩
  have : (2 * p ^ 2 + (n - 2 * p) ^ 2) / 3 = r := by omega
  rw [this]; exact hr

theorem rep_case {n : ℕ} {S : Finset ℕ} (h : IsRepresentable n) (hn : n ∉ S) :
    (¬ IsRepresentable n ↔ n ∈ S) :=
  ⟨fun h' => absurd h h', fun h' => absurd h' hn⟩

theorem exc_case {n : ℕ} {S : Finset ℕ} (h : ¬ IsRepresentable n) (hn : n ∈ S) :
    (¬ IsRepresentable n ↔ n ∈ S) :=
  ⟨fun _ => hn, fun _ => h⟩

theorem primes_le : ∀ n : ℕ, n ≤ 271 → n.Prime →
    n ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271] : List ℕ) := by
  intro n hn hp
  interval_cases n <;> first | (exfalso; revert hp; norm_num; done) | simp

end OMA.Sol_oeis_a355521_R1_H1

open OMA.S_oeis_a355521 OMA.Sol_oeis_a355521_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a355521_R1.H1 := by
  intro n hn hp
  have h := primes_le n hn hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exc_case (notRep_of 2 2 (by norm_num) (by
      intro p hp
      interval_cases p <;> norm_num)) (by decide)
  · exact exc_case (notRep_of 3 2 (by norm_num) (by
      intro p hp
      interval_cases p <;> norm_num)) (by decide)
  · exact exc_case (notRep_of 5 3 (by norm_num) (by
      intro p hp
      interval_cases p <;> norm_num)) (by decide)
  · exact exc_case (notRep_of 7 4 (by norm_num) (by
      intro p hp
      interval_cases p <;> norm_num)) (by decide)
  · exact rep_case ⟨2, 7, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact exc_case (notRep_of 13 7 (by norm_num) (by
      intro p hp
      interval_cases p <;> norm_num)) (by decide)
  · exact rep_case ⟨2, 13, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨7, 5, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨5, 13, 73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨5, 19, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact exc_case (notRep_of 31 16 (by norm_num) (by
      intro p hp
      interval_cases p <;> norm_num)) (by decide)
  · exact exc_case (notRep_of 37 19 (by norm_num) (by
      intro p hp
      interval_cases p <;> norm_num)) (by decide)
  · exact rep_case ⟨5, 31, 337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨7, 29, 313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨2, 43, 619, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨11, 31, 401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨23, 13, 409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨7, 47, 769, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨13, 41, 673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨2, 67, 1499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨7, 59, 1193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨13, 53, 1049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨2, 79, 2083, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨29, 31, 881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact exc_case (notRep_of 97 49 (by norm_num) (by
      intro p hp
      interval_cases p <;> norm_num)) (by decide)
  · exact rep_case ⟨11, 79, 2161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨31, 41, 1201, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨2, 103, 3539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨43, 23, 1409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨17, 79, 2273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨7, 113, 4289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨17, 97, 3329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨5, 127, 5393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨67, 5, 3001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨23, 103, 3889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨67, 17, 3089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨37, 83, 3209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨7, 149, 7433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨5, 157, 8233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨11, 151, 7681, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨11, 157, 8297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨37, 107, 4729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨5, 181, 10937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨31, 131, 6361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨17, 163, 9049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨79, 41, 4721, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact exc_case (notRep_of 211 106 (by norm_num) (by
      intro p hp
      interval_cases p <;> norm_num)) (by decide)
  · exact rep_case ⟨13, 197, 13049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨23, 181, 11273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨19, 191, 12401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨2, 229, 17483, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨5, 229, 17497, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨7, 227, 17209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨47, 157, 9689, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨23, 211, 15193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨11, 241, 19441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact rep_case ⟨29, 211, 15401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide)
  · exact exc_case (notRep_of 271 136 (by norm_num) (by
      intro p hp
      interval_cases p <;> norm_num)) (by decide)
