import OMAStatements.S_oeis_a079279

-- The fourteen-step pattern predicts 206 at index 97, but 203 already qualifies.
open OMA.S_oeis_a079279 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a079279.main) := by
  intro h
  let t (n : ℕ) := if n < 3 then n else if n = 97 then 203 else
    30 * ((n-3)/14) + [3,4,8,9,10,14,15,16,21,22,26,27,28,32].getD ((n-3)%14) 0
  let g (j : ℕ) := t (j+4) - t (j+3) - 1
  let ok (j d : ℕ) := shared (t (j+3)+1+d) (t (j+1)) (t (j+2)) (t (j+3)) ∈ [1,2]
  have check : ∀ i : Fin 94, let j := i.val
      t (j+4) = t (j+3)+1+g j ∧ ok j (g j) ∧ ∀ d < g j, ¬ ok j d := by decide +kernel
  have eq (n : ℕ) (b : n ≤ 97) : a n = t n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | _ | _ | _ | j
      · rfl
      · rfl
      · rfl
      · rfl
      change next (a (j+1)) (a (j+2)) (a (j+3)) = t (j+4)
      rw [ih _ (by omega) (by omega), ih _ (by omega) (by omega), ih _ (by omega) (by omega)]
      obtain ⟨e, hit, miss⟩ := check ⟨j, by omega⟩
      dsimp only at e miss
      apply IsLeast.csInf_eq
      constructor
      · rw [e]
        exact ⟨by omega, by simpa [ok] using hit⟩
      · rintro m ⟨hm, hg⟩
        by_contra ht
        apply miss (m - t (j+3) - 1) (by omega)
        unfold ok
        rw [show t (j+3)+1+(m-t (j+3)-1) = m by omega]
        simpa using hg
  have bad := h 97 (by decide)
  simp only [eq 97 (by decide), eq (97-1) (by decide), eq (97-14) (by decide),
    eq (97-15) (by decide)] at bad
  exact absurd bad (by decide +kernel)
