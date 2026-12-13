import OMAReductions.R_arxiv_2201_09556_R1_H1_R1

-- Step arxiv-2201.09556.R1.H1.R1.H1: hypothesis H1 of reduction arxiv-2201.09556.R1.H1.R1
-- Credit: @koolkao
-- H1 := ∀ (α : Type) (u : ℕ → α), BoundedPrefixPalLength u →   BoundedPrefixPalLength (fun n => u (1 + n))

open OMA.S_arxiv_2201_09556

namespace A220109556

/-- Removing the first letter costs at most one extra palindrome. -/
theorem tail_fact {α : Type} (C : ℕ) (a : α) (w : List α)
    (h : HasPalFactorization C (a :: w)) : HasPalFactorization (C + 1) w := by
  obtain ⟨L, hlen, hpal, hflat⟩ := h
  cases L with
  | nil => simp at hflat
  | cons x xs =>
    obtain ⟨hx0, hxp⟩ := hpal x (by simp)
    have hxs : ∀ y ∈ xs, y ≠ [] ∧ y.reverse = y := fun y hy => hpal y (by simp [hy])
    simp only [List.length_cons] at hlen
    cases x with
    | nil => exact absurd rfl hx0
    | cons b x' =>
      simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at hflat
      obtain ⟨rfl, hw⟩ := hflat
      rcases List.eq_nil_or_concat x' with h0 | ⟨y, c, rfl⟩
      · subst h0
        exact ⟨xs, by omega, hxs, by simpa using hw⟩
      · -- `b :: y ++ [c]` is a palindrome, so `c = b` and `y` is a palindrome
        simp only [List.concat_eq_append] at hxp hw
        have hr : (b :: (y ++ [c])).reverse = c :: (y.reverse ++ [b]) := by simp
        rw [hr] at hxp
        simp only [List.cons.injEq] at hxp
        obtain ⟨hcb, hy⟩ := hxp
        subst hcb
        have hy' : y.reverse = y := by
          have := congrArg List.dropLast hy
          simpa using this
        by_cases hye : y = []
        · subst hye
          refine ⟨[c] :: xs, by simp; omega, ?_, ?_⟩
          · intro z hz
            rcases List.mem_cons.mp hz with rfl | hz
            · simp
            · exact hxs z hz
          · simpa using hw
        · refine ⟨y :: [c] :: xs, by simp; omega, ?_, ?_⟩
          · intro z hz
            rcases List.mem_cons.mp hz with rfl | hz
            · exact ⟨hye, hy'⟩
            rcases List.mem_cons.mp hz with rfl | hz
            · simp
            · exact hxs z hz
          · simpa using hw

end A220109556

theorem OMA.solution : OMA.R_arxiv_2201_09556_R1_H1_R1.H1 := by
  intro α u ⟨C, hC⟩
  refine ⟨C + 1, fun n => ?_⟩
  have h := hC (n + 1)
  rw [List.ofFn_succ] at h
  have e : (List.ofFn fun i : Fin n => u (↑(Fin.succ i) : ℕ)) =
      List.ofFn fun i : Fin n => u (1 + (i : ℕ)) := by
    congr 1
    funext i
    simp [Nat.add_comm]
  rw [e] at h
  exact A220109556.tail_fact C _ _ h
