import OMAReductions.R_oeis_a143589_R1

-- Step oeis-a143589.R1.H1: hypothesis H1 of reduction oeis-a143589.R1
-- Row n+1 has length (row n).sum, and all row entries are 1 or 2, so
-- L(n+1) = c1 + 2 c2 and L(n) = c1 + c2, giving 2 L(n+1) - 3 L(n) = c2 - c1.

open OMA.S_oeis_a143589 in
theorem OMA.solution : OMA.R_oeis_a143589_R1.H1 := by
  have hlen : ∀ (t : ℕ) (l : List ℕ), (expand t l).length = l.sum := by
    intro t l
    unfold expand
    rw [List.length_flatMap]
    have : (List.map (fun a => (List.replicate (l.getD a 0)
        (if a % 2 = 0 then t else 3 - t)).length) (List.range l.length)) = l := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp [List.getElem?_eq_getElem h2]
    rw [this]
  have hmem : ∀ (t : ℕ) (l : List ℕ), t = 1 ∨ t = 2 → ∀ x ∈ expand t l, x = 1 ∨ x = 2 := by
    intro t l ht x hx
    unfold expand at hx
    simp only [List.mem_flatMap, List.mem_range, List.mem_replicate] at hx
    obtain ⟨i, _, _, rfl⟩ := hx
    split_ifs <;> omega
  have hrow : ∀ n, ∀ x ∈ row n, x = 1 ∨ x = 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n, ih with
      | 0, _ => simp [row]
      | 1, _ => simp [row]
      | k + 2, _ =>
        show ∀ x ∈ expand (s (k + 2)) (row (k + 1)), x = 1 ∨ x = 2
        apply hmem
        unfold s; split_ifs <;> simp
  have hcount : ∀ l : List ℕ, (∀ x ∈ l, x = 1 ∨ x = 2) →
      l.sum = l.count 1 + 2 * l.count 2 ∧ l.length = l.count 1 + l.count 2 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro h
      have ha := h a (by simp)
      obtain ⟨h1, h2⟩ := ih (fun x hx => h x (by simp [hx]))
      rcases ha with rfl | rfl <;> simp [List.sum_cons] <;> omega
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hL : L (k + 1 + 1) = (row (k + 1)).sum := by
    show (row (k + 2)).length = _
    exact hlen _ _
  obtain ⟨hs, hl⟩ := hcount (row (k + 1)) (hrow _)
  have hL2 : L (k + 1) = (row (k + 1)).length := rfl
  rw [hL, hL2, hs, hl]
  push_cast
  ring
