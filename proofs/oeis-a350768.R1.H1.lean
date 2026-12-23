import OMAReductions.R_oeis_a350768_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_oeis_a350768

private theorem terms_length (t : ℕ) : (terms t).length = t + 1 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [terms, ih]

private theorem a_next (t : ℕ) : a (t + 2) = next (terms t) := by
  unfold a
  change ((next (terms (t+1)) :: next (terms t) :: terms t).reverse).getD (t+1) 0 = _
  rw [List.reverse_cons, List.reverse_cons]
  simp [List.getD_eq_getElem?_getD, terms_length]

theorem OMA.solution : OMA.R_oeis_a350768_R1.H1 := by
  intro t
  let L := terms t
  let k := L.count (L.getD 0 0)
  have hk : 0 < k := by
    have hn : L ≠ [] := by
      intro h
      have := terms_length t
      change L.length = t+1 at this
      rw [h] at this
      simp at this
    unfold k
    cases h : L with
    | nil => exact (hn h).elim
    | cons x xs => simp
  refine ⟨k, hk, ?_⟩
  rw [a_next]
  change (L.filter fun x => L.count x = k).length = k * (L.toFinset.filter fun x => L.count x = k).card
  have hf : (L.filter (fun x => L.count x = k)).toFinset =
      L.toFinset.filter (fun x => L.count x = k) := by
    ext x
    simp
  calc
    (L.filter (fun x => L.count x = k)).length =
        ∑ x ∈ (L.filter (fun x => L.count x = k)).toFinset,
          (L.filter (fun x => L.count x = k)).count x :=
      (List.sum_toFinset_count_eq_length _).symm
    _ = ∑ x ∈ L.toFinset.filter (fun x => L.count x = k), k := by
      rw [hf]
      apply Finset.sum_congr rfl
      intro x hx
      have hx' : L.count x = k := (Finset.mem_filter.mp hx).2
      simpa [hx'] using (List.count_filter (l := L) (a := x)
        (p := fun x => decide (L.count x = k)) (by simp [hx']))
    _ = _ := by simp [Nat.mul_comm]

