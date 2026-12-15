import OMAStatements.S_mo_391668

-- Label each point of the segment by a permutation whose first coordinate
-- belongs to its support. The two cyclic permutations have disjoint fibers.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_391668.main) := by
  intro h
  let label (x : stdSimplex ℝ (Fin 2)) : Equiv.Perm (Fin 2) :=
    if x.val 0 = 0 then Equiv.swap 0 1 else 1
  have order : ∀ (p : Equiv.Perm (Fin 2)) (s : Finset (Fin 2)), p 0 ∈ s →
      ∀ i : Fin 2, p i ∈ s ↔ i.val < s.card := by decide
  obtain ⟨p, x, hx⟩ := h 1 (fun p => {x | label x = p}) (by
    intro s _ x hs
    refine ⟨label x, order _ _ ?_, rfl⟩
    by_contra hn
    have e := hs _ hn
    have total := x.2.2
    rw [Fin.sum_univ_two] at total
    by_cases h0 : x.val 0 = 0 <;> simp [label, h0] at e <;> linarith)
  have e : label x = p := hx p ⟨0, by simp⟩
  have f : label x = (Equiv.addRight 1).trans p := hx _ ⟨1, fun _ => rfl⟩
  exact (by decide : (0 : Fin 2) ≠ 1) (p.injective (Equiv.congr_fun (e.symm.trans f) 0))
