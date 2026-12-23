import OMAStatements.S_mo_109229

theorem OMA.solution : type_of% @OMA.S_mo_109229.main := by
  intro n r hn hr
  let B (d s : ℕ) := (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(s : ℤ)) s).filter
    (fun x => ∑ i, |x i| ≤ (s : ℤ))
  have he : {x : Fin n → ℤ | ∑ i, |x i| ≤ (r : ℤ)} = (B n r : Set (Fin n → ℤ)) := by
    ext x
    simp [B, Fintype.mem_piFinset]
    intro h i
    exact abs_le.mp ((Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)).trans h)
  rw [he, Set.ncard_coe_finset]
  clear he
  revert r
  revert n
  dsimp only [B]
  decide +kernel
