import OMAStatements.S_mo_275093

theorem OMA.solution : type_of% @OMA.S_mo_275093.main := by
  intro V G hG u w
  obtain ⟨c⟩ := hG
  have key : ∀ (a b : V) (p : G.Walk a b),
      OMA.S_mo_275093.walkSign (fun _ _ => (-1 : ℤ)) p = if c a = c b then 1 else -1 := by
    intro a b p
    induction p with
    | nil => simp [OMA.S_mo_275093.walkSign]
    | @cons x y z h p ih =>
      simp only [OMA.S_mo_275093.walkSign, ih]
      have hne : c x ≠ c y := c.valid h
      generalize c x = i at hne
      generalize c y = j at hne
      generalize c z = k
      revert i j k; decide
  rw [key]; simp
