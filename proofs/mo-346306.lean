import OMAStatements.S_mo_346306

open OMA.S_mo_346306

theorem OMA.solution : type_of% @OMA.S_mo_346306.main := by
  intro R _ a f g n
  induction n with
  | zero =>
    simp [C]
    ring
  | succ n ih =>
    have hstep : ∀ h : ℕ → R, C a h (n + 1) = C a h n + (1 - a) * h n + a * h (n + 1) := by
      intro h
      simp only [C, Finset.sum_range_succ]
      ring
    rw [hstep f, hstep g,
      hstep (fun i => f i * C a g i + C a f i * g i - (2 * a - 1) * f i * g i),
      eq_sub_of_add_eq ih.symm, hstep f, hstep g]
    ring
