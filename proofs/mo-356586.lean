import OMAStatements.S_mo_356586

-- Term-mode skeleton: regularity of V a by Nat.rec, splitting q into 0, 1 and q+2;
-- the cast mismatch in the les step is closed by convert using 1 and omega.
theorem OMA.solution : type_of% @OMA.S_mo_356586.main := fun V F d i g sp se l =>
  have r : ∀ a, OMA.S_mo_356586.Regular (V a) (a+3) := Nat.rec (by simpa using i) fun a ih => by
    have h := sp a _ (g a _ ih)
    rintro (_|_|q) hq
    · omega
    · exact se a _ (h _ hq _ (by omega))
    · convert l a _ _ q.succ_pos (ih _ q.succ_pos) (h _ hq _ (by omega)) using 1; omega
  fun a => ⟨r a, (sp a _ (g a _ (r a)) · · _ le_rfl), g a _ (r a)⟩
