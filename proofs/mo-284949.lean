import OMAStatements.S_mo_284949

-- v = p.piecewise d u differs from u only on the finite set p, so it is measurable and a.e. equal
-- to u; the second part is Measure.eqOn_open_of_ae_eq.
open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_284949.main := fun _ _ hΩ => ⟨fun p _ _ d hu => ⟨_, hu.measurable_of_countable_ne (p.countable_toSet.mono fun _ => Not.imp_symm (Eq.symm ∘ p.piecewise_eq_of_notMem _ _)), (p.countable_toSet.ae_notMem _).mono fun _ => p.piecewise_eq_of_notMem _ _, fun _ => p.piecewise_eq_of_mem d _⟩, fun _ _ a b h => Measure.eqOn_open_of_ae_eq h hΩ a b⟩
