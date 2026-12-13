import OMAStatements.S_mo_444294

open OMA.S_mo_444294

theorem OMA.solution : type_of% @OMA.S_mo_444294.main := by
  intro G _
  refine { refl := ?_, trans := ?_, antisymm := ?_ }
  · intro x
    exact ⟨le_rfl, fun h hh => ⟨1, x.N.one_mem, h, hh, (one_mul h).symm⟩⟩
  · intro x y z hxy hyz
    refine ⟨hyz.1.trans hxy.1, fun h hh => ?_⟩
    obtain ⟨n, hn, h', hh', rfl⟩ := hxy.2 h hh
    obtain ⟨n', hn', h'', hh'', rfl⟩ := hyz.2 h' hh'
    exact ⟨n * n', x.N.mul_mem hn (hxy.1 hn'), h'', hh'', (mul_assoc _ _ _).symm⟩
  · intro x y hxy hyx
    have hN : x.N = y.N := le_antisymm hyx.1 hxy.1
    have hH : x.H = y.H := by
      apply le_antisymm
      · intro h hh
        obtain ⟨n, hn, h', hh', rfl⟩ := hxy.2 h hh
        exact y.H.mul_mem (y.le (hN ▸ hn)) hh'
      · intro h hh
        obtain ⟨n, hn, h', hh', rfl⟩ := hyx.2 h hh
        exact x.H.mul_mem (x.le (hN ▸ hn)) hh'
    cases x; cases y
    simp only at hN hH
    subst hN; subst hH
    rfl
