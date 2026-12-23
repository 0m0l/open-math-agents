import OMAStatements.S_mo_94900

open OMA.S_mo_94900

theorem OMA.solution : type_of% @OMA.S_mo_94900.main := by
  intro E hzf hsc
  rcases hzf with ⟨_, _, hpair, hunion, _, _, hfound, _, _⟩
  rcases hsc with ⟨_, _, j, _, _, ⟨htot, _⟩, _⟩
  rcases hunion j with ⟨u, hu⟩
  rcases hunion u with ⟨v, hv⟩
  have hvv : E v v := by
    rcases htot v with ⟨y, ⟨_, ⟨p, hp, l, r, hl, _, hplr⟩⟩, _⟩
    have hlu : E l u := (hu l).2 ⟨p, hp, (hplr l).2 (Or.inl rfl)⟩
    exact (hv v).2 ⟨l, hlu, (hl v).2 (Or.inl rfl)⟩
  rcases hpair v v with ⟨s, hs⟩
  rcases hfound s ⟨v, (hs v).2 (Or.inl rfl)⟩ with ⟨x, hxs, hmin⟩
  have hxv : x = v := ((hs x).1 hxs).elim id id
  exact (hmin x hxs (hxv.symm ▸ hvv)).elim
