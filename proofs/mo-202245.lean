import OMAStatements.S_mo_202245

theorem OMA.solution : type_of% @OMA.S_mo_202245.main := by
  intro V W M _ _ _ x hx G _ _ hVW R hR
  rcases hVW with ⟨K, _, _, φ, _, hWK, hVker⟩
  let RK : Submonoid (M × K) :=
    { carrier := {p | ∃ g : G, (p.1, g) ∈ R ∧ φ g = p.2}
      one_mem' := ⟨1, R.one_mem, map_one φ⟩
      mul_mem' := fun ⟨g1, hg1, hφ1⟩ ⟨g2, hg2, hφ2⟩ =>
        ⟨g1 * g2, R.mul_mem hg1 hg2, by simp [map_mul, hφ1, hφ2]⟩ }
  have hRK : OMA.S_mo_202245.IsRelMorphism RK := by
    intro m
    rcases hR m with ⟨g, hg⟩
    exact ⟨φ g, g, hg, rfl⟩
  let RV : Submonoid (OMA.S_mo_202245.VKernel W M × φ.ker) :=
    { carrier := {p | (p.1.1, p.2.1) ∈ R}
      one_mem' := R.one_mem
      mul_mem' := fun ha hb => R.mul_mem ha hb }
  have hRV : OMA.S_mo_202245.IsRelMorphism RV := by
    intro y
    have hyK : (y.1, (1 : K)) ∈ RK := y.2 K hWK RK hRK
    rcases hyK with ⟨g, hgR, hφg⟩
    exact ⟨⟨g, hφg⟩, hgR⟩
  exact hx φ.ker hVker RV hRV
