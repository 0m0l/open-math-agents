import OMAStatements.S_mo_173207

open OMA.S_mo_173207

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_173207.main) := by
  intro h
  let f : C(I, Disk) := ⟨fun t => (t, 0), by fun_prop⟩
  let g : C(I, Disk) := ⟨fun t => (t, ⟨(t : ℝ) * (unitInterval.symm t : ℝ),
      unitInterval.mul_mem t.2 (unitInterval.symm t).2⟩), by
    refine Continuous.prodMk continuous_id ?_
    exact Continuous.subtype_mk (Continuous.mul continuous_subtype_val
      (continuous_subtype_val.comp unitInterval.continuous_symm)) _⟩
  have hA : (((0 : I), (0 : I)) : Disk) ≠ ((1 : I), (0 : I)) := by
    intro e
    have := congrArg (fun p : Disk => (p.1 : ℝ)) e
    simp at this
  have hf : Function.Injective f := by
    intro a b e
    exact congrArg Prod.fst e
  have hg : Function.Injective g := by
    intro a b e
    exact congrArg Prod.fst e
  have hg0 : g 0 = ((0 : I), (0 : I)) := by
    refine Prod.ext rfl (Subtype.ext ?_)
    simp [g]
  have hg1 : g 1 = ((1 : I), (0 : I)) := by
    refine Prod.ext rfl (Subtype.ext ?_)
    simp [g]
  obtain ⟨H, -, -, hfix, himg⟩ := h ((0 : I), (0 : I)) ((1 : I), (0 : I)) hA
    (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inl rfl))) f g hf hg rfl rfl hg0 hg1
  let m : I := ⟨1 / 2, by constructor <;> norm_num⟩
  have hm : g m ∈ H 1 '' Set.range f := by
    rw [himg]
    exact Set.mem_range_self m
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hm
  rw [hfix 1 (f t) (Or.inr (Or.inr (Or.inl rfl)))] at ht
  have := congrArg (fun p : Disk => (p.2 : ℝ)) ht
  simp [f, g, m] at this
  norm_num at this
