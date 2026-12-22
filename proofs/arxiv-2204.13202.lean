import OMAStatements.S_arxiv_2204_13202

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_13202.main := by
  classical
  intro k K A _ _ _ _ _ _ S
  let b := Module.finBasis K A
  let T1 : Set K := Set.range (fun i => b.repr 1 i)
  let T2 : Set K := Set.range (fun p : _ × _ × _ => b.repr (b p.1 * b p.2.1) p.2.2)
  let T3 : Set K := ⋃ s ∈ (S : Set A), Set.range (fun i => b.repr s i)
  let T : Set K := T1 ∪ T2 ∪ T3
  have hT_fin : T.Finite :=
    ((Set.finite_range _).union (Set.finite_range _)).union
      (S.finite_toSet.biUnion fun _ _ => Set.finite_range _)
  let K₀ : IntermediateField k K := IntermediateField.adjoin k T
  have hK₀_fg : K₀.FG := IntermediateField.fg_adjoin_of_finite hT_fin
  let M₀ : Submodule K₀ A := Submodule.span K₀ (Set.range b)
  have hb_mem : ∀ i, b i ∈ M₀ := fun i => Submodule.subset_span ⟨i, rfl⟩
  have h_repr_mem : ∀ x : A, (∀ i, b.repr x i ∈ K₀) → x ∈ M₀ := by
    intro x hx
    rw [← b.sum_repr x]
    refine Submodule.sum_mem M₀ fun i _ => ?_
    let c : K₀ := ⟨b.repr x i, hx i⟩
    have hc : b.repr x i • b i = c • b i := by
      simpa [c] using IsScalarTower.algebraMap_smul K c (b i)
    rw [hc]
    exact M₀.smul_mem c (hb_mem i)
  have h1_mem : (1 : A) ∈ M₀ :=
    h_repr_mem 1 fun i => IntermediateField.subset_adjoin k T (Or.inl (Or.inl ⟨i, rfl⟩))
  have hS_mem : ∀ s ∈ S, s ∈ M₀ := fun s hs =>
    h_repr_mem s fun i => IntermediateField.subset_adjoin k T (Or.inr (Set.mem_biUnion hs ⟨i, rfl⟩))
  have hmul_bb : ∀ i j, b i * b j ∈ M₀ := fun i j =>
    h_repr_mem (b i * b j) fun m =>
      IntermediateField.subset_adjoin k T (Or.inl (Or.inr ⟨(i, j, m), rfl⟩))
  have hmul_b : ∀ i, ∀ y ∈ M₀, b i * y ∈ M₀ := by
    intro i y hy
    refine Submodule.span_induction (p := fun y _ => b i * y ∈ M₀) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨j, rfl⟩
      exact hmul_bb i j
    · simp
    · intro u v _ _ hu hv
      rw [mul_add]
      exact M₀.add_mem hu hv
    · intro c u _ hu
      rw [Algebra.mul_smul_comm]
      exact M₀.smul_mem c hu
  have hmul_mem : ∀ {x y : A}, x ∈ M₀ → y ∈ M₀ → x * y ∈ M₀ := by
    intro x y hx hy
    refine Submodule.span_induction (p := fun x _ => x * y ∈ M₀) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      exact hmul_b i y hy
    · simp
    · intro u v _ _ hu hv
      rw [add_mul]
      exact M₀.add_mem hu hv
    · intro c u _ hu
      rw [Algebra.smul_mul_assoc]
      exact M₀.smul_mem c hu
  let A₀ : Subalgebra K₀ A :=
    { carrier := M₀
      one_mem' := h1_mem
      mul_mem' := fun hx hy => hmul_mem hx hy
      zero_mem' := M₀.zero_mem
      add_mem' := fun hx hy => M₀.add_mem hx hy
      algebraMap_mem' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact M₀.smul_mem c h1_mem }
  let b₀_vec : _ → A₀ := fun i => ⟨b i, hb_mem i⟩
  have hli : LinearIndependent K₀ b₀_vec := by
    have hliA : LinearIndependent K₀ (A₀.toSubmodule.subtype ∘ b₀_vec) := by
      change LinearIndependent K₀ b
      exact b.linearIndependent.restrict_scalars' K₀
    exact LinearIndependent.of_comp A₀.toSubmodule.subtype hliA
  have hsp : ⊤ ≤ Submodule.span K₀ (Set.range b₀_vec) := by
    intro x _
    have hx : (x : A) ∈ M₀ := x.2
    have hmap : Submodule.map A₀.toSubmodule.subtype (Submodule.span K₀ (Set.range b₀_vec)) = M₀ := by
      rw [Submodule.map_span]
      congr 1
      ext y
      simp [b₀_vec]
    have hx' : (x : A) ∈ Submodule.map A₀.toSubmodule.subtype (Submodule.span K₀ (Set.range b₀_vec)) := by
      rw [hmap]
      exact hx
    rcases hx' with ⟨y, hy, hyx⟩
    have hxy : y = x := Subtype.ext hyx
    simpa [hxy] using hy
  let b₀ : Module.Basis _ K₀ A₀ := Module.Basis.mk hli hsp
  let f₀ : K ⊗[K₀] A₀ →ₐ[K₀] A :=
    Algebra.TensorProduct.lift
      ((Algebra.ofId K A).restrictScalars K₀)
      A₀.val
      (fun x a => Algebra.commutes x (a : A))
  let f : K ⊗[K₀] A₀ →ₐ[K] A :=
    { toRingHom := f₀.toRingHom
      commutes' := fun r => by
        change f₀ (algebraMap K (K ⊗[K₀] A₀) r) = algebraMap K A r
        rw [Algebra.TensorProduct.algebraMap_apply]
        dsimp [f₀]
        erw [Algebra.TensorProduct.lift_tmul]
        simp }
  have hf_apply : ∀ (x : K) (a : A₀), f (x ⊗ₜ[K₀] a) = x • (a : A) := by
    intro x a
    change f₀ (x ⊗ₜ[K₀] a) = x • (a : A)
    dsimp [f₀]
    erw [Algebra.TensorProduct.lift_tmul]
    simp [Algebra.smul_def]
  have hf_bij : Function.Bijective f := by
    let B := b₀.baseChange K
    let g := B.equiv b (Equiv.refl _)
    have hfg : f.toLinearMap = g.toLinearMap := by
      refine B.ext fun i => ?_
      dsimp [B, g]
      rw [Module.Basis.equiv_apply]
      erw [Module.Basis.baseChange_apply]
      change f (1 ⊗ₜ[K₀] b₀ i) = b i
      rw [hf_apply, one_smul]
      simp [b₀, b₀_vec]
    have hbij : Function.Bijective f.toLinearMap := by
      rw [hfg]
      exact g.bijective
    exact hbij
  exact ⟨K₀, hK₀_fg, A₀, hS_mem, AlgEquiv.ofBijective f hf_bij, hf_apply⟩
