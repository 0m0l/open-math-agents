import OMAStatements.S_mo_376066

open OMA.S_mo_376066
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_376066.main := by
  intro A _ _ G K n
  classical
  let F := HomInto G
  let S := K.sc n
  let T := (termwiseHom G K).sc n
  change ∃ (e : T.cycles ≅ F.obj S.cycles)
    (compare : T.homology ⟶ F.obj S.homology)
    (b : F.obj (kernel S.homologyπ) ⟶ T.homology),
    e.hom ≫ F.map S.iCycles = T.iCycles ∧
    T.homologyπ ≫ compare = e.hom ≫ F.map S.homologyπ ∧
    b = F.map (kernel.ι S.homologyπ) ≫ e.inv ≫ T.homologyπ ∧
    (∀ x : T.homology, compare x = 0 ↔ ∃ y : F.obj (kernel S.homologyπ), b y = x) ∧
    (∀ y : F.obj (kernel S.homologyπ), b y = 0 ↔
      ∃ a : F.obj S.X₁, F.map S.toCycles a = F.map (kernel.ι S.homologyπ) y) ∧
    (∀ x : F.obj S.homology, (∃ h : T.homology, compare h = x) ↔
      ∃ z : F.obj S.cycles, F.map S.homologyπ z = x)
  have hg : T.g = F.map S.g := rfl
  have hf : T.f = F.map S.f := rfl
  let hk := KernelFork.mapIsLimit _ S.cyclesIsKernel F
  let e : T.cycles ≅ F.obj S.cycles := (T.isoCyclesOfIsLimit hk).symm
  have he : e.hom ≫ F.map S.iCycles = T.iCycles :=
    T.isoCyclesOfIsLimit_inv_ι hk
  have ht : T.toCycles ≫ e.hom = F.map S.toCycles := by
    apply (cancel_mono (F.map S.iCycles)).mp
    have h1 : (T.toCycles ≫ e.hom) ≫ F.map S.iCycles = T.toCycles ≫ T.iCycles := by
      rw [Category.assoc, he] <;> rfl
    have h2 : F.map S.toCycles ≫ F.map S.iCycles = F.map S.f := by
      rw [← F.map_comp, S.toCycles_i]
    exact h1.trans (T.toCycles_i.trans (hf.trans h2.symm))
  have hw : T.toCycles ≫ (e.hom ≫ F.map S.homologyπ) = 0 := by
    rw [← Category.assoc, ht]
    change F.map S.toCycles ≫ F.map S.homologyπ = 0
    rw [← F.map_comp, S.toCycles_comp_homologyπ, F.map_zero]
  let q := T.descHomology _ hw
  let b := F.map (kernel.ι S.homologyπ) ≫ e.inv ≫ T.homologyπ
  have hq : T.homologyπ ≫ q = e.hom ≫ F.map S.homologyπ :=
    T.π_descHomology _ hw
  have hq' (z : T.cycles) : q (T.homologyπ z) = F.map S.homologyπ (e.hom z) :=
    congrArg (fun f : T.cycles ⟶ F.obj S.homology => f z) hq
  have hh (z : T.cycles) : e.inv (e.hom z) = z :=
    congrArg (fun f : T.cycles ⟶ T.cycles => f z) e.hom_inv_id
  have hi (z : F.obj S.cycles) : e.hom (e.inv z) = z :=
    congrArg (fun f : F.obj S.cycles ⟶ F.obj S.cycles => f z) e.inv_hom_id
  have ht' (a : F.obj S.X₁) : e.hom (T.toCycles a) = F.map S.toCycles a :=
    congrArg (fun f : F.obj S.X₁ ⟶ F.obj S.cycles => f a) ht
  have hsurj : Function.Surjective T.homologyπ :=
    (AddCommGrpCat.epi_iff_surjective _).mp inferInstance
  have hex : Function.Exact T.toCycles T.homologyπ :=
    (ShortComplex.ab_exact_iff_function_exact
      (ShortComplex.mk T.toCycles T.homologyπ T.toCycles_comp_homologyπ)).mp
      (ShortComplex.exact_of_g_is_cokernel _ T.homologyIsCokernel)
  have hkzero : F.map (kernel.ι S.homologyπ) ≫ F.map S.homologyπ = 0 := by
    rw [← F.map_comp, kernel.condition, F.map_zero]
  have hexk : Function.Exact (F.map (kernel.ι S.homologyπ)) (F.map S.homologyπ) :=
    (ShortComplex.ab_exact_iff_function_exact
      (ShortComplex.mk _ _ hkzero)).mp
      (ShortComplex.exact_of_f_is_kernel _
        (KernelFork.mapIsLimit _ (kernelIsKernel S.homologyπ) F))
  refine ⟨e, q, b, he, hq, rfl, ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨z, rfl⟩ := hsurj x
      have hz := (hq' z).symm.trans hx
      obtain ⟨y, hy⟩ := (hexk (e.hom z)).mp hz
      refine ⟨y, ?_⟩
      change T.homologyπ (e.inv (F.map (kernel.ι S.homologyπ) y)) = T.homologyπ z
      rw [hy, hh]
    · rintro ⟨y, rfl⟩
      change q (T.homologyπ (e.inv (F.map (kernel.ι S.homologyπ) y))) = 0
      rw [hq', hi]
      exact (hexk _).mpr ⟨y, rfl⟩
  · intro y
    change T.homologyπ (e.inv (F.map (kernel.ι S.homologyπ) y)) = 0 ↔ _
    rw [hex]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      exact (ht' a).symm.trans ((congrArg (fun z : T.cycles => e.hom z) ha).trans (hi _))
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      rw [← ha, ← ht', hh]
  · intro x
    constructor
    · rintro ⟨h, rfl⟩
      obtain ⟨z, rfl⟩ := hsurj h
      exact ⟨e.hom z, (hq' z).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨T.homologyπ (e.inv z), by rw [hq', hi]⟩
