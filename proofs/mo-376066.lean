import OMAStatements.S_mo_376066

open CategoryTheory CategoryTheory.Limits Opposite

namespace OMA.P376066

open OMA.S_mo_376066

universe u v

theorem build {A : Type u} [Category.{v} A] [Abelian A]
    (G : A) (K : ChainComplex A ℕ) (n : ℕ) : Comparison G K n := by
  classical
  let F := HomInto G
  let S := K.sc n
  let T := (termwiseHom G K).sc n
  change ∃ (e : T.cycles ≅ F.obj S.cycles)
    (compare : T.homology ⟶ F.obj S.homology)
    (fromBoundaries : F.obj (kernel S.homologyπ) ⟶ T.homology), _
  have hKer : IsLimit (KernelFork.ofι (F.map S.iCycles)
      (show F.map S.iCycles ≫ T.g = 0 by
        change F.map S.iCycles ≫ F.map S.g = 0
        rw [← F.map_comp, S.iCycles_g, F.map_zero])) :=
    isLimitForkMapOfIsLimit' F S.iCycles_g S.cyclesIsKernel
  let e : T.cycles ≅ F.obj S.cycles :=
    T.cyclesIsKernel.conePointUniqueUpToIso hKer
  have e_i : e.hom ≫ F.map S.iCycles = T.iCycles :=
    T.cyclesIsKernel.conePointUniqueUpToIso_hom_comp hKer WalkingParallelPair.zero
  have d_e : T.toCycles ≫ e.hom = F.map S.toCycles := by
    apply (cancel_mono (F.map S.iCycles)).1
    have hleft : (T.toCycles ≫ e.hom) ≫ F.map S.iCycles = T.f := by
      have h := congrArg (fun j : T.cycles ⟶ T.X₂ => T.toCycles ≫ j) e_i
      exact Eq.trans (Category.assoc _ _ _) (Eq.trans h T.toCycles_i)
    have hright : F.map S.toCycles ≫ F.map S.iCycles = T.f := by
      rw [← F.map_comp, S.toCycles_i]
      rfl
    exact hleft.trans hright.symm
  let q := F.map S.homologyπ
  have d_q : T.toCycles ≫ (e.hom ≫ q) = 0 := by
    rw [← Category.assoc, d_e]
    change F.map S.toCycles ≫ F.map S.homologyπ = 0
    rw [← F.map_comp, S.toCycles_comp_homologyπ, F.map_zero]
  let compare := T.descHomology (e.hom ≫ q) d_q
  let k := F.map (kernel.ι S.homologyπ)
  let fromBoundaries := k ≫ e.inv ≫ T.homologyπ
  have π_compare : T.homologyπ ≫ compare = e.hom ≫ q := T.π_descHomology _ _
  have qk : k ≫ q = 0 := by
    change F.map (kernel.ι S.homologyπ) ≫ F.map S.homologyπ = 0
    rw [← F.map_comp, kernel.condition, F.map_zero]
  have δ : fromBoundaries ≫ compare = 0 := by
    simp only [fromBoundaries, Category.assoc, π_compare, Iso.inv_hom_id_assoc, qk]
  have π_surj := (AddCommGrpCat.epi_iff_surjective T.homologyπ).mp inferInstance
  have e_surj := (AddCommGrpCat.epi_iff_surjective e.hom).mp inferInstance
  have e_inj := (AddCommGrpCat.mono_iff_injective e.hom).mp inferInstance
  have π_class (z : T.cycles) : compare (T.homologyπ z) = q (e.hom z) :=
    DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom π_compare) z
  have d_class (a : T.X₁) : e.hom (T.toCycles a) = F.map S.toCycles a :=
    DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom d_e) a
  have b_class (b : F.obj (kernel S.homologyπ)) :
      fromBoundaries b = T.homologyπ (e.inv (k b)) := rfl
  have bd_criterion (z : T.cycles) :
      T.homologyπ z = 0 ↔ ∃ a : T.X₁, T.toCycles a = z := by
    have hExact := ShortComplex.exact_of_g_is_cokernel
      (ShortComplex.mk T.toCycles T.homologyπ T.toCycles_comp_homologyπ)
      T.homologyIsCokernel
    constructor
    · intro hz
      exact ((ShortComplex.ab_exact_iff _).1 hExact) z hz
    · rintro ⟨a, rfl⟩
      exact (ShortComplex.mk T.toCycles T.homologyπ T.toCycles_comp_homologyπ).ab_zero_apply a
  refine ⟨e, compare, fromBoundaries, e_i, π_compare, rfl, ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨z, rfl⟩ := π_surj x
      rw [π_class] at hx
      have hz : (e.hom z : G ⟶ S.cycles) ≫ S.homologyπ = 0 := hx
      let b : F.obj (kernel S.homologyπ) :=
        (kernel.lift _ (e.hom z) hz : G ⟶ kernel S.homologyπ)
      have hb : k b = e.hom z := kernel.lift_ι _ _ _
      refine ⟨b, ?_⟩
      calc
        fromBoundaries b = T.homologyπ (e.inv (k b)) := b_class b
        _ = T.homologyπ (e.inv (e.hom z)) := congrArg (fun t => T.homologyπ (e.inv t)) hb
        _ = T.homologyπ z := congrArg (fun t => T.homologyπ t) <|
          DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom e.hom_inv_id) z
    · rintro ⟨b, rfl⟩
      exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom δ) b
  · intro b
    rw [b_class, bd_criterion]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      rw [← d_class, ha]
      exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom e.inv_hom_id) (k b)
    · rintro ⟨a, ha⟩
      refine ⟨a, e_inj ?_⟩
      calc
        e.hom (T.toCycles a) = F.map S.toCycles a := d_class a
        _ = k b := ha
        _ = e.hom (e.inv (k b)) :=
          (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom e.inv_hom_id) (k b)).symm
  · intro x
    constructor
    · rintro ⟨h, rfl⟩
      obtain ⟨z, rfl⟩ := π_surj h
      exact ⟨e.hom z, (π_class z).symm⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨w, rfl⟩ := e_surj z
      exact ⟨T.homologyπ w, π_class w⟩

end OMA.P376066

open OMA.S_mo_376066

theorem OMA.solution : type_of% @OMA.S_mo_376066.main := by
  intro A _ _ G K n
  exact OMA.P376066.build G K n
