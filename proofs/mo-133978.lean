import OMAStatements.S_mo_133978

open OMA.S_mo_133978
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

namespace OMA.P_mo_133978

universe u v

section
variable {C : Type v} [Category.{u} C] (J : GrothendieckTopology C)
variable [HasSheafify J AddCommGrpCat.{u}]
variable [HasExt.{u} (Sheaf J AddCommGrpCat.{u})]
variable [EnoughInjectives (Sheaf J AddCommGrpCat.{u})]

noncomputable abbrev L :=
  yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
    presheafToSheaf J AddCommGrpCat.{u}

noncomputable abbrev adj :=
  (AddCommGrpCat.adj.whiskerRight Cᵒᵖ).comp (sheafificationAdjunction J AddCommGrpCat.{u})

noncomputable def ev (U : C) (F : Sheaf J AddCommGrpCat.{u}) :
    ((L J).obj U ⟶ F) ≃ F.obj.obj (op U) :=
  ((adj J).homEquiv (yoneda.obj U) F).trans yonedaEquiv

lemma ev_left {U V : C} (f : V ⟶ U) {F : Sheaf J AddCommGrpCat.{u}}
    (g : (L J).obj U ⟶ F) :
    ev J V F ((L J).map f ≫ g) = F.obj.map f.op (ev J U F g) := by
  unfold ev
  rw [Equiv.trans_apply, Equiv.trans_apply]
  change yonedaEquiv (((adj J).homEquiv _ _) (((_ ⋙ _).map (yoneda.map f)) ≫ g)) = _
  rw [Adjunction.homEquiv_naturality_left]
  exact (yonedaEquiv_naturality _ _).symm

lemma ev_right {U : C} {F G : Sheaf J AddCommGrpCat.{u}}
    (g : (L J).obj U ⟶ F) (f : F ⟶ G) :
    ev J U G (g ≫ f) = f.hom.app _ (ev J U F g) := by
  unfold ev
  rw [Equiv.trans_apply, Equiv.trans_apply, Adjunction.homEquiv_naturality_right,
    yonedaEquiv_comp]
  rfl

set_option maxHeartbeats 800000 in
lemma kill
    (locally : ∀ (F G : Sheaf J AddCommGrpCat.{u}) (f : F ⟶ G), Epi f →
      Presheaf.IsLocallySurjective J f.hom) {Good : C → Prop}
    (cover : ∀ (U : C), Good U → ∀ R : Sieve U, R ∈ J U →
      ∃ (V : C) (f : V ⟶ U), Good V ∧ R f)
    (n : ℕ) (F : Sheaf J AddCommGrpCat.{u}) (U : C) (hU : Good U)
    (a : Ext ((L J).obj U) F (n+1)) :
    ∃ (V : C) (f : V ⟶ U), Good V ∧
      (Ext.mk₀ ((L J).map f)).comp a (zero_add _) = 0 := by
  induction n generalizing F U with
  | zero =>
    let S : ShortComplex (Sheaf J AddCommGrpCat.{u}) := ShortComplex.mk _ _ (cokernel.condition (Injective.ι F))
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
    obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₁ ((L J).obj U) (S := S) hS a
      (Ext.eq_zero_of_injective _) (rfl : 0+1 = 1)
    obtain ⟨g, rfl⟩ := Ext.addEquiv₀.symm.surjective b
    change (Ext.mk₀ g).comp hS.extClass (zero_add 1) = a at hb
    haveI : Epi S.g := hS.epi_g
    haveI : Presheaf.IsLocallySurjective J S.g.hom := locally _ _ _ inferInstance
    obtain ⟨V, f, hV, t, ht⟩ := cover U hU
      (Presheaf.imageSieve S.g.hom (ev J U S.X₃ g))
      (Presheaf.imageSieve_mem J S.g.hom _)
    let k := (ev J V S.X₂).symm t
    have hk : k ≫ S.g = (L J).map f ≫ g := by
      apply (ev J V S.X₃).injective
      rw [ev_right, ev_left, Equiv.apply_symm_apply]
      exact ht
    refine ⟨V, f, hV, ?_⟩
    change (Ext.mk₀ ((L J).map f)).comp a (zero_add 1) = 0
    rw [← hb, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
    rw [← hk, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
      hS.comp_extClass, Ext.comp_zero]
  | succ n ih =>
    let S : ShortComplex (Sheaf J AddCommGrpCat.{u}) := ShortComplex.mk _ _ (cokernel.condition (Injective.ι F))
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
    obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₁ ((L J).obj U) (S := S) hS a
      (Ext.eq_zero_of_injective _) (rfl : (n+1)+1 = _)
    obtain ⟨V, f, hV, hf⟩ := ih S.X₃ U hU b
    refine ⟨V, f, hV, ?_⟩
    rw [← hb, ← Ext.comp_assoc _ _ _ (zero_add (n+1)) (rfl : (n+1) + 1 = _ ) (by omega), hf]
    simp

end

lemma coverField (K : Type u) [Field K] {X : Scheme.{u}}
    (U : X.Etale) (hU : Nonempty U.left) (R : Sieve U)
    (hR : R ∈ X.smallEtaleTopology U) :
    ∃ (V : X.Etale) (f : V ⟶ U), Nonempty V.left ∧ R f := by
  obtain ⟨I, Z, g, rfl⟩ := R.exists_eq_ofArrows
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff] at hR
  have hx : hU.some ∈ ⋃ i, Set.range (g i).left := by rw [hR]; trivial
  obtain ⟨i, y, hy⟩ := Set.mem_iUnion.mp hx
  exact ⟨Z i, g i, ⟨y⟩, Sieve.ofArrows_mk _ _ i⟩

lemma finiteAffine (K : Type u) [Field K] {A : Scheme.{u}} [IsAffine A]
    (f : A ⟶ Spec (CommRingCat.of K)) [Etale f] : IsFinite f := by
  let e := A.isoSpec
  have h : Etale (e.inv ≫ f) := inferInstance
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (e.inv ≫ f)
  rw [← hφ, HasRingHomProperty.Spec_iff (P := @Etale)] at h
  algebraize [φ.hom]
  have : Algebra.Etale K Γ(A, ⊤) := h
  have : Module.Finite K Γ(A, ⊤) := .of_quasiFinite
  have hf : IsFinite (Spec.map φ) := (IsFinite.SpecMap_iff φ).2 (by
    change φ.hom.Finite
    rwa [← φ.hom.algebraMap_toAlgebra, RingHom.finite_algebraMap])
  rw [hφ] at hf
  letI := hf
  have hcomp : IsFinite (e.hom ≫ e.inv ≫ f) := inferInstance
  simpa using hcomp

end OMA.P_mo_133978

open OMA.P_mo_133978

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_133978.main := by
  intro K _ X T F _ n hn P a
  have hT : Nonempty T.left := by
    let g := terminal.from (Scheme.Etale.mk (𝟙 X))
    exact ⟨g.left (Nonempty.some (inferInstance : Nonempty X))⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  obtain ⟨V, g, ⟨y⟩, hg⟩ := kill X.smallEtaleTopology
    (fun _ _ f hf => (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat f).mpr hf)
    (Good := fun U => Nonempty U.left) (coverField K) m F T hT a
  obtain ⟨R, f, hf, z, hz⟩ := Scheme.exists_Spec_apply_eq y
  letI := hf
  let W : X.Etale := Scheme.Etale.mk (f ≫ V.hom)
  let j : W ⟶ V := MorphismProperty.Over.homMk f rfl
  have hfin : IsFinite (f ≫ V.hom) := finiteAffine K _
  haveI : Nonempty (Spec R) := ⟨z⟩
  haveI : Subsingleton X := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have hsurj : Surjective (f ≫ V.hom) := by
    constructor
    intro x
    exact ⟨z, Subsingleton.elim (show X from (f ≫ V.hom) z) (show X from x)⟩
  refine ⟨W, hfin, hsurj, ?_⟩
  have h : terminal.from W = j ≫ g := Subsingleton.elim _ _
  change (P.map ((terminal.from W : W ⟶ T).op)) a = 0
  rw [h, op_comp, P.map_comp]
  change (P.map j.op) ((P.map g.op) a) = 0
  have hg' : (P.map g.op) a = 0 := hg
  rw [hg']
  exact map_zero (ConcreteCategory.hom (P.map j.op))
