import OMAReductions.R_mo_317644_R1

/- Credit: @bigdegenenergy. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian OMA.S_mo_317644

namespace OMA.RepFinite

noncomputable section

private lemma fgZero {B : Type} [Ring B] (X : FGModuleCat B) :
    IsZero X ↔ Subsingleton X := by
  constructor
  · intro h
    have he : (𝟙 X : X ⟶ X) = 0 := h.eq_of_src _ _
    have hz (x : X) : x = 0 :=
      LinearMap.congr_fun (congrArg (fun f : X ⟶ X => f.hom.hom) he) x
    exact ⟨fun x y => (hz x).trans (hz y).symm⟩
  · intro h
    exact IsZero.of_full_of_faithful_of_isZero (ModuleCat.isFG B).ι X
      (ModuleCat.isZero_iff_subsingleton.mpr (show Subsingleton X.obj from h))

private def biprodEquiv {B : Type} [Ring B] [IsNoetherianRing B] (U W : FGModuleCat B) :
    (↑(U ⊞ W) : Type) ≃ₗ[B] (U × W) := by
  let f : (U ⊞ W) ⟶ U := biprod.fst
  let g : (U ⊞ W) ⟶ W := biprod.snd
  let a : U ⟶ (U ⊞ W) := biprod.inl
  let b : W ⟶ (U ⊞ W) := biprod.inr
  refine LinearEquiv.ofLinearMap (f.hom.hom.prod g.hom.hom)
    (a.hom.hom.coprod b.hom.hom) ?_ ?_
  · apply LinearMap.ext
    intro x
    apply Prod.ext
    · have h₁ : a ≫ f = 𝟙 U := biprod.inl_fst
      have h₂ : b ≫ f = 0 := biprod.inr_fst
      change f.hom.hom (a.hom.hom x.1 + b.hom.hom x.2) = x.1
      rw [map_add]
      change (a ≫ f).hom.hom x.1 + (b ≫ f).hom.hom x.2 = x.1
      rw [h₁, h₂]
      exact add_zero _
    · have h₁ : a ≫ g = 0 := biprod.inl_snd
      have h₂ : b ≫ g = 𝟙 W := biprod.inr_snd
      change g.hom.hom (a.hom.hom x.1 + b.hom.hom x.2) = x.2
      rw [map_add]
      change (a ≫ g).hom.hom x.1 + (b ≫ g).hom.hom x.2 = x.2
      rw [h₁, h₂]
      exact zero_add _
  · apply LinearMap.ext
    intro x
    exact LinearMap.congr_fun (congrArg (fun t : (U ⊞ W) ⟶ (U ⊞ W) => t.hom.hom)
      (biprod.total : f ≫ a + g ≫ b = 𝟙 (U ⊞ W))) x

private def SplitPower {B : Type} [Ring B] (M X : FGModuleCat B) : Prop :=
  ∃ (n : ℕ) (i : X →ₗ[B] (Fin n → M)) (p : (Fin n → M) →ₗ[B] X),
    Function.LeftInverse p i

section Decomposition

variable (k B : Type) [fk : Field k] [Ring B] [alg : Algebra k B] [fd : FiniteDimensional k B]
  [IsNoetherianRing B]

local instance fgScalars (X : FGModuleCat B) : Module k X := Module.restrictScalars k B X
local instance fgTower (X : FGModuleCat B) : IsScalarTower k B X :=
  IsScalarTower.restrictScalars k B X
local instance fgFinite (X : FGModuleCat B) : Module.Finite k X :=
  Module.Finite.trans B X

include fk alg fd in
set_option maxHeartbeats 800000 in
private lemma splitPowers (h : FiniteRepresentationType B) :
    ∃ M : FGModuleCat.{0} B, ∀ X : FGModuleCat.{0} B, SplitPower M X := by
  classical
  letI : Module.Finite k B := ‹FiniteDimensional k B›
  obtain ⟨n, V, _, hV⟩ := h
  let M := FGModuleCat.of B (∀ j, V j)
  refine ⟨M, ?_⟩
  have aux (d : ℕ) : ∀ X : FGModuleCat B, Module.finrank k X = d → SplitPower M X := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro X hd
      by_cases hz : IsZero X
      · exact ⟨0, 0, 0, fun x => @Subsingleton.elim X ((fgZero X).mp hz) _ _⟩
      by_cases hi : Indecomposable X
      · obtain ⟨j, ⟨e⟩⟩ := hV X hi
        let l := FGModuleCat.isoToLinearEquiv e
        let ev : M →ₗ[B] V j := LinearMap.proj (φ := fun j => (V j : Type)) j
        refine ⟨1, (LinearMap.pi fun _ => LinearMap.single B (fun j => (V j : Type)) j).comp
          l.toLinearMap, l.symm.toLinearMap.comp
          (ev.comp (LinearMap.proj (φ := fun _ : Fin 1 => (M : Type)) (0 : Fin 1))), ?_⟩
        intro x
        change l.symm ((LinearMap.single B (fun j => (V j : Type)) j (l x)) j) = x
        simp
      · have hh : ∃ (U W : FGModuleCat B) (_ : X ≅ U ⊞ W), ¬ IsZero U ∧ ¬ IsZero W := by
          unfold Indecomposable at hi
          push Not at hi
          exact hi hz
        obtain ⟨U, W, e, hu, hw⟩ := hh
        let l := (FGModuleCat.isoToLinearEquiv e).trans (biprodEquiv U W)
        have hdim : Module.finrank k U + Module.finrank k W = d := by
          rw [← Module.finrank_prod, ← (l.restrictScalars k).finrank_eq, hd]
        have hu' : 0 < Module.finrank k U := Nat.pos_of_ne_zero fun he =>
          hu ((fgZero U).mpr ((Module.finrank_eq_zero_iff_of_free k U).mp he))
        have hw' : 0 < Module.finrank k W := Nat.pos_of_ne_zero fun he =>
          hw ((fgZero W).mpr ((Module.finrank_eq_zero_iff_of_free k W).mp he))
        obtain ⟨a, ia, pa, ha⟩ := ih _ (by omega : Module.finrank k U < d) U rfl
        obtain ⟨b, ib, pb, hb⟩ := ih _ (by omega : Module.finrank k W < d) W rfl
        let c : (Fin (a + b) → M) ≃ₗ[B] (Fin a → M) × (Fin b → M) :=
          (LinearEquiv.piCongrLeft' B (fun _ => (M : Type)) finSumFinEquiv.symm).trans
            (LinearEquiv.sumArrowLequivProdArrow _ _ B M)
        refine ⟨a + b, c.symm.toLinearMap.comp ((ia.prodMap ib).comp l.toLinearMap),
          l.symm.toLinearMap.comp ((pa.prodMap pb).comp c.toLinearMap), ?_⟩
        intro x
        change l.symm ((pa.prodMap pb) (c (c.symm ((ia.prodMap ib) (l x))))) = x
        rw [c.apply_symm_apply]
        change l.symm (pa (ia (l x).1), pb (ib (l x).2)) = x
        rw [ha, hb]
        exact l.symm_apply_apply x
  intro X
  exact aux _ X rfl

end Decomposition

private def mkSC {R : Type} [Ring R] {X Y Z : Type}
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [AddCommGroup Z] [Module R Z] (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z)
    (h : Function.Exact f g) : ShortComplex (ModuleCat R) :=
  ShortComplex.moduleCatMk f g h.linearMap_comp_eq_zero

private lemma mkSC_exact {R : Type} [Ring R] {X Y Z : Type}
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [AddCommGroup Z] [Module R Z] (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z)
    (h : Function.Exact f g) (hf : Function.Injective f) (hg : Function.Surjective g) :
    (mkSC f g h).ShortExact where
  exact := (ShortComplex.moduleCat_exact_iff _).mpr fun x hx => (h x).mp hx
  mono_f := (ModuleCat.mono_iff_injective _).mpr hf
  epi_g := (ModuleCat.epi_iff_surjective _).mpr hg

private abbrev EndRing {B : Type} [Ring B] (M : FGModuleCat.{0} B) := Module.End B M

section Endomorphisms

variable {B : Type} [Ring B] (M : FGModuleCat.{0} B)

private def coords (n : ℕ) : ((Fin n → M) →ₗ[B] M) ≃ₗ[EndRing M] (Fin n → EndRing M) :=
  (LinearMap.lsum B (fun _ : Fin n => (M : Type)) (EndRing M)).symm

private lemma projHomPower (n : ℕ) : Projective (ModuleCat.of (EndRing M) ((Fin n → M) →ₗ[B] M)) := by
  classical
  exact Projective.of_iso (coords M n).symm.toModuleIso
    (ModuleCat.projective_of_free (Pi.basisFun (EndRing M) (Fin n)))

private lemma homProjective (X : FGModuleCat.{0} B) (h : SplitPower M X) :
    Projective (ModuleCat.of (EndRing M) (X →ₗ[B] M)) := by
  obtain ⟨n, i, p, hp⟩ := h
  letI := projHomPower M n
  let r : Retract (ModuleCat.of (EndRing M) (X →ₗ[B] M))
      (ModuleCat.of (EndRing M) ((Fin n → M) →ₗ[B] M)) :=
    { i := ModuleCat.ofHom (LinearMap.lcomp (EndRing M) M p)
      r := ModuleCat.ofHom (LinearMap.lcomp (EndRing M) M i)
      retract := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro f
        apply LinearMap.ext
        intro x
        change f (p (i x)) = f x
        rw [hp x] }
  exact r.projective

set_option maxHeartbeats 800000 in
/-- A finite set of generators of a left ideal gives a map of powers of M.
    The maps that vanish on its image are the maps from its cokernel. -/
private lemma cyclicBound [IsNoetherianRing (EndRing M)] [IsNoetherianRing B]
    (hM : ∀ X : FGModuleCat.{0} B, SplitPower M X) (I : Submodule (EndRing M) (EndRing M)) :
    HasProjectiveDimensionLE (ModuleCat.of (EndRing M) (EndRing M ⧸ I)) 2 := by
  classical
  let E := EndRing M
  obtain ⟨n, r, hr⟩ := Module.Finite.exists_fin' (EndRing M) I
  let d : M →ₗ[B] (Fin n → M) := LinearMap.pi fun j => (r (Pi.single j 1) : E)
  let f : ((Fin n → M) →ₗ[B] M) →ₗ[E] E := LinearMap.lcomp E M d
  have he : f.comp (coords M n).symm.toLinearMap = I.subtype.comp r := by
    apply (Pi.basisFun E (Fin n)).ext
    intro j
    rw [Pi.basisFun_apply]
    apply LinearMap.ext
    intro x
    change LinearMap.lsum B (fun _ : Fin n => (M : Type)) E (Pi.single j 1) (d x) = _
    simp [LinearMap.lsum_apply, Pi.single_apply, d]
    rw [Finset.sum_eq_single j]
    · simp
    · intro c _ hc
      simp [hc]
    · simp
  have hfr : LinearMap.range f = I := by
    rw [← LinearMap.range_comp_of_range_eq_top f
      (LinearMap.range_eq_top.mpr (coords M n).symm.surjective), he,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hr),
      Submodule.range_subtype]
  let Q := FGModuleCat.of B ((Fin n → M) ⧸ LinearMap.range d)
  let q : (Fin n → M) →ₗ[B] Q := (LinearMap.range d).mkQ
  let g := LinearMap.lcomp E M q
  have hex : Function.Exact g f := by
    intro u
    change u.comp d = 0 ↔ ∃ v : Q →ₗ[B] M, v.comp q = u
    constructor
    · intro hu
      have hu' : LinearMap.range d ≤ LinearMap.ker u := by
        rintro _ ⟨x, rfl⟩
        exact LinearMap.congr_fun hu x
      exact ⟨(LinearMap.range d).liftQ u hu', Submodule.liftQ_mkQ _ _ _⟩
    · rintro ⟨v, rfl⟩
      apply LinearMap.ext
      intro x
      change v (q (d x)) = 0
      have hx : q (d x) = 0 := by
        change d x ∈ LinearMap.ker ((LinearMap.range d).mkQ)
        rw [Submodule.ker_mkQ]
        exact LinearMap.mem_range_self d x
      rw [hx, map_zero]
  let f' := f.codRestrict I (fun x => hfr ▸ LinearMap.mem_range_self f x)
  have hf' : Function.Surjective f' := by
    intro x
    have hx : (x : E) ∈ LinearMap.range f := hfr.symm ▸ x.property
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, Subtype.ext hy⟩
  have hex' : Function.Exact g f' := fun u =>
    (Subtype.ext_iff (a1 := f' u) (a2 := 0)).trans (hex u)
  let S := mkSC g f' hex'
  let T := mkSC I.subtype I.mkQ (LinearMap.exact_subtype_mkQ I)
  have hS : S.ShortExact := mkSC_exact _ _ _ (LinearMap.lcomp_injective_of_surjective q
    (LinearMap.range d).mkQ_surjective) hf'
  have hT : T.ShortExact := mkSC_exact _ _ _ Subtype.val_injective I.mkQ_surjective
  have hS₂ : Projective S.X₂ := projHomPower M n
  have hT₂ : Projective T.X₂ := by
    change Projective (ModuleCat.of E E)
    exact ModuleCat.projective_of_free (Module.Basis.singleton Unit E)
  have hQ : HasProjectiveDimensionLT S.X₁ 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp (homProjective M Q (hM Q))
  have hI : HasProjectiveDimensionLT T.X₁ 2 := (hS.hasProjectiveDimensionLT_X₃_iff 0 hS₂).2 hQ
  exact (hT.hasProjectiveDimensionLT_X₃_iff 1 hT₂).2 hI

end Endomorphisms

private lemma baerFromExt {R : Type} [Ring R] (N : ModuleCat.{0} R)
    (h : ∀ I : Submodule R R, Subsingleton (Ext (ModuleCat.of R (R ⧸ I)) N 1)) :
    Injective N := by
  apply (Module.injective_iff_injective_object R N).mp
  apply Module.Baer.iff_injective.mp
  intro I f
  let S := mkSC I.subtype I.mkQ (LinearMap.exact_subtype_mkQ I)
  have hS : S.ShortExact := mkSC_exact _ _ _ Subtype.val_injective I.mkQ_surjective
  let t : S.X₁ ⟶ N := ModuleCat.ofHom f
  have hz : hS.extClass.comp (Ext.mk₀ t) (show 1 + 0 = 1 from rfl) = 0 :=
    (h I).elim _ _
  obtain ⟨e, he⟩ := Ext.contravariant_sequence_exact₁ hS N (Ext.mk₀ t) (n₁ := 1) rfl hz
  refine ⟨(Ext.homEquiv₀ e).hom, ?_⟩
  rw [← Ext.mk₀_homEquiv₀_apply e, Ext.mk₀_comp_mk₀] at he
  have he' := Ext.homEquiv₀.symm.injective he
  intro x hx
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom he') (⟨x, hx⟩ : I)

private def cosyz {R : Type} [Ring R] (N : ModuleCat.{0} R) : ShortComplex (ModuleCat.{0} R) :=
  ShortComplex.cokernelSequence (Injective.ι N)

private lemma cosyz_exact {R : Type} [Ring R] (N : ModuleCat.{0} R) : (cosyz N).ShortExact where
  exact := ShortComplex.cokernelSequence_exact _
  mono_f := inferInstanceAs (Mono (Injective.ι N))
  epi_g := inferInstanceAs (Epi (cokernel.π (Injective.ι N)))

private lemma allBound {R : Type} [Ring R]
    (h : ∀ I : Submodule R R, HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) 2)
    (Y : ModuleCat.{0} R) : HasProjectiveDimensionLE Y 2 := by
  apply HasProjectiveDimensionLT.mk
  intro n hn N x
  let S := cosyz N
  let T := cosyz S.X₃
  have hS : S.ShortExact := cosyz_exact N
  have hT : T.ShortExact := cosyz_exact S.X₃
  have hS₂ : Injective S.X₂ := inferInstanceAs (Injective (Injective.under N))
  have hT₂ : Injective T.X₂ := inferInstanceAs (Injective (Injective.under S.X₃))
  have hT₃ : Injective T.X₃ := by
    apply baerFromExt
    intro I
    let X := ModuleCat.of R (R ⧸ I)
    letI : HasProjectiveDimensionLE X 2 := h I
    have step₁ (e : Ext X S.X₃ 2) : e = 0 := by
      obtain ⟨v, hv⟩ := Ext.covariant_sequence_exact₃ X hS e (n₁ := 3) rfl
        (Ext.eq_zero_of_hasProjectiveDimensionLT _ 3 (by decide))
      letI : Injective S.X₂ := hS₂
      have hv' : v = 0 := Ext.eq_zero_of_injective (n := 1) v
      rw [hv', Ext.zero_comp] at hv
      exact hv.symm
    have step₂ (e : Ext X T.X₃ 1) : e = 0 := by
      obtain ⟨v, hv⟩ := Ext.covariant_sequence_exact₃ X hT e (n₁ := 2) rfl (step₁ _)
      letI : Injective T.X₂ := hT₂
      have hv' : v = 0 := Ext.eq_zero_of_injective (n := 0) v
      rw [hv', Ext.zero_comp] at hv
      exact hv.symm
    exact ⟨fun a b => (step₂ a).trans (step₂ b).symm⟩
  have step {U : ShortComplex (ModuleCat.{0} R)} (hU : U.ShortExact)
      (i : Injective U.X₂) {m : ℕ} (hm : HasInjectiveDimensionLT U.X₃ m) :
      HasInjectiveDimensionLT U.X₁ (m + 1) := by
    letI := injective_iff_hasInjectiveDimensionLT_one.mp i
    exact hU.hasInjectiveDimensionLT_X₁ m hm
      (hasInjectiveDimensionLT_of_ge U.X₂ 1 _ (by omega))
  letI : HasInjectiveDimensionLT N 3 :=
    step hS hS₂ (step hT hT₂ (injective_iff_hasInjectiveDimensionLT_one.mp hT₃))
  exact Ext.eq_zero_of_hasInjectiveDimensionLT x 3 hn

end

end OMA.RepFinite

open OMA.RepFinite

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_mo_317644_R1.H1 := by
  intro k hk B hB hAlg hFin
  letI := IsNoetherianRing.of_finite k B
  intro h
  obtain ⟨M, hM⟩ := splitPowers k B h
  refine ⟨M, ?_, ?_⟩
  · intro X
    obtain ⟨n, i, p, hp⟩ := hM X
    exact ⟨⟨n, p, hp.surjective⟩, ⟨n, i, hp.injective⟩⟩
  · letI : Module k M := Module.restrictScalars k B M
    letI : IsScalarTower k B M := IsScalarTower.restrictScalars k B M
    letI : Module.Finite k M := Module.Finite.trans B M
    letI : IsNoetherianRing (Module.End B M) := IsNoetherianRing.of_finite k _
    exact allBound (cyclicBound M hM)
