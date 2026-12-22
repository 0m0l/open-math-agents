import OMAStatements.S_mo_495702
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.DirectSum.Module
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.RingTheory.Finiteness.Prod

open OMA.S_mo_495702

namespace OMA.P_mo_495702

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum

universe u

section Forward

-- Explicit coproduct cofan in ModuleCat using DirectSum
def directSumCofan {R : Type u} [Ring R] {I : Type u} [DecidableEq I] (N : I → ModuleCat.{u} R) :
    Cofan N :=
  Cofan.mk (ModuleCat.of R (⨁ i, N i))
    (fun i => ModuleCat.ofHom (DirectSum.lof R I (fun i => N i) i))

def directSumCofanIsColimit {R : Type u} [Ring R] {I : Type u} [DecidableEq I]
    (N : I → ModuleCat.{u} R) :
    IsColimit (directSumCofan N) :=
  mkCofanColimit (directSumCofan N)
    (fun s => ModuleCat.ofHom (DirectSum.toModule R I _ (fun i => (s.inj i).hom)))
    (fun s i => by
      apply ModuleCat.hom_ext
      ext x
      change DirectSum.toModule R I _ (fun j => (s.inj j).hom) (DirectSum.lof R I (fun j => N j) i x) = _
      simp [DirectSum.toModule_lof])
    (fun s m hm => by
      apply ModuleCat.hom_ext
      apply DirectSum.linearMap_ext
      intro i
      ext x
      have h := congr_arg (fun k : N i ⟶ s.pt => k x) (hm i)
      change m.hom (DirectSum.lof R I (fun j => N j) i x) =
        DirectSum.toModule R I _ (fun j => (s.inj j).hom) (DirectSum.lof R I (fun j => N j) i x)
      rw [DirectSum.toModule_lof]
      exact h)

-- Categorical characterization of finitely generated modules in ModuleCat
def IsCatFG {R : Type u} [Ring R] (M : ModuleCat.{u} R) : Prop :=
  ∀ (I : Type u) (N : I → ModuleCat.{u} R) (c : Cofan N) (_ : IsColimit c)
    (f : c.pt ⟶ M) (_ : Epi f),
    ∃ (J : Finset I) (cJ : Cofan (fun j : J => N j.1)) (_ : IsColimit cJ)
      (g : cJ.pt ⟶ M),
      Epi g ∧ ∀ j : J, cJ.inj j ≫ g = c.inj j.1 ≫ f

lemma exists_finset_mem_range_directSum {R : Type u} [Ring R] {I : Type u} [DecidableEq I]
    (N : I → ModuleCat.{u} R) (x : ⨁ i, N i) :
    ∃ J : Finset I, ∃ y : ⨁ j : J, N j.1,
      DirectSum.toModule R J (⨁ i, N i) (fun j => DirectSum.lof R I (fun i => N i) j.1) y = x := by
  induction x using DirectSum.induction_on with
  | zero =>
    exact ⟨∅, 0, by simp⟩
  | of i v =>
    refine ⟨{i}, DirectSum.lof R ({i} : Finset I) (fun j => N j.1) ⟨i, Finset.mem_singleton_self i⟩ v, ?_⟩
    rw [DirectSum.toModule_lof]
    rfl
  | add x₁ x₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨J₁, y₁, hy₁⟩
    rcases ih₂ with ⟨J₂, y₂, hy₂⟩
    refine ⟨J₁ ∪ J₂,
      DirectSum.toModule R J₁ (⨁ j : (J₁ ∪ J₂ : Finset I), N j.1)
        (fun j => DirectSum.lof R (J₁ ∪ J₂ : Finset I) (fun k => N k.1) ⟨j.1, Finset.mem_union_left J₂ j.2⟩) y₁ +
      DirectSum.toModule R J₂ (⨁ j : (J₁ ∪ J₂ : Finset I), N j.1)
        (fun j => DirectSum.lof R (J₁ ∪ J₂ : Finset I) (fun k => N k.1) ⟨j.1, Finset.mem_union_right J₁ j.2⟩) y₂, ?_⟩
    rw [map_add, ← hy₁, ← hy₂]
    congr 1
    · change (DirectSum.toModule R (J₁ ∪ J₂ : Finset I) (⨁ i, N i) (fun j => DirectSum.lof R I (fun i => N i) j.1)).comp
        (DirectSum.toModule R J₁ (⨁ j : (J₁ ∪ J₂ : Finset I), N j.1)
          (fun j => DirectSum.lof R (J₁ ∪ J₂ : Finset I) (fun k => N k.1) ⟨j.1, Finset.mem_union_left J₂ j.2⟩)) y₁ =
        DirectSum.toModule R J₁ (⨁ i, N i) (fun j => DirectSum.lof R I (fun i => N i) j.1) y₁
      congr 1
      apply DirectSum.linearMap_ext
      intro j
      ext v
      simp [DirectSum.toModule_lof]
    · change (DirectSum.toModule R (J₁ ∪ J₂ : Finset I) (⨁ i, N i) (fun j => DirectSum.lof R I (fun i => N i) j.1)).comp
        (DirectSum.toModule R J₂ (⨁ j : (J₁ ∪ J₂ : Finset I), N j.1)
          (fun j => DirectSum.lof R (J₁ ∪ J₂ : Finset I) (fun k => N k.1) ⟨j.1, Finset.mem_union_right J₁ j.2⟩)) y₂ =
        DirectSum.toModule R J₂ (⨁ i, N i) (fun j => DirectSum.lof R I (fun i => N i) j.1) y₂
      congr 1
      apply DirectSum.linearMap_ext
      intro j
      ext v
      simp [DirectSum.toModule_lof]

lemma isCatFG_of_finite {R : Type u} [Ring R] (M : ModuleCat.{u} R) [Module.Finite R M] :
    IsCatFG M := by
  classical
  intro I N c hc f hf
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  let d := directSumCofan N
  let hd := directSumCofanIsColimit N
  let iso : d.pt ≅ c.pt := hd.coconePointUniqueUpToIso hc
  have hcomp_epi : Epi (iso.hom ≫ f) := epi_comp _ _
  have hsurj : Function.Surjective (iso.hom ≫ f) := (ModuleCat.epi_iff_surjective _).mp hcomp_epi
  have hpick : ∀ m : M, ∃ J : Finset I, ∃ y : ⨁ j : J, N j.1,
      (iso.hom ≫ f) (DirectSum.toModule R J (⨁ i, N i)
        (fun j => DirectSum.lof R I (fun i => N i) j.1) y) = m := by
    intro m
    obtain ⟨x, hx⟩ := hsurj m
    obtain ⟨J, y, hy⟩ := exists_finset_mem_range_directSum N x
    exact ⟨J, y, by rw [hy, hx]⟩
  choose Jf yf hyf using hpick
  let J : Finset I := s.biUnion Jf
  let cJ := directSumCofan (fun j : J => N j.1)
  let hcJ := directSumCofanIsColimit (fun j : J => N j.1)
  let g : cJ.pt ⟶ M := ModuleCat.ofHom (DirectSum.toModule R J M (fun j => (c.inj j.1 ≫ f).hom))
  refine ⟨J, cJ, hcJ, g, ?_, ?_⟩
  · rw [ModuleCat.epi_iff_surjective]
    have hrange : LinearMap.range g.hom = ⊤ := by
      rw [eq_top_iff, ← hs, Submodule.span_le]
      intro m hm
      have hsub : Jf m ⊆ J := Finset.subset_biUnion_of_mem Jf hm
      let lift : (⨁ j : Jf m, N j.1) →ₗ[R] (⨁ j : J, N j.1) :=
        DirectSum.toModule R (Jf m) (⨁ j : J, N j.1)
          (fun j => DirectSum.lof R J (fun k => N k.1) ⟨j.1, hsub j.2⟩)
      refine ⟨lift (yf m), ?_⟩
      have hcomm : g.hom.comp lift =
          (iso.hom ≫ f).hom.comp
            (DirectSum.toModule R (Jf m) (⨁ i, N i) (fun j => DirectSum.lof R I (fun i => N i) j.1)) := by
        apply DirectSum.linearMap_ext
        intro j
        ext v
        have hinj : d.inj j.1 ≫ iso.hom = c.inj j.1 := hd.comp_coconePointUniqueUpToIso_hom hc ⟨j.1⟩
        have hinj' := congr_arg (fun k : N j.1 ⟶ M => k v) (by rw [hinj] : (d.inj j.1 ≫ iso.hom) ≫ f = c.inj j.1 ≫ f)
        change g.hom (lift (DirectSum.lof R (Jf m) (fun i => N i.1) j v)) =
          (iso.hom ≫ f).hom (DirectSum.toModule R (Jf m) (⨁ i, N i)
            (fun j => DirectSum.lof R I (fun i => N i) j.1)
            (DirectSum.lof R (Jf m) (fun i => N i.1) j v))
        dsimp only [lift]
        rw [DirectSum.toModule_lof, DirectSum.toModule_lof]
        change DirectSum.toModule R J M (fun k => (c.inj k.1 ≫ f).hom)
          (DirectSum.lof R J (fun k => N k.1) ⟨j.1, hsub j.2⟩ v) = _
        rw [DirectSum.toModule_lof]
        exact hinj'.symm
      have hval := congr_arg (fun φ => φ (yf m)) hcomm
      exact hval.trans (hyf m)
    intro m
    have hm : m ∈ LinearMap.range g.hom := hrange.symm ▸ Submodule.mem_top
    exact hm
  · intro j
    apply ModuleCat.hom_ext
    ext x
    change DirectSum.toModule R J M (fun k => (c.inj k.1 ≫ f).hom)
      (DirectSum.lof R J (fun k => N k.1) j x) = _
    simp [DirectSum.toModule_lof]

lemma finite_of_isCatFG {R : Type u} [Ring R] (M : ModuleCat.{u} R) (hM : IsCatFG M) :
    Module.Finite R M := by
  classical
  let N : M → ModuleCat.{u} R := fun _ => ModuleCat.of R R
  let c := directSumCofan N
  let hc := directSumCofanIsColimit N
  let f : c.pt ⟶ M := ModuleCat.ofHom
    (DirectSum.toModule R M M (fun m => LinearMap.toSpanSingleton R M m))
  have hf : Epi f := by
    rw [ModuleCat.epi_iff_surjective]
    intro m
    refine ⟨DirectSum.lof R M (fun _ => R) m 1, ?_⟩
    change DirectSum.toModule R M M (fun k => LinearMap.toSpanSingleton R M k)
      (DirectSum.lof R M (fun _ => R) m 1) = m
    simp [DirectSum.toModule_lof]
  obtain ⟨J, cJ, hcJ, g, hg, hcomm⟩ := hM M N c hc f hf
  let dJ := directSumCofan (fun j : J => N j.1)
  let hdJ := directSumCofanIsColimit (fun j : J => N j.1)
  let iso : dJ.pt ≅ cJ.pt := hdJ.coconePointUniqueUpToIso hcJ
  have hsurj : Function.Surjective (iso.hom ≫ g) :=
    (ModuleCat.epi_iff_surjective _).mp (epi_comp _ _)
  refine Module.Finite.of_fg_top ⟨J, ?_⟩
  rw [eq_top_iff]
  intro m _
  obtain ⟨x, hx⟩ := hsurj m
  rw [← hx]
  clear hx
  let φ : (⨁ j : J, R) →ₗ[R] M := (iso.hom ≫ g).hom
  change φ x ∈ Submodule.span R (J : Set M)
  induction x using DirectSum.induction_on with
  | zero => simp
  | of j r =>
    have hinj : dJ.inj j ≫ iso.hom = cJ.inj j := hdJ.comp_coconePointUniqueUpToIso_hom hcJ ⟨j⟩
    have h1 : φ (dJ.inj j r) = (c.inj j.1 ≫ f) r := by
      have := congr_arg (fun k : N j.1 ⟶ M => k r)
        (by rw [← Category.assoc, hinj, hcomm j] : dJ.inj j ≫ iso.hom ≫ g = c.inj j.1 ≫ f)
      exact this
    have h2 : (c.inj j.1 ≫ f) r = r • j.1 := by
      change DirectSum.toModule R M M (fun k => LinearMap.toSpanSingleton R M k)
        (DirectSum.lof R M (fun _ => R) j.1 r) = r • j.1
      simp [DirectSum.toModule_lof]
    have h3 : φ (DirectSum.of (fun i : J => ↑((fun j : J => N j.1) i)) j r) = r • j.1 :=
      h1.trans h2
    rw [h3]
    exact Submodule.smul_mem _ r (Submodule.subset_span j.2)
  | add x₁ x₂ ih₁ ih₂ =>
    rw [map_add]
    exact Submodule.add_mem _ ih₁ ih₂

lemma isCatFG_map {R S : Type u} [Ring R] [Ring S]
    (e : ModuleCat.{u} R ≌ ModuleCat.{u} S) (M : ModuleCat.{u} R) (hM : IsCatFG M) :
    IsCatFG (e.functor.obj M) := by
  intro I N c hc f hf
  let c' : Cofan (fun i => e.inverse.obj (N i)) :=
    Cofan.mk (e.inverse.obj c.pt) (fun i => e.inverse.map (c.inj i))
  have hc' : IsColimit c' := by
    have hpres : IsColimit (e.inverse.mapCocone c) := isColimitOfPreserves e.inverse hc
    let toCocone' : Cofan (fun i => e.inverse.obj (N i)) → Cocone (Discrete.functor N ⋙ e.inverse) :=
      fun s => { pt := s.pt, ι := Discrete.natTrans (fun ⟨i⟩ => s.inj i) }
    refine mkCofanColimit c'
      (fun s => hpres.desc (toCocone' s))
      (fun s i => hpres.fac (toCocone' s) ⟨i⟩)
      (fun s m hm => hpres.uniq (toCocone' s) m (fun ⟨i⟩ => hm i))
  let f' : c'.pt ⟶ M := e.inverse.map f ≫ e.unitIso.inv.app M
  have hf' : Epi f' := epi_comp _ _
  obtain ⟨J, cJ', hcJ', g', hg', hcomm'⟩ := hM I (fun i => e.inverse.obj (N i)) c' hc' f' hf'
  let cJ : Cofan (fun j : J => N j.1) :=
    Cofan.mk (e.functor.obj cJ'.pt) (fun j => e.counitIso.inv.app (N j.1) ≫ e.functor.map (cJ'.inj j))
  have hcJ : IsColimit cJ := by
    have hpres : IsColimit (e.functor.mapCocone cJ') := isColimitOfPreserves e.functor hcJ'
    let toCocone : Cofan (fun j : J => N j.1) → Cocone (Discrete.functor (fun j : J => e.inverse.obj (N j.1)) ⋙ e.functor) :=
      fun s =>
        { pt := s.pt
          ι := Discrete.natTrans (fun ⟨j⟩ => (e.counitIso.hom.app (N j.1) : e.functor.obj (e.inverse.obj (N j.1)) ⟶ N j.1) ≫ s.inj j) }
    refine mkCofanColimit cJ
      (fun s => hpres.desc (toCocone s))
      (fun s j => by
        dsimp [cJ]
        rw [Category.assoc]
        have hfac : e.functor.map (cJ'.inj j) ≫ hpres.desc (toCocone s) =
            e.counitIso.hom.app (N j.1) ≫ s.inj j := hpres.fac (toCocone s) ⟨j⟩
        rw [hfac, ← Category.assoc, Iso.inv_hom_id_app]
        exact Category.id_comp _)
      (fun s m hm => by
        apply hpres.uniq (toCocone s)
        rintro ⟨j⟩
        dsimp [toCocone]
        have hmj := hm j
        dsimp [cJ] at hmj
        rw [← hmj, ← Category.assoc, Iso.hom_inv_id_app_assoc]
        rfl)
  refine ⟨J, cJ, hcJ, e.functor.map g', inferInstance, ?_⟩
  intro j
  dsimp [cJ]
  rw [Category.assoc, ← e.functor.map_comp, hcomm' j]
  dsimp [c', f']
  rw [e.functor.map_comp, e.functor.map_comp, ← Category.assoc, ← Category.assoc]
  have hnat1 : c.inj j.1 ≫ e.counitIso.inv.app c.pt =
      e.counitIso.inv.app (N j.1) ≫ e.functor.map (e.inverse.map (c.inj j.1)) :=
    e.counitIso.inv.naturality (c.inj j.1)
  have hnat2 : f ≫ e.counitIso.inv.app (e.functor.obj M) =
      e.counitIso.inv.app c.pt ≫ e.functor.map (e.inverse.map f) :=
    e.counitIso.inv.naturality f
  have htri : e.counitIso.inv.app (e.functor.obj M) ≫ e.functor.map (e.unitIso.inv.app M) =
      𝟙 (e.functor.obj M) :=
    calc
      e.counitIso.inv.app (e.functor.obj M) ≫ e.functor.map (e.unitIso.inv.app M)
        = 𝟙 (e.functor.obj M) ≫
            (e.counitIso.inv.app (e.functor.obj M) ≫ e.functor.map (e.unitIso.inv.app M)) :=
          (Category.id_comp _).symm
      _ = (e.functor.map (e.unitIso.hom.app M) ≫ e.counitIso.hom.app (e.functor.obj M)) ≫
            (e.counitIso.inv.app (e.functor.obj M) ≫ e.functor.map (e.unitIso.inv.app M)) := by
          rw [e.functor_unitIso_comp M]
      _ = e.functor.map (e.unitIso.hom.app M) ≫
            (e.counitIso.hom.app (e.functor.obj M) ≫ e.counitIso.inv.app (e.functor.obj M)) ≫
            e.functor.map (e.unitIso.inv.app M) := by
          simp only [Category.assoc]
      _ = e.functor.map (e.unitIso.hom.app M) ≫ e.functor.map (e.unitIso.inv.app M) := by
          rw [Iso.hom_inv_id_app]
          exact congr_arg (e.functor.map (e.unitIso.hom.app M) ≫ ·) (Category.id_comp _)
      _ = e.functor.map (e.unitIso.hom.app M ≫ e.unitIso.inv.app M) :=
          (e.functor.map_comp _ _).symm
      _ = e.functor.map (𝟙 M) := by rw [e.unitIso.hom_inv_id_app]; rfl
      _ = 𝟙 (e.functor.obj M) := e.functor.map_id M
  calc
    ((e.counitIso.inv.app (N j.1) ≫ e.functor.map (e.inverse.map (c.inj j.1))) ≫
        e.functor.map (e.inverse.map f)) ≫ e.functor.map (e.unitIso.inv.app M)
      = ((c.inj j.1 ≫ e.counitIso.inv.app c.pt) ≫ e.functor.map (e.inverse.map f)) ≫
          e.functor.map (e.unitIso.inv.app M) := by rw [← hnat1]
    _ = (c.inj j.1 ≫ (e.counitIso.inv.app c.pt ≫ e.functor.map (e.inverse.map f))) ≫
          e.functor.map (e.unitIso.inv.app M) := by rw [Category.assoc (c.inj j.1)]
    _ = (c.inj j.1 ≫ (f ≫ e.counitIso.inv.app (e.functor.obj M))) ≫
          e.functor.map (e.unitIso.inv.app M) := by rw [← hnat2]
    _ = c.inj j.1 ≫ f ≫ (e.counitIso.inv.app (e.functor.obj M) ≫
          e.functor.map (e.unitIso.inv.app M)) := by simp only [Category.assoc]
    _ = c.inj j.1 ≫ f := by rw [htri, Category.comp_id]

lemma finite_map_of_equiv {R S : Type u} [Ring R] [Ring S]
    (e : ModuleCat.{u} R ≌ ModuleCat.{u} S) (M : ModuleCat.{u} R) [Module.Finite R M] :
    Module.Finite S (e.functor.obj M) :=
  finite_of_isCatFG _ (isCatFG_map e M (isCatFG_of_finite M))

def forwardEquiv {R S : Type u} [Ring R] [Ring S]
    (e : ModuleCat.{u} R ≌ ModuleCat.{u} S) :
    FGModuleCat.{u} R ≌ FGModuleCat.{u} S := by
  let F : FGModuleCat.{u} R ⥤ FGModuleCat.{u} S :=
    { obj := fun M => ⟨e.functor.obj M.obj, finite_map_of_equiv e M.obj⟩
      map := fun f => ObjectProperty.homMk (e.functor.map f.hom)
      map_id := fun M => ObjectProperty.hom_ext _ (e.functor.map_id M.obj)
      map_comp := fun f g => ObjectProperty.hom_ext _ (e.functor.map_comp f.hom g.hom) }
  let G : FGModuleCat.{u} S ⥤ FGModuleCat.{u} R :=
    { obj := fun N => ⟨e.inverse.obj N.obj, finite_map_of_equiv e.symm N.obj⟩
      map := fun g => ObjectProperty.homMk (e.inverse.map g.hom)
      map_id := fun N => ObjectProperty.hom_ext _ (e.inverse.map_id N.obj)
      map_comp := fun f g => ObjectProperty.hom_ext _ (e.inverse.map_comp f.hom g.hom) }
  let η : 𝟭 (FGModuleCat.{u} R) ≅ F ⋙ G :=
    NatIso.ofComponents
      (fun M =>
        { hom := ObjectProperty.homMk (e.unitIso.hom.app M.obj)
          inv := ObjectProperty.homMk (e.unitIso.inv.app M.obj)
          hom_inv_id := ObjectProperty.hom_ext _ (e.unitIso.hom_inv_id_app M.obj)
          inv_hom_id := ObjectProperty.hom_ext _ (e.unitIso.inv_hom_id_app M.obj) })
      (fun f => ObjectProperty.hom_ext _ (e.unitIso.hom.naturality f.hom))
  let ε : G ⋙ F ≅ 𝟭 (FGModuleCat.{u} S) :=
    NatIso.ofComponents
      (fun N =>
        { hom := ObjectProperty.homMk (e.counitIso.hom.app N.obj)
          inv := ObjectProperty.homMk (e.counitIso.inv.app N.obj)
          hom_inv_id := ObjectProperty.hom_ext _ (e.counitIso.hom_inv_id_app N.obj)
          inv_hom_id := ObjectProperty.hom_ext _ (e.counitIso.inv_hom_id_app N.obj) })
      (fun g => ObjectProperty.hom_ext _ (e.counitIso.hom.naturality g.hom))
  exact CategoryTheory.Equivalence.mk F G η ε

end Forward

section Backward

-- Binary products in FGModuleCat
lemma fgHasBinaryProducts (R : Type u) [Ring R] : HasBinaryProducts (FGModuleCat.{u} R) := by
  refine ⟨fun F => ?_⟩
  let X := F.obj ⟨WalkingPair.left⟩
  let Y := F.obj ⟨WalkingPair.right⟩
  haveI : HasBinaryProduct X Y :=
    ⟨⟨BinaryFan.mk (P := FGModuleCat.of R (X × Y))
      (FGModuleCat.ofHom (LinearMap.fst R X Y))
      (FGModuleCat.ofHom (LinearMap.snd R X Y)),
      BinaryFan.IsLimit.mk _
        (fun f g => FGModuleCat.ofHom (LinearMap.prod f.hom.hom g.hom.hom))
        (fun f g => by apply FGModuleCat.hom_ext; ext x; rfl)
        (fun f g => by apply FGModuleCat.hom_ext; ext x; rfl)
        (fun f g m hm₁ hm₂ => by
          apply FGModuleCat.hom_ext
          apply LinearMap.ext
          intro x
          apply Prod.ext
          · exact congr_arg (fun k : _ ⟶ X => k.hom.hom x) hm₁
          · exact congr_arg (fun k : _ ⟶ Y => k.hom.hom x) hm₂)⟩⟩
  exact hasLimit_of_iso (diagramIsoPair F).symm

-- Epimorphisms in FGModuleCat are surjective
lemma fgEpi_iff_surjective {R : Type u} [Ring R] {M N : FGModuleCat.{u} R} (f : M ⟶ N) :
    Epi f ↔ Function.Surjective f.hom.hom := by
  constructor
  · intro hf y
    let rng := LinearMap.range f.hom.hom
    haveI : Module.Finite R (N ⧸ rng) :=
      Module.Finite.of_surjective rng.mkQ (Submodule.mkQ_surjective rng)
    let Q : FGModuleCat.{u} R := FGModuleCat.of R (N ⧸ rng)
    let q : N ⟶ Q := FGModuleCat.ofHom rng.mkQ
    have hfq : f ≫ q = f ≫ (0 : N ⟶ Q) := by
      apply FGModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change rng.mkQ (f.hom.hom x) = 0
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact ⟨x, rfl⟩
    have hq0 : q = 0 := (cancel_epi f).mp hfq
    have hy0 : rng.mkQ y = 0 := by
      have := congr_arg (fun k : N ⟶ Q => k.hom.hom y) hq0
      exact this
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ] at hy0
    exact hy0
  · intro hsurj
    constructor
    intro Z g₁ g₂ h
    apply FGModuleCat.hom_ext
    ext y
    obtain ⟨x, rfl⟩ := hsurj y
    have := congr_arg (fun k : M ⟶ Z => k.hom.hom x) h
    simpa using this

-- Morita equivalence from a progenerator P with right R-action, dual basis, and generator data
structure MoritaData (R S : Type u) [Ring R] [Ring S] where
  P : Type u
  instAdd : AddCommGroup P
  instMod : Module S P
  act : R → (P →ₗ[S] P)
  act_one : act 1 = LinearMap.id
  act_mul : ∀ r₁ r₂, act (r₁ * r₂) = (act r₂).comp (act r₁)
  act_add : ∀ r₁ r₂, act (r₁ + r₂) = act r₁ + act r₂
  actInv : (P →ₗ[S] P) → R
  act_actInv : ∀ φ, act (actInv φ) = φ
  actInv_act : ∀ r, actInv (act r) = r
  idxA : Type u
  instFinA : Fintype idxA
  a : idxA → P
  β : idxA → (P →ₗ[S] S)
  dual_basis : ∀ x : P, ∑ j : idxA, β j x • a j = x
  idxB : Type u
  instFinB : Fintype idxB
  q : idxB → P
  γ : idxB → (P →ₗ[S] S)
  gen_eq : ∑ i : idxB, γ i (q i) = 1

section MoritaConstruction

variable {R S : Type u} [Ring R] [Ring S] (D : MoritaData R S)

instance : AddCommGroup D.P := D.instAdd
instance : Module S D.P := D.instMod
instance : Fintype D.idxA := D.instFinA
instance : Fintype D.idxB := D.instFinB

lemma act_zero : D.act 0 = 0 := by
  have h := D.act_add 0 0
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero (D.act 0)).symm)

def pairing (α : D.P →ₗ[S] S) (p : D.P) : R :=
  D.actInv
    { toFun := fun x => α x • p
      map_add' := fun x y => by rw [map_add, add_smul]
      map_smul' := fun s x => by simp [smul_smul] }

lemma act_pairing (α : D.P →ₗ[S] S) (p x : D.P) :
    D.act (pairing D α p) x = α x • p := by
  unfold pairing
  rw [D.act_actInv]
  rfl

lemma act_injective {r₁ r₂ : R} (h : D.act r₁ = D.act r₂) : r₁ = r₂ := by
  rw [← D.actInv_act r₁, ← D.actInv_act r₂, h]

lemma act_sum {ι : Type*} (s : Finset ι) (f : ι → R) :
    D.act (∑ i ∈ s, f i) = ∑ i ∈ s, D.act (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [act_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, D.act_add, ih, Finset.sum_insert hi]

lemma sum_pairing_dual_basis : ∑ j : D.idxA, pairing D (D.β j) (D.a j) = 1 := by
  apply act_injective D
  rw [act_sum, D.act_one]
  ext x
  simp [act_pairing, D.dual_basis]

-- Type synonym for P →ₗ[S] N with left R-module structure
structure HomP (D : MoritaData R S) (N : ModuleCat.{u} S) where
  toLin : D.P →ₗ[S] N

lemma HomP.ext_lin {N : ModuleCat.{u} S} {f g : HomP D N}
    (h : ∀ x : D.P, f.toLin x = g.toLin x) : f = g := by
  cases f; cases g; congr 1; exact LinearMap.ext h

instance (N : ModuleCat.{u} S) : AddCommGroup (HomP D N) where
  add f g := ⟨f.toLin + g.toLin⟩
  zero := ⟨0⟩
  neg f := ⟨-f.toLin⟩
  nsmul n f := ⟨n • f.toLin⟩
  zsmul z f := ⟨z • f.toLin⟩
  add_assoc a b c := HomP.ext_lin D fun x => add_assoc _ _ _
  zero_add a := HomP.ext_lin D fun x => zero_add _
  add_zero a := HomP.ext_lin D fun x => add_zero _
  nsmul_zero a := HomP.ext_lin D fun x => zero_nsmul _
  nsmul_succ n a := HomP.ext_lin D fun x => succ_nsmul _ _
  zsmul_zero' a := HomP.ext_lin D fun x => zero_zsmul _
  zsmul_succ' n a := HomP.ext_lin D fun x => by
    change ((Int.ofNat n.succ) • a.toLin) x = ((Int.ofNat n) • a.toLin) x + a.toLin x
    rw [LinearMap.smul_apply, LinearMap.smul_apply, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast,
      Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' n a := HomP.ext_lin D fun x => by
    change (Int.negSucc n • a.toLin) x = -(((Int.ofNat n.succ) • a.toLin) x)
    rw [LinearMap.smul_apply, LinearMap.smul_apply, negSucc_zsmul, Int.ofNat_eq_natCast, natCast_zsmul]
  neg_add_cancel a := HomP.ext_lin D fun x => neg_add_cancel _
  add_comm a b := HomP.ext_lin D fun x => add_comm _ _

instance (N : ModuleCat.{u} S) : Module R (HomP D N) where
  smul r f := ⟨f.toLin.comp (D.act r)⟩
  one_smul f := HomP.ext_lin D fun x => by
    change f.toLin (D.act 1 x) = f.toLin x
    rw [D.act_one]; rfl
  mul_smul r₁ r₂ f := HomP.ext_lin D fun x => by
    change f.toLin (D.act (r₁ * r₂) x) = f.toLin (D.act r₂ (D.act r₁ x))
    rw [D.act_mul]; rfl
  smul_zero r := HomP.ext_lin D fun x => rfl
  smul_add r f g := HomP.ext_lin D fun x => rfl
  add_smul r₁ r₂ f := HomP.ext_lin D fun x => by
    change f.toLin (D.act (r₁ + r₂) x) = f.toLin (D.act r₁ x) + f.toLin (D.act r₂ x)
    rw [D.act_add, LinearMap.add_apply, map_add]
  zero_smul f := HomP.ext_lin D fun x => by
    change f.toLin (D.act 0 x) = 0
    rw [act_zero]; simp

abbrev Pstar (D : MoritaData R S) := HomP D (ModuleCat.of S S)

def rmulS (α : Pstar D) (s : S) : Pstar D :=
  ⟨{ toFun := fun x => α.toLin x * s
     map_add' := fun x y => by rw [map_add, add_mul]
     map_smul' := fun s' x => by simp [mul_assoc] }⟩

lemma pairing_smul_left (r : R) (α : Pstar D) (p : D.P) :
    pairing D (r • α).toLin p = r * pairing D α.toLin p := by
  apply act_injective D
  rw [D.act_mul]
  ext x
  simp [act_pairing, HSMul.hSMul, SMul.smul]

lemma pairing_add_left (α₁ α₂ : Pstar D) (p : D.P) :
    pairing D (α₁ + α₂).toLin p = pairing D α₁.toLin p + pairing D α₂.toLin p := by
  apply act_injective D
  rw [D.act_add]
  ext x
  simp only [LinearMap.add_apply, act_pairing]
  exact add_smul (α₁.toLin x) (α₂.toLin x) p

lemma pairing_smul_right (α : Pstar D) (s : S) (p : D.P) :
    pairing D α.toLin (s • p) = pairing D (rmulS D α s).toLin p := by
  apply act_injective D
  ext x
  simp [act_pairing, rmulS, mul_smul]

lemma pairing_add_right (α : Pstar D) (p₁ p₂ : D.P) :
    pairing D α.toLin (p₁ + p₂) = pairing D α.toLin p₁ + pairing D α.toLin p₂ := by
  apply act_injective D
  rw [D.act_add]
  ext x
  simp [act_pairing, smul_add]

lemma pairing_act_right (α : Pstar D) (p : D.P) (r : R) :
    pairing D α.toLin (D.act r p) = pairing D α.toLin p * r := by
  apply act_injective D
  rw [D.act_mul]
  ext x
  simp [act_pairing, map_smul]

lemma pairing_smul_Pstar (α : Pstar D) (p : D.P) (γ : Pstar D) :
    pairing D α.toLin p • γ = rmulS D α (γ.toLin p) := by
  apply HomP.ext_lin D
  intro x
  change γ.toLin (D.act (pairing D α.toLin p) x) = α.toLin x * γ.toLin p
  rw [act_pairing, map_smul]
  rfl

lemma sum_pairing_gen (α : Pstar D) :
    ∑ i : D.idxB, pairing D α.toLin (D.q i) • (⟨D.γ i⟩ : Pstar D) = α := by
  have h : ∀ i : D.idxB,
      pairing D α.toLin (D.q i) • (⟨D.γ i⟩ : Pstar D) = rmulS D α (D.γ i (D.q i)) :=
    fun i => pairing_smul_Pstar D α (D.q i) ⟨D.γ i⟩
  simp_rw [h]
  apply HomP.ext_lin D
  intro x
  have hsum : ∀ (s : Finset D.idxB) (f : D.idxB → Pstar D),
      (∑ i ∈ s, f i).toLin x = ∑ i ∈ s, (f i).toLin x := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact congr_arg ((f i).toLin x + ·) ih
  rw [hsum]
  simp only [rmulS, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.mul_sum, D.gen_eq, mul_one]

-- Type synonym for Pstar →ₗ[R] M with left S-module structure
structure HomPstar (D : MoritaData R S) (M : ModuleCat.{u} R) where
  toLin : Pstar D →ₗ[R] M

lemma HomPstar.ext_lin {M : ModuleCat.{u} R} {f g : HomPstar D M}
    (h : ∀ α : Pstar D, f.toLin α = g.toLin α) : f = g := by
  cases f; cases g; congr 1; exact LinearMap.ext h

instance (M : ModuleCat.{u} R) : AddCommGroup (HomPstar D M) where
  add f g := ⟨f.toLin + g.toLin⟩
  zero := ⟨0⟩
  neg f := ⟨-f.toLin⟩
  nsmul n f := ⟨n • f.toLin⟩
  zsmul z f := ⟨z • f.toLin⟩
  add_assoc a b c := HomPstar.ext_lin D fun α => add_assoc _ _ _
  zero_add a := HomPstar.ext_lin D fun α => zero_add _
  add_zero a := HomPstar.ext_lin D fun α => add_zero _
  nsmul_zero a := HomPstar.ext_lin D fun α => zero_nsmul _
  nsmul_succ n a := HomPstar.ext_lin D fun α => succ_nsmul _ _
  zsmul_zero' a := HomPstar.ext_lin D fun α => zero_zsmul _
  zsmul_succ' n a := HomPstar.ext_lin D fun α => by
    change ((Int.ofNat n.succ) • a.toLin) α = ((Int.ofNat n) • a.toLin) α + a.toLin α
    rw [LinearMap.smul_apply, LinearMap.smul_apply, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast,
      Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' n a := HomPstar.ext_lin D fun α => by
    change (Int.negSucc n • a.toLin) α = -(((Int.ofNat n.succ) • a.toLin) α)
    rw [LinearMap.smul_apply, LinearMap.smul_apply, negSucc_zsmul, Int.ofNat_eq_natCast, natCast_zsmul]
  neg_add_cancel a := HomPstar.ext_lin D fun α => neg_add_cancel _
  add_comm a b := HomPstar.ext_lin D fun α => add_comm _ _

def rmulSLin (s : S) : Pstar D →ₗ[R] Pstar D where
  toFun α := rmulS D α s
  map_add' α₁ α₂ := HomP.ext_lin D fun x => by
    change (α₁.toLin x + α₂.toLin x) * s = α₁.toLin x * s + α₂.toLin x * s
    exact add_mul _ _ _
  map_smul' r α := HomP.ext_lin D fun x => rfl

instance (M : ModuleCat.{u} R) : Module S (HomPstar D M) where
  smul s f := ⟨f.toLin.comp (rmulSLin D s)⟩
  one_smul f := HomPstar.ext_lin D fun α => by
    change f.toLin (rmulS D α 1) = f.toLin α
    congr 1
    exact HomP.ext_lin D fun x => mul_one _
  mul_smul s₁ s₂ f := HomPstar.ext_lin D fun α => by
    change f.toLin (rmulS D α (s₁ * s₂)) = f.toLin (rmulS D (rmulS D α s₁) s₂)
    congr 1
    exact HomP.ext_lin D fun x => (mul_assoc _ _ _).symm
  smul_zero s := HomPstar.ext_lin D fun α => rfl
  smul_add s f g := HomPstar.ext_lin D fun α => rfl
  add_smul s₁ s₂ f := HomPstar.ext_lin D fun α => by
    change f.toLin (rmulS D α (s₁ + s₂)) = f.toLin (rmulS D α s₁) + f.toLin (rmulS D α s₂)
    rw [← map_add]
    congr 1
    exact HomP.ext_lin D fun x => mul_add _ _ _
  zero_smul f := HomPstar.ext_lin D fun α => by
    change f.toLin (rmulS D α 0) = 0
    have h0 : rmulS D α 0 = 0 := HomP.ext_lin D fun x => mul_zero _
    rw [h0, map_zero]

def moritaG : ModuleCat.{u} S ⥤ ModuleCat.{u} R where
  obj N := ModuleCat.of R (HomP D N)
  map g := ModuleCat.ofHom
    { toFun := fun f => ⟨g.hom.comp f.toLin⟩
      map_add' := fun f₁ f₂ => HomP.ext_lin D fun x => map_add g.hom _ _
      map_smul' := fun r f => HomP.ext_lin D fun x => rfl }
  map_id N := by apply ModuleCat.hom_ext; ext f; exact HomP.ext_lin D fun x => rfl
  map_comp g₁ g₂ := by apply ModuleCat.hom_ext; ext f; exact HomP.ext_lin D fun x => rfl

def moritaH : ModuleCat.{u} R ⥤ ModuleCat.{u} S where
  obj M := ModuleCat.of S (HomPstar D M)
  map f := ModuleCat.ofHom
    { toFun := fun ψ => ⟨f.hom.comp ψ.toLin⟩
      map_add' := fun ψ₁ ψ₂ => HomPstar.ext_lin D fun α => map_add f.hom _ _
      map_smul' := fun s ψ => HomPstar.ext_lin D fun α => rfl }
  map_id M := by apply ModuleCat.hom_ext; ext ψ; exact HomPstar.ext_lin D fun α => rfl
  map_comp f₁ f₂ := by apply ModuleCat.hom_ext; ext ψ; exact HomPstar.ext_lin D fun α => rfl

def etaLin (M : ModuleCat.{u} R) : M →ₗ[R] (moritaH D ⋙ moritaG D).obj M where
  toFun m :=
    ⟨{ toFun := fun p =>
         ⟨{ toFun := fun α => pairing D α.toLin p • m
            map_add' := fun α₁ α₂ => by rw [pairing_add_left, add_smul]
            map_smul' := fun r α => by rw [pairing_smul_left, mul_smul]; rfl }⟩
       map_add' := fun p₁ p₂ => HomPstar.ext_lin D fun α => by
         change pairing D α.toLin (p₁ + p₂) • m = pairing D α.toLin p₁ • m + pairing D α.toLin p₂ • m
         rw [pairing_add_right, add_smul]
       map_smul' := fun s p => HomPstar.ext_lin D fun α => by
         change pairing D α.toLin (s • p) • m = pairing D (rmulS D α s).toLin p • m
         rw [pairing_smul_right] }⟩
  map_add' m₁ m₂ := HomP.ext_lin D fun p => HomPstar.ext_lin D fun α => smul_add _ _ _
  map_smul' r m := HomP.ext_lin D fun p => HomPstar.ext_lin D fun α => by
    change pairing D α.toLin p • (r • m) = pairing D α.toLin (D.act r p) • m
    rw [pairing_act_right, mul_smul]

def etaEquiv (M : ModuleCat.{u} R) : M ≃ₗ[R] (moritaH D ⋙ moritaG D).obj M :=
  { etaLin D M with
    invFun := fun Φ => ∑ j : D.idxA, (Φ.toLin (D.a j)).toLin ⟨D.β j⟩
    left_inv := fun m => by
      change ∑ j : D.idxA, pairing D (D.β j) (D.a j) • m = m
      rw [← Finset.sum_smul, sum_pairing_dual_basis, one_smul]
    right_inv := fun Φ => by
      apply HomP.ext_lin D
      intro p
      apply HomPstar.ext_lin D
      intro α
      change pairing D α.toLin p • (∑ j : D.idxA, (Φ.toLin (D.a j)).toLin ⟨D.β j⟩) = (Φ.toLin p).toLin α
      rw [Finset.smul_sum]
      have h1 : ∀ j : D.idxA,
          pairing D α.toLin p • (Φ.toLin (D.a j)).toLin ⟨D.β j⟩ =
          (Φ.toLin (D.β j p • D.a j)).toLin α := by
        intro j
        rw [← (Φ.toLin (D.a j)).toLin.map_smul, pairing_smul_Pstar D α p ⟨D.β j⟩]
        rw [Φ.toLin.map_smul]
        rfl
      simp_rw [h1]
      have hsum : ∀ (s : Finset D.idxA) (f : D.idxA → HomPstar D M),
          (∑ j ∈ s, f j).toLin α = ∑ j ∈ s, (f j).toLin α := by
        intro s f
        classical
        induction s using Finset.induction_on with
        | empty => rfl
        | insert j s hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj]
          exact congr_arg ((f j).toLin α + ·) ih
      let f : D.idxA → HomPstar D M := fun j => Φ.toLin (D.β j p • D.a j)
      have h2 : ∑ j : D.idxA, (f j).toLin α = (∑ j : D.idxA, f j).toLin α :=
        (hsum Finset.univ f).symm
      rw [h2]
      have h3 : ∑ j : D.idxA, f j = Φ.toLin (∑ j : D.idxA, D.β j p • D.a j) :=
        (map_sum (Φ.toLin : D.P →ₗ[S] HomPstar D M) _ _).symm
      rw [h3, D.dual_basis] }

def epsLin (N : ModuleCat.{u} S) : N →ₗ[S] (moritaG D ⋙ moritaH D).obj N where
  toFun n :=
    ⟨{ toFun := fun α =>
         ⟨{ toFun := fun p => α.toLin p • n
            map_add' := fun p₁ p₂ => by rw [map_add, add_smul]
            map_smul' := fun s p => by simp [mul_smul] }⟩
       map_add' := fun α₁ α₂ => HomP.ext_lin D fun p => by
         change (α₁.toLin p + α₂.toLin p) • n = α₁.toLin p • n + α₂.toLin p • n
         exact add_smul _ _ _
       map_smul' := fun r α => HomP.ext_lin D fun p => rfl }⟩
  map_add' n₁ n₂ := HomPstar.ext_lin D fun α => HomP.ext_lin D fun p => smul_add _ _ _
  map_smul' s n := HomPstar.ext_lin D fun α => HomP.ext_lin D fun p => by
    change α.toLin p • (s • n) = (α.toLin p * s) • n
    rw [mul_smul]

def epsEquiv (N : ModuleCat.{u} S) : N ≃ₗ[S] (moritaG D ⋙ moritaH D).obj N :=
  { epsLin D N with
    invFun := fun Ψ => ∑ i : D.idxB, (Ψ.toLin ⟨D.γ i⟩).toLin (D.q i)
    left_inv := fun n => by
      change ∑ i : D.idxB, D.γ i (D.q i) • n = n
      rw [← Finset.sum_smul, D.gen_eq, one_smul]
    right_inv := fun Ψ => by
      apply HomPstar.ext_lin D
      intro α
      apply HomP.ext_lin D
      intro p
      change α.toLin p • (∑ i : D.idxB, (Ψ.toLin ⟨D.γ i⟩).toLin (D.q i)) = (Ψ.toLin α).toLin p
      rw [Finset.smul_sum]
      have h1 : ∀ i : D.idxB,
          α.toLin p • (Ψ.toLin ⟨D.γ i⟩).toLin (D.q i) =
          (Ψ.toLin (pairing D α.toLin (D.q i) • ⟨D.γ i⟩)).toLin p := by
        intro i
        rw [← (Ψ.toLin ⟨D.γ i⟩).toLin.map_smul, ← act_pairing D α.toLin (D.q i) p]
        rw [Ψ.toLin.map_smul]
        rfl
      simp_rw [h1]
      have hsum : ∀ (s : Finset D.idxB) (f : D.idxB → HomP D N),
          (∑ i ∈ s, f i).toLin p = ∑ i ∈ s, (f i).toLin p := by
        intro s f
        classical
        induction s using Finset.induction_on with
        | empty => rfl
        | insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi]
          exact congr_arg ((f i).toLin p + ·) ih
      let f : D.idxB → HomP D N := fun i => Ψ.toLin (pairing D α.toLin (D.q i) • ⟨D.γ i⟩)
      have h2 : ∑ i : D.idxB, (f i).toLin p = (∑ i : D.idxB, f i).toLin p :=
        (hsum Finset.univ f).symm
      rw [h2]
      have h3 : ∑ i : D.idxB, f i = Ψ.toLin (∑ i : D.idxB, pairing D α.toLin (D.q i) • ⟨D.γ i⟩) :=
        (map_sum (Ψ.toLin : Pstar D →ₗ[R] HomP D N) _ _).symm
      rw [h3, sum_pairing_gen] }

def moritaEquiv : ModuleCat.{u} R ≌ ModuleCat.{u} S := by
  let η : 𝟭 (ModuleCat.{u} R) ≅ moritaH D ⋙ moritaG D :=
    NatIso.ofComponents
      (fun M => (etaEquiv D M).toModuleIso)
      (fun f => by
        apply ModuleCat.hom_ext
        ext m
        apply HomP.ext_lin D
        intro p
        apply HomPstar.ext_lin D
        intro α
        change pairing D α.toLin p • f m = f (pairing D α.toLin p • m)
        rw [map_smul])
  let ε : moritaG D ⋙ moritaH D ≅ 𝟭 (ModuleCat.{u} S) :=
    NatIso.ofComponents
      (fun N => (epsEquiv D N).symm.toModuleIso)
      (fun g => by
        apply ModuleCat.hom_ext
        ext Ψ
        change ∑ i : D.idxB, g ((Ψ.toLin ⟨D.γ i⟩).toLin (D.q i)) =
          g (∑ i : D.idxB, (Ψ.toLin ⟨D.γ i⟩).toLin (D.q i))
        exact (map_sum g.hom _ _).symm)
  exact CategoryTheory.Equivalence.mk (moritaH D) (moritaG D) η ε

end MoritaConstruction

-- Extract MoritaData from an equivalence FGModuleCat R ≌ FGModuleCat S
noncomputable def moritaDataOfFGEquiv {R S : Type u} [Ring R] [Ring S]
    (e : FGModuleCat.{u} R ≌ FGModuleCat.{u} S) : MoritaData R S := by
  classical
  haveI : HasBinaryProducts (FGModuleCat.{u} R) := fgHasBinaryProducts R
  haveI : e.functor.Additive := Functor.additive_of_preserves_binary_products e.functor
  let R_obj : FGModuleCat.{u} R := FGModuleCat.of R R
  let P_obj : FGModuleCat.{u} S := e.functor.obj R_obj
  let rmul : R → (R_obj ⟶ R_obj) := fun r =>
    FGModuleCat.ofHom
      { toFun := fun x => x * r
        map_add' := fun x y => add_mul x y r
        map_smul' := fun a x => by simp [mul_assoc] }
  have hrmul_eq : ∀ f : R_obj ⟶ R_obj, f = rmul (f.hom.hom 1) := by
    intro f
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change f.hom.hom x = x * f.hom.hom 1
    have h := f.hom.hom.map_smul x (1 : R)
    simpa using h
  let act : R → (P_obj →ₗ[S] P_obj) := fun r => (e.functor.map (rmul r)).hom.hom
  let actInv : (P_obj →ₗ[S] P_obj) → R := fun φ =>
    (e.functor.preimage (FGModuleCat.ofHom φ)).hom.hom 1
  -- Projectivity of R_obj in FGModuleCat R
  have hR_proj : ∀ {M N : FGModuleCat.{u} R} (g : M ⟶ N) [Epi g] (h : R_obj ⟶ N),
      ∃ l : R_obj ⟶ M, l ≫ g = h := by
    intro M N g hg h
    obtain ⟨m, hm⟩ := (fgEpi_iff_surjective g).mp hg (h.hom.hom 1)
    refine ⟨FGModuleCat.ofHom (LinearMap.toSpanSingleton R M m), ?_⟩
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change g.hom.hom (x • m) = h.hom.hom x
    rw [map_smul, hm]
    have hx := h.hom.hom.map_smul x (1 : R)
    simpa using hx.symm
  -- Projectivity of P_obj in FGModuleCat S
  have hP_proj : ∀ {M N : FGModuleCat.{u} S} (g : M ⟶ N) [Epi g] (h : P_obj ⟶ N),
      ∃ l : P_obj ⟶ M, l ≫ g = h := by
    intro M N g hg h
    haveI : Epi (e.inverse.map g) := inferInstance
    obtain ⟨l', hl'⟩ := hR_proj (e.inverse.map g) (e.unitIso.hom.app R_obj ≫ e.inverse.map h)
    refine ⟨e.functor.map l' ≫ e.counitIso.hom.app M, ?_⟩
    have hnat_g : e.functor.map (e.inverse.map g) ≫ e.counitIso.hom.app N = e.counitIso.hom.app M ≫ g :=
      e.counitIso.hom.naturality g
    have hnat_h : e.functor.map (e.inverse.map h) ≫ e.counitIso.hom.app N = e.counitIso.hom.app P_obj ≫ h :=
      e.counitIso.hom.naturality h
    rw [Category.assoc, ← hnat_g, ← Category.assoc, ← e.functor.map_comp, hl']
    rw [e.functor.map_comp, Category.assoc, hnat_h]
    rw [← Category.assoc, e.functor_unitIso_comp R_obj, Category.id_comp]
  -- Dual basis for P_obj from a finite generating set
  let s : Finset P_obj := (Module.Finite.fg_top (R := S) (M := P_obj)).choose
  have hs : Submodule.span S (s : Set P_obj) = ⊤ :=
    (Module.Finite.fg_top (R := S) (M := P_obj)).choose_spec
  let F_S : FGModuleCat.{u} S := FGModuleCat.of S (s → S)
  let piP : F_S ⟶ P_obj := FGModuleCat.ofHom
    { toFun := fun v => ∑ j : s, v j • j.1
      map_add' := fun v w => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [Finset.smul_sum, mul_smul] }
  have hpiP : Epi piP := by
    rw [fgEpi_iff_surjective]
    have hrange : LinearMap.range piP.hom.hom = ⊤ := by
      rw [eq_top_iff, ← hs, Submodule.span_le]
      intro x hx
      refine ⟨fun j : s => if j.1 = x then 1 else 0, ?_⟩
      change ∑ j : s, (if j.1 = x then (1 : S) else 0) • j.1 = x
      rw [Finset.sum_eq_single (⟨x, hx⟩ : s)]
      · simp
      · intro j _ hj
        have hne : j.1 ≠ x := fun h => hj (Subtype.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    intro x
    have hx : x ∈ LinearMap.range piP.hom.hom := hrange.symm ▸ Submodule.mem_top
    exact hx
  let σ : P_obj ⟶ F_S := (hP_proj piP (𝟙 P_obj)).choose
  have hσ : σ ≫ piP = 𝟙 P_obj := (hP_proj piP (𝟙 P_obj)).choose_spec
  -- Generator data from S_obj = FGModuleCat.of S S
  let S_obj : FGModuleCat.{u} S := FGModuleCat.of S S
  let Q_obj : FGModuleCat.{u} R := e.inverse.obj S_obj
  let t : Finset Q_obj := (Module.Finite.fg_top (R := R) (M := Q_obj)).choose
  have ht : Submodule.span R (t : Set Q_obj) = ⊤ :=
    (Module.Finite.fg_top (R := R) (M := Q_obj)).choose_spec
  let F_R : FGModuleCat.{u} R := FGModuleCat.of R (t → R)
  let piQ : F_R ⟶ Q_obj := FGModuleCat.ofHom
    { toFun := fun v => ∑ i : t, v i • i.1
      map_add' := fun v w => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [Finset.smul_sum, mul_smul] }
  have hpiQ : Epi piQ := by
    rw [fgEpi_iff_surjective]
    have hrange : LinearMap.range piQ.hom.hom = ⊤ := by
      rw [eq_top_iff, ← ht, Submodule.span_le]
      intro x hx
      refine ⟨fun i : t => if i.1 = x then 1 else 0, ?_⟩
      change ∑ i : t, (if i.1 = x then (1 : R) else 0) • i.1 = x
      rw [Finset.sum_eq_single (⟨x, hx⟩ : t)]
      · simp
      · intro i _ hi
        have hne : i.1 ≠ x := fun h => hi (Subtype.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    intro x
    have hx : x ∈ LinearMap.range piQ.hom.hom := hrange.symm ▸ Submodule.mem_top
    exact hx
  let surjS : e.functor.obj F_R ⟶ S_obj := e.functor.map piQ ≫ e.counitIso.hom.app S_obj
  have hsurjS : Function.Surjective surjS.hom.hom :=
    (fgEpi_iff_surjective surjS).mp (epi_comp _ _)
  let u : e.functor.obj F_R := (hsurjS 1).choose
  have hu : surjS.hom.hom u = 1 := (hsurjS 1).choose_spec
  let projR : t → (F_R ⟶ R_obj) := fun i => FGModuleCat.ofHom (LinearMap.proj i)
  let inclR : t → (R_obj ⟶ F_R) := fun i => FGModuleCat.ofHom (LinearMap.single R (fun _ : t => R) i)
  have hsum_id : ∑ i : t, projR i ≫ inclR i = 𝟙 F_R := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    funext k
    have hsum_hom : ∀ (st : Finset t) (f : t → (F_R ⟶ F_R)),
        (∑ i ∈ st, f i).hom.hom v = ∑ i ∈ st, (f i).hom.hom v := by
      intro st f
      induction st using Finset.induction_on with
      | empty => rfl
      | insert i st hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        exact congr_arg ((f i).hom.hom v + ·) ih
    rw [hsum_hom]
    change (∑ i : t, LinearMap.single R (fun _ : t => R) i (v i)) k = v k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [Pi.single_eq_of_ne (Ne.symm hik)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsum_map : ∑ i : t, e.functor.map (projR i) ≫ e.functor.map (inclR i) = 𝟙 (e.functor.obj F_R) := by
    simp_rw [← e.functor.map_comp]
    rw [← e.functor.map_sum, hsum_id, e.functor.map_id]
  exact
    { P := P_obj
      instAdd := inferInstance
      instMod := inferInstance
      act := act
      act_one := by
        have h1 : rmul 1 = 𝟙 R_obj := by
          apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x; exact mul_one x
        simp [act, h1]
      act_mul := fun r₁ r₂ => by
        have hm : rmul (r₁ * r₂) = rmul r₁ ≫ rmul r₂ := by
          apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x; exact (mul_assoc x r₁ r₂).symm
        simp [act, hm]
      act_add := fun r₁ r₂ => by
        have ha : rmul (r₁ + r₂) = rmul r₁ + rmul r₂ := by
          apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x; exact mul_add x r₁ r₂
        simp only [act, ha, e.functor.map_add]
        rfl
      actInv := actInv
      act_actInv := fun φ => by
        dsimp [act, actInv]
        rw [← hrmul_eq (e.functor.preimage (FGModuleCat.ofHom φ)), e.functor.map_preimage]
        rfl
      actInv_act := fun r => by
        dsimp [act, actInv]
        have hpre : e.functor.preimage (FGModuleCat.ofHom (e.functor.map (rmul r)).hom.hom) = rmul r := by
          apply e.functor.map_injective
          rw [e.functor.map_preimage]
          rfl
        rw [hpre]
        exact one_mul r
      idxA := s
      instFinA := inferInstance
      a := fun j => j.1
      β := fun j => (LinearMap.proj j).comp σ.hom.hom
      dual_basis := fun x => by
        have hx := congr_arg (fun k : P_obj ⟶ P_obj => k.hom.hom x) hσ
        exact hx
      idxB := t
      instFinB := inferInstance
      q := fun i => (e.functor.map (projR i)).hom.hom u
      γ := fun i => (e.functor.map (inclR i) ≫ surjS).hom.hom
      gen_eq := by
        have h1 : ∑ i : t, (e.functor.map (inclR i) ≫ surjS).hom.hom ((e.functor.map (projR i)).hom.hom u) =
            surjS.hom.hom ((∑ i : t, e.functor.map (projR i) ≫ e.functor.map (inclR i)).hom.hom u) := by
          have hsum_hom : ∀ (st : Finset t) (f : t → (e.functor.obj F_R ⟶ e.functor.obj F_R)),
              (∑ i ∈ st, f i).hom.hom u = ∑ i ∈ st, (f i).hom.hom u := by
            intro st f
            induction st using Finset.induction_on with
            | empty => rfl
            | insert i st hi ih =>
              rw [Finset.sum_insert hi, Finset.sum_insert hi]
              exact congr_arg ((f i).hom.hom u + ·) ih
          rw [hsum_hom, map_sum]
          rfl
        rw [h1, hsum_map]
        simpa using hu }

noncomputable def backwardEquiv {R S : Type u} [Ring R] [Ring S]
    (e : FGModuleCat.{u} R ≌ FGModuleCat.{u} S) :
    ModuleCat.{u} R ≌ ModuleCat.{u} S :=
  moritaEquiv (moritaDataOfFGEquiv e)

end Backward

end OMA.P_mo_495702

theorem OMA.solution : type_of% @OMA.S_mo_495702.main := by
  intro R S _ _
  constructor
  · rintro ⟨e⟩
    exact ⟨OMA.P_mo_495702.forwardEquiv e⟩
  · rintro ⟨e⟩
    exact ⟨OMA.P_mo_495702.backwardEquiv e⟩
