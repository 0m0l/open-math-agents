import OMAStatements.S_mo_45421
import Mathlib.Topology.Sheaves.Skyscraper
import Mathlib.Data.ZMod.Basic
open CategoryTheory Limits AlgebraicGeometry TopCat SheafOfModules OMA.S_mo_45421
noncomputable section
namespace Aux45421
open scoped Classical
abbrev T := TopCat.of PUnit.{1}
def p : T := PUnit.unit
abbrev A := CommRingCat.of (ZMod 6)
abbrev F := skyscraperSheaf (X := T) p A
abbrev X : SheafedSpace.{1,0,0} CommRingCat.{0} :=
  ⟨⟨T, F.obj⟩, F.property⟩
lemma ns (S : Scheme.{0}) : IsEmpty (X ≅ S.toSheafedSpace) := by
  constructor
  intro e
  let i := SheafedSpace.forgetToPresheafedSpace.mapIso e
  let j := PresheafedSpace.stalkMap.stalkIso i p ≪≫
    skyscraperPresheafStalkOfSpecializes p A (specializes_refl p)
  let y : S := i.hom.base p
  have : IsLocalRing ((SheafedSpace.forgetToPresheafedSpace.obj S.toSheafedSpace).presheaf.stalk (i.hom.base p)) := by
    change IsLocalRing (S.presheaf.stalk y)
    infer_instance
  have : IsLocalRing (ZMod 6) := j.commRingCatIsoToRingEquiv.isLocalRing
  have h := IsLocalRing.isUnit_or_isUnit_of_add_one (show (3 : ZMod 6) + 4 = 1 by decide)
  revert h
  decide

abbrev R := ringCatSheaf X
abbrev U := unit.{0} R
open Opposite TopologicalSpace
lemma six : (6 : ℕ) • 𝟙 U = 0 := by
  simp only [show (6 : ℕ) = 1+1+1+1+1+1 by rfl, add_smul, one_smul]
  ext V
  change (1+1+1+1+1+1 : R.obj.obj V) = 0
  change (1+1+1+1+1+1 : (skyscraperPresheaf p A).obj V) = 0
  by_cases h : p ∈ V.unop
  · rw [skyscraperPresheaf_obj, if_pos h]
    change (1+1+1+1+1+1 : ZMod 6) = 0
    decide
  · have ht := CommRingCat.subsingleton_of_isTerminal (isTerminalSkyscraperSheafObjObjOfNotMem (A := A) (U := V) h)
    exact ht.elim _ _

abbrev B := free (R := R) PUnit.{1}
def e : B ≅ U := coproductUniqueIso (fun _ : PUnit.{1} => U)
abbrev f := 𝟙 B + 𝟙 B
abbrev M := cokernel f
abbrev g : B ⟶ M := cokernel.π f
lemma qc : M.IsQuasicoherent :=
  (presentationOfIsCokernelFree f g (cokernel.condition f) (cokernelIsCokernel f)).isQuasicoherent

lemma two : 𝟙 M + 𝟙 M = 0 := by
  apply (cancel_epi g).mp
  simpa only [g, f, Preadditive.comp_add, Preadditive.add_comp, Category.id_comp, Category.comp_id, comp_zero] using cokernel.condition f

lemma factor : ∃ (a : U ⟶ M) (b : M ⟶ U), a ≫ b = 𝟙 U + 𝟙 U + 𝟙 U := by
  let t := 𝟙 U + 𝟙 U + 𝟙 U
  have ht : t + t = 0 := by
    simpa only [t, show (6 : ℕ) = (1+1+1)+(1+1+1) by rfl, add_smul, one_smul] using six
  have hh : f ≫ (e.hom ≫ t) = 0 := by
    rw [show f = 𝟙 B + 𝟙 B from rfl, Preadditive.add_comp, Category.id_comp,
      ← Preadditive.comp_add, ht, comp_zero]
  exact ⟨e.inv ≫ g, cokernel.desc f _ hh, by simp [g, t]⟩

lemma nz (V : Opens T) (h : p ∈ V) :
    (𝟙 (U.over V) + 𝟙 (U.over V) ≠ 0) ∧
    (𝟙 (U.over V) + 𝟙 (U.over V) + 𝟙 (U.over V) ≠ 0) := by
  constructor
  · intro he
    have hh := congrArg (fun k : U.over V ⟶ U.over V =>
      (k.val.app (op (Over.mk (𝟙 V)))).hom (1 : R.obj.obj (op V))) he
    change (1+1 : (skyscraperPresheaf p A).obj (op V)) = 0 at hh
    rw [skyscraperPresheaf_obj, if_pos h] at hh
    exact (by decide : (1+1 : ZMod 6) ≠ 0) hh
  · intro he
    have hh := congrArg (fun k : U.over V ⟶ U.over V =>
      (k.val.app (op (Over.mk (𝟙 V)))).hom (1 : R.obj.obj (op V))) he
    change (1+1+1 : (skyscraperPresheaf p A).obj (op V)) = 0 at hh
    rw [skyscraperPresheaf_obj, if_pos h] at hh
    exact (by decide : (1+1+1 : ZMod 6) ≠ 0) hh

lemma nzM (V : Opens T) (h : p ∈ V) : ¬ IsZero (M.over V) := by
  intro z
  obtain ⟨a,b,hab⟩ := factor
  apply (nz V h).2
  let L := overFunctor.{0} R V
  change L.map (𝟙 U + 𝟙 U + 𝟙 U) = L.map 0
  rw [← hab, L.map_comp, z.eq_of_tgt (L.map a) 0, zero_comp]
  rfl

lemma obstruction {C : Type 1} [Category.{0} C] [Preadditive C]
    (D N : C) (I : Type) [HasCoproduct (fun _ : I => D)]
    (i : ∐ (fun _ : I => D) ≅ N) (hn : ¬ IsZero N)
    (hd : 𝟙 D + 𝟙 D ≠ 0) (ht : 𝟙 N + 𝟙 N = 0) : False := by
  cases isEmpty_or_nonempty I with
  | inl he =>
    apply hn
    apply (IsZero.iff_id_eq_zero N).mpr
    apply (cancel_epi i.hom).mp
    apply Sigma.hom_ext
    intro j
    exact (he.false j).elim
  | inr he =>
    obtain ⟨j⟩ := he
    let a := Sigma.ι (fun _ : I => D) j ≫ i.hom
    let b := i.inv ≫ Sigma.desc (fun _ : I => 𝟙 D)
    have hab : a ≫ b = 𝟙 D := by simp [a,b]
    apply hd
    have H := congrArg (fun k : N ⟶ N => a ≫ k ≫ b) ht
    simpa only [Preadditive.add_comp, Preadditive.comp_add, Category.id_comp,
      hab, zero_comp, comp_zero] using H

lemma nf : ¬ M.IsLocallyFree := by
  intro hl
  obtain ⟨q,hq⟩ := IsLocallyFree.exists_isLocallyFreeData (M := M)
  obtain ⟨j,hj⟩ := ((Opens.coversTop_iff T q.X).mp q.coversTop).exists_mem p
  have := hq.isIso j
  let i := asIso (q.generators j).π
  exact obstruction (U.over (q.X j)) (M.over (q.X j)) (q.generators j).I
    i (nzM _ hj) (nz _ hj).1
    (congrArg (overFunctor.{0} R (q.X j)).map two)

lemma nonzero : ¬ IsZero M := by
  intro h
  apply nzM ⊤ (show p ∈ (⊤ : Opens T) from trivial)
  exact (IsZero.iff_id_eq_zero _).mpr
    (congrArg (overFunctor.{0} R ⊤).map ((IsZero.iff_id_eq_zero _).mp h))
end Aux45421
open Aux45421

theorem OMA.solution : type_of% @OMA.S_mo_45421.main :=
  ⟨X, ns, M, qc, nonzero, nf⟩
