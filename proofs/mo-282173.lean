import OMAStatements.S_mo_282173
import Mathlib
-- Credit: @pankajarm

open CategoryTheory CategoryTheory.Limits

namespace OMA.P282173

open OMA.S_mo_282173

variable {G : Type} [Groupoid.{0} G] {B : Type} {b : B → G}

theorem factorSingleton {X Z : Site b} (g : Z ⟶ X) (j : Z.I) (c : InducedCategory G b)
    (x : X.I) (hj : g.f j = x) (φ : c ⟶ X.obj x) :
    ∃ k : (FormalCoproduct.incl _).obj c ⟶ Z, k ≫ g = FormalCoproduct.Hom.fromIncl x φ := by
  subst hj
  refine ⟨FormalCoproduct.Hom.fromIncl j (φ ≫ Groupoid.inv (g.φ j)), ?_⟩
  refine FormalCoproduct.hom_ext rfl (fun _ => ?_)
  show ((φ ≫ Groupoid.inv (g.φ j)) ≫ g.φ j) ≫ 𝟙 _ = φ
  simp

variable (b) in
def topJ : GrothendieckTopology (Site b) where
  sieves X := {S | ∀ i : X.I, ∃ (Y : Site b) (f : Y ⟶ X) (j : Y.I), S f ∧ f.f j = i}
  top_mem' X i := ⟨X, 𝟙 X, i, trivial, rfl⟩
  pullback_stable' X Y S f hS i := by
    obtain ⟨Z, g, j, hg, hj⟩ := hS (f.f i)
    obtain ⟨k, hk⟩ := factorSingleton g j (Y.obj i) (f.f i) hj (f.φ i)
    refine ⟨(FormalCoproduct.incl _).obj (Y.obj i),
      FormalCoproduct.Hom.fromIncl i (𝟙 _), PUnit.unit, ?_, rfl⟩
    have e : FormalCoproduct.Hom.fromIncl i (𝟙 _) ≫ f = k ≫ g := by
      rw [hk]
      exact FormalCoproduct.hom_ext rfl (fun _ => by
        show (𝟙 _ ≫ f.φ i) ≫ 𝟙 _ = f.φ i
        simp)
    rw [Sieve.pullback_apply, e]
    exact S.downward_closed hg k
  transitive' X S hS R hR i := by
    obtain ⟨Z, g, j, hg, hj⟩ := hS i
    obtain ⟨W, h, k, hh, hk⟩ := hR hg j
    refine ⟨W, h ≫ g, k, hh, ?_⟩
    show g.f (h.f k) = i
    rw [hk, hj]

theorem mem_topJ (X : Site b) (S : Sieve X) : S ∈ topJ b X ↔
    ∀ i : X.I, ∃ (Y : Site b) (f : Y ⟶ X) (j : Y.I), S f ∧ f.f j = i := Iff.rfl

instance coverDense : (FormalCoproduct.incl (InducedCategory G b)).IsCoverDense (topJ b) where
  is_cover U i := ⟨(FormalCoproduct.incl _).obj (U.obj i),
    FormalCoproduct.Hom.fromIncl i (𝟙 _), PUnit.unit, Presieve.in_coverByImage _ _, rfl⟩

theorem induced_eq_bot :
    (FormalCoproduct.incl (InducedCategory G b)).inducedTopology (topJ b) = ⊥ := by
  ext X S
  rw [Functor.mem_inducedTopology_iff_of_isCoverDense, GrothendieckTopology.bot_covering]
  constructor
  · intro h
    obtain ⟨Y, f, j, ⟨Z, g, h', hg, e⟩, hj⟩ := h PUnit.unit
    rw [← Sieve.id_mem_iff_eq_top]
    have := S.downward_closed hg (Groupoid.inv g)
    simpa using this
  · rintro rfl
    rw [Sieve.functorPushforward_top]
    exact (topJ b).top_mem _

end OMA.P282173

theorem OMA.solution : type_of% @OMA.S_mo_282173.main := by
  intro G _ B b hb
  refine ⟨OMA.P282173.topJ b, fun X S => Iff.rfl, ?_⟩
  intro A _ _
  have e1 := (FormalCoproduct.incl (InducedCategory G b)).sheafInducedTopologyEquivOfIsCoverDense
    (OMA.P282173.topJ b) A
  rw [OMA.P282173.induced_eq_bot] at e1
  have : (inducedFunctor b).EssSurj := ⟨fun x => by
    obtain ⟨y, ⟨f⟩⟩ := hb x
    exact ⟨y, ⟨(Groupoid.isoEquivHom _ _).symm f⟩⟩⟩
  have : (inducedFunctor b).IsEquivalence := { }
  let E : InducedCategory G b ≌ G := (inducedFunctor b).asEquivalence
  let E2 : (InducedCategory G b)ᵒᵖ ≌ G := E.op.trans (Groupoid.invEquivalence (C := G)).symm
  exact ⟨(E2.congrLeft (E := A)).symm.trans ((sheafBotEquivalence A).symm.trans e1)⟩
