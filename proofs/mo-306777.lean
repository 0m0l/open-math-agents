import OMAStatements.S_mo_306777
import Mathlib

-- Problem: mo-306777
-- Upstream: https://mathoverflow.net/questions/306777
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open AlgebraicGeometry CategoryTheory Limits OMA.S_mo_306777

namespace OMA.Aux_mo_306777

universe u

variable (S : Scheme.{u})

def B : SmoothOver S := ⟨base S, by
  change Smooth (𝟙 S)
  infer_instance⟩

lemma uniq {F : Presheaf S} (f g : F ⟶ (restrictedYoneda S).obj (base S)) :
    f = g := by
  apply NatTrans.ext
  funext X
  apply ConcreteCategory.hom_ext
  intro x
  have aux {Y : Over S} (a b : Y ⟶ base S) : a = b := by
    apply Over.OverMorphism.ext
    have ha := Over.w a
    have hb := Over.w b
    change a.left ≫ 𝟙 S = Y.hom at ha
    change b.left ≫ 𝟙 S = Y.hom at hb
    exact (cancel_mono (𝟙 (base S).left)).mp (ha.trans hb.symm)
  exact aux _ _

lemma distinct (hS : Nonempty S) : endpoint S 0 ≠ endpoint S 1 := by
  intro h
  have e := congrArg (fun f => f.app (Opposite.op (B S)) (𝟙 (base S))) h
  change 𝟙 (base S) ≫ sectionAt (base S) 0 = 𝟙 (base S) ≫ sectionAt (base S) 1 at e
  rw [Category.id_comp, Category.id_comp] at e
  have w := congrArg (fun f => f.left.appTop (AffineSpace.coord S (PUnit.unit : PUnit.{u+1}))) e
  change (AffineSpace.homOfVector (𝟙 S) (fun _ : PUnit.{u+1} => (↑(0 : ℕ) : Γ(S, ⊤)))).appTop _ =
    (AffineSpace.homOfVector (𝟙 S) (fun _ : PUnit.{u+1} => (↑(1 : ℕ) : Γ(S, ⊤)))).appTop _ at w
  rw [AffineSpace.homOfVector_appTop_coord, AffineSpace.homOfVector_appTop_coord,
    Nat.cast_zero, Nat.cast_one] at w
  let : Nonempty (⊤ : S.Opens) := ⟨⟨hS.some, trivial⟩⟩
  exact (zero_ne_one : (0 : Γ(S, ⊤)) ≠ 1) w

end OMA.Aux_mo_306777

open OMA.Aux_mo_306777

theorem OMA.solution : type_of% @OMA.S_mo_306777.main := by
  intro S hS
  constructor
  · intro F hF
    have hb := hF (B S)
    let p := (restrictedYoneda S).map (projection (base S))
    have ep : endpoint S 0 ≫ p = 𝟙 _ := uniq S _ _
    have surj : Function.Surjective (fun g : (restrictedYoneda S).obj (base S) ⟶ F => p ≫ g) := hb.2
    constructor
    · intro f g e
      obtain ⟨a, rfl⟩ := surj f
      obtain ⟨b, rfl⟩ := surj g
      change endpoint S 0 ≫ p ≫ a = endpoint S 0 ≫ p ≫ b at e
      rw [← Category.assoc, ← Category.assoc, ep, Category.id_comp, Category.id_comp] at e
      rw [e]
    · intro f
      exact ⟨p ≫ f, by change endpoint S 0 ≫ p ≫ f = f
                       rw [← Category.assoc, ep, Category.id_comp]⟩
  · intro h
    let P := pullback (endpoint S 0) (endpoint S 1)
    have unique {F : Presheaf S} (f g : F ⟶ P) : f = g :=
      pullback.hom_ext (uniq S _ _) (uniq S _ _)
    have localP : affineLineLocal S P := by
      intro X
      constructor
      · intro f g _
        exact unique f g
      · intro f
        exact ⟨(restrictedYoneda S).map (sectionAt X.obj 0) ≫ f, unique _ _⟩
    obtain ⟨g, _⟩ := (h P localP).2 (𝟙 P)
    have eq := congrArg (fun f => g ≫ f) (pullback.condition (f := endpoint S 0) (g := endpoint S 1))
    rw [← Category.assoc, ← Category.assoc, uniq S (g ≫ pullback.fst _ _) (𝟙 _),
      uniq S (g ≫ pullback.snd _ _) (𝟙 _), Category.id_comp, Category.id_comp] at eq
    exact distinct S hS eq
