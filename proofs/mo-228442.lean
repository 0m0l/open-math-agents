import OMAStatements.S_mo_228442
import Mathlib

-- Problem: mo-228442
-- Upstream: https://mathoverflow.net/questions/228442
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_228442

open OMA.S_mo_228442 CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory Simplicial

variable {X Y Z K L : SSet.{0}} {f : X ⟶ Z} {g : Y ⟶ Z}

lemma factor (K : SSet.{0}) (n : SimplexCategory) :
    fst K (simplex n) ≫ pointSection K = along K (SimplexCategory.const n ⦋0⦌ 0) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [pointSection, along]
  · exact SSet.stdSimplex.ext₀

lemma ends (K : SSet.{0}) (n : SimplexCategory) (i : Fin 2) :
    along K (endpoint n i) = fst K (simplex n) ≫ pathEndpoint K i := by
  rw [pathEndpoint, ← Category.assoc, factor]
  unfold along
  rw [← whiskerLeft_comp, ← Functor.map_comp SSet.stdSimplex.{0}]
  rfl

noncomputable def forward (c : CobarCone f g K) : PathCone f g K where
  left := pointSection K ≫ c.left ⦋0⦌
  right := pointSection K ≫ c.right ⦋0⦌
  path := c.coord ⦋1⦌ (𝟙 _)
  path_left := by
    rw [pathEndpoint, Category.assoc, c.coord_natural, Category.comp_id, c.coord_left,
      Category.assoc]
  path_right := by
    rw [pathEndpoint, Category.assoc, c.coord_natural, Category.comp_id, c.coord_right,
      Category.assoc]

def backward (p : PathCone f g K) : CobarCone f g K where
  left n := fst K (simplex n) ≫ p.left
  right n := fst K (simplex n) ≫ p.right
  coord _ b := along K b ≫ p.path
  left_natural a := by simp [along]
  right_natural a := by simp [along]
  coord_natural a b := by rw [along, along, along, Functor.map_comp SSet.stdSimplex.{0}, whiskerLeft_comp,
    Category.assoc]
  coord_left n := by rw [ends, Category.assoc, p.path_left, Category.assoc]
  coord_right n := by rw [ends, Category.assoc, p.path_right, Category.assoc]

lemma ceq (a b : CobarCone f g K) (l : a.left = b.left) (r : a.right = b.right)
    (h : a.coord = b.coord) : a = b := by
  cases a
  cases b
  congr

lemma peq (a b : PathCone f g K) (l : a.left = b.left) (r : a.right = b.right)
    (h : a.path = b.path) : a = b := by
  cases a
  cases b
  congr

noncomputable def equiv (f : X ⟶ Z) (g : Y ⟶ Z) (K : SSet.{0}) :
    CobarCone f g K ≃ PathCone f g K where
  toFun := forward
  invFun := backward
  left_inv c := by
    apply ceq
    · funext n
      simp only [backward, forward, ← Category.assoc, factor, c.left_natural]
    · funext n
      simp only [backward, forward, ← Category.assoc, factor, c.right_natural]
    · funext n b
      simp only [backward, forward, c.coord_natural, Category.comp_id]
  right_inv p := by
    apply peq
    · simp [forward, backward, pointSection]
    · simp [forward, backward, pointSection]
    · simp [forward, backward, along, CategoryTheory.Functor.map_id SSet.stdSimplex.{0}]

lemma natural (u : L ⟶ K) (c : CobarCone f g K) :
    forward (CobarCone.precomp u c) = PathCone.precomp u (forward c) := by
  have h : pointSection L ≫ u ▷ simplex ⦋0⦌ = u ≫ pointSection K := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [pointSection]
    · exact SSet.stdSimplex.ext₀
  apply peq
  · simp only [forward, CobarCone.precomp, PathCone.precomp, ← Category.assoc, h]
  · simp only [forward, CobarCone.precomp, PathCone.precomp, ← Category.assoc, h]
  · rfl

end OMA.Aux_mo_228442

open CategoryTheory OMA.Aux_mo_228442 OMA.S_mo_228442 in
theorem OMA.solution : type_of% @OMA.S_mo_228442.main := by
  intro X Y Z f g
  refine ⟨NatIso.ofComponents (fun n => (equiv f g (simplex n.unop)).toIso) ?_⟩
  intro m n a
  ext c
  exact natural (SSet.stdSimplex.map a.unop) c
