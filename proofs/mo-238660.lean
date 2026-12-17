import OMAStatements.S_mo_238660
import Mathlib.CategoryTheory.Monoidal.Free.Coherence

open OMA.S_mo_238660
open CategoryTheory CategoryTheory.FreeMonoidalCategory

lemma mo238660_value_eq_prod {A : Type*} [Semigroup A] (b : Bracketing A) :
    ((leaves b).map (fun a : A => (a : WithOne A))).prod =
      (↑(value b) : WithOne A) := by
  induction b with
  | leaf a => simp [leaves, value]
  | node s t ihs iht =>
      simp only [leaves, List.map_append, List.prod_append, ihs, iht, value, WithOne.coe_mul]

lemma mo238660_normalize_eq_foldl {A : Type*} (s : FreeMonoidalCategory A)
    (n : NormalMonoidalObject A) :
    normalizeObj s n = (word s).foldl NormalMonoidalObject.tensor n := by
  induction s generalizing n with
  | of a => rfl
  | unit => rfl
  | tensor s t ihs iht =>
      simp only [normalizeObj, word, List.foldl_append, ihs, iht]

theorem OMA.solution : type_of% @OMA.S_mo_238660.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ s t h
    apply WithOne.coe_injective
    rw [← mo238660_value_eq_prod s, ← mo238660_value_eq_prod t, h]
  · intro A s t h
    have hn : (fullNormalize A ⋙ inclusion).obj s =
        (fullNormalize A ⋙ inclusion).obj t := by
      change inclusionObj (normalizeObj s .unit) = inclusionObj (normalizeObj t .unit)
      simp only [mo238660_normalize_eq_foldl, h]
    let i : s ≅ t := ((fullNormalizeIso A).app s).trans
      ((eqToIso hn).trans ((fullNormalizeIso A).app t).symm)
    exact ⟨i, fun f => Subsingleton.elim f i.hom⟩
  · intro A C _ _ F s t f g
    exact congrArg (fun k : s ⟶ t => (FreeMonoidalCategory.project F).map k)
      (Subsingleton.elim f g)
