import Mathlib

/-!
Source: https://mathoverflow.net/questions/247645
Credit: @kent234535

This answers the cylinder-object part, allowing arbitrary complexes in the
unbounded projective model structure. Cohomological indexing is obtained
from the question's homological convention by negating degrees. For a
cofibrant replacement Q → M use the cone of (q, -q) : Q → M ⊞ M.
The cokernel of the endpoint inclusion is Q[1]. We use the projective
cofibration criterion: monomorphisms with degreewise projective,
K-projective cokernel. A split epimorphic quasi-isomorphism is a trivial
fibration in the requested model structure.
-/

namespace OMA.S_mo_247645

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex

universe u

abbrev Complex (R : Type u) [Ring R] := CochainComplex (ModuleCat.{u} R) ℤ

noncomputable def attach {R : Type u} [Ring R] {Q M : Complex R} (q : Q ⟶ M) :
    Q ⟶ M ⊞ M := biprod.lift q (-q)

noncomputable abbrev Cyl {R : Type u} [Ring R] {Q M : Complex R} (q : Q ⟶ M) :=
  mappingCone (attach q)

noncomputable def endpoint {R : Type u} [Ring R] {Q M : Complex R} (q : Q ⟶ M) :
    M ⊞ M ⟶ Cyl q := mappingCone.inr (attach q)

noncomputable def adjustment {R : Type u} [Ring R] {Q M : Complex R} (q : Q ⟶ M) :
    Cyl q ⟶ M.cylinder :=
  mappingCone.map (attach q) (attach (𝟙 M)) q (𝟙 _) (by
    apply biprod.hom_ext <;> simp [attach, Preadditive.comp_neg])

noncomputable def collapse {R : Type u} [Ring R] {Q M : Complex R} (q : Q ⟶ M) :
    Cyl q ⟶ M := adjustment q ≫ cylinder.π M

theorem main : ∀ (R : Type u) [Ring R] (Q M : Complex R) (q : Q ⟶ M),
    QuasiIso q → Q.IsKProjective → (∀ n : ℤ, Projective (Q.X n)) →
    Mono (endpoint q) ∧
    (∃ e : cokernel (endpoint q) ≅ Q⟦(1 : ℤ)⟧,
      (cokernel (endpoint q)).IsKProjective ∧
        ∀ n : ℤ, Projective ((cokernel (endpoint q)).X n)) ∧
    endpoint q ≫ collapse q = biprod.desc (𝟙 M) (𝟙 M) ∧
    Epi (collapse q) ∧ QuasiIso (collapse q) := by
  sorry

end OMA.S_mo_247645
