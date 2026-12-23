import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
import Mathlib.GroupTheory.Coset.Basic

/-!
MathOverflow 112224: Cohomology of a fiber bundle with fiber `H` and base space `BG`.
https://mathoverflow.net/questions/112224

Formalizes the group-cohomology theorem in the answer (for a subgroup `G ≤ H` and the
`G`-module `∏_{h ∈ H} ℤ = (H → ℤ)` with right-translation action `(g • f)(h) = f(h · g)`):
1. In degree 0, `H⁰(G, ∏_{h ∈ H} ℤ) ≅ ∏_{hG ∈ H/G} ℤ` as `ℤ`-modules.
2. In every positive degree `i ≥ 1`, `H^i(G, ∏_{h ∈ H} ℤ) = 0`.
-/

namespace OMA.S_mo_112224

/-- The `ℤ`-linear representation of a subgroup `G ≤ H` on `∏_{h ∈ H} ℤ = (H → ℤ)`
by right translation `(g • f)(h) = f(h * g)`. -/
def prodIntRep {H : Type} [Group H] (G : Subgroup H) : Rep ℤ G :=
  Rep.of (X := H → ℤ)
    { toFun := fun g =>
        { toFun := fun f h => f (h * g.1)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_one' := by
        ext f h
        simp
      map_mul' := fun g₁ g₂ => by
        ext f h
        simp [mul_assoc] }

/-- For any group `H` and subgroup `G ≤ H`, the group cohomology of `G` with coefficients
in `∏_{h ∈ H} ℤ` (with the right-translation `G`-action) is isomorphic to `∏_{hG ∈ H/G} ℤ`
in degree `0` and vanishes in every positive degree `n + 1`. -/
theorem main :
    ∀ {H : Type} [Group H] (G : Subgroup H),
      Nonempty (groupCohomology (prodIntRep G) 0 ≃ₗ[ℤ] ((H ⧸ G) → ℤ)) ∧
      ∀ n : ℕ, Subsingleton (groupCohomology (prodIntRep G) (n + 1)) := by
  sorry

end OMA.S_mo_112224
