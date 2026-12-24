import Mathlib

/-!
# Are 2d gauge anomalies determined by genus-one data?

Source: https://mathoverflow.net/questions/284465
Credit: @nlhoahiep

Question, as the source states it: "Let G be a (finite, say) group and α ∈ H³(BG; U(1))
a 3-cohomology class. For each oriented 3-manifold X³ equipped with a G-bundle P : X → BG,
one can pull back α and integrate: ∫_X P*α ∈ U(1). I would like to restrict attention just
to genus-one mapping tori. By this I mean: given γ ∈ SL(2, ℤ), build the manifold
T(γ) = T² × [0,1] / ~ where for (x, y) ∈ T², I set ((x, y), 0) ~ (γ(x, y), 1).
Question: Is the class α necessarily determined by the values of ∫_{T(γ)} P*α for all
γ ∈ SL(2, ℤ) and P : T(γ) → BG?"

Conventions (standard readings, none stated otherwise in the source):
* `G` is a finite group (`[Group G] [Finite G]`). Every finite group is isomorphic to one
  on a type in universe `0`, so quantifying over `G : Type` loses no generality.
* `U(1) ≅ ℝ / ℤ` is represented additively as `AddCircle (1 : ℝ)` with the trivial action
  (`Rep.trivial ℤ G (AddCircle (1 : ℝ))`).
* Since `G` is finite (discrete), `BG` is a `K(G, 1)` space, so singular cohomology
  `H³(BG; U(1))` is canonically isomorphic to group cohomology `H³(G; U(1))`, represented
  by Mathlib's `groupCohomology (trivialU1 G) 3`.
* For each `γ ∈ SL(2, ℤ)` (`Matrix.SpecialLinearGroup (Fin 2) ℤ`), the genus-one mapping
  torus `T(γ)` is a closed, connected, orientable aspherical 3-manifold with universal
  cover `ℝ² × ℝ` and fundamental group `π₁(T(γ)) ≅ ℤ² ⋊_γ ℤ`, where the generator `1 ∈ ℤ`
  acts on `ℤ²` by `γ`. This group is formalized as `MappingTorusGroup γ` via
  `SemidirectProduct`.
* Since both `T(γ)` and `BG` are `K(π, 1)` spaces, free homotopy classes of maps
  `P : T(γ) → BG` correspond to conjugacy classes of group homomorphisms
  `φ : π₁(T(γ)) →* G`, and inner automorphisms act trivially on `H³(G; U(1))`. Thus
  quantifying over all `φ : MappingTorusGroup γ →* G` yields the same family of pullbacks
  `P*α` (`pullbackH3 φ α`).
* Since `T(γ)` is a closed, connected, oriented 3-manifold and `U(1) ≅ ℝ / ℤ` is divisible
  (hence `Ext¹_ℤ(H₂(T(γ); ℤ), U(1)) = 0`), the universal coefficient theorem shows that
  integration `∫_{T(γ)} : H³(T(γ); U(1)) → U(1)` is an isomorphism. Therefore two classes
  `α, β ∈ H³(BG; U(1))` have the same integrals `∫_{T(γ)} P*α = ∫_{T(γ)} P*β` for all `γ`
  and `P` if and only if `pullbackH3 φ α = pullbackH3 φ β` for all `γ` and `φ`.

`main` states the positive answer.
-/

namespace OMA.S_mo_284465

open CategoryTheory

/-- The action of `Multiplicative ℤ` on `Multiplicative (Fin 2 → ℤ)` induced by `γ ∈ SL(2, ℤ)`,
where `1 ∈ ℤ` acts by the matrix automorphism `γ`. -/
def mappingTorusAction (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Multiplicative ℤ →* MulAut (Multiplicative (Fin 2 → ℤ)) where
  toFun m :=
    (AddEquiv.toMultiplicative γ.toLin'.toAddEquiv :
      MulAut (Multiplicative (Fin 2 → ℤ))) ^ m.toAdd
  map_one' := by simp
  map_mul' m n := by simp [zpow_add]

/-- The fundamental group `π₁(T(γ)) ≅ ℤ² ⋊_γ ℤ` of the genus-one mapping torus `T(γ)`. -/
abbrev MappingTorusGroup (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Type :=
  Multiplicative (Fin 2 → ℤ) ⋊[mappingTorusAction γ] Multiplicative ℤ

/-- The trivial `ℤ`-linear representation of `G` on `U(1) ≅ ℝ / ℤ`. -/
noncomputable abbrev trivialU1 (G : Type) [Group G] : Rep ℤ G :=
  Rep.trivial ℤ G (AddCircle (1 : ℝ))

/-- Pullback in degree-3 group cohomology with trivial `U(1)` coefficients along a group
homomorphism `φ : H →* G`. -/
noncomputable def pullbackH3 {H G : Type} [Group H] [Group G] (φ : H →* G) :
    groupCohomology (trivialU1 G) 3 ⟶ groupCohomology (trivialU1 H) 3 :=
  groupCohomology.map φ (Rep.ofHom ⟨LinearMap.id, fun _ => by simp⟩) 3

theorem main :
    ∀ (G : Type) [Group G] [Finite G]
      (α β : groupCohomology (trivialU1 G) 3),
      (∀ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
         (φ : MappingTorusGroup γ →* G),
         pullbackH3 φ α = pullbackH3 φ β) →
      α = β := by
  sorry

end OMA.S_mo_284465

