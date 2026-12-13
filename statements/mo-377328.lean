import Mathlib

/-!
# Evaluating the Euler class of a circle bundle on fibers

Source: https://mathoverflow.net/questions/377328 (BrianT, 24 November 2020)
Credit: @sobrien032

“Is it true that there always exists a 2-cycle on which the Euler class evaluates to 1 ?
In other words, do we always have : $\langle eu(\pi), H_2(M; \mathbb{Z}) \rangle = \mathbb{Z}$ ?”

`main` states the affirmative assertion for every principal circle bundle `π : V → M`.

* The circle group is Mathlib's `AddCircle (1 : ℝ)`, with the positive generator given by a
  real lift of displacement `1`. `IsPrincipalCircleBundle` uses Mathlib's local trivializations
  and a continuous fiber-preserving action. The charts identify the action with translation
  on the circle factor. The statement uses the topological meaning of a principal bundle.
* Chains are finite integral linear combinations of continuous maps from Mathlib's standard
  simplex, with the usual alternating face boundary. This is the free-module presentation of
  Mathlib's integral singular chain complex. The quantified 2-chain has zero boundary.
* `EulerCocycle` presents the integral Euler class by the primary obstruction to a section.
  Choose a fiber point at each base point and a lift of each singular edge joining the chosen
  endpoints. For each singular triangle choose a section of its pullback bundle. On each
  face the edge lift differs from that section by a circle-valued function. Lift that
  function to the real line and take the alternating sum of the three endpoint increments.
  This is the oriented boundary winding number, hence an integer. The resulting cocycle
  represents the Euler class. Equivalently one can use the ordered simplices of the fat
  realization of the singular simplicial set and the primary obstruction on its 2-cells.
  The circle acts by translations, so its fundamental group gives constant integer coefficients.
* The pairing is evaluation on a cycle representative. Any two Euler cocycles differ by a
  coboundary and boundaries evaluate to zero. Since the evaluation is an integer-linear map,
  a value of 1 is equivalent to image ℤ. Reversing the convention for the Euler class sign
  leaves this existence assertion unchanged. The opening motivation specifies no further claim.
-/

namespace OMA.S_mo_377328

universe u

abbrev CircleGroup := AddCircle (1 : ℝ)

/-- Local equivariant triviality for a principal circle bundle. -/
structure IsPrincipalCircleBundle {M V : Type*} [TopologicalSpace M] [TopologicalSpace V]
    [AddAction CircleGroup V] (π : C(V, M)) : Prop where
  continuous_action : Continuous (fun p : CircleGroup × V => p.1 +ᵥ p.2)
  proj_action : ∀ (g : CircleGroup) (v : V), π (g +ᵥ v) = π v
  local_trivial : ∀ x : M, ∃ e : Bundle.Trivialization CircleGroup (π : V → M),
    x ∈ e.baseSet ∧
      ∀ (g : CircleGroup) (v : V), π v ∈ e.baseSet → (e (g +ᵥ v)).2 = g + (e v).2

abbrev Simplex (n : ℕ) := stdSimplex ℝ (Fin (n + 1))

abbrev SingularSimplex (M : Type*) [TopologicalSpace M] (n : ℕ) := C(Simplex n, M)

abbrev SingularChain (M : Type*) [TopologicalSpace M] (n : ℕ) := SingularSimplex M n →₀ ℤ

/-- Insert a zero barycentric coordinate at the omitted vertex. -/
noncomputable def faceMap {n : ℕ} (i : Fin (n + 2)) : C(Simplex n, Simplex (n + 1)) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩

noncomputable def face {M : Type*} [TopologicalSpace M] {n : ℕ}
    (σ : SingularSimplex M (n + 1)) (i : Fin (n + 2)) : SingularSimplex M n :=
  σ.comp (faceMap i)

noncomputable def boundary {M : Type*} [TopologicalSpace M] (n : ℕ) :
    SingularChain M (n + 1) →ₗ[ℤ] SingularChain M n :=
  Finsupp.linearCombination ℤ (fun σ =>
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • Finsupp.single (face σ i) 1)

/-- An integral Euler cocycle with the pullback sections and real lifts that represent it. -/
structure EulerCocycle {M V : Type*} [TopologicalSpace M] [TopologicalSpace V]
    [AddAction CircleGroup V] (π : C(V, M)) where
  vertexLift : M → V
  vertex_proj : ∀ x, π (vertexLift x) = x
  edgeLift : SingularSimplex M 1 → C(Simplex 1, V)
  edge_proj : ∀ σ x, π (edgeLift σ x) = σ x
  edge_vertex : ∀ σ (i : Fin 2),
    edgeLift σ (stdSimplex.vertex i) = vertexLift (σ (stdSimplex.vertex i))
  triangleLift : SingularSimplex M 2 → C(Simplex 2, V)
  triangle_proj : ∀ σ x, π (triangleLift σ x) = σ x
  realLift : SingularSimplex M 2 → Fin 3 → C(Simplex 1, ℝ)
  real_spec : ∀ σ i x,
    ((realLift σ i x : ℝ) : CircleGroup) +ᵥ triangleLift σ (faceMap i x) = edgeLift (face σ i) x
  value : SingularSimplex M 2 → ℤ
  value_spec : ∀ σ, (value σ : ℝ) = ∑ i : Fin 3, (-1 : ℝ) ^ i.val *
    (realLift σ i (stdSimplex.vertex 1) - realLift σ i (stdSimplex.vertex 0))
  closed : ∀ σ : SingularSimplex M 3,
    Finsupp.linearCombination ℤ value (boundary 2 (Finsupp.single σ 1)) = 0

/-- Every principal circle bundle has an integral 2-cycle of Euler evaluation 1. -/
theorem main :
    ∀ (M V : Type u) [TopologicalSpace M] [TopologicalSpace V] [AddAction CircleGroup V]
      (π : C(V, M)), IsPrincipalCircleBundle π →
      ∃ (e : EulerCocycle π) (c : SingularChain M 2),
        boundary 1 c = 0 ∧ Finsupp.linearCombination ℤ e.value c = 1 := by
  sorry

end OMA.S_mo_377328
