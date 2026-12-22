import Mathlib

/-!
# Does SO(n) have Lafforgue's Strong Property (T)?

Source: https://mathoverflow.net/questions/444430 (Aleksander Skenderi, 9 April 2023)
Credit: @sobrien032

Question. "Is it known whether for $n \geq 3$, the group $\mathrm{SO}(n)$ has
Lafforgue's strong property (T)?" "For instance, do compact groups possess Lafforgue's (T)?
Is it preserved under taking quotients?"

`main` states the affirmative answer to all three questions.

* Strong property (T) is Lafforgue's strengthened property (T) for strongly continuous
  representations on complex Hilbert spaces by bounded linear operators. For every continuous
  symmetric subadditive length vanishing at the identity, the slope is strictly positive and is
  chosen before the additive growth constant. The bound on a representation is
  `‖π g‖ ≤ exp (c + s * ℓ g)`.
* We use uniform approximation of the Kazhdan projection in the representation norm, the
  supremum of the operator norms over the bounded-growth representations. A real signed
  compactly supported finite measure is represented by the difference of two finite positive
  Borel measures carried by compact sets. The sequence is common to all representations and
  may be indexed to have error at most `1 / (n + 1)` in operator norm. Its limit takes values
  in the invariant vectors and acts as the identity on them.
* This measure formulation gives the usual completion of continuous compactly supported
  functions against Haar measure for the purpose of existence of the projection. The direction
  from functions uses the positive and negative parts of real Haar densities. In the reverse
  direction convolve the signed measures on the right with a fixed real continuous compactly
  supported Haar density of integral one. The convolutions have continuous compactly supported
  densities and are Cauchy in the same representation norm. Right multiplication by the
  integrated density preserves the two defining projection conditions. The involution is
  isometric by closure of the representation family under adjoint contragredients. If the real
  idempotent is `p`, then `p` and `p*` act as the identity on invariant vectors, by integration
  in the trivial representation. Thus `p* p = p`, so the idempotent is self-adjoint.
* Groups are Hausdorff topological groups, locally compact for the general quotient claim.
  Quotients are by closed normal subgroups and use the quotient topology. SO(n) denotes the
  real special orthogonal group with its matrix-entry topology, for every natural `n ≥ 3`.
* The monograph question concerns historical terminology and was clarified in the first edit.
  The locution about what is known asks for the status of the claim. The second and third
  conjuncts specify the two concrete parallels with ordinary property (T) that the asker names.
-/

namespace OMA.S_mo_444430

open MeasureTheory Set

/-- A continuous length function on a topological group. -/
structure Length (G : Type*) [Group G] [TopologicalSpace G] where
  toFun : G → ℝ
  continuous_toFun : Continuous toFun
  nonneg : ∀ g, 0 ≤ toFun g
  map_one : toFun 1 = 0
  map_inv : ∀ g, toFun g⁻¹ = toFun g
  map_mul_le : ∀ g h, toFun (g * h) ≤ toFun g + toFun h

/-- A finite positive measure carried by a compact set. -/
structure CompactMeasure (G : Type*) [TopologicalSpace G] [MeasurableSpace G] where
  measure : Measure G
  finite : measure univ < ⊤
  carried : ∃ K : Set G, IsCompact K ∧ measure Kᶜ = 0

/-- The positive and negative terms describing a real signed measure. -/
abbrev SignedAverage (G : Type*) [TopologicalSpace G] [MeasurableSpace G] :=
  CompactMeasure G × CompactMeasure G

/-- The integrated action of a signed measure on a vector. -/
noncomputable def integrateAction {G E : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (μ : SignedAverage G) (π : G →* (E →L[ℂ] E)) (x : E) : E :=
  (∫ g, π g x ∂μ.1.measure) - (∫ g, π g x ∂μ.2.measure)

/-- Strong property (T) expressed by a common sequence of integrated operators. -/
def StrongPropertyT.{u, v} (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  letI : MeasurableSpace G := borel G
  ∀ ℓ : Length G, ∃ s : ℝ, 0 < s ∧
    ∀ c : ℝ, 0 ≤ c → ∃ μ : ℕ → SignedAverage G,
      ∀ (E : Type (max u v)) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        (π : G →* (E →L[ℂ] E)),
        (∀ x : E, Continuous (fun g : G ↦ π g x)) →
        (∀ g : G, ‖π g‖ ≤ Real.exp (c + s * ℓ.toFun g)) →
        ∃ P : E →L[ℂ] E,
          (∀ (x : E) (g : G), π g (P x) = P x) ∧
          (∀ x : E, (∀ g : G, π g x = x) → P x = x) ∧
          (∀ (n : ℕ) (x : E),
            ‖integrateAction (μ n) π x - P x‖ ≤ (1 / ((n : ℝ) + 1)) * ‖x‖)

universe u v

/-- SO(n) and compact groups have strong property (T), which passes to quotients. -/
theorem main :
    (∀ n : ℕ, 3 ≤ n → StrongPropertyT.{0, v} (Matrix.specialOrthogonalGroup (Fin n) ℝ)) ∧
    (∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [CompactSpace G], StrongPropertyT.{u, v} G) ∧
    (∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [LocallyCompactSpace G] (N : Subgroup G) [N.Normal],
      IsClosed (N : Set G) → StrongPropertyT.{u, v} G → StrongPropertyT.{u, v} (G ⧸ N)) := by
  sorry

end OMA.S_mo_444430
