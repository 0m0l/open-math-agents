import Mathlib

/-!
# MathOverflow 344992: Continuous families of pull-backs of a discrete cohomology class

For a compact Lie group (and more generally any compact Hausdorff second-countable topological
group) `G` and degree `n ≥ 1`, let `H^n(G, U(1))` be the cohomology of Borel measurable cochains
`G^n → U(1)` with the usual inhomogeneous coboundary map `δ`. Every homomorphism `φ : ℤ^n → G`
pulls back a measurable `n`-cocycle `ω` to an `n`-cocycle on `ℤ^n`, whose discrete cohomology
class in `H^n(ℤ^n, U(1)) ≅ U(1)` is given by evaluating on the fundamental `n`-cycle
`∑_{σ ∈ S_n} sgn(σ) [e_{σ(1)} | ... | e_{σ(n)}]`.

We ask for which compact groups `G` and measurable `n`-cocycles `ω` the pullback image
`S = {φ^*([ω]) : φ ∈ Hom(ℤ^n, G)} ⊆ U(1)` equals `U(1)` (or contains a nonconstant continuous
family). The theorem gives the complete classification:
1. `evalFundCycle` is invariant under discrete cohomology and surjective onto `U(1)` for all
   `n ≥ 1`, and `pullbackSet` depends only on the measurable cohomology class of `ω`.
2. `S = U(1)` — and equivalently, `S` contains the image of a nonconstant continuous curve
   `γ : ℝ → U(1)` — if and only if `n = 1` and `ω` is nontrivial on the identity component of `G`.
3. For every `n ≥ 2`, every element of `S` is a root of unity, `S` is countable, and the
   intrinsic pullback image in `H^n(ℤ^n, U(1))` never covers all of `H^n(ℤ^n, U(1))`.
4. At `n = 1`, `G = Circle` with `ω(g) = g` is a compact Lie group realizing `S = U(1)`.
-/

open scoped BigOperators

namespace OMA.S_mo_344992

/-- A Borel measurable `n`-cochain `G^n → U(1)` with respect to the Borel σ-algebra on `G^n`. -/
def IsMeasurableCochain {G : Type*} [TopologicalSpace G] {n : ℕ}
    (f : (Fin n → G) → Circle) : Prop :=
  @Measurable (Fin n → G) Circle (borel (Fin n → G)) (borel Circle) f

/-- Replace the adjacent pair `(x i.castSucc, x i.succ)` in `x : Fin (n + 1) → G` by their
product. -/
def mergeAt {G : Type*} [Group G] {n : ℕ} (i : Fin n) (x : Fin (n + 1) → G) : Fin n → G :=
  fun j =>
    if j < i then x j.castSucc
    else if j = i then x i.castSucc * x i.succ
    else x j.succ

/-- The usual inhomogeneous group cohomology coboundary `δ : C^n(G, U(1)) → C^{n+1}(G, U(1))`
with trivial `G`-action on `U(1)`. -/
noncomputable def coboundary {G : Type*} [Group G] (n : ℕ) (f : (Fin n → G) → Circle) :
    (Fin (n + 1) → G) → Circle :=
  fun x =>
    f (fun j => x j.succ) *
      (∏ i : Fin n, (f (mergeAt i x)) ^ ((-1 : ℤ) ^ (i.val + 1))) *
      (f (fun j => x j.castSucc)) ^ ((-1 : ℤ) ^ (n + 1))

/-- A Borel measurable `n`-cocycle `G^n → U(1)`. -/
def IsMeasurableCocycle {G : Type*} [TopologicalSpace G] [Group G] (n : ℕ)
    (ω : (Fin n → G) → Circle) : Prop :=
  IsMeasurableCochain ω ∧ ∀ x, coboundary n ω x = 1

/-- Two `n`-cochains on `G` are measurably cohomologous if they differ by a measurable
coboundary. -/
def MeasCohomologous {G : Type*} [TopologicalSpace G] [Group G] :
    (n : ℕ) → ((Fin n → G) → Circle) → ((Fin n → G) → Circle) → Prop
  | 0, ω₁, ω₂ => ω₁ = ω₂
  | n + 1, ω₁, ω₂ =>
      ∃ β : (Fin n → G) → Circle, IsMeasurableCochain β ∧
        ∀ x, ω₁ x * (ω₂ x)⁻¹ = coboundary n β x

/-- Two `n`-cochains on a discrete group `H` are cohomologous if they differ by a coboundary. -/
def DiscreteCohomologous {H : Type*} [Group H] :
    (n : ℕ) → ((Fin n → H) → Circle) → ((Fin n → H) → Circle) → Prop
  | 0, ω₁, ω₂ => ω₁ = ω₂
  | n + 1, ω₁, ω₂ => ∃ β : (Fin n → H) → Circle, ∀ x, ω₁ x * (ω₂ x)⁻¹ = coboundary n β x

/-- Pullback of an `n`-cochain on `G` along a group homomorphism `φ : ℤ^n → G`. -/
def pullbackCochain {G : Type*} [Group G] {n : ℕ}
    (φ : Multiplicative (Fin n → ℤ) →* G) (ω : (Fin n → G) → Circle) :
    (Fin n → Multiplicative (Fin n → ℤ)) → Circle :=
  fun x => ω (fun i => φ (x i))

/-- The canonical evaluation map `Z^n(ℤ^n, U(1)) → U(1)` on the fundamental `n`-cycle
`∑_{σ ∈ S_n} sgn(σ) [e_{σ(1)} | ... | e_{σ(n)}]` of `ℤ^n`, realizing `H^n(ℤ^n, U(1)) ≅ U(1)`. -/
noncomputable def evalFundCycle (n : ℕ) (ω : (Fin n → Multiplicative (Fin n → ℤ)) → Circle) :
    Circle :=
  ∏ σ : Equiv.Perm (Fin n),
    (ω (fun i => Multiplicative.ofAdd (Pi.single (σ i) (1 : ℤ)))) ^
      ((Equiv.Perm.sign σ : ℤˣ) : ℤ)

/-- The subset `S = {φ^*(α) : φ ∈ Hom(ℤ^n, G)} ⊆ U(1)` of pulled-back cohomology classes. -/
def pullbackSet (G : Type*) [Group G] (n : ℕ) (ω : (Fin n → G) → Circle) : Set Circle :=
  {u : Circle | ∃ φ : Multiplicative (Fin n → ℤ) →* G,
    evalFundCycle n (pullbackCochain φ ω) = u}

/-- Complete classification theorem for MO 344992. -/
theorem main :
    -- (1) `evalFundCycle` is cohomology-invariant and surjective onto `U(1)` for all `n ≥ 1`,
    -- and `pullbackSet` depends only on the measurable cohomology class of `ω`.
    (∀ n : ℕ, 1 ≤ n →
      (∀ ω₁ ω₂ : (Fin n → Multiplicative (Fin n → ℤ)) → Circle,
        DiscreteCohomologous n ω₁ ω₂ → evalFundCycle n ω₁ = evalFundCycle n ω₂) ∧
      (∀ u : Circle, ∃ τ : (Fin n → Multiplicative (Fin n → ℤ)) → Circle,
        (∀ x, coboundary n τ x = 1) ∧ evalFundCycle n τ = u) ∧
      (∀ (G : Type) [TopologicalSpace G] [Group G] (ω₁ ω₂ : (Fin n → G) → Circle),
        MeasCohomologous n ω₁ ω₂ → pullbackSet G n ω₁ = pullbackSet G n ω₂)) ∧
    -- (2) Exact classification of `S = U(1)` and continuous pullback families across all `n ≥ 1`
    -- and compact Hausdorff second-countable groups (including all compact Lie groups).
    (∀ (n : ℕ), 1 ≤ n →
      ∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
        [CompactSpace G] [T2Space G] [SecondCountableTopology G]
        (ω : (Fin n → G) → Circle), IsMeasurableCocycle n ω →
        (pullbackSet G n ω = Set.univ ↔
          n = 1 ∧ ∃ g ∈ connectedComponent (1 : G), ω (fun _ => g) ≠ 1) ∧
        ((∃ γ : ℝ → Circle, Continuous γ ∧ (∀ t, γ t ∈ pullbackSet G n ω) ∧
            ¬ ∀ t₁ t₂, γ t₁ = γ t₂) ↔
          n = 1 ∧ ∃ g ∈ connectedComponent (1 : G), ω (fun _ => g) ≠ 1)) ∧
    -- (3) Higher-degree rigidity (`n ≥ 2`): every pullback value is a root of unity, `S` is
    -- countable, and the intrinsic pullback image in `H^n(ℤ^n, U(1))` is never all of `H^n`.
    (∀ (n : ℕ), 2 ≤ n →
      ∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
        [CompactSpace G] [T2Space G] [SecondCountableTopology G]
        (ω : (Fin n → G) → Circle), IsMeasurableCocycle n ω →
        (∀ u ∈ pullbackSet G n ω, ∃ k : ℕ, 0 < k ∧ u ^ k = 1) ∧
        (pullbackSet G n ω).Countable ∧
        ∃ τ : (Fin n → Multiplicative (Fin n → ℤ)) → Circle,
          (∀ x, coboundary n τ x = 1) ∧
          ∀ φ : Multiplicative (Fin n → ℤ) →* G,
            ¬ DiscreteCohomologous n (pullbackCochain φ ω) τ) ∧
    -- (4) Explicit compact Lie group witness at `n = 1`: `G = Circle` with `ω(g) = g`.
    (IsMeasurableCocycle 1 (fun x : Fin 1 → Circle => x 0) ∧
      pullbackSet Circle 1 (fun x : Fin 1 → Circle => x 0) = Set.univ) := by
  sorry

end OMA.S_mo_344992
