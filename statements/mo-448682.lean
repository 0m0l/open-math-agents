import Mathlib

/-!
# Points of the free log chart versus the zero-dimensional stratum

Source: https://mathoverflow.net/questions/448682
Credit: @pankajarm

The question. Fix a zero-dimensional boundary stratum of the moduli of
stable curves whose curves have n nodes, and let P be the free commutative
monoid on the nodes. The log scheme Spec(P → k[P]) satisfies
Hom(S, Spec(P → k[P])) = Hom(P, M_S), which looks like assigning a length
to every node, so it seems to be the moduli of log curves of that type. But
its underlying scheme is affine n-space, not Spec k. Where is the mistake?

The answer formalized here. The displayed formula is correct, but the chart
is not the moduli of curves in the stratum: a length map ℓ : P → M_S also
fixes the underlying morphism, through the structure map α of S, and this
morphism lands in the stratum, namely the origin of the chart, exactly when
α sends every node length to zero. A length map sending a node to a unit
gives a point off the origin, a smoothing of that node, and for a log point
over k every point of the chart arises this way, so the chart parametrizes a
neighborhood of the stratum. The stratum itself, with its induced log
structure, is the log point Spec(P → k) sending every element other than 1
to 0. Its log maps from S are exactly the length maps compatible with that
structure, and they are precisely the chart maps over the origin.

Reading choices. As the question allows, S = Spec k for a field k, with a
monoid M and a structure map α : M → k that is a log structure: α is a
bijection from the preimage of the units onto the units. A log morphism from
S to an affine log scheme with global chart β : P → A, A a k-algebra, is a
k-algebra map f : A → k (the underlying morphism) together with a monoid map
ℓ : P → M such that α ∘ ℓ = f ∘ β as monoid maps P → k.
-/

namespace OMA.S_mo_448682

/-- The free commutative monoid on the n nodes, written multiplicatively. -/
abbrev NodeLengths (n : ℕ) := Multiplicative (Fin n →₀ ℕ)

/-- The generator of the free monoid attached to the node `i`. -/
noncomputable def nodeGen {n : ℕ} (i : Fin n) : NodeLengths n :=
  Multiplicative.ofAdd (Finsupp.single i 1)

/-- The structure map `α : M → k` of a log structure on `Spec k`. -/
def IsLogStructure {k M : Type} [Field k] [CommMonoid M] (α : M →* k) : Prop :=
  Function.Bijective (fun m : {m : M // IsUnit (α m)} =>
    (⟨α m, m.property⟩ : {x : k // IsUnit x}))

/-- The chart `P → k[P]` of the log scheme `Spec(P → k[P])`: a monomial for each element. -/
noncomputable def freeChart (k : Type) [Field k] (n : ℕ) :
    NodeLengths n →* MvPolynomial (Fin n) k :=
  MvPolynomial.monomialOneHom k (Fin n)

/-- A pair (underlying point, length map) is a log morphism from `(Spec k, α)` to the chart. -/
def IsChartMorphism {k M : Type} [Field k] [CommMonoid M] {n : ℕ} (α : M →* k)
    (f : MvPolynomial (Fin n) k →ₐ[k] k) (ℓ : NodeLengths n →* M) : Prop :=
  α.comp ℓ = (f : MvPolynomial (Fin n) k →* k).comp (freeChart k n)

/-- The origin of the chart, the zero-dimensional stratum. -/
noncomputable def chartOrigin (k : Type) [Field k] (n : ℕ) :
    MvPolynomial (Fin n) k →ₐ[k] k :=
  MvPolynomial.aeval (fun _ => 0)

/-- The log structure of the stratum, the log point `Spec(P → k)`: `1 ↦ 1`, all else `↦ 0`. -/
noncomputable def stratumStructure (k : Type) [Field k] (n : ℕ) : NodeLengths n →* k where
  toFun p := if p = 1 then 1 else 0
  map_one' := if_pos rfl
  map_mul' p q := by
    have key : p * q = 1 ↔ p = 1 ∧ q = 1 := by
      constructor
      · intro h
        have h' : Multiplicative.toAdd p + Multiplicative.toAdd q = 0 := congrArg Multiplicative.toAdd h
        rw [add_eq_zero] at h'
        exact ⟨congrArg Multiplicative.ofAdd h'.1, congrArg Multiplicative.ofAdd h'.2⟩
      · rintro ⟨rfl, rfl⟩
        exact mul_one 1
    by_cases hp : p = 1 <;> by_cases hq : q = 1 <;> simp [key, hp, hq]

/-- Main theorem: the chart formula is right, but only the length maps that `α` sends to zero
lie over the stratum, and in general the chart maps reach points far from it. -/
theorem main :
    ∀ (k M : Type) [Field k] [CommMonoid M] (α : M →* k), IsLogStructure α → ∀ n : ℕ,
    -- each length map determines a unique underlying point of the chart
    (∀ ℓ : NodeLengths n →* M, ∃! f, IsChartMorphism α f ℓ) ∧
    -- that point is the stratum exactly when every node length goes to zero
    (∀ (ℓ : NodeLengths n →* M) (f : MvPolynomial (Fin n) k →ₐ[k] k),
      IsChartMorphism α f ℓ → (f = chartOrigin k n ↔ ∀ i, α (ℓ (nodeGen i)) = 0)) ∧
    -- log maps to the stratum log point are exactly the chart morphisms over the origin
    (∀ ℓ : NodeLengths n →* M,
      α.comp ℓ = stratumStructure k n ↔ IsChartMorphism α (chartOrigin k n) ℓ) ∧
    -- every point whose zero coordinates can be realized is the underlying point of a length
    -- map; in particular the whole torus of all-smoothed curves is reached
    (∀ c : Fin n → k, (∀ i, c i = 0 → ∃ m : M, α m = 0) →
      ∃ ℓ : NodeLengths n →* M, IsChartMorphism α (MvPolynomial.aeval c) ℓ) ∧
    -- with at least one node, some length map lies off the stratum
    (0 < n → ∃ (ℓ : NodeLengths n →* M) (f : MvPolynomial (Fin n) k →ₐ[k] k),
      IsChartMorphism α f ℓ ∧ f ≠ chartOrigin k n) := by
  sorry

end OMA.S_mo_448682
