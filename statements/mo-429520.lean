import Mathlib

/-!
https://mathoverflow.net/questions/429520 asks whether the usual global
Euler characteristic formula, or at least its upper bound, survives when
the primes dividing the coefficient order need not all belong to S. We
formalize the proposed upper bound. Its failure also excludes equality.

A complex embedding fixes an ambient field for the compositum of all
finite extensions unramified outside the chosen finite primes. All
archimedean places are included separately. O is a presentation of the
ring of integers of the ground field. The Galois group has the Krull
topology and acts continuously on the finite discrete additive group M.
We use normalized continuous inhomogeneous cocycles modulo coboundaries
in degrees one and two. Degree zero is the group of invariant elements.
At an infinite place we choose an embedding extending that place. Its
decomposition group is the group preserving the extended absolute value.
The inequality clears positive finite cardinality denominators.

The MathOverflow answer by Adrien Morin discusses an alternative using
étale cohomology. The counterexample here concerns the proposed
inequality for the original Galois cohomology groups. Take K = ℚ with only the
archimedean place, and M = ZMod 3 with trivial action. By Minkowski's theorem
G_{ℚ,∅} is trivial, so χ = 3, while the proposed bound is 3⁻¹ · 3 = 1. The
open-ended request for a general formula is not formalized.

Credit: @mjkang-estrella
-/

namespace OMA.S_mo_429520

open NumberField Set

def admissible (O K : Type*) [CommRing O] [Field K] [Algebra O K] [Algebra K ℂ]
    (S : Finset (Ideal O)) (L : IntermediateField K ℂ) : Prop :=
  FiniteDimensional K L ∧ ∀ [a : Algebra O L],
    (∀ x : O, algebraMap O L x = algebraMap K L (algebraMap O K x)) → ∀ p : Ideal O, p ≠ ⊥ → p.IsPrime → p ∉ S →
    Algebra.IsUnramifiedIn (integralClosure O L) p

noncomputable def fieldS (O K : Type*) [CommRing O] [Field K] [Algebra O K] [Algebra K ℂ]
    (S : Finset (Ideal O)) : IntermediateField K ℂ := sSup {L | admissible O K S L}

abbrev GroupS (O K : Type*) [CommRing O] [Field K] [Algebra O K] [Algebra K ℂ]
    (S : Finset (Ideal O)) := (fieldS O K S ≃ₐ[K] fieldS O K S)

section
variable {G M : Type*} [Group G] [TopologicalSpace G] [AddCommGroup M] [TopologicalSpace M]
variable (ρ : G →* Module.End ℤ M)

def Inv := {m : M // ∀ g, ρ g m = m}

def ZOne := {f : G → M // Continuous f ∧ f 1 = 0 ∧
  ∀ g h, f (g*h) = f g + ρ g (f h)}

def HOne := Quot (fun f g : ZOne ρ => ∃ m : M, ∀ x, f.1 x - g.1 x = ρ x m - m)

def ZTwo := {f : G × G → M // Continuous f ∧ (∀ g, f (1,g) = 0) ∧
  (∀ g, f (g,1) = 0) ∧ ∀ g h k,
    ρ g (f (h,k)) - f (g*h,k) + f (g,h*k) - f (g,h) = 0}

def HTwo := Quot (fun f g : ZTwo ρ => ∃ b : G → M, Continuous b ∧ b 1 = 0 ∧
  ∀ x y, f.1 (x,y) - g.1 (x,y) = ρ x (b y) - b (x*y) + b x)

end

def LocalInv {O K : Type*} [CommRing O] [Field K] [Algebra O K] [Algebra K ℂ]
    {S : Finset (Ideal O)} {M : Type*} [AddCommGroup M] (ρ : GroupS O K S →* Module.End ℤ M)
    (e : fieldS O K S →+* ℂ) :=
  {m : M // ∀ g : GroupS O K S, (∀ x, ‖e (g x)‖ = ‖e x‖) → ρ g m = m}

theorem main : ∀ (K O : Type) [Field K] [NumberField K] [Algebra K ℂ]
    [CommRing O] [IsDomain O] [Algebra O K] [IsFractionRing O K] [IsIntegralClosure O ℤ K]
    (S : Finset (Ideal O)), (∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime) →
    ∀ (M : Type) [AddCommGroup M] [Finite M] [TopologicalSpace M] [DiscreteTopology M]
    (ρ : GroupS O K S →* Module.End ℤ M), (∀ m, Continuous (fun g => ρ g m)) →
    ∀ e : InfinitePlace K → (fieldS O K S →+* ℂ),
    (∀ v, InfinitePlace.mk ((e v).comp (algebraMap K (fieldS O K S))) = v) →
    Finite (Inv ρ) → Finite (HOne ρ) → Finite (HTwo ρ) →
    Nat.card (Inv ρ) * Nat.card (HTwo ρ) * Nat.card M ^ Module.finrank ℚ K ≤
      Nat.card (HOne ρ) * ∏ v : InfinitePlace K, Nat.card (LocalInv ρ (e v)) := by
  sorry

end OMA.S_mo_429520
