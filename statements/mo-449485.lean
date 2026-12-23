import Mathlib

namespace OMA.S_mo_449485

open NumberField
open scoped Pointwise

/-- A Galois extension is abelian if its automorphism group is commutative. -/
def IsAbelianExtension (K E : Type*) [Field K] [Field E] [Algebra K E] : Prop :=
  IsGalois K E ∧ IsMulCommutative (E ≃ₐ[K] E)

/-- The finite subextensions of an abelian pro-p extension have p-power degree. -/
def IsAbelianProPExtension (p : ℕ) (K E : Type*) [Field K] [Field E] [Algebra K E] : Prop :=
  IsAbelianExtension K E ∧
    ∀ M : IntermediateField K E, FiniteDimensional K M →
      ∃ r : ℕ, Module.finrank K M = p ^ r

/-- Unramified at finite primes and at real places, in the ordinary class field convention. -/
def IsEverywhereUnramified (K E : Type*) [Field K] [Field E] [Algebra K E] : Prop :=
  (∀ P : Ideal (𝓞 E), P.IsPrime → P ≠ ⊥ → P.inertia (E ≃ₐ[K] E) = ⊥) ∧
    ∀ v : K →+* ℝ, ∃ w : E →+* ℝ, w.comp (algebraMap K E) = v

/-- Complete splitting at the primes over p is triviality of their decomposition groups. -/
def SplitsAbove (p : ℕ) (K E : Type*) [Field K] [Field E] [Algebra K E] : Prop :=
  ∀ P : Ideal (𝓞 E), P.IsPrime → (p : 𝓞 E) ∈ P →
    MulAction.stabilizer (E ≃ₐ[K] E) P = ⊥

/-- Total ramification at the primes over p is fullness of their inertia groups. -/
def TotallyRamifiedAbove (p : ℕ) (K E : Type*) [Field K] [Field E] [Algebra K E] : Prop :=
  ∀ P : Ideal (𝓞 E), P.IsPrime → (p : 𝓞 E) ∈ P →
    P.inertia (E ≃ₐ[K] E) = ⊤

/-- The layer fixed by the inverse image of the additive subgroup p^n ℤ_p. -/
noncomputable def layer {F E : Type*} [Field F] [Field E] [Algebra F E] (p : ℕ) [Fact p.Prime]
    (γ : (E ≃ₐ[F] E) ≃ₜ* Multiplicative ℤ_[p]) (n : ℕ) : IntermediateField F E :=
  IntermediateField.fixedField
    (((Ideal.span {((p : ℤ_[p]) ^ n)}).toAddSubgroup.toSubgroup).comap
      γ.toMulEquiv.toMonoidHom)

/-- The maximal unramified abelian pro-p extension with complete splitting over p. -/
def splitHilbertField (p : ℕ) (K E : Type*) [Field K] [Field E] [Algebra K E] :
    IntermediateField K E :=
  sSup {M | IsAbelianProPExtension p K M ∧ IsEverywhereUnramified K M ∧ SplitsAbove p K M}

/-- The maximal abelian extension of K inside E, inside the common ambient field Ω. -/
def maximalAbelianInside {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    (K E : IntermediateField F Ω) : IntermediateField F Ω :=
  (sSup {M : IntermediateField K Ω |
    M.restrictScalars F ≤ E ∧ IsAbelianExtension K M}).restrictScalars F

/--
Source https://mathoverflow.net/questions/449485, asked by mathemather.

For every n ≥ n₀, where n₀ satisfies the stated total ramification condition, the
compositum of Lₙ and ℒₙ₀ is ℒₙ.

The sentence introducing the ℤ_p extension uses the topological isomorphism of
Galois groups, with the Krull topology on the left and the additive group of the
p-adic integers on the right. The next sentence specifies the fixed fields of
p^n ℤ_p. The common ambient field is an algebraic closure of F, so compositum
is the join of intermediate fields.

The sentences defining Lₙ and L∞ use abelian p-extensions in the pro-p sense,
allowing infinite extensions at the top of the tower. Unramified includes
real places, using the ordinary class group convention suggested by the
reference to the Iwasawa class group comparison in the edit. At finite
primes, unramified means trivial inertia and complete splitting means
trivial decomposition group. Primes over p are the prime ideals containing p
in the ring of integers. In the sentence introducing n₀, total ramification
means that the inertia group is the full relative Galois group.

Numerical controls used PARI/GP with `bnfinit(f,1)`, `bnfcertify`,
`idealprimedec`, `bnfsunit`, and `bnflog`. For the cyclotomic ℤ₂ and ℤ₃
towers of ℚ, at n = 0, 1, 2 the p-primary S-class group and the degree-zero
logarithmic class group both had order 1. These compute [Lₙ : Fₙ] and
[ℒₙ : F∞], respectively, in the cyclotomic tower.

In the cyclotomic ℤ₂ tower of ℚ(√−31), the two primes above 2 have
completion ℚ₂ at the base and are totally ramified in the tower. For
n = 0, 1, 2 the S-class group orders at 2 were 1, 2, 8, and the
degree-zero logarithmic class group orders were 2, 4, 16. The logarithmic
group at n = 1 had exponent 2. Thus lifts of the same generator of
Gal(F∞/F₁) in the decomposition groups at 2 in ℒ₁ have equal squares.
Their common subgroup over F₂ has fixed field contained in L₂ and gives
L₂ℒ₁ = L₂F∞. The resulting degree comparison for (n₀,n) = (1,2) is
[L₂ℒ₁ : F∞] = 8 and [ℒ₂ : F∞] = 16.
See https://www.math.u-bordeaux.fr/~jjaulent/Articles/J32.pdf for the
logarithmic class field identification.

Not stated here: the edit asks separately whether F∞ = LₙF∞ and requests a
reference. The two inclusions in the original post are covered by the equality.
-/
theorem main : ∀ (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [NumberField F]
    (F_infty : IntermediateField F (AlgebraicClosure F)) [IsGalois F F_infty]
    (γ : (F_infty ≃ₐ[F] F_infty) ≃ₜ* Multiplicative ℤ_[p])
    (n₀ : ℕ)
    (ramification : ∀ n ≥ n₀, TotallyRamifiedAbove p (layer p γ n) F_infty)
    (n : ℕ), n₀ ≤ n →
    let Fₙ := IntermediateField.lift (layer p γ n)
    let Fₙ₀ := IntermediateField.lift (layer p γ n₀)
    let Lₙ := (splitHilbertField p Fₙ (AlgebraicClosure F)).restrictScalars F
    let L_infty := (splitHilbertField p F_infty (AlgebraicClosure F)).restrictScalars F
    Lₙ ⊔ maximalAbelianInside Fₙ₀ L_infty = maximalAbelianInside Fₙ L_infty := by
  sorry

end OMA.S_mo_449485
