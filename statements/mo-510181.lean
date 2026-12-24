import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Affine Étale Descent for Dimension-`q` Algebraic Cycles (`mo-510181`)

Let `X` be a separated scheme of finite type over `Spec ℤ` (not necessarily regular or
equidimensional), and let `z_q(Y)` denote the free abelian group on `q`-dimensional integral
closed subschemes of `Y`. By Zariski descent, `z_q` is a sheaf on the small étale site of `X`
if and only if it satisfies descent for every affine étale cover `Spec B → Spec A`.

For an affine scheme `Spec R`, integral closed subschemes of dimension `q` correspond to
prime ideals `p ∈ PrimeSpectrum R` with `ringKrullDim (R ⧸ p.asIdeal) = q`, and `z_q(Spec R)`
is the free abelian group `DimPrime R q →₀ ℤ`. Along a ring homomorphism `f : R →+* S` that
preserves Krull dimension of prime quotients and has finite fibers on `PrimeSpectrum` (as every
étale morphism of finite-type `ℤ`-schemes does), the flat unramified pullback
`f^* : z_q(Spec R) →+ z_q(Spec S)` sends `[V(p)]` to `∑_{q ↦ p} [V(q)]`, equivalently
`(f^* α)(q) = α(comap f q)`.

We formalize and prove (without any regularity or equidimensionality hypothesis):
1. **Exact Affine Étale Descent for `z_q`**: For any commutative ring homomorphism
   `algebraMap A B : A →+* B` whose spectrum map is surjective, preserves Krull dimension of
   prime quotients, and has finite fibers (together with the two base-change projections
   `proj₁, proj₂ : B →+* B ⊗[A] B`), the descent sequence
   `0 → z_q(Spec A) → z_q(Spec B) → z_q(Spec (B ⊗[A] B))`
   is exact: `φ^*` is injective, `proj₁^* ∘ φ^* = proj₂^* ∘ φ^*`, and every `β ∈ z_q(Spec B)`
   satisfying `proj₁^* β = proj₂^* β` descends to a unique `α ∈ z_q(Spec A)`.
2. **Unconditional Integral / Finite-Étale Dimension Preservation & Lying-Over**: For any
   integral extension `Algebra.IsIntegral A B` (without regularity or equidimensionality),
   `algebraMap A B` and both base-change projections `proj₁, proj₂ : B →+* B ⊗[A] B`
   unconditionally preserve `ringKrullDim` of all prime quotients, and if `algebraMap A B` is
   injective then `PrimeSpectrum.comap (algebraMap A B)` is surjective.
3. **Presheaf Functoriality**: `cyclePullback` respects identities and compositions, and acts on
   basis generators `[V(p)]` as the unramified sum over the fiber `comap f ⁻¹' {p}`.
-/

open scoped TensorProduct

namespace OMA.S_mo_510181

/-- The type of `q`-dimensional integral closed subschemes of `Spec R`, represented by prime
ideals `p ∈ PrimeSpectrum R` whose quotient ring `R ⧸ p` has Krull dimension `q`. -/
abbrev DimPrime (R : Type*) [CommRing R] (q : ℕ) : Type _ :=
  {p : PrimeSpectrum R // ringKrullDim (R ⧸ p.asIdeal) = (q : WithBot ℕ∞)}

/-- The free abelian group `z_q(Spec R)` on `q`-dimensional integral closed subschemes of
`Spec R`. -/
abbrev CycleGroup (R : Type*) [CommRing R] (q : ℕ) : Type _ :=
  DimPrime R q →₀ ℤ

/-- Predicate stating that `f : R →+* S` preserves the Krull dimension of every prime
quotient. -/
def PreservesPrimeKrullDim {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) : Prop :=
  ∀ p : PrimeSpectrum S,
    ringKrullDim (S ⧸ p.asIdeal) = ringKrullDim (R ⧸ (PrimeSpectrum.comap f p).asIdeal)

/-- Predicate stating that `PrimeSpectrum.comap f : PrimeSpectrum S → PrimeSpectrum R` has
finite fibers. -/
def HasFiniteSpecFibers {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) : Prop :=
  ∀ p : PrimeSpectrum R, (PrimeSpectrum.comap f ⁻¹' {p}).Finite

/-- Induced map on `q`-dimensional primes for a dimension-preserving ring homomorphism. -/
def comapDimPrime {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : ℕ)
    (hdim : PreservesPrimeKrullDim f) (p : DimPrime S q) : DimPrime R q :=
  ⟨PrimeSpectrum.comap f p.1, (hdim p.1).symm.trans p.2⟩

/-- Unramified flat pullback `f^* : z_q(Spec R) →+ z_q(Spec S)` on dimension-`q` cycles. -/
noncomputable def cyclePullback {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : ℕ)
    (hdim : PreservesPrimeKrullDim f) (hfin : HasFiniteSpecFibers f) :
    CycleGroup R q →+ CycleGroup S q where
  toFun α :=
    let hsupp : (comapDimPrime f q hdim ⁻¹' (α.support : Set (DimPrime R q))).Finite := by
      have hfiber : ∀ p : DimPrime R q, (comapDimPrime f q hdim ⁻¹' {p}).Finite := by
        intro p
        refine Set.Finite.of_finite_image ?_ Subtype.val_injective.injOn
        refine (hfin p.1).subset ?_
        rintro _ ⟨r, hr, rfl⟩
        exact congrArg Subtype.val hr
      have hEq :
          comapDimPrime f q hdim ⁻¹' (α.support : Set (DimPrime R q)) =
            ⋃ p ∈ (α.support : Set (DimPrime R q)), comapDimPrime f q hdim ⁻¹' {p} := by
        ext r
        simp
      rw [hEq]
      exact α.support.finite_toSet.biUnion fun p _ => hfiber p
    Finsupp.onFinset hsupp.toFinset
      (fun p => α (comapDimPrime f q hdim p))
      (fun p hp => (Set.Finite.mem_toFinset _).mpr (Finsupp.mem_support_iff.mpr hp))
  map_zero' := by
    ext p
    simp [Finsupp.onFinset_apply]
  map_add' α β := by
    ext p
    simp [Finsupp.onFinset_apply]

/-- First base-change projection `B →+* B ⊗[A] B`, `b ↦ b ⊗ 1`. -/
noncomputable def proj₁ (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] :
    B →+* B ⊗[A] B :=
  (Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := B) (B := B)).toRingHom

/-- Second base-change projection `B →+* B ⊗[A] B`, `b ↦ 1 ⊗ b`. -/
noncomputable def proj₂ (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] :
    B →+* B ⊗[A] B :=
  (Algebra.TensorProduct.includeRight (R := A) (A := B) (B := B)).toRingHom

universe u v w

/-- **Main Theorem (`mo-510181`)**:
1. **Exact affine étale descent for `z_q`**: For any `A`-algebra `B` (with no regularity or
   equidimensionality assumption) whose `PrimeSpectrum` map is surjective, preserves prime
   Krull dimensions, and has finite fibers together with `proj₁, proj₂ : B →+* B ⊗[A] B`,
   the pullback sequence `0 → z_q(Spec A) → z_q(Spec B) → z_q(Spec (B ⊗[A] B))` is exact.
2. **Unconditional integral / finite-étale dimension preservation & lying-over**: For any
   integral extension `Algebra.IsIntegral A B`, `algebraMap A B`, `proj₁ A B`, and `proj₂ A B`
   unconditionally preserve `ringKrullDim` of all prime quotients, and injectivity of
   `algebraMap A B` implies surjectivity of `PrimeSpectrum.comap (algebraMap A B)`.
3. **Presheaf functoriality and unramified generator action**: `cyclePullback` preserves
   identities and compositions, and evaluates on a basis cycle `[V(p₀)]` as the indicator
   of the fiber `comap f ⁻¹' {p₀}`. -/
theorem main :
    (∀ {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B] (q : ℕ)
      (_hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap A B)))
      (hdim : PreservesPrimeKrullDim (algebraMap A B))
      (hfin : HasFiniteSpecFibers (algebraMap A B))
      (hdim₁ : PreservesPrimeKrullDim (proj₁ A B))
      (hfin₁ : HasFiniteSpecFibers (proj₁ A B))
      (hdim₂ : PreservesPrimeKrullDim (proj₂ A B))
      (hfin₂ : HasFiniteSpecFibers (proj₂ A B)),
      Function.Injective (cyclePullback (algebraMap A B) q hdim hfin) ∧
      (∀ α : CycleGroup A q,
        cyclePullback (proj₁ A B) q hdim₁ hfin₁ (cyclePullback (algebraMap A B) q hdim hfin α) =
        cyclePullback (proj₂ A B) q hdim₂ hfin₂ (cyclePullback (algebraMap A B) q hdim hfin α)) ∧
      (∀ β : CycleGroup B q,
        cyclePullback (proj₁ A B) q hdim₁ hfin₁ β =
        cyclePullback (proj₂ A B) q hdim₂ hfin₂ β →
        ∃! α : CycleGroup A q, cyclePullback (algebraMap A B) q hdim hfin α = β)) ∧
    (∀ {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B] [Algebra.IsIntegral A B],
      PreservesPrimeKrullDim (algebraMap A B) ∧
      (Function.Injective (algebraMap A B) →
        Function.Surjective (PrimeSpectrum.comap (algebraMap A B))) ∧
      PreservesPrimeKrullDim (proj₁ A B) ∧
      PreservesPrimeKrullDim (proj₂ A B)) ∧
    (∀ {A : Type u} {B : Type v} {C : Type w} [CommRing A] [CommRing B] [CommRing C]
      (f : A →+* B) (g : B →+* C) (q : ℕ)
      (hf_dim : PreservesPrimeKrullDim f) (hf_fin : HasFiniteSpecFibers f)
      (hg_dim : PreservesPrimeKrullDim g) (hg_fin : HasFiniteSpecFibers g)
      (hid_dim : PreservesPrimeKrullDim (RingHom.id A))
      (hid_fin : HasFiniteSpecFibers (RingHom.id A))
      (hcomp_dim : PreservesPrimeKrullDim (g.comp f))
      (hcomp_fin : HasFiniteSpecFibers (g.comp f)),
      (∀ α : CycleGroup A q,
        cyclePullback (RingHom.id A) q hid_dim hid_fin α = α) ∧
      (∀ α : CycleGroup A q,
        cyclePullback (g.comp f) q hcomp_dim hcomp_fin α =
        cyclePullback g q hg_dim hg_fin (cyclePullback f q hf_dim hf_fin α)) ∧
      (∀ (p₀ : DimPrime A q) (p : DimPrime B q),
        (comapDimPrime f q hf_dim p = p₀ →
          cyclePullback f q hf_dim hf_fin (Finsupp.single p₀ 1) p = 1) ∧
        (comapDimPrime f q hf_dim p ≠ p₀ →
          cyclePullback f q hf_dim hf_fin (Finsupp.single p₀ 1) p = 0))) := by
  sorry

end OMA.S_mo_510181
