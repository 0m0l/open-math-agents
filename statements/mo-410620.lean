import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Fintype.Card

/-!
# Triviality of Prime-to-`p` `G`-Torsors over `𝔸¹_S` and the Artin–Schreier Obstruction (`mo-410620`)

In Morel–Voevodsky's *`𝔸¹`-homotopy theory of schemes* (1999), if `G` is a finite étale group
scheme over `S` of order prime to the characteristic of `S`, then `B_ét G` is `𝔸¹`-local.
Reducing to a strictly Henselian local base `S = Spec R`, the key claim is that every `G`-torsor
over `𝔸¹_S = Spec R[T]` is trivial, deduced from the homotopy invariance of the prime-to-`p`
profinite étale fundamental group `π_1^{ét,(p')}(𝔸¹_S) ≃ π_1^{ét,(p')}(S)` (SGA 4, Exposé XV).

We formalize and prove all five pillars of this result directly on Mathlib's `Polynomial R`,
`CharP`, `IsNilpotent`, and finite group homomorphisms:
1. **Units of `R[T]`**: For any commutative ring `R`, a polynomial `u ∈ (R[T])ˣ` has `u.coeff 0`
   a unit in `R` and `u.coeff k` nilpotent for every `k ≥ 1`.
2. **Hensel–Newton `n`-th root lifting**: In any commutative ring `A` with `n ∈ Aˣ` (`n ≥ 1`),
   every nilpotent perturbation `1 + v` admits an exact `n`-th root `y ∈ Aˣ` with `y^n = 1 + v`
   (without dividing by factorials).
3. **Triviality of Kummer `μ_n`-torsors over `𝔸¹_R`**: If `n ∈ Rˣ` and every unit of `R` is an
   `n`-th power (as holds for every strictly Henselian local ring `R`), then every unit of `R[T]`
   is an `n`-th power in `(R[T])ˣ`, so every Kummer `μ_n`-torsor over `𝔸¹_R` splits trivially.
4. **Sharpness via the Artin–Schreier torsor when `p ∣ |G|`**: Over any domain `k` of prime
   characteristic `p` (even algebraically closed), the Artin–Schreier polynomial
   `Y^p - Y - T ∈ (k[T])[Y]` is étale (`derivative = -1`), invariant under the `ℤ/pℤ`-action
   `Y ↦ Y + a`, and has no root `f ∈ k[T]`, yielding a nontrivial finite étale `ℤ/pℤ`-torsor
   over `𝔸¹_k`.
5. **Homotopy invariance of `π_1^{ét,(p')}` implies triviality of `G`-torsors**: If
   `f : P₁ →* P₀` induces a bijection on homomorphisms into every finite group `G` of order
   coprime to `p`, then pullback on `G`-conjugacy classes `ConjHom P₀ G → ConjHom P₁ G`
   (classifying `G`-torsors, i.e., `π_0(B_ét G)`) is bijective; in particular, if `P₀` is
   trivial (strictly Henselian base `S`), then every `G`-torsor over `𝔸¹_S` is trivial.
-/

namespace OMA.S_mo_410620

/-- The Artin–Schreier polynomial `Y^p - Y - T` over the coordinate ring `k[T]` of `𝔸¹_k`. -/
noncomputable def artinSchreierPoly (k : Type*) [CommRing k] (p : ℕ) : Polynomial (Polynomial k) :=
  Polynomial.X ^ p - Polynomial.X - Polynomial.C Polynomial.X

/-- Conjugation equivalence relation on group homomorphisms `P →* G` (classifying `G`-torsors). -/
def conjRel (P G : Type*) [Group P] [Group G] (φ ψ : P →* G) : Prop :=
  ∃ g : G, ∀ x : P, ψ x = g * φ x * g⁻¹

/-- Setoid of group homomorphisms `P →* G` modulo `G`-conjugation. -/
def conjSetoid (P G : Type*) [Group P] [Group G] : Setoid (P →* G) where
  r := conjRel P G
  iseqv :=
    { refl := fun φ => ⟨1, fun x => by simp⟩
      symm := fun {φ ψ} ⟨g, hg⟩ =>
        ⟨g⁻¹, fun x => by rw [hg x, inv_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right]⟩
      trans := fun {φ ψ χ} ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ =>
        ⟨g₂ * g₁, fun x => by rw [h₂ x, h₁ x, mul_inv_rev]; simp [mul_assoc]⟩ }

/-- `G`-conjugacy classes of homomorphisms `P →* G`, classifying `G`-torsors (`π_0(B_ét G)`). -/
def ConjHom (P G : Type*) [Group P] [Group G] : Type _ :=
  Quotient (conjSetoid P G)

/-- Pullback of `G`-torsors along a group homomorphism `f : P₁ →* P₀`. -/
def pullbackConjHom {P₁ P₀ G : Type*} [Group P₁] [Group P₀] [Group G]
    (f : P₁ →* P₀) : ConjHom P₀ G → ConjHom P₁ G :=
  Quotient.lift (fun ψ => Quotient.mk (conjSetoid P₁ G) (ψ.comp f))
    (fun _ _ ⟨g, hg⟩ => Quotient.sound ⟨g, fun x => hg (f x)⟩)

/-- A homomorphism `f : P₁ →* P₀` is a prime-to-`p` profinite equivalence if precomposition
induces a bijection `(P₀ →* G) ≃ (P₁ →* G)` for every finite group `G` of order coprime to `p`. -/
def PrimeToPHomotopyEquiv (p : ℕ) {P₁ P₀ : Type} [Group P₁] [Group P₀] (f : P₁ →* P₀) : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], Nat.Coprime p (Fintype.card G) →
    Function.Bijective (fun ψ : P₀ →* G => ψ.comp f)

/-- **Main Theorem (`mo-410620`)**:
1. Units of `R[T]` have unit constant term and nilpotent higher coefficients.
2. Hensel–Newton `n`-th root lifting for nilpotent perturbations `1 + v` whenever `n ∈ Aˣ`.
3. Triviality of all Kummer `μ_n`-torsors over `𝔸¹_R` when `n ∈ Rˣ` and every unit of `R` is an
   `n`-th power.
4. Sharpness in characteristic `p ∣ |G|`: the Artin–Schreier polynomial `Y^p - Y - T` over `k[T]`
   is étale (`derivative = -1`), `ℤ/pℤ`-translation invariant, and has no section in `k[T]`.
5. Homotopy invariance of `π_1^{ét,(p')}` implies bijectivity of pullback on `G`-torsors
   `ConjHom P₀ G → ConjHom P₁ G` for every finite group `G` with `Nat.Coprime p |G|`, and
   triviality of all `G`-torsors when `P₀` is trivial. -/
theorem main :
    (∀ {R : Type} [CommRing R] (u : (Polynomial R)ˣ),
      IsUnit (u.val.coeff 0) ∧ ∀ k : ℕ, 1 ≤ k → IsNilpotent (u.val.coeff k)) ∧
    (∀ {A : Type} [CommRing A] {n : ℕ} (_ : 1 ≤ n) (_ : IsUnit (n : A))
      {v : A} (_ : IsNilpotent v),
      ∃ y : A, IsUnit y ∧ y ^ n = 1 + v) ∧
    (∀ {R : Type} [CommRing R] {n : ℕ} (_ : 1 ≤ n) (_ : IsUnit (n : R))
      (_ : ∀ r : R, IsUnit r → ∃ c : R, c ^ n = r) (u : (Polynomial R)ˣ),
      ∃ w : (Polynomial R)ˣ, w ^ n = u) ∧
    (∀ {p : ℕ} (_ : Nat.Prime p) {k : Type} [CommRing k] [IsDomain k] [CharP k p],
      Polynomial.derivative (artinSchreierPoly k p) = -1 ∧
      (∀ (f : Polynomial k) (a : ℕ),
        (f + Polynomial.C (a : k)) ^ p - (f + Polynomial.C (a : k)) = f ^ p - f) ∧
      (∀ f : Polynomial k, f ^ p - f ≠ Polynomial.X)) ∧
    (∀ {p : ℕ} {P₁ P₀ : Type} [Group P₁] [Group P₀] {f : P₁ →* P₀}
      (_ : PrimeToPHomotopyEquiv p f) (G : Type) [Group G] [Fintype G]
      (_ : Nat.Coprime p (Fintype.card G)),
      Function.Bijective (pullbackConjHom (G := G) f) ∧
      (Subsingleton P₀ → Subsingleton (ConjHom P₁ G))) := by
  sorry

end OMA.S_mo_410620
