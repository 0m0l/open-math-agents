import Mathlib

/-!
# Scheme-Theoretic Support of Coherent Sheaves with Scalar Endomorphisms

Source: https://arxiv.org/abs/1801.02513 (Section 3, Lemma `lem:known` in `main.tex`).

Statement: Let `f : X → Y` be a morphism of schemes and let `E ∈ Coh(X)` be set-theoretically
supported on the scheme-theoretic fiber `f⁻¹(p)` for some `p ∈ Y`, with `Hom(E, E) = ℂ`.
Then `E` is scheme-theoretically supported on `f⁻¹(p)` (i.e., `E` is an `O_{f⁻¹(p)}`-module).

We formalize the commutative-algebraic and glued quasi-compact core of Lemma `lem:known`:
1. (Affine `Spec A → Spec B` version) Let `φ : B →+* A` be a ring homomorphism, `𝔭 : Ideal B`,
   and `M` a finitely generated `A`-module whose support `Module.support A M : Set (PrimeSpectrum A)`
   is contained in `PrimeSpectrum.zeroLocus (Ideal.map φ 𝔭 : Set A)`. If every `A`-linear
   endomorphism `ψ : M →ₗ[A] M` is either zero or bijective, then
   `Ideal.map φ 𝔭 ≤ Module.annihilator A M` (in particular, `∀ u ∈ 𝔭, ∀ m : M, φ u • m = 0`).
2. (`K`-algebra scalar endomorphism corollary) If `A` is a `K`-algebra over a field `K` and
   every `ψ : M →ₗ[A] M` satisfies `∃ c : K, ψ = c • LinearMap.id`, then the dichotomy holds
   automatically and `Ideal.map φ 𝔭 ≤ Module.annihilator A M`.
3. (Exact `O_{f⁻¹(p)}`-module equivalence) For any ideal `I : Ideal A` and `A`-module `M`,
   `I ≤ Module.annihilator A M` if and only if the `A`-module structure on `M` factors through
   the quotient ring `A ⧸ I`.
4. (Finite affine cover / global `End(E)` version) For a finite index type `ι` of affine charts
   `(A i, φ i : B →+* A i, M i)` with `M i` finitely generated over `A i` and set-theoretically
   supported on `V(φ i (𝔭))`, and a global endomorphism ring `E` with a ring map `α : B →+* E`
   and faithful restriction maps `res i : E →+* Module.End (A i) (M i)` satisfying
   `res i (α u) m = φ i u • m`, if every element of `E` is either `0` or a unit, then
   `Ideal.map (φ i) 𝔭 ≤ Module.annihilator (A i) (M i)` on every chart `i` (so `E` is an
   `O_{f⁻¹(V(𝔭))}`-module).
5. (Non-vacuity and sharpness over `ℂ`) Taking `B = Polynomial ℂ`,
   `A = Polynomial ℂ ⧸ Ideal.span {X^2}`, and `𝔭 = Ideal.span {X}`:
   - `M = Polynomial ℂ ⧸ Ideal.span {X}` is finitely generated over `A`, nontrivial,
     set-theoretically supported on `V(φ(𝔭))`, satisfies `End_A(M) = ℂ · id`, and IS
     scheme-theoretically supported on `V(φ(𝔭))`.
   - `M' = A` is finitely generated over `A`, nontrivial, set-theoretically supported on
     `V(φ(𝔭))`, yet is NOT scheme-theoretically supported on `V(φ(𝔭))` (showing the
     simple-endomorphism hypothesis cannot be dropped).

Conventions mapped to Mathlib:
- `Module.support A M : Set (PrimeSpectrum A)` and `PrimeSpectrum.zeroLocus`.
- `Module.annihilator A M : Ideal A` and quotient ring `A ⧸ I`.
- Not stated: the full Grothendieck topology / sheaf cohomology apparatus for non-separated
  non-quasi-compact schemes (Part 4 covers any quasi-compact scheme via a finite affine cover).

Credit: @yhay81
-/

namespace OMA.S_arxiv_1801_02513

/-- Main theorem formalizing Lemma `lem:known` of arXiv:1801.02513 (affine `Spec` form,
`End = K · id` corollary, `A ⧸ I`-module characterization, finite-cover global form,
and non-vacuous positive and negative examples over `ℂ`). -/
theorem main :
    -- (1) Affine Spec A → Spec B form with End dichotomy
    (∀ (B : Type) [CommRing B] (A : Type) [CommRing A]
      (φ : B →+* A) (𝔭 : Ideal B)
      (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M],
      Module.support A M ⊆ PrimeSpectrum.zeroLocus (Ideal.map φ 𝔭 : Set A) →
      (∀ ψ : M →ₗ[A] M, ψ = 0 ∨ Function.Bijective ψ) →
      Ideal.map φ 𝔭 ≤ Module.annihilator A M) ∧
    -- (2) K-algebra End_A(M) = K · id corollary
    (∀ (K : Type) [Field K]
      (B : Type) [CommRing B] (A : Type) [CommRing A] [Algebra K A]
      (φ : B →+* A) (𝔭 : Ideal B)
      (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M] [Module K M]
      [IsScalarTower K A M],
      Module.support A M ⊆ PrimeSpectrum.zeroLocus (Ideal.map φ 𝔭 : Set A) →
      (∀ ψ : M →ₗ[A] M, ∃ c : K, ψ = c • (LinearMap.id : M →ₗ[A] M)) →
      Ideal.map φ 𝔭 ≤ Module.annihilator A M) ∧
    -- (3) Exact characterization of scheme-theoretic support (descent to A ⧸ I)
    (∀ (A : Type) [CommRing A] (I : Ideal A) (M : Type) [AddCommGroup M] [Module A M],
      I ≤ Module.annihilator A M ↔
        ∃ _ : Module (A ⧸ I) M, ∀ (a : A) (m : M), Ideal.Quotient.mk I a • m = a • m) ∧
    -- (4) Global finite affine cover version (quasi-compact scheme X → Y)
    (∀ (B : Type) [CommRing B] (𝔭 : Ideal B)
      (ι : Type) [Fintype ι]
      (A : ι → Type) [∀ i, CommRing (A i)]
      (φ : ∀ i, B →+* A i)
      (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module (A i) (M i)]
      [∀ i, Module.Finite (A i) (M i)]
      (E : Type) [Ring E]
      (α : B →+* E)
      (res : ∀ i, E →+* Module.End (A i) (M i)),
      (∀ i, Module.support (A i) (M i) ⊆ PrimeSpectrum.zeroLocus (Ideal.map (φ i) 𝔭 : Set (A i))) →
      (∀ i (u : B) (m : M i), res i (α u) m = φ i u • m) →
      (∀ e : E, (∀ i, res i e = 0) → e = 0) →
      (∀ e : E, e = 0 ∨ IsUnit e) →
      ∀ i : ι, Ideal.map (φ i) 𝔭 ≤ Module.annihilator (A i) (M i)) ∧
    -- (5) Non-vacuity and sharpness on the fat point Spec ℂ[X]/(X^2)
    (let B := Polynomial ℂ
     let I₂ : Ideal B := Ideal.span {Polynomial.X ^ 2}
     let I₁ : Ideal B := Ideal.span {Polynomial.X}
     let A := B ⧸ I₂
     let φ : B →+* A := Ideal.Quotient.mk I₂
     let M₁ := B ⧸ I₁
     letI : Module A M₁ :=
       { smul := fun a m =>
           Quotient.liftOn₂' a m
             (fun p q => Ideal.Quotient.mk I₁ (p * q))
             (fun p₁ q₁ p₂ q₂ hp hq => by
               apply Ideal.Quotient.eq.mpr
               change p₁ * q₁ - p₂ * q₂ ∈ I₁
               have hp' : p₁ - p₂ ∈ I₁ := by
                 have h2 : p₁ - p₂ ∈ I₂ := (Submodule.quotientRel_def I₂).mp hp
                 rw [Ideal.mem_span_singleton] at h2 ⊢
                 exact dvd_trans (dvd_pow_self Polynomial.X (by decide : 2 ≠ 0)) h2
               have hq' : q₁ - q₂ ∈ I₁ := (Submodule.quotientRel_def I₁).mp hq
               rw [show p₁ * q₁ - p₂ * q₂ = (p₁ - p₂) * q₁ + p₂ * (q₁ - q₂) by ring]
               exact I₁.add_mem (I₁.mul_mem_right q₁ hp') (I₁.mul_mem_left p₂ hq'))
         one_smul := fun m => Quotient.inductionOn' m fun q => by
           change Ideal.Quotient.mk I₁ (1 * q) = Ideal.Quotient.mk I₁ q; rw [one_mul]
         mul_smul := fun a b m => Quotient.inductionOn₃' a b m fun p q r => by
           change Ideal.Quotient.mk I₁ ((p * q) * r) = Ideal.Quotient.mk I₁ (p * (q * r)); rw [mul_assoc]
         smul_zero := fun a => Quotient.inductionOn' a fun p => by
           change Ideal.Quotient.mk I₁ (p * 0) = Ideal.Quotient.mk I₁ 0; rw [mul_zero]
         smul_add := fun a m₁ m₂ => Quotient.inductionOn₃' a m₁ m₂ fun p q r => by
           change Ideal.Quotient.mk I₁ (p * (q + r)) =
             Ideal.Quotient.mk I₁ (p * q) + Ideal.Quotient.mk I₁ (p * r)
           rw [mul_add, map_add]
         add_smul := fun a b m => Quotient.inductionOn₃' a b m fun p q r => by
           change Ideal.Quotient.mk I₁ ((p + q) * r) =
             Ideal.Quotient.mk I₁ (p * r) + Ideal.Quotient.mk I₁ (q * r)
           rw [add_mul, map_add]
         zero_smul := fun m => Quotient.inductionOn' m fun q => by
           change Ideal.Quotient.mk I₁ (0 * q) = Ideal.Quotient.mk I₁ 0; rw [zero_mul] }
     Nontrivial M₁ ∧
     Module.Finite A M₁ ∧
     Module.support A M₁ ⊆ PrimeSpectrum.zeroLocus (Ideal.map φ I₁ : Set A) ∧
     (∀ ψ : M₁ →ₗ[A] M₁, ∃ c : ℂ, ∀ m : M₁, ψ m = c • m) ∧
     Ideal.map φ I₁ ≤ Module.annihilator A M₁ ∧
     Nontrivial A ∧
     Module.support A A ⊆ PrimeSpectrum.zeroLocus (Ideal.map φ I₁ : Set A) ∧
     ¬ Ideal.map φ I₁ ≤ Module.annihilator A A) := by
  sorry

end OMA.S_arxiv_1801_02513
