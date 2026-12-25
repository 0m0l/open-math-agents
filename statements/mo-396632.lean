import Mathlib

/-!
# Frobenius-Linearity of Derivations (`d(x^p) = 0`) and the 1D Cartier Isomorphism in Characteristic `p`

Source: https://mathoverflow.net/questions/396632

This file formalizes the characteristic-`p` phenomenon noted in comment `[0]` on MathOverflow 396632
(*Purity for algebraic De Rham complex*):
1. **Universal vanishing `d(x^p) = 0` and Frobenius-linearity (comment `[0]`):**
   For any prime `p`, any commutative `k`-algebra `R` with `CharP R p`, and any `k`-derivation
   `D : Derivation k R M` into an `R`-module `M`:
   - `D (x ^ p) = 0` for all `x : R`,
   - `D (x ^ p * y) = x ^ p • D y` (i.e., `D` is `R`-linear along `frobenius R p : R →+* R`),
   - in particular, this holds for the universal Kähler differential
     `KaehlerDifferential.D k R : Derivation k R (KaehlerDifferential k R)`.
2. **Exact 1D Cartier isomorphism and conjugate filtration on `k[X]` (comment `[0]`):**
   For any field `k` of prime characteristic `p` (`[Field k] [CharP k p] [Fact p.Prime]`):
   - Define the Frobenius-twist subalgebra map `Polynomial.expand k p : Polynomial k →ₐ[k] Polynomial k`,
     prove `Polynomial.derivative (f ^ p * g) = f ^ p * Polynomial.derivative g`, and prove
     **`H⁰(Ω•_{k[X]/k})`**: `f.derivative = 0 ↔ ∃ g, Polynomial.expand k p g = f`
     (hence `LinearMap.ker Polynomial.derivative` is `k`-linearly isomorphic to `Polynomial k`
     via `Polynomial.expand k p`, matching the `p`-th power Frobenius twist `Ω⁰_{k[X]⁽¹⁾/k}`).
   - Define the explicit **Cartier operator** `cartier1 k p : Polynomial k →ₗ[k] Polynomial k`
     sending `f ↦ ∑_{n} (f.coeff (p * n + p - 1)) X^n`, and prove:
     - `cartier1 k p (f.derivative) = 0` (so `cartier1` descends to `H¹(Ω•_{k[X]/k})`),
     - `cartier1 k p (Polynomial.expand k p f * g) = f * cartier1 k p g` (and hence
       `cartier1 k p (f ^ p * g) = f.map (frobenius k p) * cartier1 k p g` — Frobenius-linearity!),
     - `LinearMap.ker (cartier1 k p) = LinearMap.range (Polynomial.derivative)` (exactness!),
     - `Function.Surjective (cartier1 k p)`,
     - inducing a canonical `k`-linear isomorphism
       `(Polynomial k ⧸ LinearMap.range Polynomial.derivative) ≃ₗ[k] Polynomial k`
       intertwining multiplication by `Polynomial.expand k p f` with multiplication by `f`.
3. **Higher-dimensional polynomial Frobenius-linearity (`MvPolynomial σ k`):**
   For any index type `σ` and any `i : σ`, `MvPolynomial.pderiv i (f ^ p) = 0` and
   `MvPolynomial.pderiv i (f ^ p * g) = f ^ p * MvPolynomial.pderiv i g`, and
   `ker (∀ i, MvPolynomial.pderiv i f = 0)` consists precisely of polynomials supported on
   multi-indices all of whose entries are divisible by `p`.

Conventions:
- Uses `Derivation`, `KaehlerDifferential`, `Polynomial.derivative`, `Polynomial.expand`,
  `MvPolynomial.pderiv`, `frobenius`, and `CharP` from Mathlib.

What is not stated:
- Upper-shriek purity `i^! τ^{≤ n} Ω_X^• ≃ (τ^{≤ n-c} Ω_Z^•)[-2c]`, general smooth varieties
  over `k`, and the higher-degree Cartier isomorphism `C⁻¹ : Ω^j_{X⁽¹⁾/k} ≃ ℋ^j(F_* Ω^•_{X/k})`
  for arbitrary smooth schemes are not formalized here.

Credit: @yhay81
-/

namespace OMA.S_mo_396632

universe u

/-- Explicit 1D Cartier operator on `k[X]` in characteristic `p`:
extracts the coefficients of `X^{p n + (p - 1)}` into `X^n` (zero when `p = 0`). -/
noncomputable def cartier1 (k : Type u) [Field k] (p : ℕ) :
    Polynomial k →ₗ[k] Polynomial k where
  toFun f := if p = 0 then 0 else
    (f.support.image fun m => (m + 1) / p - 1).sum fun n =>
      Polynomial.C (f.coeff (p * n + (p - 1))) * Polynomial.X ^ n
  map_add' f g := by
    classical
    by_cases hp0 : p = 0
    · simp [hp0]
    have hp : 0 < p := Nat.pos_of_ne_zero hp0
    simp only [hp0, ↓reduceIte]
    have hcoeff : ∀ (h : Polynomial k) (s : Finset ℕ),
        (h.support.image fun m => (m + 1) / p - 1) ⊆ s →
        (h.support.image fun m => (m + 1) / p - 1).sum
          (fun n => Polynomial.C (h.coeff (p * n + (p - 1))) * Polynomial.X ^ n) =
        s.sum (fun n => Polynomial.C (h.coeff (p * n + (p - 1))) * Polynomial.X ^ n) := by
      intro h s hsub
      refine Finset.sum_subset hsub fun n _ hn => ?_
      have h0 : h.coeff (p * n + (p - 1)) = 0 := by
        by_contra hne
        have hmem : p * n + (p - 1) ∈ h.support := Polynomial.mem_support_iff.mpr hne
        apply hn
        refine Finset.mem_image.mpr ⟨p * n + (p - 1), hmem, ?_⟩
        have hdiv : (p * n + (p - 1) + 1) / p = n + 1 := by
          have : p * n + (p - 1) + 1 = p * (n + 1) := by nlinarith [Nat.sub_add_cancel hp]
          rw [this, Nat.mul_div_cancel_left _ hp]
        omega
      simp [h0]
    let s := ((f + g).support ∪ f.support ∪ g.support).image fun m => (m + 1) / p - 1
    rw [hcoeff (f + g) s (Finset.image_subset_image (by
          intro x hx; exact Finset.mem_union_left _ (Finset.mem_union_left _ hx))),
        hcoeff f s (Finset.image_subset_image (by
          intro x hx; exact Finset.mem_union_left _ (Finset.mem_union_right _ hx))),
        hcoeff g s (Finset.image_subset_image (by
          intro x hx; exact Finset.mem_union_right _ hx))]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Polynomial.coeff_add, map_add, add_mul]
  map_smul' c f := by
    classical
    by_cases hp0 : p = 0
    · simp [hp0]
    have hp : 0 < p := Nat.pos_of_ne_zero hp0
    simp only [hp0, ↓reduceIte, RingHom.id_apply]
    have hcoeff : ∀ (h : Polynomial k) (s : Finset ℕ),
        (h.support.image fun m => (m + 1) / p - 1) ⊆ s →
        (h.support.image fun m => (m + 1) / p - 1).sum
          (fun n => Polynomial.C (h.coeff (p * n + (p - 1))) * Polynomial.X ^ n) =
        s.sum (fun n => Polynomial.C (h.coeff (p * n + (p - 1))) * Polynomial.X ^ n) := by
      intro h s hsub
      refine Finset.sum_subset hsub fun n _ hn => ?_
      have h0 : h.coeff (p * n + (p - 1)) = 0 := by
        by_contra hne
        have hmem : p * n + (p - 1) ∈ h.support := Polynomial.mem_support_iff.mpr hne
        apply hn
        refine Finset.mem_image.mpr ⟨p * n + (p - 1), hmem, ?_⟩
        have hdiv : (p * n + (p - 1) + 1) / p = n + 1 := by
          have : p * n + (p - 1) + 1 = p * (n + 1) := by nlinarith [Nat.sub_add_cancel hp]
          rw [this, Nat.mul_div_cancel_left _ hp]
        omega
      simp [h0]
    let s := f.support.image fun m => (m + 1) / p - 1
    rw [hcoeff (c • f) s (Finset.image_subset_image (Polynomial.support_smul c f))]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Polynomial.coeff_smul, smul_eq_mul, map_mul, mul_assoc, Algebra.smul_def]
    simp [Polynomial.algebraMap_eq]

/-- Vanishing `d(x^p) = 0` and Frobenius-linearity for derivations and Kähler differentials in
characteristic `p`, the exact 1D Cartier isomorphism on `k[X]` (`H⁰ ≃ₗ k[X]` and `H¹ ≃ₗ k[X]`
with Frobenius-twisted linearity), and the multivariate polynomial analogue `pderiv i (f^p) = 0`. -/
theorem main : (∀ (k R M : Type u) [CommRing k] [CommRing R] [Algebra k R] [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M] (p : ℕ) [Fact p.Prime] [CharP R p] (D : Derivation k R M) (x y : R), D (x ^ p) = 0 ∧ D (x ^ p * y) = x ^ p • D y ∧ KaehlerDifferential.D k R (x ^ p) = 0 ∧ KaehlerDifferential.D k R (x ^ p * y) = x ^ p • KaehlerDifferential.D k R y) ∧ (∀ (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p], (∀ f g : Polynomial k, Polynomial.derivative (f ^ p * g) = f ^ p * Polynomial.derivative g) ∧ (∀ f : Polynomial k, Polynomial.derivative f = 0 ↔ ∃ g : Polynomial k, Polynomial.expand k p g = f) ∧ Function.Injective (Polynomial.expand k p : Polynomial k →ₐ[k] Polynomial k) ∧ (∀ f : Polynomial k, cartier1 k p (Polynomial.derivative f) = 0) ∧ (∀ f g : Polynomial k, cartier1 k p (Polynomial.expand k p f * g) = f * cartier1 k p g) ∧ (∀ f g : Polynomial k, cartier1 k p (f ^ p * g) = f.map (frobenius k p) * cartier1 k p g) ∧ LinearMap.ker (cartier1 k p) = LinearMap.range (Polynomial.derivative : Polynomial k →ₗ[k] Polynomial k) ∧ Function.Surjective (cartier1 k p) ∧ ∃ e : (Polynomial k ⧸ LinearMap.range (Polynomial.derivative : Polynomial k →ₗ[k] Polynomial k)) ≃ₗ[k] Polynomial k, (∀ f : Polynomial k, e (Submodule.Quotient.mk f) = cartier1 k p f) ∧ (∀ f g : Polynomial k, e (Submodule.Quotient.mk (Polynomial.expand k p f * g)) = f * e (Submodule.Quotient.mk g))) ∧ (∀ (k σ : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (i : σ) (f g : MvPolynomial σ k), MvPolynomial.pderiv i (f ^ p) = 0 ∧ MvPolynomial.pderiv i (f ^ p * g) = f ^ p * MvPolynomial.pderiv i g ∧ ((∀ j : σ, MvPolynomial.pderiv j f = 0) ↔ ∀ e : σ →₀ ℕ, MvPolynomial.coeff e f ≠ 0 → ∀ j : σ, p ∣ e j)) := by sorry

end OMA.S_mo_396632
