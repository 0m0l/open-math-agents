import Mathlib

/-!
# Algebraic Hessian at a critical point via the second-order jet exact sequence

Source: https://mathoverflow.net/questions/245695 (comment [0] on the question:
"The hessian can be defined in a completely algebraic manner at a singular point (df=0).
Without loss of generality assume f=0 at the critical point. Consider the 2nd order jet
sequence 0 -> Sym^2 T^*_X -> J^2 -> J^1 -> 0. Since the 1-st order jet vanishes at the
critical point f defines a unique symmetric bilinear form on the tangent space.").

Conventions mapped to Mathlib:
- `A := MvPolynomial (Fin n) k` for a field `k` with `2 ≠ 0` (`(2 : k) ≠ 0`), at a
  `k`-rational point `a : Fin n → k`, with maximal ideal `m = RingHom.ker (MvPolynomial.aeval a)`.
- Cotangent space `Cot := m ⧸ (m ^ 2)` (as a `k`-vector space, modeled as
  `Submodule.Quotient (mSqInM n k a)`), Zariski tangent space `Tan := Cot →ₗ[k] k`,
  first-order jet space `J1 := A ⧸ m²`, second-order jet space `J2 := A ⧸ m³`,
  and `JetKernel := m² ⧸ m³`.
- We prove:
  1. `0 → m² / m³ → A / m³ → A / m² → 0` is a short exact sequence of `k`-vector spaces.
  2. `f ∈ m² ↔ f(a) = 0 ∧ ∀ i, (∂_i f)(a) = 0` (vanishing 1st-order jet).
  3. There exists a unique `k`-linear map `H : (m² / m³) →ₗ[k] LinearMap.BilinForm k Tan`
     such that `H x` is symmetric and `H (g * h mod m³) v w = v(ḡ) w(h̄) + v(h̄) w(ḡ)`
     for all `g, h ∈ m`. Moreover `H` is a `k`-linear bijection onto symmetric bilinear forms
     on `Tan` (identifying `m² / m³ ≅ Sym² T^*`), and on any `f ∈ m²` equals the classical
     Hessian bilinear form `(v, w) ↦ ∑ i j, (∂_i ∂_j f)(a) v(dx_i) w(dx_j)`.
  4. Coordinate invariance: for any `k`-algebra automorphism `φ : A ≃ₐ[k] A` preserving the
     point `a`, `H (φ f mod m³) v w = H (f mod m³) (v ∘ dφ) (w ∘ dφ)`.
- Not stated: general smooth affine varieties `V(g)` beyond affine space `𝔸^n_k`, or the
  Poincaré polynomial part of the question.

Credit: @yhay81
-/

namespace OMA.S_mo_245695

/-- The maximal ideal of `k[x_1, ..., x_n]` vanishing at `a : Fin n → k`. -/
noncomputable def maxIdeal (n : ℕ) (k : Type*) [Field k] (a : Fin n → k) :
    Ideal (MvPolynomial (Fin n) k) :=
  RingHom.ker (MvPolynomial.aeval a).toRingHom

/-- `m^2` viewed as a `k`-submodule of `m`. -/
noncomputable def mSqInM (n : ℕ) (k : Type*) [Field k] (a : Fin n → k) :
    Submodule k ((maxIdeal n k a).restrictScalars k) :=
  Submodule.comap ((maxIdeal n k a).restrictScalars k).subtype
    (((maxIdeal n k a) ^ 2).restrictScalars k)

/-- `m^3` viewed as a `k`-submodule of `m^2`. -/
noncomputable def mCubeInMSq (n : ℕ) (k : Type*) [Field k] (a : Fin n → k) :
    Submodule k (((maxIdeal n k a) ^ 2).restrictScalars k) :=
  Submodule.comap (((maxIdeal n k a) ^ 2).restrictScalars k).subtype
    (((maxIdeal n k a) ^ 3).restrictScalars k)

/-- The Zariski cotangent space `m / m^2` at `a`. -/
abbrev Cot (n : ℕ) (k : Type*) [Field k] (a : Fin n → k) : Type _ :=
  (maxIdeal n k a).restrictScalars k ⧸ mSqInM n k a

/-- The Zariski tangent space `Hom_k(m / m^2, k)` at `a`. -/
abbrev Tan (n : ℕ) (k : Type*) [Field k] (a : Fin n → k) : Type _ :=
  Cot n k a →ₗ[k] k

/-- The quotient `m^2 / m^3` at `a`. -/
abbrev JetKernel (n : ℕ) (k : Type*) [Field k] (a : Fin n → k) : Type _ :=
  ((maxIdeal n k a) ^ 2).restrictScalars k ⧸ mCubeInMSq n k a

/-- Second-order jet space `A / m^3` as a `k`-vector space. -/
abbrev J2 (n : ℕ) (k : Type*) [Field k] (a : Fin n → k) : Type _ :=
  MvPolynomial (Fin n) k ⧸ ((maxIdeal n k a) ^ 3).restrictScalars k

/-- First-order jet space `A / m^2` as a `k`-vector space. -/
abbrev J1 (n : ℕ) (k : Type*) [Field k] (a : Fin n → k) : Type _ :=
  MvPolynomial (Fin n) k ⧸ ((maxIdeal n k a) ^ 2).restrictScalars k

/-- Canonical inclusion `m^2 / m^3 → A / m^3`. -/
noncomputable def jetIncl (n : ℕ) (k : Type*) [Field k] (a : Fin n → k) :
    JetKernel n k a →ₗ[k] J2 n k a :=
  Submodule.mapQ (mCubeInMSq n k a) (((maxIdeal n k a) ^ 3).restrictScalars k)
    (((maxIdeal n k a) ^ 2).restrictScalars k).subtype
    (fun _ hx => hx)

/-- Canonical projection `A / m^3 → A / m^2`. -/
noncomputable def jetProj (n : ℕ) (k : Type*) [Field k] (a : Fin n → k) :
    J2 n k a →ₗ[k] J1 n k a :=
  Submodule.mapQ (((maxIdeal n k a) ^ 3).restrictScalars k)
    (((maxIdeal n k a) ^ 2).restrictScalars k)
    LinearMap.id
    (fun _ hx => Ideal.pow_le_pow_right (by norm_num : (2 : ℕ) ≤ 3) hx)

/-- Quotient class of an element of `m` in the cotangent space `m / m^2`. -/
noncomputable def cotMk (n : ℕ) (k : Type*) [Field k] (a : Fin n → k)
    (g : MvPolynomial (Fin n) k) (hg : g ∈ maxIdeal n k a) : Cot n k a :=
  Submodule.Quotient.mk (p := mSqInM n k a) ⟨g, hg⟩

/-- Quotient class of an element of `m^2` in `m^2 / m^3`. -/
noncomputable def jetKerMk (n : ℕ) (k : Type*) [Field k] (a : Fin n → k)
    (f : MvPolynomial (Fin n) k) (hf : f ∈ (maxIdeal n k a) ^ 2) : JetKernel n k a :=
  Submodule.Quotient.mk (p := mCubeInMSq n k a) ⟨f, hf⟩

/-- A `k`-algebra automorphism fixing `a` preserves powers of the maximal ideal `m`. -/
def mapMaxIdealPow (n : ℕ) (k : Type*) [Field k] (a : Fin n → k)
    (φ : MvPolynomial (Fin n) k ≃ₐ[k] MvPolynomial (Fin n) k)
    (hφ : (MvPolynomial.aeval a).comp φ.toAlgHom = MvPolynomial.aeval a)
    (r : ℕ) {f : MvPolynomial (Fin n) k} (hf : f ∈ (maxIdeal n k a) ^ r) :
    φ f ∈ (maxIdeal n k a) ^ r := by
  have hmap : ∀ g, g ∈ maxIdeal n k a → φ g ∈ maxIdeal n k a := fun g hg => by
    change MvPolynomial.aeval a (φ g) = 0
    have h := congrArg (fun ψ : MvPolynomial (Fin n) k →ₐ[k] k => ψ g) hφ
    exact h.trans hg
  induction r generalizing f with
  | zero => simp
  | succ r ih =>
    rw [pow_succ] at hf ⊢
    refine Submodule.mul_induction_on hf (fun x hx y hy => ?_) (fun x y hx hy => ?_)
    · rw [map_mul]
      exact Ideal.mul_mem_mul (ih hx) (hmap y hy)
    · rw [map_add]
      exact Ideal.add_mem _ hx hy

/-- Induced `k`-linear map on the cotangent space `m / m^2` for an automorphism fixing `a`. -/
noncomputable def cotangentMap (n : ℕ) (k : Type*) [Field k] (a : Fin n → k)
    (φ : MvPolynomial (Fin n) k ≃ₐ[k] MvPolynomial (Fin n) k)
    (hφ : (MvPolynomial.aeval a).comp φ.toAlgHom = MvPolynomial.aeval a) :
    Cot n k a →ₗ[k] Cot n k a :=
  Submodule.mapQ (mSqInM n k a) (mSqInM n k a)
    (LinearMap.codRestrict ((maxIdeal n k a).restrictScalars k)
      (φ.toLinearMap.comp ((maxIdeal n k a).restrictScalars k).subtype)
      (fun x => by
        have hx1 : x.1 ∈ (maxIdeal n k a) ^ 1 := by rw [pow_one]; exact x.2
        have h := mapMaxIdealPow n k a φ hφ 1 hx1
        rw [pow_one] at h
        exact h))
    (fun _ hx => mapMaxIdealPow n k a φ hφ 2 hx)

/-- Statement of the algebraic Hessian construction and second-order jet exact sequence
(mo-245695 comment [0]). -/
theorem main :
    ∀ {k : Type*} [Field k] (_ : (2 : k) ≠ 0) (n : ℕ) (a : Fin n → k),
      (Function.Injective (jetIncl n k a) ∧
        Function.Surjective (jetProj n k a) ∧
        LinearMap.ker (jetProj n k a) = LinearMap.range (jetIncl n k a)) ∧
      (∀ f : MvPolynomial (Fin n) k,
        f ∈ (maxIdeal n k a) ^ 2 ↔
          MvPolynomial.eval a f = 0 ∧
          ∀ i : Fin n, MvPolynomial.eval a (MvPolynomial.pderiv i f) = 0) ∧
      ∃! H : JetKernel n k a →ₗ[k] LinearMap.BilinForm k (Tan n k a),
        (∀ x : JetKernel n k a, (H x).IsSymm) ∧
        (∀ (g h : MvPolynomial (Fin n) k) (hg : g ∈ maxIdeal n k a) (hh : h ∈ maxIdeal n k a)
          (v w : Tan n k a),
          H (jetKerMk n k a (g * h) (by rw [sq]; exact Ideal.mul_mem_mul hg hh)) v w =
            v (cotMk n k a g hg) * w (cotMk n k a h hh) +
            v (cotMk n k a h hh) * w (cotMk n k a g hg)) ∧
        Function.Injective H ∧
        (∀ B : LinearMap.BilinForm k (Tan n k a), B.IsSymm → ∃ x : JetKernel n k a, H x = B) ∧
        (∀ (f : MvPolynomial (Fin n) k) (hf : f ∈ (maxIdeal n k a) ^ 2) (v w : Tan n k a),
          H (jetKerMk n k a f hf) v w =
            ∑ i : Fin n, ∑ j : Fin n,
              MvPolynomial.eval a (MvPolynomial.pderiv i (MvPolynomial.pderiv j f)) *
                v (cotMk n k a (MvPolynomial.X i - MvPolynomial.C (a i)) (by simp [maxIdeal])) *
                w (cotMk n k a (MvPolynomial.X j - MvPolynomial.C (a j)) (by simp [maxIdeal]))) ∧
        (∀ (φ : MvPolynomial (Fin n) k ≃ₐ[k] MvPolynomial (Fin n) k)
          (hφ : (MvPolynomial.aeval a).comp φ.toAlgHom = MvPolynomial.aeval a)
          (f : MvPolynomial (Fin n) k) (hf : f ∈ (maxIdeal n k a) ^ 2)
          (v w : Tan n k a),
          H (jetKerMk n k a (φ f) (mapMaxIdealPow n k a φ hφ 2 hf)) v w =
            H (jetKerMk n k a f hf)
              (v.comp (cotangentMap n k a φ hφ))
              (w.comp (cotangentMap n k a φ hφ))) := by
  sorry

end OMA.S_mo_245695
