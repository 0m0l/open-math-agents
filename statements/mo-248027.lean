import Mathlib

/-!
# Formalism behind local characterizations of formal smoothness, unramifiedness, and etaleness

Source: https://mathoverflow.net/questions/248027
Question body (tangent-bundle pullback characterization `TM -> TN x_N M` for formally
unramified, smooth, and etale morphisms, and failure of pointwise tangent bijectivity
without smoothness/reducedness) and comment [3] (counterexample to the claimed general
identity `T_x M ~= T_{f(x)} N x_N M`).

Conventions mapped to Mathlib:
- A morphism `f : Spec B -> Spec A` of affine schemes over a commutative ring `k` is
  represented by a scalar tower `k -> A -> B` of commutative rings.
- Infinitesimal tangent vectors over `R` valued in an `R`-module `M` are modeled by the
  split square-zero extension `TrivSqZeroExt R M`, with base-point projection
  `TrivSqZeroExt.fstHom k R M`. Setting `M = R` recovers the dual numbers `DualNumber R`.
- The map `TM -> TN x_N M` sends `g : B ->ₐ[k] TrivSqZeroExt R M` to
  `(g.comp (IsScalarTower.toAlgHom k A B), (TrivSqZeroExt.fstHom k R M).comp g)`.
- We state:
  (1) `Algebra.FormallyUnramified A B` iff `TM -> TN x_N M` is injective for all `(R, M)`.
  (2) `Algebra.FormallySmooth A B` implies `TM -> TN x_N M` is surjective for all `(R, M)`
      (and in particular on dual numbers `DualNumber R`).
  (3) `Algebra.FormallyEtale A B` implies `TM -> TN x_N M` is bijective for all `(R, M)`
      (and in particular on dual numbers `DualNumber R`), and is equivalent to being both
      formally unramified and formally smooth.
  (4) For every field `k`, the fiber identity `T_x M ~= T_{f(x)} N x_N M` fails for
      `k ->ₐ[k] Polynomial k` at `x = (eval 0)` (comment [3]).
  (5) For the closed immersion `Q[X]/(X^2) -> Spec Q[X]/(X^3)` given by any `Q`-algebra
      map `phi` sending `X` to `X`, `phi` exists, is formally unramified, and induces a
      bijection on `DualNumber Q`-tangent spaces at every `Q`-point, yet is neither formally
      smooth nor formally etale and fails to be surjective on `DualNumber (Q[X]/(X^2))`-points.

Not formalized: the tangent-cone criterion for general singular varieties over algebraically
closed fields mentioned as background in the question body, and the strictly henselian
inverse function theorem remark in comment [2].

Credit: @yhay81
-/

namespace OMA.S_mo_248027

theorem main :
    (∀ (k A B : Type) [CommRing k] [CommRing A] [CommRing B]
        [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B],
      (Algebra.FormallyUnramified A B ↔
        ∀ (R M : Type) [CommRing R] [Algebra k R]
          [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
          [Module k M] [IsScalarTower k R M],
          Function.Injective
            (fun g : B →ₐ[k] TrivSqZeroExt R M =>
              (g.comp (IsScalarTower.toAlgHom k A B),
               (TrivSqZeroExt.fstHom k R M).comp g))) ∧
      (Algebra.FormallySmooth A B →
        ∀ (R M : Type) [CommRing R] [Algebra k R]
          [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
          [Module k M] [IsScalarTower k R M],
          Function.Surjective
            (fun g : B →ₐ[k] TrivSqZeroExt R M =>
              (⟨(g.comp (IsScalarTower.toAlgHom k A B),
                 (TrivSqZeroExt.fstHom k R M).comp g), rfl⟩ :
                {p : (A →ₐ[k] TrivSqZeroExt R M) × (B →ₐ[k] R) //
                  (TrivSqZeroExt.fstHom k R M).comp p.1 =
                    p.2.comp (IsScalarTower.toAlgHom k A B)}))) ∧
      (Algebra.FormallyEtale A B →
        ∀ (R M : Type) [CommRing R] [Algebra k R]
          [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
          [Module k M] [IsScalarTower k R M],
          Function.Bijective
            (fun g : B →ₐ[k] TrivSqZeroExt R M =>
              (⟨(g.comp (IsScalarTower.toAlgHom k A B),
                 (TrivSqZeroExt.fstHom k R M).comp g), rfl⟩ :
                {p : (A →ₐ[k] TrivSqZeroExt R M) × (B →ₐ[k] R) //
                  (TrivSqZeroExt.fstHom k R M).comp p.1 =
                    p.2.comp (IsScalarTower.toAlgHom k A B)})))) ∧
    (∀ (k : Type) [Field k],
      let x : Polynomial k →ₐ[k] k := Polynomial.aeval 0
      IsEmpty
        ({g : Polynomial k →ₐ[k] DualNumber k //
            (TrivSqZeroExt.fstHom k k k).comp g = x} ≃
         {h : k →ₐ[k] DualNumber k //
            (TrivSqZeroExt.fstHom k k k).comp h = x.comp (Algebra.ofId k (Polynomial k))})) ∧
    (∃ φ : (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 3}) →ₐ[ℚ]
           (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}),
      φ (Ideal.Quotient.mk _ Polynomial.X) = Ideal.Quotient.mk _ Polynomial.X ∧
      ∀ (x : (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}) →ₐ[ℚ] ℚ),
        Function.Bijective
          (fun g : {g : (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}) →ₐ[ℚ]
                          DualNumber ℚ //
                      (TrivSqZeroExt.fstHom ℚ ℚ ℚ).comp g = x} =>
            (⟨g.val.comp φ, by
                ext a
                exact congrArg (fun f => f (φ a)) g.property⟩ :
              {h : (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 3}) →ₐ[ℚ]
                      DualNumber ℚ //
                  (TrivSqZeroExt.fstHom ℚ ℚ ℚ).comp h = x.comp φ})) ∧
      (letI : Algebra (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 3})
                      (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}) :=
         φ.toRingHom.toAlgebra
       Algebra.FormallyUnramified
         (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 3})
         (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}) ∧
       ¬ Algebra.FormallySmooth
         (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 3})
         (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}) ∧
       ¬ Algebra.FormallyEtale
         (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 3})
         (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2})) ∧
      ¬ Function.Surjective
          (fun g : (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}) →ₐ[ℚ]
                     DualNumber (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}) =>
            (⟨(g.comp φ, (TrivSqZeroExt.fstHom ℚ _ _).comp g), rfl⟩ :
              {p : ((Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 3}) →ₐ[ℚ]
                      DualNumber (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2})) ×
                   ((Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}) →ₐ[ℚ]
                      (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2})) //
                (TrivSqZeroExt.fstHom ℚ _ _).comp p.1 = p.2.comp φ}))) := by sorry

end OMA.S_mo_248027
