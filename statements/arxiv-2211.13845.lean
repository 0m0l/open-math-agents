import Mathlib

/-!
# Commuting-Matrix Presentation of the Hilbert Scheme of Points (`V(R, n)^{st} / GL_n`)

Source: https://arxiv.org/abs/2211.13845
Nachiketa Adhikari, *Derived quot schemes* (Section 4, Example `eg:quotn` and the following
Proposition).

What is stated:
Over an arbitrary field `k` and integers `m, r, n : ℕ` with defining polynomials
`f : Fin r → MvPolynomial (Fin m) k`, put `I = Ideal.span (Set.range f)` and
`R = MvPolynomial (Fin m) k ⧸ I`. Let `V(R, n)` be the set of pairs `(φ, v)` with
`φ : R →ₐ[k] Matrix (Fin n) (Fin n) k` and `v : Fin n → k`, let `V(R, n)^{st}` be the stable
locus where the `k`-linear evaluation map `evalLin φ v : R →ₗ[k] (Fin n → k)`,
`a ↦ (φ a).mulVec v`, is surjective, and let `GL_n(k) = Matrix.GeneralLinearGroup (Fin n) k`
act by conjugation `act g (φ, v) = (g φ g⁻¹, g v)`. We state:
1. Commuting-matrix presentation: every tuple `X : Fin m → Matrix (Fin n) (Fin n) k` of pairwise
   commuting matrices admits a unique `k`-algebra homomorphism
   `ψ : MvPolynomial (Fin m) k →ₐ[k] Matrix (Fin n) (Fin n) k` with
   `ψ (MvPolynomial.X i) = X i`; moreover `∀ s, ψ (f s) = 0` iff `ψ` factors uniquely through
   `φ : R →ₐ[k] Matrix (Fin n) (Fin n) k` sending `mk (X i) ↦ X i`.
2. Group action and stability: `act` is a left `GL_n(k)`-action preserving `IsStable`.
3. Freeness on `V(R, n)^{st}`: if `IsStable p` and `act g p = p`, then `g = 1`.
4. Hilbert scheme bijection (`Hilb^n(Spec R) ≃ V(R, n)^{st} / GL_n(k)`): for every stable `p`,
   the kernel ideal `stabIdeal p = {a ∈ R | (p.1 a).mulVec p.2 = 0}` has `Module.Finite k (R ⧸ stabIdeal p)`
   and `Module.finrank k (R ⧸ stabIdeal p) = n`; two stable points `p, q` have
   `stabIdeal p = stabIdeal q` iff `∃! g ∈ GL_n(k), act g p = q` (giving both the orbit-relation
   bijection `V(R, n)^{st} × GL_n(k) ≃ {(p, q) ∈ (V(R, n)^{st})² | ∃ g, act g p = q}`, the
   classical shadow of `[V(R, n)^{st} / G] ≃ dQuot^n(X)`, and injectivity on orbits); and every
   ideal `J : Ideal R` with `Module.Finite k (R ⧸ J)` and `Module.finrank k (R ⧸ J) = n` equals
   `stabIdeal p` for some stable `p`.

Not stated:
- Complete-intersection or nonsingularity assumptions (unnecessary for the above algebraic
  bijection; the base field is generalized from `ℂ` to an arbitrary field `k`).
- Zariski openness of `V(R, n)^{st}` and the scheme-theoretic / good-quotient isomorphism
  `Hilb^n(X) ≃ V(R, n)^{st} / G`.
- The derived dg-algebra resolution `cofib R_n`, derived stacks `dQuot_F`, shifted symplectic
  structures, Example `eg:fermat`, and Conjecture `conjecture`.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2211_13845

abbrev QuotAlg (k : Type) [Field k] {m r : ℕ}
    (f : Fin r → MvPolynomial (Fin m) k) : Type :=
  MvPolynomial (Fin m) k ⧸ Ideal.span (Set.range f)

def conjAlgHom {k R : Type} [Field k] [CommRing R] [Algebra k R] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) k)
    (φ : R →ₐ[k] Matrix (Fin n) (Fin n) k) :
    R →ₐ[k] Matrix (Fin n) (Fin n) k where
  toFun a :=
    (g : Matrix (Fin n) (Fin n) k) * φ a *
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k)
  map_one' := by simp
  map_mul' a b := by
    simp only [map_mul, Matrix.mul_assoc]
    congr 2
    rw [← Matrix.mul_assoc ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k),
      show ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k) *
        (g : Matrix (Fin n) (Fin n) k) = 1 from g.inv_mul,
      Matrix.one_mul]
  map_zero' := by simp
  map_add' a b := by simp [mul_add, add_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one,
      show (g : Matrix (Fin n) (Fin n) k) *
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k) = 1 from g.mul_inv,
      ← Algebra.algebraMap_eq_smul_one]

def evalLin {k R : Type} [Field k] [CommRing R] [Algebra k R] {n : ℕ}
    (φ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (v : Fin n → k) :
    R →ₗ[k] (Fin n → k) where
  toFun a := (φ a).mulVec v
  map_add' a b := by simp [Matrix.add_mulVec]
  map_smul' c a := by simp [Matrix.smul_mulVec]

def IsStable {k R : Type} [Field k] [CommRing R] [Algebra k R] {n : ℕ}
    (p : (R →ₐ[k] Matrix (Fin n) (Fin n) k) × (Fin n → k)) : Prop :=
  Function.Surjective (evalLin p.1 p.2)

def act {k R : Type} [Field k] [CommRing R] [Algebra k R] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) k)
    (p : (R →ₐ[k] Matrix (Fin n) (Fin n) k) × (Fin n → k)) :
    (R →ₐ[k] Matrix (Fin n) (Fin n) k) × (Fin n → k) :=
  (conjAlgHom g p.1, (g : Matrix (Fin n) (Fin n) k).mulVec p.2)

def stabIdeal {k R : Type} [Field k] [CommRing R] [Algebra k R] {n : ℕ}
    (p : (R →ₐ[k] Matrix (Fin n) (Fin n) k) × (Fin n → k)) : Ideal R where
  carrier := {a | (p.1 a).mulVec p.2 = 0}
  add_mem' := fun ha hb => by
    change (p.1 _).mulVec p.2 = 0
    rw [map_add, Matrix.add_mulVec, ha, hb, add_zero]
  zero_mem' := by change (p.1 0).mulVec p.2 = 0; simp
  smul_mem' := fun r a ha => by
    change (p.1 (r * a)).mulVec p.2 = 0
    rw [map_mul, ← Matrix.mulVec_mulVec, ha, Matrix.mulVec_zero]

def MainClaim : Prop :=
  ∀ (k : Type) [Field k] (m r n : ℕ) (f : Fin r → MvPolynomial (Fin m) k),
    (∀ (X : Fin m → Matrix (Fin n) (Fin n) k),
      (∀ i j, X i * X j = X j * X i) →
      ∃! ψ : MvPolynomial (Fin m) k →ₐ[k] Matrix (Fin n) (Fin n) k,
        (∀ i, ψ (MvPolynomial.X i) = X i) ∧
        ((∀ s, ψ (f s) = 0) ↔
          ∃! φ : QuotAlg k f →ₐ[k] Matrix (Fin n) (Fin n) k,
            ∀ i, φ (Ideal.Quotient.mk (Ideal.span (Set.range f)) (MvPolynomial.X i)) = X i)) ∧
    (∀ (p : (QuotAlg k f →ₐ[k] Matrix (Fin n) (Fin n) k) × (Fin n → k)),
      act 1 p = p ∧
      ∀ g h : Matrix.GeneralLinearGroup (Fin n) k, act (g * h) p = act g (act h p)) ∧
    (∀ (g : Matrix.GeneralLinearGroup (Fin n) k)
      (p : (QuotAlg k f →ₐ[k] Matrix (Fin n) (Fin n) k) × (Fin n → k)),
      IsStable p → IsStable (act g p)) ∧
    (∀ (g : Matrix.GeneralLinearGroup (Fin n) k)
      (p : (QuotAlg k f →ₐ[k] Matrix (Fin n) (Fin n) k) × (Fin n → k)),
      IsStable p → act g p = p → g = 1) ∧
    (∀ (p : (QuotAlg k f →ₐ[k] Matrix (Fin n) (Fin n) k) × (Fin n → k)),
      IsStable p →
      Module.Finite k (QuotAlg k f ⧸ stabIdeal p) ∧
      Module.finrank k (QuotAlg k f ⧸ stabIdeal p) = n) ∧
    (∀ (p q : (QuotAlg k f →ₐ[k] Matrix (Fin n) (Fin n) k) × (Fin n → k)),
      IsStable p → IsStable q →
      (stabIdeal p = stabIdeal q ↔
        ∃! g : Matrix.GeneralLinearGroup (Fin n) k, act g p = q)) ∧
    (∀ (J : Ideal (QuotAlg k f)),
      Module.Finite k (QuotAlg k f ⧸ J) →
      Module.finrank k (QuotAlg k f ⧸ J) = n →
      ∃ p : (QuotAlg k f →ₐ[k] Matrix (Fin n) (Fin n) k) × (Fin n → k),
        IsStable p ∧ stabIdeal p = J)

theorem main : MainClaim := by sorry

end OMA.S_arxiv_2211_13845
