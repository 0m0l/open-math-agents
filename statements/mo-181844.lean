import Mathlib

/-!
# Nilpotency of the kernel of the rank map on K_0 (Gabber's Lemma K(i))

Source: https://mathoverflow.net/questions/181844 (answer by anonymous/community user,
score 2, citing Tabuada and van den Bergh, "Noncommutative motives of Azumaya algebras",
Theorem 2.3, generalizing part (i) of Gabber's "Lemma K").

The answer cites the theorem that for a quasi-compact quasi-separated scheme `X`,
the kernel of the rank morphism `K_0(X) → ℤ` (more generally `H^0(X, ℤ)` when `X`
is not connected) is nilpotent (every element in the kernel is nilpotent).

This file formalizes the affine case (`X = Spec R` for an arbitrary commutative ring
`R : Type u`, with no Noetherian, regularity, or connectedness hypotheses), representing
finitely generated projective `R`-modules as idempotent square matrices `IdempProj R`:
1. `ProjEquiv P Q` holds iff `LinearMap.range P.mat.mulVecLin ≃ₗ[R] LinearMap.range Q.mat.mulVecLin`,
   and every finitely generated projective `R`-module `M : Type u` is isomorphic to
   `LinearMap.range P.mat.mulVecLin` for some `P : IdempProj R`.
2. `K0 R` is the Grothendieck commutative ring of `IdempProj R` (pairs `(P, Q)` modulo
   stable isomorphism, with addition given by block-diagonal direct sum and
   multiplication given by Kronecker tensor product).
3. For every prime `p : PrimeSpectrum R`, `rankHom R p : K0 R →+* ℤ` sends `[P] - [Q]`
   to `dim_{κ(p)}(im P_{κ(p)}) - dim_{κ(p)}(im Q_{κ(p)})` over the residue field
   `κ(p) = p.asIdeal.ResidueField`.
4. Main theorem (Tabuada–van den Bergh Theorem 2.3 / Gabber's Lemma K(i) for affine
   schemes): for every `x : K0 R`,
   `IsNilpotent x ↔ ∀ p : PrimeSpectrum R, rankHom R p x = 0`,
   and when `Spec R` is connected (and nonempty), `rankHom` is independent of `p`,
   so `x ∈ ker(rankHom R p)` implies `IsNilpotent x`.

Not formalized: general non-affine quasi-compact quasi-separated schemes, the
Bass–Serre splitting/cancellation theorems asked about in the question body, or
Weibel's counterexample on projective schemes.

Credit: @yhay81
-/

namespace OMA.S_mo_181844

universe u

open scoped Matrix

/-- A finitely generated projective `R`-module presented as an idempotent square matrix
over `R`. -/
structure IdempProj (R : Type u) [CommRing R] : Type u where
  n : ℕ
  mat : Matrix (Fin n) (Fin n) R
  idem : mat * mat = mat

namespace IdempProj

variable {R : Type u} [CommRing R]

/-- Direct sum via block diagonal matrices, reindexed from `Fin n ⊕ Fin m` to `Fin (n + m)`. -/
def add (P Q : IdempProj R) : IdempProj R where
  n := P.n + Q.n
  mat := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks P.mat 0 0 Q.mat)
  idem := by
    rw [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    simp [Matrix.fromBlocks_multiply, P.idem, Q.idem]

/-- Tensor product via Kronecker product, reindexed from `Fin n × Fin m` to `Fin (n * m)`. -/
def mul (P Q : IdempProj R) : IdempProj R where
  n := P.n * Q.n
  mat := Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kronecker P.mat Q.mat)
  idem := by
    rw [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    dsimp only [Matrix.kronecker]
    rw [← Matrix.mul_kronecker_mul, P.idem, Q.idem]

/-- The zero projective module `(0, 0)`. -/
def zero : IdempProj R where
  n := 0
  mat := 0
  idem := by ext i; exact Fin.elim0 i

/-- The rank-one free module `(1, 1)`. -/
def one : IdempProj R where
  n := 1
  mat := 1
  idem := by simp

/-- Explicit matrix isomorphism between the images of two idempotent matrices. -/
def Equiv (P Q : IdempProj R) : Prop :=
  ∃ (U : Matrix (Fin Q.n) (Fin P.n) R) (V : Matrix (Fin P.n) (Fin Q.n) R),
    Q.mat * U = U ∧ U * P.mat = U ∧ P.mat * V = V ∧ V * Q.mat = V ∧
    V * U = P.mat ∧ U * V = Q.mat

end IdempProj

/-- Stable equivalence on pairs `(P, Q)` representing formal differences `[P] - [Q]`. -/
def k0Rel (R : Type u) [CommRing R] (a b : IdempProj R × IdempProj R) : Prop :=
  ∃ S : IdempProj R,
    IdempProj.Equiv (IdempProj.add (IdempProj.add a.1 b.2) S)
      (IdempProj.add (IdempProj.add b.1 a.2) S)

/-- Grothendieck ring `K_0(R)` constructed from idempotent matrices over `R`. -/
def K0 (R : Type u) [CommRing R] : Type u :=
  Quot (k0Rel R)

/-- Class `[P] - [Q]` in `K0 R`. -/
def mkK0 {R : Type u} [CommRing R] (P Q : IdempProj R) : K0 R :=
  Quot.mk (k0Rel R) (P, Q)

/-- Rank of an idempotent matrix over the residue field `κ(p)` at `p : PrimeSpectrum R`. -/
noncomputable def rankAt {R : Type u} [CommRing R] (p : PrimeSpectrum R) (P : IdempProj R) : ℕ :=
  Module.finrank p.asIdeal.ResidueField
    (LinearMap.range (P.mat.map (algebraMap R p.asIdeal.ResidueField)).mulVecLin)

/-- Signed rank of a pair `(P, Q)` at `p : PrimeSpectrum R`. -/
noncomputable def rankPair {R : Type u} [CommRing R] (p : PrimeSpectrum R)
    (a : IdempProj R × IdempProj R) : ℤ :=
  (rankAt p a.1 : ℤ) - (rankAt p a.2 : ℤ)

/-- Multiplication on `K0 R` is induced by `(P₁, Q₁) * (P₂, Q₂) = (P₁⊗P₂ ⊕ Q₁⊗Q₂, P₁⊗Q₂ ⊕ Q₁⊗P₂)`. -/
def k0MulPair {R : Type u} [CommRing R]
    (a b : IdempProj R × IdempProj R) : IdempProj R × IdempProj R :=
  (IdempProj.add (IdempProj.mul a.1 b.1) (IdempProj.mul a.2 b.2),
   IdempProj.add (IdempProj.mul a.1 b.2) (IdempProj.mul a.2 b.1))

/-- Full statement of affine Gabber Lemma K(i) (Tabuada–van den Bergh Theorem 2.3):
the Grothendieck ring structure on `K0 R`, equivalence of `IdempProj.Equiv` with module
isomorphism, universality for all finitely generated projective `R`-modules, the ring
homomorphism `rankHom R p : K0 R →+* ℤ`, the exact equality
`IsNilpotent x ↔ ∀ p : PrimeSpectrum R, rankHom R p x = 0`, and the connected-spectrum
rank constancy corollary. -/
def MainClaim : Prop :=
  ∀ (R : Type u) [CommRing R],
    (∀ P Q : IdempProj R,
      IdempProj.Equiv P Q ↔
        Nonempty (LinearMap.range P.mat.mulVecLin ≃ₗ[R] LinearMap.range Q.mat.mulVecLin)) ∧
    (∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M],
      ∃ P : IdempProj R, Nonempty (M ≃ₗ[R] LinearMap.range P.mat.mulVecLin)) ∧
    ∃ (_inst : CommRing (K0 R)) (rankHom : PrimeSpectrum R → (K0 R →+* ℤ)),
      (∀ P Q P' Q' : IdempProj R,
        mkK0 P Q + mkK0 P' Q' = mkK0 (IdempProj.add P P') (IdempProj.add Q Q')) ∧
      (∀ P Q P' Q' : IdempProj R,
        mkK0 P Q * mkK0 P' Q' =
          mkK0 (k0MulPair (P, Q) (P', Q')).1 (k0MulPair (P, Q) (P', Q')).2) ∧
      (∀ P Q : IdempProj R, -(mkK0 P Q) = mkK0 Q P) ∧
      (mkK0 (IdempProj.zero : IdempProj R) IdempProj.zero = 0) ∧
      (mkK0 (IdempProj.one : IdempProj R) IdempProj.zero = 1) ∧
      (∀ (p : PrimeSpectrum R) (P Q : IdempProj R),
        rankHom p (mkK0 P Q) = (rankAt p P : ℤ) - (rankAt p Q : ℤ)) ∧
      (∀ x : K0 R, IsNilpotent x ↔ ∀ p : PrimeSpectrum R, rankHom p x = 0) ∧
      (ConnectedSpace (PrimeSpectrum R) →
        ∀ (p₀ : PrimeSpectrum R) (x : K0 R), rankHom p₀ x = 0 → IsNilpotent x)

theorem main : MainClaim := by sorry

end OMA.S_mo_181844
