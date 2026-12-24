import Mathlib

/-!
# Anisotropic semisimple groups with no real compact factor

Source: https://mathoverflow.net/questions/464648

Let $F$ be a number field, and let $G$ be a semi-simple, connected, anisotropic algebraic group
over $F$ which is $F$-simple (or $F$-almost-simple, up to isogeny). Suppose further that $G(F_v)$
is non-compact for each archimedean place $v$ of $F$. Must $G$ be (up to $F$-isogeny) either of
exceptional type ($G_2, F_4, E_6, E_7, E_8$), of type $D_4$, or the norm $1$ group of a division
algebra?

Formalization notes:
* Every connected semisimple algebraic group over a field $F$ of characteristic $0$ is affine and
  admits a faithful Zariski-closed embedding $G \hookrightarrow \mathrm{SL}_{n,F}$. We represent
  $G$ as a closed affine subgroup scheme of $\mathrm{SL}_{n,F}$ cut out by an ideal
  $I \subseteq F[X_{ij}]_{1 \le i,j \le n}$ containing $\det(X) - 1$, whose functor of points
  $R \mapsto G(R) \subseteq M_n(R)$ is closed under the identity, matrix multiplication, and
  inversion (given by the adjugate matrix since $\det = 1$).
* Over a field $F$ of characteristic $0$ (Cartier's theorem): $G$ is smooth and connected iff
  $G_{\bar F}$ is integral, i.e., $I \cdot \bar F[X_{ij}]$ is prime; its $K$-Lie algebra
  $\mathrm{Lie}(G_K) = \{X \in M_n(K) : I_n + \varepsilon X \in G(K[\varepsilon])\}$ is
  non-abelian and $F$-simple at $K = F$ iff $G$ is semisimple and $F$-almost-simple; and $G$ is
  $F$-anisotropic iff every $F$-algebraic group homomorphism $\mathbb{G}_{m,F} \to G$ is trivial.
* Since the question is agnostic to $F$-isogenies and two connected semisimple $F$-groups in
  characteristic $0$ are $F$-isogenous iff their $F$-Lie algebras are isomorphic, the conclusion
  asks whether $G$ has geometric Lie algebra isomorphic to a finite product $\mathfrak{g}_0^d$
  ($d \ge 1$, accommodating Weil restrictions $R_{F'/F}$) with $\mathfrak{g}_0$ exceptional
  ($G_2, F_4, E_6, E_7, E_8$) or $\mathfrak{so}_8$ (type $D_4$), or has $F$-Lie algebra
  isomorphic to $[D, D] = \mathrm{Lie}(R_{Z(D)/F}\mathrm{SL}_1(D))$ for a finite-dimensional
  division algebra $D$ over $F$.
-/

namespace OMA.S_mo_464648

open scoped DirectSum

local instance (priority := 900) {A : Type} [Ring A] : LieRing A := LieRing.ofAssociativeRing
local instance (priority := 900) {R A : Type} [CommRing R] [Ring A] [Algebra R A] :
    LieAlgebra R A := LieAlgebra.ofAssociativeAlgebra

/-- A Zariski-closed linear algebraic subgroup scheme of $\mathrm{SL}_{n,F}$. -/
structure LinearAlgGroup (F : Type) [Field F] (n : ℕ) where
  ideal : Ideal (MvPolynomial (Fin n × Fin n) F)
  det_sub_one_mem :
    Matrix.det (Matrix.of fun i j : Fin n => MvPolynomial.X (i, j)) - 1 ∈ ideal
  one_mem :
    ∀ (R : Type) [CommRing R] [Algebra F R],
      ∀ p ∈ ideal,
        MvPolynomial.aeval
          (fun ij : Fin n × Fin n => (1 : Matrix (Fin n) (Fin n) R) ij.1 ij.2) p = 0
  mul_mem :
    ∀ (R : Type) [CommRing R] [Algebra F R] {A B : Matrix (Fin n) (Fin n) R},
      (∀ p ∈ ideal, MvPolynomial.aeval (fun ij : Fin n × Fin n => A ij.1 ij.2) p = 0) →
      (∀ p ∈ ideal, MvPolynomial.aeval (fun ij : Fin n × Fin n => B ij.1 ij.2) p = 0) →
      ∀ p ∈ ideal, MvPolynomial.aeval (fun ij : Fin n × Fin n => (A * B) ij.1 ij.2) p = 0
  adjugate_mem :
    ∀ (R : Type) [CommRing R] [Algebra F R] {A : Matrix (Fin n) (Fin n) R},
      (∀ p ∈ ideal, MvPolynomial.aeval (fun ij : Fin n × Fin n => A ij.1 ij.2) p = 0) →
      ∀ p ∈ ideal,
        MvPolynomial.aeval (fun ij : Fin n × Fin n => A.adjugate ij.1 ij.2) p = 0

/-- The $R$-points $G(R) \subseteq M_n(R)$ of $G$ for a commutative $F$-algebra $R$. -/
def LinearAlgGroup.points {F : Type} [Field F] {n : ℕ} (G : LinearAlgGroup F n)
    (R : Type) [CommRing R] [Algebra F R] : Set (Matrix (Fin n) (Fin n) R) :=
  {A | ∀ p ∈ G.ideal, MvPolynomial.aeval (fun ij : Fin n × Fin n => A ij.1 ij.2) p = 0}

/-- Geometric connectedness of $G$: the base-changed defining ideal in $\bar F[X_{ij}]$ is
prime (so $G_{\bar F}$ is integral). -/
def LinearAlgGroup.IsConnected {F : Type} [Field F] {n : ℕ} (G : LinearAlgGroup F n) : Prop :=
  (Ideal.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F))) G.ideal).IsPrime

/-- The $K$-Lie algebra $\mathrm{Lie}(G_K) \subseteq \mathfrak{gl}_n(K)$, cut out by dual-number
points $I_n + \varepsilon X \in G(K[\varepsilon])$. -/
noncomputable def LinearAlgGroup.lieAlgebra {F : Type} [Field F] {n : ℕ}
    (G : LinearAlgGroup F n) (K : Type) [CommRing K] [Algebra F K] :
    LieSubalgebra K (Matrix (Fin n) (Fin n) K) :=
  LieSubalgebra.lieSpan K (Matrix (Fin n) (Fin n) K)
    {X | 1 + X.map (TrivSqZeroExt.inrHom K K) ∈ G.points (DualNumber K)}

/-- In characteristic $0$, a connected linear algebraic group $G$ over $F$ is semisimple and
$F$-almost-simple iff its $F$-Lie algebra $\mathrm{Lie}(G)$ is non-abelian and $F$-simple. -/
def LinearAlgGroup.IsSemisimpleAlmostSimple {F : Type} [Field F] {n : ℕ}
    (G : LinearAlgGroup F n) : Prop :=
  ¬ IsLieAbelian (G.lieAlgebra F) ∧ LieAlgebra.IsSimple F (G.lieAlgebra F)

/-- Evaluation of a Laurent polynomial in $F[T, T^{-1}]$ at a unit $u \in R^\times$. -/
noncomputable def evalLaurent {F R : Type} [CommRing F] [CommRing R] [Algebra F R]
    (u : Rˣ) : LaurentPolynomial F →ₐ[F] R :=
  AddMonoidAlgebra.liftNCAlgHom (Algebra.ofId F R)
    ((Units.coeHom R).comp (zpowersHom Rˣ u)) fun _ _ => Commute.all _ _

/-- An $F$-cocharacter $\lambda : \mathbb{G}_{m,F} \to G$, represented by its universal matrix
$M \in G(F[T, T^{-1}])$ satisfying $M(st) = M(s) M(t)$ on units of every commutative
$F$-algebra $R$. -/
def LinearAlgGroup.IsCocharacter {F : Type} [Field F] {n : ℕ} (G : LinearAlgGroup F n)
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)) : Prop :=
  M ∈ G.points (LaurentPolynomial F) ∧
    ∀ (R : Type) [CommRing R] [Algebra F R] (s t : Rˣ),
      M.map (evalLaurent (s * t)) = M.map (evalLaurent s) * M.map (evalLaurent t)

/-- $F$-anisotropy of $G$: every $F$-group homomorphism $\mathbb{G}_{m,F} \to G$ is trivial. -/
def LinearAlgGroup.IsAnisotropic {F : Type} [Field F] {n : ℕ} (G : LinearAlgGroup F n) : Prop :=
  ∀ M : Matrix (Fin n) (Fin n) (LaurentPolynomial F), G.IsCocharacter M → M = 1

/-- Non-compactness of $G(F_v)$ (in the archimedean topology induced from $M_n(F_v)$) at every
infinite place $v$ of a number field $F$. -/
def LinearAlgGroup.NonCompactAtInfinitePlaces {F : Type} [Field F] [NumberField F] {n : ℕ}
    (G : LinearAlgGroup F n) : Prop :=
  ∀ v : NumberField.InfinitePlace F, ¬ IsCompact (G.points v.Completion)

/-- $G$ is of exceptional Killing-Cartan type ($G_2, F_4, E_6, E_7$, or $E_8$, including Weil
restrictions across finite extensions of $F$). -/
def LinearAlgGroup.IsExceptionalType {F : Type} [Field F] {n : ℕ}
    (G : LinearAlgGroup F n) : Prop :=
  let K := AlgebraicClosure F
  ∃ d : ℕ, 0 < d ∧
    (Nonempty (G.lieAlgebra K ≃ₗ⁅K⁆ (⨁ _ : Fin d, Matrix.ToLieAlgebra K CartanMatrix.G₂)) ∨
     Nonempty (G.lieAlgebra K ≃ₗ⁅K⁆ (⨁ _ : Fin d, Matrix.ToLieAlgebra K CartanMatrix.F₄)) ∨
     Nonempty (G.lieAlgebra K ≃ₗ⁅K⁆ (⨁ _ : Fin d, Matrix.ToLieAlgebra K CartanMatrix.E₆)) ∨
     Nonempty (G.lieAlgebra K ≃ₗ⁅K⁆ (⨁ _ : Fin d, Matrix.ToLieAlgebra K CartanMatrix.E₇)) ∨
     Nonempty (G.lieAlgebra K ≃ₗ⁅K⁆ (⨁ _ : Fin d, Matrix.ToLieAlgebra K CartanMatrix.E₈)))

/-- $G$ is of Killing-Cartan type $D_4$ (geometric simple factor $\mathfrak{so}_8$, including
triality forms and Weil restrictions across finite extensions of $F$). -/
def LinearAlgGroup.IsTypeD4 {F : Type} [Field F] {n : ℕ} (G : LinearAlgGroup F n) : Prop :=
  let K := AlgebraicClosure F
  ∃ d : ℕ, 0 < d ∧
    Nonempty (G.lieAlgebra K ≃ₗ⁅K⁆ (⨁ _ : Fin d, LieAlgebra.Orthogonal.so (Fin 8) K))

/-- $G$ is $F$-isogenous to the reduced-norm-$1$ group $\mathrm{SL}_1(D)$ (or its Weil restriction
$R_{Z(D)/F}\mathrm{SL}_1(D)$) of a finite-dimensional division algebra $D$ over $F$. -/
def LinearAlgGroup.IsNormOneDivisionAlgebra {F : Type} [Field F] {n : ℕ}
    (G : LinearAlgGroup F n) : Prop :=
  ∃ (D : Type) (_ : DivisionRing D) (_ : Algebra F D),
    letI : DivisionRing D := ‹_›
    letI : Algebra F D := ‹_›
    FiniteDimensional F D ∧
      Nonempty (G.lieAlgebra F ≃ₗ⁅F⁆ LieAlgebra.derivedSeries F D 1)

/-- Question: must every connected, semisimple, $F$-anisotropic, $F$-almost-simple algebraic group
$G$ over a number field $F$ with $G(F_v)$ non-compact at all archimedean places $v$ be (up to
$F$-isogeny) of exceptional type, of type $D_4$, or the norm-$1$ group of a division algebra? -/
theorem main :
    ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (G : LinearAlgGroup F n),
      G.IsConnected →
      G.IsSemisimpleAlmostSimple →
      G.IsAnisotropic →
      G.NonCompactAtInfinitePlaces →
      G.IsExceptionalType ∨ G.IsTypeD4 ∨ G.IsNormOneDivisionAlgebra := by
  sorry

end OMA.S_mo_464648
