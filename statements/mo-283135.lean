import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# MathOverflow 283135: Dynkin diagrams and Lie algebras

Source: https://mathoverflow.net/questions/283135

MathOverflow 283135 asks whether the Dynkin-diagram classification of finite-dimensional
simple Lie algebras, affine Kac-Moody algebras, and hyperbolic Kac-Moody algebras extends
further to larger classes of Lie algebras (and Lie superalgebras).

We formalize the Cartan-matrix and Dynkin-diagram classification hierarchy over `ℤ` and `ℚ`
using native Mathlib matrices, permutations, and finite sets:
- **Generalized Cartan matrices** (`IsGCM`) classify Kac-Moody Lie algebras via generalized
  Dynkin diagrams;
- **Borcherds-Cartan matrices** (`IsBorcherdsCartan`) allow non-positive diagonal entries
  (imaginary simple roots) and classify Borcherds (generalized Kac-Moody) Lie algebras;
- **Vinberg-Kac quadratic form characterization and strict trichotomy** (`IsFiniteGCM`,
  `IsAffineGCM`, `IsIndefiniteGCM`) for symmetrizable indecomposable GCMs;
- **Strict extension beyond hyperbolic Kac-Moody algebras**: while finite (`A_n`), affine
  (`A_{n-1}^{(1)}`), and hyperbolic (`n = 2`) types all occur, for every `n ≥ 3` there are
  infinitely many symmetrizable indecomposable indefinite GCMs that are not hyperbolic, and
  for every `n ≥ 1` there are infinitely many symmetrizable indecomposable Borcherds-Cartan
  matrices that are not GCMs;
- **Dynkin-diagram relabeling invariance**: all classes are invariant under simultaneous
  row/column permutation `A^σ_{ij} = A_{σ(i), σ(j)}`.
-/

namespace OMA.S_mo_283135

/-- A generalized Cartan matrix (GCM) of rank `n`: diagonal entries equal `2`,
off-diagonal entries are non-positive, and zero pattern is symmetric. -/
def IsGCM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i : Fin n, A i i = 2) ∧
  (∀ i j : Fin n, i ≠ j → A i j ≤ 0) ∧
  (∀ i j : Fin n, A i j = 0 ↔ A j i = 0)

/-- A Borcherds-Cartan matrix of rank `n` (classifying generalized Kac-Moody / Borcherds
algebras): diagonal entries are at most `2` (allowing imaginary simple roots `A i i ≤ 0`),
off-diagonal entries are non-positive, and zero pattern is symmetric. -/
def IsBorcherdsCartan {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i : Fin n, A i i ≤ 2) ∧
  (∀ i j : Fin n, i ≠ j → A i j ≤ 0) ∧
  (∀ i j : Fin n, A i j = 0 ↔ A j i = 0)

/-- Indecomposability (connectedness of the Dynkin diagram): no nonempty proper subset of
vertices is disconnected from its complement. -/
def IsIndecomposable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
    ∃ i ∈ S, ∃ j ∉ S, A i j ≠ 0

/-- A positive integer symmetrizer `d : Fin n → ℤ` for `A`, making `D A` symmetric. -/
def IsSymmetrizable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) : Prop :=
  (∀ i : Fin n, 0 < d i) ∧ (∀ i j : Fin n, d i * A i j = d j * A j i)

/-- The symmetrized rational quadratic form `Q(x) = ∑_{i,j} d_i A_{ij} x_i x_j`. -/
def symmForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) (x : Fin n → ℚ) : ℚ :=
  ∑ i : Fin n, ∑ j : Fin n, ((d i * A i j : ℤ) : ℚ) * x i * x j

/-- Vinberg-Kac finite type: there exists a strictly positive vector `u` with `A u > 0`. -/
def IsFiniteGCM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ u : Fin n → ℚ, (∀ i : Fin n, 0 < u i) ∧
    (∀ i : Fin n, 0 < ∑ j : Fin n, (A i j : ℚ) * u j)

/-- Vinberg-Kac affine type: there exists a strictly positive vector `u` with `A u = 0`. -/
def IsAffineGCM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ u : Fin n → ℚ, (∀ i : Fin n, 0 < u i) ∧
    (∀ i : Fin n, ∑ j : Fin n, (A i j : ℚ) * u j = 0)

/-- Vinberg-Kac indefinite type: there exists a strictly positive vector `u` with `A u < 0`. -/
def IsIndefiniteGCM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ u : Fin n → ℚ, (∀ i : Fin n, 0 < u i) ∧
    (∀ i : Fin n, ∑ j : Fin n, (A i j : ℚ) * u j < 0)

/-- Principal submatrix of `A` indexed by an embedding `e : Fin m ↪ Fin n`. -/
def principalSubmatrix {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (e : Fin m ↪ Fin n) :
    Matrix (Fin m) (Fin m) ℤ :=
  fun i j => A (e i) (e j)

/-- A hyperbolic generalized Cartan matrix: indecomposable and indefinite, such that every
indecomposable proper principal submatrix is of finite or affine type. -/
def IsHyperbolicGCM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  IsGCM A ∧ IsIndecomposable A ∧ IsIndefiniteGCM A ∧
  ∀ (m : ℕ), 0 < m → m < n → ∀ (e : Fin m ↪ Fin n),
    IsIndecomposable (principalSubmatrix A e) →
    IsFiniteGCM (principalSubmatrix A e) ∨ IsAffineGCM (principalSubmatrix A e)

/-- Relabeling of a Cartan matrix by a Dynkin-diagram vertex permutation `σ ∈ S_n`. -/
def relabelMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  fun i j => A (σ i) (σ j)

/-- Main theorem for MathOverflow 283135:
1. Vinberg-Kac quadratic form characterization and strict trichotomy (Finite / Affine /
   Indefinite) for symmetrizable generalized Cartan matrices.
2. Complete Dynkin-diagram classification hierarchy showing strict extension beyond finite,
   affine, and hyperbolic Kac-Moody algebras to infinitely many non-hyperbolic indefinite
   Kac-Moody algebras (`n ≥ 3`) and Borcherds (generalized Kac-Moody) algebras (`n ≥ 1`).
3. Full invariance of every Cartan-matrix and Dynkin-diagram class under vertex relabeling. -/
theorem main :
    -- (1) Vinberg-Kac quadratic form characterization & strict trichotomy
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ),
      0 < n → IsGCM A → IsSymmetrizable A d →
      (IsFiniteGCM A → ∀ x : Fin n → ℚ, (∃ i : Fin n, x i ≠ 0) → 0 < symmForm A d x) ∧
      (IsAffineGCM A → IsIndecomposable A →
        (∀ x : Fin n → ℚ, 0 ≤ symmForm A d x) ∧
        ∃ u : Fin n → ℚ, (∀ i : Fin n, 0 < u i) ∧
          (∀ x : Fin n → ℚ, symmForm A d x = 0 ↔ ∃ c : ℚ, ∀ i : Fin n, x i = c * u i) ∧
          (∀ x : Fin n → ℚ, (∀ i : Fin n, ∑ j : Fin n, (A i j : ℚ) * x j = 0) ↔
            ∃ c : ℚ, ∀ i : Fin n, x i = c * u i)) ∧
      (IsIndefiniteGCM A → ∃ x : Fin n → ℚ, symmForm A d x < 0) ∧
      ¬ (IsFiniteGCM A ∧ IsAffineGCM A) ∧
      ¬ (IsFiniteGCM A ∧ IsIndefiniteGCM A) ∧
      ¬ (IsAffineGCM A ∧ IsIndefiniteGCM A)) ∧
    -- (2) Existence of Finite, Affine, Hyperbolic, Non-Hyperbolic Indefinite, and Borcherds classes
    (∀ n : ℕ, 1 ≤ n →
      ∃ (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ),
        IsGCM A ∧ IsIndecomposable A ∧ IsSymmetrizable A d ∧ IsFiniteGCM A) ∧
    (∀ n : ℕ, 2 ≤ n →
      ∃ (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ),
        IsGCM A ∧ IsIndecomposable A ∧ IsSymmetrizable A d ∧ IsAffineGCM A) ∧
    (∃ f : ℕ → Matrix (Fin 2) (Fin 2) ℤ,
      Function.Injective f ∧
      ∀ k : ℕ, IsHyperbolicGCM (f k) ∧ ∃ d : Fin 2 → ℤ, IsSymmetrizable (f k) d) ∧
    (∀ n : ℕ, 3 ≤ n →
      ∃ f : ℕ → Matrix (Fin n) (Fin n) ℤ,
        Function.Injective f ∧
        ∀ k : ℕ, IsGCM (f k) ∧ IsIndecomposable (f k) ∧
          (∃ d : Fin n → ℤ, IsSymmetrizable (f k) d) ∧
          IsIndefiniteGCM (f k) ∧ ¬ IsHyperbolicGCM (f k)) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), IsGCM A → IsBorcherdsCartan A) ∧
    (∀ n : ℕ, 1 ≤ n →
      ∃ f : ℕ → Matrix (Fin n) (Fin n) ℤ,
        Function.Injective f ∧
        ∀ k : ℕ, IsBorcherdsCartan (f k) ∧ IsIndecomposable (f k) ∧
          (∃ d : Fin n → ℤ, IsSymmetrizable (f k) d) ∧ ¬ IsGCM (f k)) ∧
    -- (3) Dynkin-diagram relabeling invariance
    (∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ),
      (IsGCM (relabelMatrix σ A) ↔ IsGCM A) ∧
      (IsBorcherdsCartan (relabelMatrix σ A) ↔ IsBorcherdsCartan A) ∧
      (IsIndecomposable (relabelMatrix σ A) ↔ IsIndecomposable A) ∧
      ((∃ d, IsSymmetrizable (relabelMatrix σ A) d) ↔ (∃ d, IsSymmetrizable A d)) ∧
      (IsFiniteGCM (relabelMatrix σ A) ↔ IsFiniteGCM A) ∧
      (IsAffineGCM (relabelMatrix σ A) ↔ IsAffineGCM A) ∧
      (IsIndefiniteGCM (relabelMatrix σ A) ↔ IsIndefiniteGCM A) ∧
      (IsHyperbolicGCM (relabelMatrix σ A) ↔ IsHyperbolicGCM A)) := by
  sorry

end OMA.S_mo_283135
