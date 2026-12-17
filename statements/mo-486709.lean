import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic

namespace OMA.S_mo_486709

open scoped BigOperators

/-!
# Homogeneous Riemannian Metrics on R^3 and Bianchi Groups (MO 486709)

Every homogeneous Riemannian 3-manifold diffeomorphic to R^3 is isometric to a
simply connected 3-dimensional Lie group (a Bianchi I-VIII group) equipped with a
left-invariant Riemannian metric; the sole simply connected 3D homogeneous Riemannian
manifold without a simply transitive 3D Lie group of isometries is S^2 x R.

We formalize the complete Lie-algebraic and Riemannian classification from first
principles over any ordered field K (in particular K = R):
1. No 2-dimensional Lie subalgebra of so(3): for any two linearly independent vectors
   u, v in (K^3, x), the triple (u, v, u x v) is linearly independent, forcing the
   isotropy subalgebra h subset so(3) to have dimension in {0, 1, 3}.
2. Structure and Jacobi locus of 4-dimensional SO(2)-isotropic homogeneous 3-space
   Lie algebras: any bracket on g = K J + span(e_1, e_2, e_3) with ad_J rotating
   (e_1, e_2) and fixing e_3 is parameterized by (a, b, c, tau), and is a Lie algebra
   if and only if a * c = 0 and a * tau = 0.
3. Exact dichotomy for a simply transitive 3D Bianchi subalgebra s subset g
   complementary to K J:
   - When c > 0 and tau = 0, no complementary 3D Lie subalgebra exists (the closure
     condition forces c = -(lam_1^2 + lam_2^2) <= 0), and for c = r^2 > 0 the algebra
     g(0, b, r^2, 0) is explicitly isomorphic to so(3) + K (Isom_0(S^2 x R)).
   - Whenever not (c > 0 and tau = 0) (and -c has a square root when c < 0, tau = 0),
     an explicit complementary 3D Bianchi Lie subalgebra exists.
4. Isotropic non-compact 3-spaces (dim h = 3, curvature kappa = -alpha^2 <= 0):
   the Bianchi V (and Bianchi I when alpha = 0) solvable Lie algebra realizes exact
   constant sectional curvature -alpha^2 <= 0.
-/

def dot {K : Type*} [CommRing K] {m : ℕ} (u v : Fin m → K) : K :=
  ∑ i : Fin m, u i * v i

def stdBasis {K : Type*} [CommRing K] {m : ℕ} (i : Fin m) : Fin m → K :=
  fun j => if j = i then 1 else 0

def isLinearMap {K : Type*} [CommRing K] {m : ℕ} (L : (Fin m → K) → (Fin m → K)) : Prop :=
  (∀ X Y, L (X + Y) = L X + L Y) ∧ (∀ (c : K) X, L (c • X) = c • L X)

def isBilinearOp {K : Type*} [CommRing K] {m : ℕ}
    (B : (Fin m → K) → (Fin m → K) → (Fin m → K)) : Prop :=
  (∀ X, isLinearMap (fun Y => B X Y)) ∧ (∀ Y, isLinearMap (fun X => B X Y))

def isLieAlgebra {K : Type*} [CommRing K] {m : ℕ}
    (br : (Fin m → K) → (Fin m → K) → (Fin m → K)) : Prop :=
  isBilinearOp br ∧
  (∀ X, br X X = 0) ∧
  (∀ X Y Z, br (br X Y) Z + br (br Y Z) X + br (br Z X) Y = 0)

def cross3 {K : Type*} [CommRing K] (u v : Fin 3 → K) : Fin 3 → K :=
  fun r =>
    if r.val = 0 then u 1 * v 2 - u 2 * v 1
    else if r.val = 1 then u 2 * v 0 - u 0 * v 2
    else u 0 * v 1 - u 1 * v 0

def iso4Bracket {K : Type*} [CommRing K] (a b c tau : K)
    (X Y : Fin 4 → K) : Fin 4 → K :=
  let d01 := X 0 * Y 1 - Y 0 * X 1
  let d02 := X 0 * Y 2 - Y 0 * X 2
  let d12 := X 1 * Y 2 - Y 1 * X 2
  let d31 := X 3 * Y 1 - Y 3 * X 1
  let d32 := X 3 * Y 2 - Y 3 * X 2
  fun r =>
    if r.val = 0 then c * d12
    else if r.val = 1 then -d02 + a * d31 - b * d32
    else if r.val = 2 then d01 + b * d31 + a * d32
    else tau * d12

def inGraphSubspace {K : Type*} [CommRing K] (lam : Fin 3 → K) (X : Fin 4 → K) : Prop :=
  X 0 = lam 0 * X 1 + lam 1 * X 2 + lam 2 * X 3

def isComplementarySubalgebra {K : Type*} [CommRing K]
    (br : (Fin 4 → K) → (Fin 4 → K) → (Fin 4 → K)) (lam : Fin 3 → K) : Prop :=
  ∀ X Y, inGraphSubspace lam X → inGraphSubspace lam Y → inGraphSubspace lam (br X Y)

def iso4ToSO3Add {K : Type*} [CommRing K] (r b : K) (X : Fin 4 → K) : (Fin 3 → K) × K :=
  (fun i => if i.val = 0 then X 0 + b * X 3 else if i.val = 1 then r * X 1 else r * X 2, X 3)

def so3AddToIso4 {K : Type*} [Field K] (r b : K) (p : (Fin 3 → K) × K) : Fin 4 → K :=
  fun i =>
    if i.val = 0 then p.1 0 - b * p.2
    else if i.val = 1 then r⁻¹ * p.1 1
    else if i.val = 2 then r⁻¹ * p.1 2
    else p.2

def bianchiVBracket {K : Type*} [CommRing K] (α : K) (X Y : Fin 3 → K) : Fin 3 → K :=
  fun r =>
    if r.val = 0 then 0
    else if r.val = 1 then α * (X 0 * Y 1 - Y 0 * X 1)
    else α * (X 0 * Y 2 - Y 0 * X 2)

def leviCivita3 {K : Type*} [Field K]
    (br : (Fin 3 → K) → (Fin 3 → K) → (Fin 3 → K))
    (X Y : Fin 3 → K) : Fin 3 → K :=
  fun i =>
    (1 / 2 : K) * (dot (br X Y) (stdBasis i) - dot (br Y (stdBasis i)) X + dot (br (stdBasis i) X) Y)

def riemannCurv3 {K : Type*} [Field K]
    (br : (Fin 3 → K) → (Fin 3 → K) → (Fin 3 → K))
    (X Y Z : Fin 3 → K) : Fin 3 → K :=
  leviCivita3 br X (leviCivita3 br Y Z) -
  leviCivita3 br Y (leviCivita3 br X Z) -
  leviCivita3 br (br X Y) Z

theorem main :
    -- (1) so(3) = (K^3, cross3) is a Lie algebra with no 2-dimensional Lie subalgebra
    (∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      isLieAlgebra (cross3 (K := K)) ∧
      ∀ (u v : Fin 3 → K),
        (∀ c1 c2 : K, c1 • u + c2 • v = 0 → c1 = 0 ∧ c2 = 0) →
        (cross3 u v ≠ 0 ∧
         ∀ c1 c2 c3 : K, c1 • u + c2 • v + c3 • cross3 u v = 0 → c1 = 0 ∧ c2 = 0 ∧ c3 = 0)) ∧
    -- (2) Complete characterization of 4D SO(2)-isotropic homogeneous 3-space Lie algebras
    (∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (a b c tau : K),
      iso4Bracket a b c tau (stdBasis 0) (stdBasis 1) = stdBasis 2 ∧
      iso4Bracket a b c tau (stdBasis 0) (stdBasis 2) = -stdBasis 1 ∧
      iso4Bracket a b c tau (stdBasis 0) (stdBasis 3) = 0 ∧
      (isLieAlgebra (iso4Bracket a b c tau) ↔ a * c = 0 ∧ a * tau = 0)) ∧
    -- (3) Exact Bianchi subalgebra dichotomy & S^2 x R obstruction (c > 0, tau = 0)
    (∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (a b c tau : K),
      a * c = 0 →
      (0 < c → tau = 0 → ∀ lam : Fin 3 → K, ¬ isComplementarySubalgebra (iso4Bracket a b c tau) lam) ∧
      (∀ r : K, r ≠ 0 → c = r * r → tau = 0 →
        (∀ X, so3AddToIso4 r b (iso4ToSO3Add r b X) = X) ∧
        (∀ p, iso4ToSO3Add r b (so3AddToIso4 r b p) = p) ∧
        (∀ X Y, iso4ToSO3Add r b (iso4Bracket a b c tau X Y) =
          (cross3 (iso4ToSO3Add r b X).1 (iso4ToSO3Add r b Y).1, 0))) ∧
      ((c = 0 → ∃ lam, isComplementarySubalgebra (iso4Bracket a b c tau) lam) ∧
       (tau ≠ 0 → ∃ lam, isComplementarySubalgebra (iso4Bracket a b c tau) lam) ∧
       (∀ r : K, c = -(r * r) → tau = 0 →
         ∃ lam, isComplementarySubalgebra (iso4Bracket a b c tau) lam))) ∧
    -- (4) Non-compact isotropic 3-spaces (E^3, H^3) realized by Bianchi I / V with curvature -alpha^2 <= 0
    (∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (α : K),
      isLieAlgebra (bianchiVBracket α) ∧
      ∀ X Y : Fin 3 → K,
        dot (riemannCurv3 (bianchiVBracket α) X Y Y) X =
          -(α * α) * (dot X X * dot Y Y - dot X Y * dot X Y) ∧
        dot (riemannCurv3 (bianchiVBracket α) X Y Y) X ≤ 0) := by
  sorry

end OMA.S_mo_486709
