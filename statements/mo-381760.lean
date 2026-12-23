import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic

namespace OMA.S_mo_381760

open scoped BigOperators

/-!
# Purely Real Representative for a Metrized Solvable Lie Group (MO 381760)

Every simply connected solvable Lie group equipped with a left-invariant Riemannian
metric is isometric to a purely real (completely solvable / R-triangulable) solvable
Lie group via a Gordon-Wilson normal modification (the real shadow construction).

We formalize four tightly coupled parts from first principles:
1. Gordon-Wilson normal modification of any finite-dimensional Lie algebra preserves
   the Lie algebra axioms and vanishes on all modified commutators.
2. When the modification consists of skew-symmetric derivations for the Euclidean
   inner product, the Levi-Civita connection shifts by the modification map, and the
   Riemann curvature tensor (hence sectional curvature and nonpositive curvature) is
   identically preserved.
3. Global metric isometry for semidirect-product solvable Lie groups: factoring out a
   commuting isometric automorphism action yields a purely real semidirect product
   whose left-invariant metric is globally isometric to the original group via the
   identity bijection.
4. Explicit real shadow for general semidirect solvable Lie algebras a ⋉_{S+K} n
   (completely eliminating the skew-symmetric part K while preserving curvature) and
   the concrete 3D spiral-Heintze family R ⋉_{αI + βJ} R^2: for β ≠ 0, ad(e_0) has no
   real eigenvalues on the derived ideal, whereas its isometric real shadow R ⋉_{αI} R^2
   has purely real diagonal spectrum and identical constant nonpositive sectional
   curvature -α^2 ≤ 0.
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

def isDerivation {K : Type*} [CommRing K] {m : ℕ}
    (br : (Fin m → K) → (Fin m → K) → (Fin m → K))
    (D : (Fin m → K) → (Fin m → K)) : Prop :=
  isLinearMap D ∧ ∀ X Y, D (br X Y) = br (D X) Y + br X (D Y)

def isSkewSymm {K : Type*} [CommRing K] {m : ℕ}
    (D : (Fin m → K) → (Fin m → K)) : Prop :=
  ∀ X Y, dot (D X) Y + dot X (D Y) = 0

def isNormalMod {K : Type*} [CommRing K] {m : ℕ}
    (br φ : (Fin m → K) → (Fin m → K) → (Fin m → K)) : Prop :=
  isBilinearOp φ ∧
  (∀ X, isDerivation br (φ X)) ∧
  (∀ X Y Z, φ (br X Y) Z = 0) ∧
  (∀ X Y Z, φ (φ X Y) Z = 0) ∧
  (∀ X Y Z, φ X (φ Y Z) = φ Y (φ X Z))

def modBracket {K : Type*} [CommRing K] {m : ℕ}
    (br φ : (Fin m → K) → (Fin m → K) → (Fin m → K))
    (X Y : Fin m → K) : Fin m → K :=
  br X Y + φ X Y - φ Y X

def leviCivita {K : Type*} [Field K] {m : ℕ}
    (br : (Fin m → K) → (Fin m → K) → (Fin m → K))
    (X Y : Fin m → K) : Fin m → K :=
  fun i =>
    (1 / 2 : K) * (dot (br X Y) (stdBasis i) - dot (br Y (stdBasis i)) X + dot (br (stdBasis i) X) Y)

def riemannCurv {K : Type*} [Field K] {m : ℕ}
    (br : (Fin m → K) → (Fin m → K) → (Fin m → K))
    (X Y Z : Fin m → K) : Fin m → K :=
  leviCivita br X (leviCivita br Y Z) -
  leviCivita br Y (leviCivita br X Z) -
  leviCivita br (br X Y) Z

def sdpMul {A N : Type*} [AddCommGroup A] [Group N]
    (act : A → N → N) (p q : A × N) : A × N :=
  (p.1 + q.1, p.2 * act p.1 q.2)

def isGroupActionByAut {A N : Type*} [AddCommGroup A] [Group N]
    (act : A → N → N) : Prop :=
  (∀ v, act 0 v = v) ∧
  (∀ a b v, act (a + b) v = act a (act b v)) ∧
  (∀ a u v, act a (u * v) = act a u * act a v)

def sdpBracket {K : Type*} [CommRing K] {k n : ℕ}
    (brN : (Fin n → K) → (Fin n → K) → (Fin n → K))
    (D : (Fin k → K) → (Fin n → K) → (Fin n → K))
    (X Y : Fin (k + n) → K) : Fin (k + n) → K :=
  fun r =>
    if _h : r.val < k then
      0
    else
      let Xk : Fin k → K := fun i => X ⟨i.val, by omega⟩
      let Yk : Fin k → K := fun i => Y ⟨i.val, by omega⟩
      let Xn : Fin n → K := fun j => X ⟨k + j.val, by omega⟩
      let Yn : Fin n → K := fun j => Y ⟨k + j.val, by omega⟩
      let idx : Fin n := ⟨r.val - k, by omega⟩
      brN Xn Yn idx + D Xk Yn idx - D Yk Xn idx

def sdpModMap {K : Type*} [CommRing K] {k n : ℕ}
    (Kact : (Fin k → K) → (Fin n → K) → (Fin n → K))
    (X Y : Fin (k + n) → K) : Fin (k + n) → K :=
  fun r =>
    if _h : r.val < k then
      0
    else
      let Xk : Fin k → K := fun i => X ⟨i.val, by omega⟩
      let Yn : Fin n → K := fun j => Y ⟨k + j.val, by omega⟩
      let idx : Fin n := ⟨r.val - k, by omega⟩
      0 - Kact Xk Yn idx

def spiralHeintzeBracket {K : Type*} [CommRing K] (α β : K)
    (X Y : Fin 3 → K) : Fin 3 → K :=
  fun r =>
    if r.val = 0 then 0
    else if r.val = 1 then
      X 0 * (α * Y 1 - β * Y 2) - Y 0 * (α * X 1 - β * X 2)
    else
      X 0 * (β * Y 1 + α * Y 2) - Y 0 * (β * X 1 + α * X 2)

def spiralModMap {K : Type*} [CommRing K] (β : K)
    (X Y : Fin 3 → K) : Fin 3 → K :=
  fun r =>
    if r.val = 0 then 0
    else if r.val = 1 then
      X 0 * (β * Y 2)
    else
      -(X 0 * (β * Y 1))

theorem main :
    -- (1) Gordon-Wilson normal modification preserves Lie algebra structure and vanishes on modified commutators
    (∀ (K : Type) [CommRing K] (m : ℕ)
      (br φ : (Fin m → K) → (Fin m → K) → (Fin m → K)),
      isLieAlgebra br → isNormalMod br φ →
      isLieAlgebra (modBracket br φ) ∧
      (∀ X Y Z, φ (modBracket br φ X Y) Z = 0)) ∧
    -- (2) Skew-symmetric normal modification shifts Levi-Civita by φ and preserves Riemann & nonpositive curvature
    (∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (m : ℕ)
      (br φ : (Fin m → K) → (Fin m → K) → (Fin m → K)),
      isLieAlgebra br → isNormalMod br φ → (∀ X, isSkewSymm (φ X)) →
      (∀ X Y, leviCivita (modBracket br φ) X Y = leviCivita br X Y + φ X Y) ∧
      (∀ X Y Z, riemannCurv (modBracket br φ) X Y Z = riemannCurv br X Y Z) ∧
      (∀ X Y, dot (riemannCurv (modBracket br φ) X Y Y) X ≤ 0 ↔
              dot (riemannCurv br X Y Y) X ≤ 0)) ∧
    -- (3) Global metric isometry between A ⋉_{σ∘κ} N and its purely real shadow A ⋉_σ N
    (∀ (A N D : Type) [AddCommGroup A] [Group N]
      (σ κ : A → N → N) (d : (A × N) → (A × N) → D),
      isGroupActionByAut σ → isGroupActionByAut κ →
      (∀ a b v, σ a (κ b v) = κ b (σ a v)) →
      (∀ p q r, d (sdpMul (fun a v => σ a (κ a v)) p q)
                  (sdpMul (fun a v => σ a (κ a v)) p r) = d q r) →
      (∀ c q r, d (q.1, κ c q.2) (r.1, κ c r.2) = d q r) →
      isGroupActionByAut (fun a v => σ a (κ a v)) ∧
      (∀ p q r, sdpMul σ (sdpMul σ p q) r = sdpMul σ p (sdpMul σ q r)) ∧
      (∀ p, sdpMul σ (0, 1) p = p ∧ sdpMul σ p (0, 1) = p) ∧
      (∀ p, ∃ q, sdpMul σ p q = (0, 1) ∧ sdpMul σ q p = (0, 1)) ∧
      (∀ p q r, d (sdpMul σ p q) (sdpMul σ p r) = d q r)) ∧
    -- (4a) Explicit real shadow for general semidirect solvable Lie algebras a ⋉_{S+K} n
    (∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (k n : ℕ)
      (brN : (Fin n → K) → (Fin n → K) → (Fin n → K))
      (S Kact : (Fin k → K) → (Fin n → K) → (Fin n → K)),
      isLieAlgebra brN →
      (∀ a b u, S (a + b) u = S a u + S b u) →
      (∀ (c : K) a u, S (c • a) u = c • S a u) →
      (∀ a, isDerivation brN (S a)) →
      (∀ a b u, Kact (a + b) u = Kact a u + Kact b u) →
      (∀ (c : K) a u, Kact (c • a) u = c • Kact a u) →
      (∀ a, isDerivation brN (Kact a)) →
      (∀ a, isSkewSymm (Kact a)) →
      (∀ a b u, S a (S b u) = S b (S a u)) →
      (∀ a b u, Kact a (Kact b u) = Kact b (Kact a u)) →
      (∀ a b u, S a (Kact b u) = Kact b (S a u)) →
      let Dfull : (Fin k → K) → (Fin n → K) → (Fin n → K) := fun a u => S a u + Kact a u
      isLieAlgebra (sdpBracket brN Dfull) ∧
      isNormalMod (sdpBracket brN Dfull) (sdpModMap Kact) ∧
      (∀ X, isSkewSymm (sdpModMap Kact X)) ∧
      modBracket (sdpBracket brN Dfull) (sdpModMap Kact) = sdpBracket brN S ∧
      (∀ X Y Z, riemannCurv (sdpBracket brN S) X Y Z =
                riemannCurv (sdpBracket brN Dfull) X Y Z)) ∧
    -- (4b) Concrete 3D spiral-Heintze family R ⋉_{αI + βJ} R^2 and its purely real isometric shadow
    (∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (α β : K),
      isLieAlgebra (spiralHeintzeBracket α β) ∧
      isNormalMod (spiralHeintzeBracket α β) (spiralModMap β) ∧
      (∀ X, isSkewSymm (spiralModMap β X)) ∧
      modBracket (spiralHeintzeBracket α β) (spiralModMap β) = spiralHeintzeBracket α 0 ∧
      (β ≠ 0 → ∀ (lam : K) (v : Fin 3 → K),
        v 0 = 0 → (v 1 ≠ 0 ∨ v 2 ≠ 0) →
        spiralHeintzeBracket α β (stdBasis 0) v ≠ lam • v) ∧
      (∀ (X v : Fin 3 → K), v 0 = 0 →
        spiralHeintzeBracket α 0 X v = (α * X 0) • v) ∧
      (∀ X Y,
        dot (riemannCurv (spiralHeintzeBracket α β) X Y Y) X =
          -(α * α) * (dot X X * dot Y Y - dot X Y * dot X Y) ∧
        dot (riemannCurv (spiralHeintzeBracket α 0) X Y Y) X =
          -(α * α) * (dot X X * dot Y Y - dot X Y * dot X Y) ∧
        dot (riemannCurv (spiralHeintzeBracket α β) X Y Y) X ≤ 0)) := by
  sorry

end OMA.S_mo_381760
