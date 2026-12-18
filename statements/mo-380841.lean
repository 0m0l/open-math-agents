import Mathlib.Order.Basic

/-!
# MathOverflow 380841 — Hodge Structure on Intersection Cohomology of Toric Varieties

This statement formalizes the Hodge-theoretic and combinatorial intersection-cohomology
theorems answering MathOverflow 380841 in the affirmative: for any complex projective
toric variety `X_P` (smooth or singular) associated to a rational convex polytope `P`,
the pure Hodge structure on its intersection cohomology `IH*(X_P)` is of pure Hodge–Tate
type, i.e., `IH^{p, q}(X_P) = 0` whenever `p ≠ q` (and in particular `IH^{2k+1}(X_P) = 0`).

We formalize four tightly coupled results:
1. **Pure Hodge Structures & Decomposition-Theorem Inheritance of Hodge–Tate Type**:
   For bigraded pure Hodge profiles `h : ℕ → ℕ → ℕ` of weight `n` (`h p q = 0` for `p + q ≠ n`,
   Hodge symmetry `h p q = h q p`), the Hodge–Tate property (`∀ p q, p ≠ q → h p q = 0`)
   implies complete vanishing in odd weight `n = 2k + 1`, diagonal collapse in even weight
   `n = 2k`, closure under direct sums and Tate twists `(p, q) ↦ (p + 1, q + 1)`, and
   inheritance by direct summands (`h_IH + h_rem = h_smooth`, modeling Saito's / BBDG
   Decomposition Theorem for a smooth toric resolution `π : X̃ → X`).
2. **Simplicial Toric `h`-Vector & Polynomial Transform**:
   For every dimension `d`, every face vector `f : ℕ → ℤ` (`f i = f_{i-1}`), and every
   `t : ℤ`, the alternating binomial toric `h`-vector
   `h_k(d, f) = ∑_{i=0}^k (-1)^{k-i} C(d - i, d - k) f_i` satisfies the exact McMullen–Stanley
   polynomial identity `∑_{k=0}^d h_k(d, f) t^{d-k} = ∑_{i=0}^d f_i (t - 1)^{d-i}`.
3. **Projective Space `ℙ^d` (`d`-Simplex `Δ^d`)**:
   For every `d : ℕ` and `k ≤ d`, the `d`-simplex face vector `f_i = C(d + 1, i)` yields
   `h_k(Δ^d) = 1`, giving `h^{k, k}(ℙ^d) = 1` and `h^{p, q}(ℙ^d) = 0` for `p ≠ q`.
4. **Canonical Singular Projective Toric 3-Fold (Square Pyramid `P_pyr`) & Toric Resolution**:
   Computing the exact Stanley intersection `h`-polynomial `h(P_pyr, t) = 1 + 2t + 2t² + t³`
   (symmetric Poincaré duality), its small toric resolution `f = (1, 5, 9, 6)` with
   `h(P̃, t) = 1 + 2t + 2t² + t³`, and its divisorial toric resolution (octahedron `P̂`,
   `f = (1, 6, 12, 8)`) with `h(P̂, t) = 1 + 3t + 3t² + t³ = h(P_pyr, t) + t(1 + t)`,
   matching the exact Decomposition Theorem splitting `H*(X̂) ≅ IH*(X_{P_pyr}) ⊕ H*(ℙ¹)(-1)`
   and yielding `IH^{p, q}(X_{P_pyr}) = 0` for all `p ≠ q`.
-/

namespace OMA.S_mo_380841

/-- Bigraded Hodge number profile `h^{p, q} ∈ ℕ` of pure weight `n` with Hodge symmetry. -/
structure PureHodgeProfile (n : Nat) where
  h : Nat → Nat → Nat
  pure_weight : ∀ p q, p + q ≠ n → h p q = 0
  hodge_symm : ∀ p q, h p q = h q p

/-- A pure Hodge profile is of Hodge–Tate (diagonal) type if `h^{p, q} = 0` whenever `p ≠ q`. -/
def IsHodgeTate {n : Nat} (H : PureHodgeProfile n) : Prop :=
  ∀ p q, p ≠ q → H.h p q = 0

/-- Direct sum of two pure Hodge profiles of weight `n`. -/
def hodgeAdd {n : Nat} (H1 H2 : PureHodgeProfile n) : PureHodgeProfile n where
  h := fun p q => H1.h p q + H2.h p q
  pure_weight := fun p q hne => by rw [H1.pure_weight p q hne, H2.pure_weight p q hne]
  hodge_symm := fun p q => by rw [H1.hodge_symm p q, H2.hodge_symm p q]

/-- Tate twist `H(-1)` shifting `(p, q) ↦ (p + 1, q + 1)` and increasing weight by `2`. -/
def hodgeTateTwist {n : Nat} (H : PureHodgeProfile n) : PureHodgeProfile (n + 2) where
  h := fun p q =>
    match p, q with
    | p' + 1, q' + 1 => H.h p' q'
    | _, _ => 0
  pure_weight := fun p q hne => by
    cases p with
    | zero => rfl
    | succ p' =>
      cases q with
      | zero => rfl
      | succ q' => exact H.pure_weight p' q' (by omega)
  hodge_symm := fun p q => by
    cases p with
    | zero => cases q <;> rfl
    | succ p' =>
      cases q with
      | zero => rfl
      | succ q' => exact H.hodge_symm p' q'

/-- Canonical diagonal (Hodge–Tate) pure Hodge profile of even weight `2k` with `h^{k,k} = b`. -/
def diagHodgeProfile (k b : Nat) : PureHodgeProfile (2 * k) where
  h := fun p q => if p = k ∧ q = k then b else 0
  pure_weight := fun p q hne => by
    have hnot : ¬ (p = k ∧ q = k) := by omega
    rw [if_neg hnot]
  hodge_symm := fun p q => by
    by_cases h : p = k ∧ q = k
    · have h' : q = k ∧ p = k := ⟨h.2, h.1⟩
      rw [if_pos h, if_pos h']
    · have h' : ¬ (q = k ∧ p = k) := fun hq => h ⟨hq.2, hq.1⟩
      rw [if_neg h, if_neg h']

/-- Pascal binomial coefficient `C(n, k)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Recursive integer sum `∑_{i=0}^{n-1} g i`. -/
def intSum (g : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => intSum g n + g n

/-- Integer power `t ^ n`. -/
def intPow (t : Int) : Nat → Int
  | 0 => 1
  | n + 1 => intPow t n * t

/-- Alternating sign `(-1)^k`. -/
def altOne (k : Nat) : Int :=
  if k % 2 = 0 then 1 else -1

/-- Simplicial toric `h`-vector entry `h_k(d, f) = ∑_{i=0}^k (-1)^{k-i} C(d-i, d-k) f_i`. -/
def simplicialH (d : Nat) (f : Nat → Int) (k : Nat) : Int :=
  intSum (fun i => altOne (k - i) * (binom (d - i) (d - k) : Int) * f i) (k + 1)

/-- Toric `h`-polynomial evaluated at `t`: `∑_{k=0}^d h_k(d, f) t^{d-k}`. -/
def simplicialHPoly (d : Nat) (f : Nat → Int) (t : Int) : Int :=
  intSum (fun k => simplicialH d f k * intPow t (d - k)) (d + 1)

/-- Toric `f`-polynomial shifted by `t - 1`: `∑_{i=0}^d f_i (t - 1)^{d-i}`. -/
def simplicialFPoly (d : Nat) (f : Nat → Int) (t : Int) : Int :=
  intSum (fun i => f i * intPow (t - 1) (d - i)) (d + 1)

/-- Face vector of the small toric resolution `P̃` of the square pyramid (`f = (1, 5, 9, 6)`). -/
def smallResF : Nat → Int
  | 0 => 1
  | 1 => 5
  | 2 => 9
  | 3 => 6
  | _ => 0

/-- Face vector of the divisorial toric resolution `P̂` (octahedron, `f = (1, 6, 12, 8)`). -/
def octahedronF : Nat → Int
  | 0 => 1
  | 1 => 6
  | 2 => 12
  | 3 => 8
  | _ => 0

/-- Stanley intersection `h`-vector of the singular square pyramid `P_pyr` (`1, 2, 2, 1`),
computed via `h(P_pyr, t) = 1·(t-1)³ + 5·(t-1)² + 8·(t-1) + 4·1 + 1·(1 + t)`. -/
def pyramidIH : Nat → Int
  | 0 => 1
  | 1 => 2
  | 2 => 2
  | 3 => 1
  | _ => 0

/-- Main theorem for MathOverflow 380841:
pure Hodge–Tate structure and Decomposition-Theorem summand inheritance, the simplicial
toric `h`-polynomial transform, exact `ℙ^d` Hodge–Tate Betti numbers, and the canonical
singular square-pyramid toric 3-fold Decomposition Theorem splitting. -/
theorem main :
    -- Part 1: Pure Hodge–Tate properties & Decomposition-Theorem inheritance
    ((∀ k (H : PureHodgeProfile (2 * k + 1)), IsHodgeTate H → ∀ p q, H.h p q = 0) ∧
     (∀ n (H1 H2 : PureHodgeProfile n),
       IsHodgeTate H1 → IsHodgeTate H2 → IsHodgeTate (hodgeAdd H1 H2)) ∧
     (∀ n (H : PureHodgeProfile n),
       IsHodgeTate H → IsHodgeTate (hodgeTateTwist H)) ∧
     (∀ n (H_IH H_rem H_smooth : PureHodgeProfile n),
       (∀ p q, H_IH.h p q + H_rem.h p q = H_smooth.h p q) →
       IsHodgeTate H_smooth →
       IsHodgeTate H_IH) ∧
     (∀ k b, IsHodgeTate (diagHodgeProfile k b) ∧ (diagHodgeProfile k b).h k k = b)) ∧
    -- Part 2: General simplicial toric `h`-polynomial transform identity
    (∀ (d : Nat) (f : Nat → Int) (t : Int),
      simplicialHPoly d f t = simplicialFPoly d f t) ∧
    -- Part 3: Exact `h`-vector of the `d`-simplex `Δ^d` (`ℙ^d`)
    (∀ (d k : Nat), k ≤ d →
      simplicialH d (fun i => (binom (d + 1) i : Int)) k = 1) ∧
    -- Part 4: Singular square-pyramid toric 3-fold & Decomposition Theorem splitting
    ((∀ k, k ≤ 3 → pyramidIH k = pyramidIH (3 - k)) ∧
     (∀ t : Int,
       intSum (fun k => pyramidIH k * intPow t (3 - k)) 4 =
         1 * intPow (t - 1) 3 + 5 * intPow (t - 1) 2 + 8 * intPow (t - 1) 1 + 4 + (1 + t)) ∧
     (∀ k, k ≤ 3 → simplicialH 3 smallResF k = pyramidIH k) ∧
     (∀ t : Int,
       simplicialHPoly 3 octahedronF t =
         intSum (fun k => pyramidIH k * intPow t (3 - k)) 4 + t * (1 + t)) ∧
     (∀ k, k ≤ 3 →
       let H_IH := diagHodgeProfile k (pyramidIH k).toNat
       let H_exc := diagHodgeProfile k (if k = 1 ∨ k = 2 then 1 else 0)
       let H_smooth := diagHodgeProfile k (simplicialH 3 octahedronF k).toNat
       (∀ p q, H_IH.h p q + H_exc.h p q = H_smooth.h p q) ∧
       IsHodgeTate H_smooth ∧
       IsHodgeTate H_IH)) := by
  sorry

end OMA.S_mo_380841
