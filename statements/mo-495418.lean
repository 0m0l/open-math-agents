import Mathlib.Algebra.Ring.Defs

/-!
# A 4-Manifold with Infinitely Many Homology Classes Represented by Genus Two Surfaces (mo-495418)

Why can a smooth compact 4-manifold have infinitely many homology classes represented by
embedded genus-2 surfaces while no non-trivial class is represented by an immersed torus,
whereas this is impossible in dimension 3? This file formalizes the four governing
topological-algebraic mechanisms from first principles:

1. 3-Manifold Thurston Norm Finiteness Obstruction: for any non-degenerate polyhedral
   Thurston seminorm `x(v) = max_i |<l_i, v>|` on `Z^r` (reflecting the absence of
   non-trivial classes represented by immersed tori or spheres), `x` satisfies homogeneity
   and the triangle inequality, and for every genus bound `C` (in particular `C = 2`),
   there is no infinite injective sequence of classes `v_k in Z^r` with `x(v_k) <= C`.
2. 4-Manifold Indefinite Intersection Form & Infinite Isometry Orbit: on `Z^3` equipped
   with the unimodular indefinite intersection form `Q(u, v) = u1*v1 + u2*v2 - u3*v3`
   of signature `(2, 1)`, the unimodular integer isometry `T in O(2, 1; Z)` is bijective,
   preserves `Q`, and generates an infinite injective orbit `k |-> T^k(v_0)` of constant
   self-intersection for every positive-cone class `v_0` (including self-intersections
   `0`, `+1`, and `-1`).
3. Contrast with Definite 4-Manifold Intersection Forms: for the positive-definite form
   `Q_pos(u, v) = u1*v1 + u2*v2 + u3*v3`, no infinite injective sequence of classes can
   have bounded self-intersection `Q_pos(v_k, v_k) <= C`.
4. Preissmann / Cyclic-Abelian Obstruction to Immersed Tori: any group homomorphism
   `psi : Z^2 -> G` whose image lies in a torsion-free cyclic subgroup has a non-trivial
   kernel element `w != (0, 0)`, so every continuous map from a torus `T^2` compresses a
   non-trivial loop and factors through a circle `S^1` (inducing the zero map on `H_2`).
-/

namespace OMA.S_mo_495418

def intDot : {r : Nat} → (Fin r → Int) → (Fin r → Int) → Int
  | 0, _, _ => 0
  | _ + 1, u, v =>
    intDot (fun i => u i.castSucc) (fun i => v i.castSucc) + u (Fin.last _) * v (Fin.last _)

def finMaxNat : {m : Nat} → (Fin m → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => max (finMaxNat (fun i => f i.castSucc)) (f (Fin.last _))

def thurstonNorm {m r : Nat} (L : Fin m → Fin r → Int) (v : Fin r → Int) : Nat :=
  finMaxNat (fun i => (intDot (L i) v).natAbs)

def Qindef (u v : Int × Int × Int) : Int :=
  u.1 * v.1 + u.2.1 * v.2.1 - u.2.2 * v.2.2

def Qpos (u v : Int × Int × Int) : Int :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

def hypIso (v : Int × Int × Int) : Int × Int × Int :=
  (v.1 + 2 * v.2.1 + 2 * v.2.2,
   2 * v.1 + v.2.1 + 2 * v.2.2,
   2 * v.1 + 2 * v.2.1 + 3 * v.2.2)

def hypIsoInv (v : Int × Int × Int) : Int × Int × Int :=
  (v.1 + 2 * v.2.1 - 2 * v.2.2,
   2 * v.1 + v.2.1 - 2 * v.2.2,
   -2 * v.1 - 2 * v.2.1 + 3 * v.2.2)

def iterHyp : Nat → Int × Int × Int → Int × Int × Int
  | 0, v => v
  | k + 1, v => hypIso (iterHyp k v)

structure Grp (G : Type*) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_left_inv : ∀ a, mul (inv a) a = one

def gPowNat {G : Type*} (grp : Grp G) (g : G) : Nat → G
  | 0 => grp.one
  | k + 1 => grp.mul (gPowNat grp g k) g

def gPow {G : Type*} (grp : Grp G) (g : G) : Int → G
  | Int.ofNat n => gPowNat grp g n
  | Int.negSucc n => grp.inv (gPowNat grp g (n + 1))

theorem main :
    -- Part 1: 3-manifold Thurston norm axioms and finiteness under non-degeneracy
    ((∀ {m r : Nat} (L : Fin m → Fin r → Int) (c : Int) (v : Fin r → Int),
       thurstonNorm L (fun i => c * v i) = c.natAbs * thurstonNorm L v) ∧
     (∀ {m r : Nat} (L : Fin m → Fin r → Int) (u v : Fin r → Int),
       thurstonNorm L (fun i => u i + v i) ≤ thurstonNorm L u + thurstonNorm L v) ∧
     (∀ {m r : Nat} (L : Fin m → Fin r → Int) (C : Nat),
       (∀ v : Fin r → Int, thurstonNorm L v = 0 → v = fun _ => 0) →
       ¬ ∃ f : Nat → (Fin r → Int),
           (∀ i j : Nat, f i = f j → i = j) ∧
           (∀ k : Nat, thurstonNorm L (f k) ≤ C))) ∧
    -- Part 2: 4-manifold indefinite intersection form and infinite unimodular isometry orbit
    ((∀ u v : Int × Int × Int, Qindef u v = Qindef v u) ∧
     (∀ v : Int × Int × Int, hypIsoInv (hypIso v) = v ∧ hypIso (hypIsoInv v) = v) ∧
     (∀ u v : Int × Int × Int, Qindef (hypIso u) (hypIso v) = Qindef u v) ∧
     (∀ v0 : Int × Int × Int, 0 ≤ v0.1 → 0 ≤ v0.2.1 → 0 < v0.2.2 →
       (∀ k : Nat, Qindef (iterHyp k v0) (iterHyp k v0) = Qindef v0 v0) ∧
       (∀ i j : Nat, iterHyp i v0 = iterHyp j v0 → i = j))) ∧
    -- Part 3: Definite 4-manifold intersection form finiteness contrast
    (∀ C : Nat,
      ¬ ∃ f : Nat → Int × Int × Int,
          (∀ i j : Nat, f i = f j → i = j) ∧
          (∀ k : Nat, Qpos (f k) (f k) ≤ (C : Int))) ∧
    -- Part 4: Preissmann / cyclic-abelian obstruction to immersed tori
    (∀ (G : Type) (grp : Grp G) (psi : Int × Int → G) (g0 : G),
      (∀ a b c d : Int, psi (a + c, b + d) = grp.mul (psi (a, b)) (psi (c, d))) →
      (∀ x : Int × Int, ∃ k : Int, psi x = gPow grp g0 k) →
      (∀ k l : Int, gPow grp g0 k = gPow grp g0 l → k = l) →
      ∃ w : Int × Int, w ≠ (0, 0) ∧ psi w = grp.one) := by
  sorry

end OMA.S_mo_495418
