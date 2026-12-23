import Mathlib.Algebra.Field.Defs

/-!
# Local vs. Global Bertini Theorem in Mixed Characteristic (mo-299062)

Let `R` be a discrete valuation ring with uniformizer `pi` and residue field `k = R / (pi)`,
and let `X -> Spec(R)` be a flat projective regular scheme. This file formalizes the core
algebraic-geometric mechanisms governing whether local Bertini implies global Bertini
for hypersurface sections `H = V(f)` in mixed characteristic:

1. DVR Flatness Criterion: on a `pi`-torsion-free ring `A` (modelling `O_X`), an effective
   Cartier divisor `A / (f)` (`f` a non-zero-divisor) is flat over `R` (`pi`-torsion-free)
   if and only if `f mod pi` is a non-zero-divisor in the special fiber `A / (pi)`.
2. Regularity vs. Flatness on a Nodal Arithmetic Surface `R[x, y] / (x*y - pi)`:
   the special fiber `k[x, y] / (x*y)` is constructed explicitly as a commutative ring
   `NodeFiber k` with `x * y = 0`. A linear section `a*x + b*y` through the node is
   regular at the node iff `a != 0 \/ b != 0`, whereas it is flat over `R` (a non-zero-divisor
   in `NodeFiber k`) iff `a != 0 /\ b != 0`. In particular, `x` is regular at the node yet
   non-flat over `R`, while `x + y` is both regular and flat.
3. Global Finite-Residue-Field Obstruction: over any field `k`, every non-zero linear form
   in `n + 2` variables vanishes at a non-zero `k`-rational point of `P^(n+1)(k)`, so when
   `k` is finite no fixed degree-1 hyperplane can avoid all `k`-rational points.
4. Positive Global Bertini Avoidance over Infinite Residue Fields: over any infinite field
   `k`, for every finite family of non-zero linear functionals on `k^n`, there exists a
   vector `w : Fin n -> k` on which every functional in the family is non-zero.
-/

namespace OMA.S_mo_299062

def InPrincipal {A : Type*} [CommRing A] (u x : A) : Prop :=
  ∃ q : A, x = u * q

def IsFlatQuot {A : Type*} [CommRing A] (pi f : A) : Prop :=
  ∀ g : A, InPrincipal f (pi * g) → InPrincipal f g

def IsNZDModPi {A : Type*} [CommRing A] (pi f : A) : Prop :=
  ∀ g : A, InPrincipal pi (f * g) → InPrincipal pi g

def finSumR {R : Type*} [CommRing R] : Nat → (Nat → R) → R
  | 0, _ => 0
  | m + 1, f => finSumR m f + f m

structure NodeFiber (k : Type*) where
  const : k
  xCoeff : Nat → k
  yCoeff : Nat → k

def nfZero {k : Type*} [CommRing k] : NodeFiber k :=
  ⟨0, fun _ => 0, fun _ => 0⟩

def nfOne {k : Type*} [CommRing k] : NodeFiber k :=
  ⟨1, fun _ => 0, fun _ => 0⟩

def nfX {k : Type*} [CommRing k] : NodeFiber k :=
  ⟨0, fun i => if i = 0 then 1 else 0, fun _ => 0⟩

def nfY {k : Type*} [CommRing k] : NodeFiber k :=
  ⟨0, fun _ => 0, fun j => if j = 0 then 1 else 0⟩

def nfAdd {k : Type*} [CommRing k] (f g : NodeFiber k) : NodeFiber k :=
  ⟨f.const + g.const,
   fun i => f.xCoeff i + g.xCoeff i,
   fun j => f.yCoeff j + g.yCoeff j⟩

def nfMul {k : Type*} [CommRing k] (f g : NodeFiber k) : NodeFiber k :=
  ⟨f.const * g.const,
   fun i =>
     f.const * g.xCoeff i + f.xCoeff i * g.const +
     finSumR i (fun a => f.xCoeff a * g.xCoeff (i - 1 - a)),
   fun j =>
     f.const * g.yCoeff j + f.yCoeff j * g.const +
     finSumR j (fun a => f.yCoeff a * g.yCoeff (j - 1 - a))⟩

def linSection {k : Type*} [CommRing k] (a b : k) : NodeFiber k :=
  ⟨0, fun i => if i = 0 then a else 0, fun j => if j = 0 then b else 0⟩

def finDot {k : Type*} [CommRing k] : {n : Nat} → (Fin n → k) → (Fin n → k) → k
  | 0, _, _ => 0
  | _ + 1, u, v => finDot (fun i => u i.castSucc) (fun i => v i.castSucc) +
      u (Fin.last _) * v (Fin.last _)

theorem main :
    -- Part 1: DVR flatness criterion for effective Cartier divisors
    (∀ (A : Type) [CommRing A] (pi f : A),
      (∀ a : A, pi * a = 0 → a = 0) →
      (∀ a : A, f * a = 0 → a = 0) →
      (IsFlatQuot pi f ↔ IsNZDModPi pi f)) ∧
    -- Part 2: Regularity vs. flatness on the nodal special fiber k[x, y]/(x*y)
    ((∀ (k : Type) [CommRing k] (f g h : NodeFiber k),
       nfMul f g = nfMul g f ∧
       nfMul nfOne f = f ∧
       nfMul f (nfAdd g h) = nfAdd (nfMul f g) (nfMul f h) ∧
       nfMul (nfX (k := k)) (nfY (k := k)) = nfZero) ∧
     (∀ (k : Type) [Field k] (a b : k),
       (∀ g : NodeFiber k, nfMul (linSection a b) g = nfZero → g = nfZero) ↔
         (a ≠ 0 ∧ b ≠ 0)) ∧
     (∀ (k : Type) [Field k],
       (∃ g : NodeFiber k, g ≠ nfZero ∧ nfMul (linSection (1 : k) 0) g = nfZero) ∧
       (∀ g : NodeFiber k, nfMul (linSection (1 : k) 1) g = nfZero → g = nfZero))) ∧
    -- Part 3: Global finite-field obstruction (every hyperplane hits a k-rational point)
    (∀ (k : Type) [Field k] (n : Nat) (c : Fin (n + 2) → k),
      (∃ i : Fin (n + 2), c i ≠ 0) →
      ∃ x : Fin (n + 2) → k, (∃ j : Fin (n + 2), x j ≠ 0) ∧ finDot c x = 0) ∧
    -- Part 4: Positive global Bertini avoidance over any infinite residue field
    (∀ (k : Type) [Field k] [DecidableEq k] (seq : Nat → k),
      (∀ i j : Nat, seq i = seq j → i = j) →
      ∀ (n : Nat) (ls : List (Fin n → k)),
        (∀ l ∈ ls, ∃ v : Fin n → k, finDot l v ≠ 0) →
        ∃ w : Fin n → k, ∀ l ∈ ls, finDot l w ≠ 0) := by
  sorry

end OMA.S_mo_299062
