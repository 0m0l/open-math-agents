import Mathlib.Algebra.Ring.Basic

/-!
# mo-468506: Higher-Order Differential Operators and Iterated Tangent Bundles

We formalize the canonical algebraic relationship between Grothendieck's higher-order
differential operators on a commutative ring `A`, the `k`-th iterated tangent bundle
algebra `T^k A` (governed by the `k`-fold iterated dual-number Weil algebra
`A[ε_0, …, ε_{k-1}] / (ε_0^2, …, ε_{k-1}^2)`), and the `k`-th order higher tangent
bundle `T^(k) A` (governed by Hasse–Schmidt higher derivations into `A[t] / (t^{k+1})`).

We prove:
1. Every section of the `k`-th iterated tangent bundle `T^k A` has all of its
   `2^k` components as Grothendieck differential operators of order bounded by
   the Hamming weight of the component mask (in particular, the top component
   has order `≤ k`).
2. Every `k`-tuple of derivations lifts canonically to a section of `T^k A` whose
   components are the exact ordered compositions of those derivations, showing that
   every `k`-fold composition of derivations is a Grothendieck differential operator
   of order `≤ k`.
3. The diagonal Weil-algebra homomorphism `t ↦ ε_0 + ⋯ + ε_{k-1}` embeds every
   order-`k` Hasse–Schmidt higher derivation (section of `T^(k) A`) into a section
   of `T^k A` scaling weight-`m` components by `m!`, and every component `H_m` is
   itself a Grothendieck differential operator of order `≤ m`.
4. Exact order-2 principal symbol characterizations: order-2 iterated tangent
   sections have symmetric rank-`≤ 2` symbols, whereas order-2 Hasse–Schmidt
   derivations have symmetric rank-`≤ 1` symbols.
5. Non-vacuous separation: for any commutative ring with two coordinate derivations
   and an origin evaluation (with a concrete formal-power-series witness constructed
   in the proof), the Laplacian `∂_x^2 + ∂_y^2` is a 2nd-order Grothendieck
   differential operator equal to the sum of top components of two `T^2`-lifts,
   yet is not realizable as the order-2 component of any single Hasse–Schmidt
   derivation.
-/

namespace OMA.S_mo_468506

section

universe u

/-- Elementary factorial on natural numbers. -/
def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

/-- Finite sum `∑_{i=0}^{n-1} f i` in any `AddCommMonoid`. -/
def sumNat {M : Type u} [AddCommMonoid M] (f : Nat → M) : Nat → M
  | 0 => 0
  | n + 1 => sumNat f n + f n

/-- Grothendieck's inductive definition of differential operators of order `≤ n`
on a commutative ring `A`. -/
def IsDiffOp {A : Type u} [CommRing A] : Nat → (A → A) → Prop
  | 0, P => ∀ a b : A, P (a * b) = a * P b
  | n + 1, P => ∀ a : A, IsDiffOp n (fun b => P (a * b) - a * P b)

/-- A derivation (vector field) on a commutative ring `A`. -/
def IsDerivation {A : Type u} [CommRing A] (D : A → A) : Prop :=
  (∀ a b : A, D (a + b) = D a + D b) ∧
  (∀ a b : A, D (a * b) = a * D b + D a * b)

/-- The `k`-th iterated dual-number algebra `T^k A = A[ε_0, …, ε_{k-1}] / (ε_i^2)`,
representing the `k`-th iterated tangent bundle algebra over `A`. -/
abbrev IterDual (A : Type u) : Nat → Type u
  | 0 => A
  | k + 1 => IterDual A k × IterDual A k

/-- Zero element of `IterDual A k`. -/
def iterZero {A : Type u} [CommRing A] : ∀ k : Nat, IterDual A k
  | 0 => 0
  | k + 1 => (iterZero k, iterZero k)

/-- Multiplicative identity of `IterDual A k`. -/
def iterOne {A : Type u} [CommRing A] : ∀ k : Nat, IterDual A k
  | 0 => 1
  | k + 1 => (iterOne k, iterZero k)

/-- Addition in `IterDual A k`. -/
def iterAdd {A : Type u} [CommRing A] : ∀ k : Nat, IterDual A k → IterDual A k → IterDual A k
  | 0, x, y => x + y
  | k + 1, (x1, x2), (y1, y2) => (iterAdd k x1 y1, iterAdd k x2 y2)

/-- Multiplication in `IterDual A k`, given recursively by `(x1 + ε x2)(y1 + ε y2) = x1 y1 + ε(x1 y2 + x2 y1)`. -/
def iterMul {A : Type u} [CommRing A] : ∀ k : Nat, IterDual A k → IterDual A k → IterDual A k
  | 0, x, y => x * y
  | k + 1, (x1, x2), (y1, y2) =>
      (iterMul k x1 y1, iterAdd k (iterMul k x1 y2) (iterMul k x2 y1))

/-- Base projection `T^k A → A` (setting all `ε_i = 0`). -/
def baseProj {A : Type u} : ∀ k : Nat, IterDual A k → A
  | 0, x => x
  | k + 1, (x1, _) => baseProj k x1

/-- Extract the coefficient of `∏_{s i = true} ε_i` from an element of `IterDual A k`. -/
def evalMask {A : Type u} : ∀ k : Nat, (Fin k → Bool) → IterDual A k → A
  | 0, _, x => x
  | k + 1, s, (x1, x2) =>
      if s 0 then evalMask k (fun i => s i.succ) x2
      else evalMask k (fun i => s i.succ) x1

/-- Hamming weight (number of `true` entries) of a bitmask `s : Fin k → Bool`. -/
def maskWeight : ∀ k : Nat, (Fin k → Bool) → Nat
  | 0, _ => 0
  | k + 1, s => (if s 0 then 1 else 0) + maskWeight k (fun i => s i.succ)

/-- A section of the `k`-th iterated tangent bundle `T^k A → A`, i.e. a ring
homomorphism `A → T^k A` lifting `id_A`. -/
def IsIterTangentSec {A : Type u} [CommRing A] (k : Nat) (φ : A → IterDual A k) : Prop :=
  φ 0 = iterZero k ∧
  φ 1 = iterOne k ∧
  (∀ a b : A, φ (a + b) = iterAdd k (φ a) (φ b)) ∧
  (∀ a b : A, φ (a * b) = iterMul k (φ a) (φ b)) ∧
  (∀ a : A, baseProj k (φ a) = a)

/-- Canonical lift of a `k`-tuple of derivations into `T^k A`. -/
def derLift {A : Type u} : ∀ k : Nat, (Fin k → A → A) → A → IterDual A k
  | 0, _, a => a
  | k + 1, Ds, a =>
      (derLift k (fun i => Ds i.succ) a, derLift k (fun i => Ds i.succ) (Ds 0 a))

/-- Ordered composition of the derivations selected by the bitmask `s : Fin k → Bool`. -/
def compMask {A : Type u} : ∀ k : Nat, (Fin k → Bool) → (Fin k → A → A) → A → A
  | 0, _, _, a => a
  | k + 1, s, Ds, a =>
      if s 0 then compMask k (fun i => s i.succ) (fun i => Ds i.succ) (Ds 0 a)
      else compMask k (fun i => s i.succ) (fun i => Ds i.succ) a

/-- An order-`k` Hasse–Schmidt higher derivation (section of the `k`-th order
higher tangent bundle `T^(k) A = A[t] / (t^{k+1})`). -/
def IsHasseSchmidt {A : Type u} [CommRing A] (k : Nat) (H : Nat → A → A) : Prop :=
  (∀ a : A, H 0 a = a) ∧
  (∀ m : Nat, m ≤ k → H m 0 = 0) ∧
  (∀ m : Nat, 1 ≤ m → m ≤ k → H m 1 = 0) ∧
  (∀ m : Nat, m ≤ k → ∀ a b : A, H m (a + b) = H m a + H m b) ∧
  (∀ m : Nat, m ≤ k → ∀ a b : A,
    H m (a * b) = sumNat (fun i => H i a * H (m - i) b) (m + 1))

/-- Canonical diagonal Weil-algebra homomorphism `A[t]/(t^{k+1}) → T^k A`
sending `t ↦ ε_0 + ⋯ + ε_{k-1}`, applied to a family `f : Nat → A`. -/
def diagWeil {A : Type u} [CommRing A] : ∀ k : Nat, (Nat → A) → IterDual A k
  | 0, f => f 0
  | k + 1, f =>
      (diagWeil k f, diagWeil k (fun m => ((m + 1 : Nat) : A) * f (m + 1)))

/-- Diagonal embedding of an order-`k` Hasse–Schmidt higher derivation into `T^k A`. -/
def diagEmbed {A : Type u} [CommRing A] (k : Nat) (H : Nat → A → A) (a : A) : IterDual A k :=
  diagWeil k (fun m => H m a)

/-- Two-variable differential ring data with coordinate derivations and origin evaluation. -/
def IsCoordDiffRing (A : Type u) [CommRing A] (X Y : A) (ev0 : A → Int)
    (dX dY : A → A) : Prop :=
  ev0 1 = 1 ∧
  (∀ a b : A, ev0 (a + b) = ev0 a + ev0 b) ∧
  (∀ a b : A, ev0 (a * b) = ev0 a * ev0 b) ∧
  ev0 X = 0 ∧ ev0 Y = 0 ∧
  IsDerivation dX ∧ IsDerivation dY ∧
  dX X = 1 ∧ dX Y = 0 ∧ dY X = 0 ∧ dY Y = 1

/--
Main theorem for `mo-468506`:
1. Every component of any `k`-th iterated tangent bundle section `A → T^k A` is a
   Grothendieck differential operator of order `≤ maskWeight k s`.
2. Every `k`-tuple of derivations lifts to a section of `T^k A` whose components
   are the exact ordered compositions `compMask k s Ds`, hence have order `≤ maskWeight k s`.
3. The diagonal Weil morphism embeds every order-`k` Hasse–Schmidt higher derivation
   into `T^k A` with weight-`m` components scaled by `m!`, and each `H m` (`m ≤ k`)
   is a Grothendieck differential operator of order `≤ m`.
4. Exact order-2 symbol identities for `T^2` sections (rank `≤ 2`) and `T^(2)`
   Hasse–Schmidt derivations (rank `≤ 1`).
5. On every coordinate differential ring (and there exists a concrete witness), the
   Laplacian `dX ∘ dX + dY ∘ dY` is a 2nd-order Grothendieck differential operator
   and equals the sum of top components of two `T^2`-lifts, yet is not `H 2` for
   any order-2 Hasse–Schmidt derivation `H`.
-/
theorem main :
    (∀ {A : Type u} [CommRing A] (k : Nat) (φ : A → IterDual A k),
      IsIterTangentSec k φ →
      ∀ s : Fin k → Bool, IsDiffOp (maskWeight k s) (fun a => evalMask k s (φ a))) ∧
    (∀ {A : Type u} [CommRing A] (k : Nat) (Ds : Fin k → A → A),
      (∀ i : Fin k, IsDerivation (Ds i)) →
      IsIterTangentSec k (derLift k Ds) ∧
      (∀ (s : Fin k → Bool) (a : A), evalMask k s (derLift k Ds a) = compMask k s Ds a) ∧
      (∀ s : Fin k → Bool, IsDiffOp (maskWeight k s) (compMask k s Ds))) ∧
    (∀ {A : Type u} [CommRing A] (k : Nat) (H : Nat → A → A),
      IsHasseSchmidt k H →
      IsIterTangentSec k (diagEmbed k H) ∧
      (∀ (s : Fin k → Bool) (a : A),
        evalMask k s (diagEmbed k H a) =
          ((natFact (maskWeight k s) : Nat) : A) * H (maskWeight k s) a) ∧
      (∀ m : Nat, m ≤ k → IsDiffOp m (H m))) ∧
    (∀ {A : Type u} [CommRing A] (φ : A → IterDual A 2),
      IsIterTangentSec 2 φ →
      let s01 : Fin 2 → Bool := fun i => i.1 == 1
      let s10 : Fin 2 → Bool := fun i => i.1 == 0
      let s11 : Fin 2 → Bool := fun _ => true
      ∀ a b : A,
        evalMask 2 s11 (φ (a * b)) - a * evalMask 2 s11 (φ b) - evalMask 2 s11 (φ a) * b =
          evalMask 2 s10 (φ a) * evalMask 2 s01 (φ b) +
          evalMask 2 s01 (φ a) * evalMask 2 s10 (φ b)) ∧
    (∀ {A : Type u} [CommRing A] (H : Nat → A → A),
      IsHasseSchmidt 2 H →
      ∀ a b : A, H 2 (a * b) - a * H 2 b - H 2 a * b = H 1 a * H 1 b) ∧
    (∀ {A : Type u} [CommRing A] (X Y : A) (ev0 : A → Int) (dX dY : A → A),
      IsCoordDiffRing A X Y ev0 dX dY →
      let lap : A → A := fun a => dX (dX a) + dY (dY a)
      let DX : Fin 2 → A → A := fun _ => dX
      let DY : Fin 2 → A → A := fun _ => dY
      let s11 : Fin 2 → Bool := fun _ => true
      IsDiffOp 2 lap ∧
      (∀ a : A, lap a = evalMask 2 s11 (derLift 2 DX a) + evalMask 2 s11 (derLift 2 DY a)) ∧
      ¬ ∃ H : Nat → A → A, IsHasseSchmidt 2 H ∧ ∀ a : A, H 2 a = lap a) ∧
    (∃ (A : Type) (_ : CommRing A) (X Y : A) (ev0 : A → Int) (dX dY : A → A),
      IsCoordDiffRing A X Y ev0 dX dY) := by
  sorry

end

end OMA.S_mo_468506
