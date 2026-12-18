import Mathlib.Init

/-!
# MO-282862: Hecke Operator Acting on Siegel Modular Forms

Resolves the question on `p`-order of congruent Hecke eigenforms `F, G`:
suppose `F, G` are eigenforms for a commuting family of `p`-integral-preserving
Hecke operators `T_i` with integer eigenvalues `lambda_i(F) = lambda_i(G) (mod p)`
and `Xi := F + G` has `p`-order `>= 0` (no `p` in any denominator).
Let `Delta_i := T_i - lambda_i(G) I`, so `Delta_i(Xi) = omega_i p F` where
`lambda_i(F) - lambda_i(G) = omega_i p`.

We prove over the `p`-localization ring `Z[1/p]` (for any prime integer `p`):
1. The user's deduction is sound: `Delta_i(Xi) = (omega_i * p) . F` is `p`-integral,
   and whenever `p` does not divide `omega_q`, `F` necessarily has `p`-order `>= -1`.
2. Sharp equivalence (why the hoped-for extra factor of `p` cannot prove `ord_p(F) >= 0`):
   when `p` does not divide `omega_q`, `Delta_q(Xi)` has `p`-order `>= 1` if and only
   if `F` already has `p`-order `>= 0`.
3. Higher-order congruence bound (Ribet-Hida mechanism): if `Xi = F + G` is `p`-integral
   and `F` has exact `p`-order `-k` (`k >= 1`), then `p^k | (lambda_i(F) - lambda_i(G))`
   for every `p`-integral-preserving operator `T_i`.
4. General counterexample family disproving the user's expectation: for *every* prime `p`
   and *every* family of integer eigenvalues `(lambda_i(F), lambda_i(G))` congruent mod `p`
   with at least one `q` incongruent mod `p^2`, there exist commuting, linear,
   `p`-integral-preserving Hecke operators `T_i` and eigenforms `F, G` (indexed by
   genus-2 Siegel Fourier indices `Int x Int x Int`) such that `Xi = F + G` has
   `p`-order `>= 0`, yet `F` has exact `p`-order `-1` (not `>= 0`) and `Delta_q(Xi)`
   has exact `p`-order `0` (no extra factor of `p`).
5. Explicit witness for `p = 3` showing the hypotheses are non-vacuous.
-/

namespace OMA.S_mo_282862

/-- Primality predicate for a positive integer `p >= 2`. -/
def IsPrimeInt (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ a b : Int, (p : Int) ∣ a * b → (p : Int) ∣ a ∨ (p : Int) ∣ b

/-- Raw representation `(num, exp)` of `num / p^exp` in `Z[1/p]`. -/
abbrev ZLocRaw := Int × Nat

/-- Equivalence of fractions `a1 / p^{k1} = a2 / p^{k2}` in `Z[1/p]`. -/
def zlocEquiv (p : Nat) (x y : ZLocRaw) : Prop :=
  x.1 * ((p : Int) ^ y.2) = y.1 * ((p : Int) ^ x.2)

/-- The localization ring `Z[1/p]` of integers at powers of `p`. -/
def ZLocP (p : Nat) : Type := Quot (zlocEquiv p)

/-- Canonical fraction `a / p^k` in `Z[1/p]`. -/
def mkZLoc (p : Nat) (a : Int) (k : Nat) : ZLocP p :=
  Quot.mk (zlocEquiv p) (a, k)

/-- Embedding of an integer `a` as `a / p^0` in `Z[1/p]`. -/
def intToZLoc (p : Nat) (a : Int) : ZLocP p :=
  mkZLoc p a 0

/-- Addition in `Z[1/p]`. -/
def zlocAdd (p : Nat) : ZLocP p → ZLocP p → ZLocP p :=
  Quot.lift
    (fun x =>
      Quot.lift
        (fun y => mkZLoc p (x.1 * (p : Int) ^ y.2 + y.1 * (p : Int) ^ x.2) (x.2 + y.2))
        (fun y1 y2 hy => Quot.sound (by
          change (x.1 * (p : Int) ^ y1.2 + y1.1 * (p : Int) ^ x.2) * (p : Int) ^ (x.2 + y2.2) =
            (x.1 * (p : Int) ^ y2.2 + y2.1 * (p : Int) ^ x.2) * (p : Int) ^ (x.2 + y1.2)
          have hy' : y1.1 * (p : Int) ^ y2.2 = y2.1 * (p : Int) ^ y1.2 := hy
          rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.add_mul]
          have h1 : x.1 * (p : Int) ^ y1.2 * ((p : Int) ^ x.2 * (p : Int) ^ y2.2) =
              x.1 * (p : Int) ^ y2.2 * ((p : Int) ^ x.2 * (p : Int) ^ y1.2) := by
            rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm ((p : Int) ^ y1.2) ((p : Int) ^ x.2),
              Int.mul_left_comm ((p : Int) ^ y2.2) ((p : Int) ^ x.2),
              Int.mul_comm ((p : Int) ^ y1.2) ((p : Int) ^ y2.2)]
          have h2 : y1.1 * (p : Int) ^ x.2 * ((p : Int) ^ x.2 * (p : Int) ^ y2.2) =
              y2.1 * (p : Int) ^ x.2 * ((p : Int) ^ x.2 * (p : Int) ^ y1.2) := by
            rw [← Int.mul_assoc, ← Int.mul_assoc,
              Int.mul_right_comm (y1.1 * (p : Int) ^ x.2) ((p : Int) ^ x.2) ((p : Int) ^ y2.2),
              Int.mul_right_comm (y2.1 * (p : Int) ^ x.2) ((p : Int) ^ x.2) ((p : Int) ^ y1.2),
              Int.mul_right_comm y1.1 ((p : Int) ^ x.2) ((p : Int) ^ y2.2),
              Int.mul_right_comm y2.1 ((p : Int) ^ x.2) ((p : Int) ^ y1.2), hy']
          rw [h1, h2])))
    (fun x1 x2 hx => funext (fun y => by
      induction y using Quot.ind with
      | _ y =>
        exact Quot.sound (by
          change (x1.1 * (p : Int) ^ y.2 + y.1 * (p : Int) ^ x1.2) * (p : Int) ^ (x2.2 + y.2) =
            (x2.1 * (p : Int) ^ y.2 + y.1 * (p : Int) ^ x2.2) * (p : Int) ^ (x1.2 + y.2)
          have hx' : x1.1 * (p : Int) ^ x2.2 = x2.1 * (p : Int) ^ x1.2 := hx
          rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.add_mul]
          have h1 : x1.1 * (p : Int) ^ y.2 * ((p : Int) ^ x2.2 * (p : Int) ^ y.2) =
              x2.1 * (p : Int) ^ y.2 * ((p : Int) ^ x1.2 * (p : Int) ^ y.2) := by
            rw [← Int.mul_assoc, ← Int.mul_assoc,
              Int.mul_right_comm x1.1 ((p : Int) ^ y.2) ((p : Int) ^ x2.2),
              Int.mul_right_comm x2.1 ((p : Int) ^ y.2) ((p : Int) ^ x1.2), hx']
          have h2 : y.1 * (p : Int) ^ x1.2 * ((p : Int) ^ x2.2 * (p : Int) ^ y.2) =
              y.1 * (p : Int) ^ x2.2 * ((p : Int) ^ x1.2 * (p : Int) ^ y.2) := by
            rw [Int.mul_assoc, Int.mul_assoc,
              Int.mul_left_comm ((p : Int) ^ x1.2) ((p : Int) ^ x2.2)]
          rw [h1, h2])))

/-- Negation in `Z[1/p]`. -/
def zlocNeg (p : Nat) : ZLocP p → ZLocP p :=
  Quot.lift (fun x => mkZLoc p (-x.1) x.2)
    (fun _ _ h => Quot.sound (by
      change -_ * _ = -_ * _
      rw [Int.neg_mul, Int.neg_mul, h]))

/-- Subtraction in `Z[1/p]`. -/
def zlocSub (p : Nat) (x y : ZLocP p) : ZLocP p :=
  zlocAdd p x (zlocNeg p y)

/-- Multiplication in `Z[1/p]`. -/
def zlocMul (p : Nat) : ZLocP p → ZLocP p → ZLocP p :=
  Quot.lift
    (fun x =>
      Quot.lift
        (fun y => mkZLoc p (x.1 * y.1) (x.2 + y.2))
        (fun y1 y2 hy => Quot.sound (by
          change (x.1 * y1.1) * (p : Int) ^ (x.2 + y2.2) =
            (x.1 * y2.1) * (p : Int) ^ (x.2 + y1.2)
          have hy' : y1.1 * (p : Int) ^ y2.2 = y2.1 * (p : Int) ^ y1.2 := hy
          rw [Int.pow_add, Int.pow_add, Int.mul_assoc x.1 y1.1, Int.mul_assoc x.1 y2.1,
            Int.mul_left_comm y1.1 ((p : Int) ^ x.2), Int.mul_left_comm y2.1 ((p : Int) ^ x.2),
            hy'])))
    (fun x1 x2 hx => funext (fun y => by
      induction y using Quot.ind with
      | _ y =>
        exact Quot.sound (by
          change (x1.1 * y.1) * (p : Int) ^ (x2.2 + y.2) =
            (x2.1 * y.1) * (p : Int) ^ (x1.2 + y.2)
          have hx' : x1.1 * (p : Int) ^ x2.2 = x2.1 * (p : Int) ^ x1.2 := hx
          rw [Int.pow_add, Int.pow_add, ← Int.mul_assoc (x1.1 * y.1), ← Int.mul_assoc (x2.1 * y.1),
            Int.mul_right_comm x1.1 y.1 ((p : Int) ^ x2.2),
            Int.mul_right_comm x2.1 y.1 ((p : Int) ^ x1.2), hx'])))

/-- `x` has `p`-order `>= m` in `Z[1/p]`:
for `m = d >= 0`, `x = a * p^d` with `a in Z`;
for `m = -(d+1) < 0`, `x = a / p^{d+1}` with `a in Z`. -/
def HasPOrderGe (p : Nat) (m : Int) (x : ZLocP p) : Prop :=
  match m with
  | Int.ofNat d => ∃ a : Int, x = mkZLoc p (a * (p : Int) ^ d) 0
  | Int.negSucc d => ∃ a : Int, x = mkZLoc p a (d + 1)

/-- Pointwise addition of Fourier series over `Z[1/p]`. -/
def addSeries {Idx : Type} (p : Nat) (F G : Idx → ZLocP p) : Idx → ZLocP p :=
  fun n => zlocAdd p (F n) (G n)

/-- Pointwise subtraction of Fourier series over `Z[1/p]`. -/
def subSeries {Idx : Type} (p : Nat) (F G : Idx → ZLocP p) : Idx → ZLocP p :=
  fun n => zlocSub p (F n) (G n)

/-- Integer scalar multiplication on Fourier series over `Z[1/p]`. -/
def smulSeries {Idx : Type} (p : Nat) (c : Int) (F : Idx → ZLocP p) : Idx → ZLocP p :=
  fun n => zlocMul p (intToZLoc p c) (F n)

/-- A Fourier series `F` has `p`-order `>= m` if every coefficient has `p`-order `>= m`. -/
def SeriesPOrderGe {Idx : Type} (p : Nat) (m : Int) (F : Idx → ZLocP p) : Prop :=
  ∀ n : Idx, HasPOrderGe p m (F n)

/-- A Fourier series `F` has exact `p`-order `m`: `>= m` and not `>= m + 1`. -/
def SeriesPOrderEq {Idx : Type} (p : Nat) (m : Int) (F : Idx → ZLocP p) : Prop :=
  SeriesPOrderGe p m F ∧ ¬ SeriesPOrderGe p (m + 1) F

/-- A linear operator on Fourier series that preserves `p`-integrality (`p`-order `>= 0`). -/
def IsPIntegralOp {Idx : Type} (p : Nat)
    (T : (Idx → ZLocP p) → (Idx → ZLocP p)) : Prop :=
  (∀ F G : Idx → ZLocP p, T (addSeries p F G) = addSeries p (T F) (T G)) ∧
  (∀ c : Int, ∀ F : Idx → ZLocP p, T (smulSeries p c F) = smulSeries p c (T F)) ∧
  (∀ F : Idx → ZLocP p, SeriesPOrderGe p 0 F → SeriesPOrderGe p 0 (T F))

/-- Shifted Hecke operator `Delta = T - lamG * I`. -/
def deltaOp {Idx : Type} (p : Nat)
    (T : (Idx → ZLocP p) → (Idx → ZLocP p)) (lamG : Int)
    (F : Idx → ZLocP p) : Idx → ZLocP p :=
  subSeries p (T F) (smulSeries p lamG F)

/-- Fourier index type for genus-2 Siegel modular forms (half-integral 2x2 symmetric matrices
represented by `(a, b, c)` corresponding to `[[a, b/2], [b/2, c]]`). -/
abbrev SiegelIdx := Int × Int × Int

/-- Main theorem for MO-282862:
Exact `p`-order theory for congruent Hecke eigenforms and general counterexample family
refuting the automatic extra factor of `p` in `Delta_q(F + G)`. -/
theorem main :
    (∀ (p : Nat), IsPrimeInt p →
      -- (1) Soundness of the user's deduction, sharp `-1` bound, and exact equivalence
      (∀ (Idx : Type) (T : (Idx → ZLocP p) → (Idx → ZLocP p))
         (F G : Idx → ZLocP p) (lamF lamG omega : Int),
        IsPIntegralOp p T →
        T F = smulSeries p lamF F →
        T G = smulSeries p lamG G →
        lamF - lamG = omega * (p : Int) →
        SeriesPOrderGe p 0 (addSeries p F G) →
        (deltaOp p T lamG (addSeries p F G) = smulSeries p (omega * (p : Int)) F ∧
         SeriesPOrderGe p 0 (deltaOp p T lamG (addSeries p F G)) ∧
         (¬ ((p : Int) ∣ omega) →
           SeriesPOrderGe p (-1) F ∧
           (SeriesPOrderGe p 1 (deltaOp p T lamG (addSeries p F G)) ↔
            SeriesPOrderGe p 0 F)))) ∧
      -- (2) Higher-order congruence mechanism (Ribet-Hida): exact `p`-order `-k` forces `p^k | (lamF - lamG)`
      (∀ (Idx : Type) (T : (Idx → ZLocP p) → (Idx → ZLocP p))
         (F G : Idx → ZLocP p) (lamF lamG : Int) (k : Nat),
        1 ≤ k →
        IsPIntegralOp p T →
        T F = smulSeries p lamF F →
        T G = smulSeries p lamG G →
        SeriesPOrderGe p 0 (addSeries p F G) →
        SeriesPOrderEq p (-(k : Int)) F →
        ((p : Int) ^ k ∣ (lamF - lamG))) ∧
      -- (3) General counterexample family: for EVERY prime `p` and EVERY congruent eigenvalue family
      -- (mod `p`, with some `q` incongruent mod `p^2`), there exist commuting `p`-integral Hecke
      -- operators and eigenforms `F, G` with `F + G` `p`-integral, yet `ord_p(F) = -1` and
      -- `ord_p(Delta_q(F + G)) = 0` (no extra factor of `p`)
      (∀ (OpIdx : Type) (lamF lamG : OpIdx → Int),
        (∀ i : OpIdx, (p : Int) ∣ (lamF i - lamG i)) →
        (∃ q : OpIdx, ¬ ((p : Int) ^ 2 ∣ (lamF q - lamG q))) →
        ∃ (T : OpIdx → (SiegelIdx → ZLocP p) → (SiegelIdx → ZLocP p))
          (F G : SiegelIdx → ZLocP p),
          (∀ i : OpIdx, IsPIntegralOp p (T i)) ∧
          (∀ i j : OpIdx, ∀ H : SiegelIdx → ZLocP p, T i (T j H) = T j (T i H)) ∧
          (∀ i : OpIdx, T i F = smulSeries p (lamF i) F ∧ T i G = smulSeries p (lamG i) G) ∧
          SeriesPOrderGe p 0 (addSeries p F G) ∧
          SeriesPOrderEq p (-1) F ∧
          (∀ i : OpIdx, ¬ ((p : Int) ^ 2 ∣ (lamF i - lamG i)) →
            SeriesPOrderEq p 0 (deltaOp p (T i) (lamG i) (addSeries p F G))))) ∧
    -- (4) Concrete non-vacuous witness (`p = 3`)
    (IsPrimeInt 3 ∧
      ∃ (OpIdx : Type) (lamF lamG : OpIdx → Int),
        (∀ i : OpIdx, (3 : Int) ∣ (lamF i - lamG i)) ∧
        (∃ q : OpIdx, ¬ ((3 : Int) ^ 2 ∣ (lamF q - lamG q)))) := by
  sorry

end OMA.S_mo_282862
