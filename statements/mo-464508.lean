import Mathlib.Algebra.Field.Defs

namespace OMA.S_mo_464508

/-!
# Nilpotent Orbits in Characteristic 0 vs. Positive Characteristic (mo-464508)

Formalization of the characteristic-independence of nilpotent orbits for `gl_n` / `sl_n`
via Jordan partitions, integral Jacobson-Morozov `sl_2`-triples and good-characteristic
exponential automorphisms, and the necessity of large characteristic via `sp_4` at `p = 2`.
-/

/-- Square `n × n` matrices over `K`. -/
def Mat (n : Nat) (K : Type) : Type := Fin n → Fin n → K

/-- Zero matrix. -/
def matZero {n : Nat} {K : Type} [Field K] : Mat n K := fun _ _ => 0

/-- Identity matrix. -/
def matId {n : Nat} {K : Type} [Field K] : Mat n K :=
  fun i j => if i = j then 1 else 0

/-- Matrix addition. -/
def matAdd {n : Nat} {K : Type} [Field K] (A B : Mat n K) : Mat n K :=
  fun i j => A i j + B i j

/-- Matrix negation. -/
def matNeg {n : Nat} {K : Type} [Field K] (A : Mat n K) : Mat n K :=
  fun i j => -A i j

/-- Matrix subtraction. -/
def matSub {n : Nat} {K : Type} [Field K] (A B : Mat n K) : Mat n K :=
  fun i j => A i j - B i j

/-- Scalar multiplication on matrices. -/
def matScale {n : Nat} {K : Type} [Field K] (c : K) (A : Mat n K) : Mat n K :=
  fun i j => c * A i j

/-- Matrix transpose. -/
def matTrans {n : Nat} {K : Type} (A : Mat n K) : Mat n K :=
  fun i j => A j i

/-- Finite sum over `Fin m`. -/
def finSum {m : Nat} {K : Type} [Field K] (f : Fin m → K) : K :=
  match m with
  | 0 => 0
  | m + 1 => finSum (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨m, Nat.lt_succ_self m⟩

/-- Matrix multiplication. -/
def matMul {n : Nat} {K : Type} [Field K] (A B : Mat n K) : Mat n K :=
  fun i j => finSum (fun k : Fin n => A i k * B k j)

/-- Matrix power `A^r`. -/
def matPow {n : Nat} {K : Type} [Field K] (A : Mat n K) : Nat → Mat n K
  | 0 => matId
  | r + 1 => matMul (matPow A r) A

/-- Matrix trace. -/
def matTrace {n : Nat} {K : Type} [Field K] (A : Mat n K) : K :=
  finSum (fun i : Fin n => A i i)

/-- Lie bracket `[A, B] = AB - BA`. -/
def matBracket {n : Nat} {K : Type} [Field K] (A B : Mat n K) : Mat n K :=
  matSub (matMul A B) (matMul B A)

/-- A matrix `X` is nilpotent if `X^r = 0` for some `r`. -/
def IsNilpotent {n : Nat} {K : Type} [Field K] (X : Mat n K) : Prop :=
  ∃ r : Nat, matPow X r = matZero

/-- Two matrices are conjugate under `GL_n(K)`. -/
def IsConj {n : Nat} {K : Type} [Field K] (A B : Mat n K) : Prop :=
  ∃ P Q : Mat n K, matMul P Q = matId ∧ matMul Q P = matId ∧ matMul P (matMul A Q) = B

/-- Descending list of strictly positive integers. -/
def IsDescPos : List Nat → Prop
  | [] => True
  | [a] => 0 < a
  | a :: b :: rest => b ≤ a ∧ 0 < a ∧ IsDescPos (b :: rest)

/-- Sum of a list of natural numbers. -/
def listSum : List Nat → Nat
  | [] => 0
  | a :: rest => a + listSum rest

/-- Partitions of `n`. -/
def Partition (n : Nat) : Type :=
  { parts : List Nat // IsDescPos parts ∧ listSum parts = n }

/-- Boolean indicator for the superdiagonal entries of Jordan blocks given by `parts`. -/
def inJordanSuper : List Nat → Nat → Nat → Nat → Bool
  | [], _, _, _ => false
  | a :: rest, off, i, j =>
      if off ≤ i ∧ i + 1 < off + a ∧ j = i + 1 then true
      else inJordanSuper rest (off + a) i j

/-- Canonical Jordan nilpotent matrix `J_λ` over `K` (defined over `ℤ` and base-changed). -/
def jordanMat {n : Nat} {K : Type} [Field K] (lam : Partition n) : Mat n K :=
  fun i j => if inJordanSuper lam.val 0 i.val j.val then 1 else 0

/-- Integral Jacobson-Morozov diagonal entry for `h_λ`. -/
def jmHEntry {K : Type} [Field K] : List Nat → Nat → Nat → K
  | [], _, _ => 0
  | a :: rest, off, i =>
      if off ≤ i ∧ i < off + a then
        ((a - 1 : Nat) : K) - (2 : K) * ((i - off : Nat) : K)
      else jmHEntry rest (off + a) i

/-- Integral Jacobson-Morozov subdiagonal entry for `f_λ`. -/
def jmFEntry {K : Type} [Field K] : List Nat → Nat → Nat → Nat → K
  | [], _, _, _ => 0
  | a :: rest, off, i, j =>
      if off ≤ j ∧ j + 1 < off + a ∧ i = j + 1 then
        (((j - off + 1) * (a - 1 - (j - off)) : Nat) : K)
      else jmFEntry rest (off + a) i j

/-- Integral `sl_2`-triple element `e_λ = jordanMat λ`. -/
def jmE {n : Nat} {K : Type} [Field K] (lam : Partition n) : Mat n K :=
  jordanMat lam

/-- Integral `sl_2`-triple element `h_λ`. -/
def jmH {n : Nat} {K : Type} [Field K] (lam : Partition n) : Mat n K :=
  fun i j => if i = j then jmHEntry lam.val 0 i.val else 0

/-- Integral `sl_2`-triple element `f_λ`. -/
def jmF {n : Nat} {K : Type} [Field K] (lam : Partition n) : Mat n K :=
  fun i j => jmFEntry lam.val 0 i.val j.val

/-- Definition of an `sl_2`-triple `(e, h, f)` for a bracket. -/
def IsSL2Triple {n : Nat} {K : Type} [Field K]
    (bracket : Mat n K → Mat n K → Mat n K) (e h f : Mat n K) : Prop :=
  bracket h e = matScale (2 : K) e ∧
  bracket h f = matScale (-(2 : K)) f ∧
  bracket e f = h

/-- Iterated adjoint operator `(ad e)^k(x)`. -/
def adPow {n : Nat} {K : Type} [Field K] (e : Mat n K) : Nat → Mat n K → Mat n K
  | 0, x => x
  | k + 1, x => matBracket e (adPow e k x)

/-- Factorial of a natural number. -/
def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

/-- Truncated exponential `∑_{j < M} (ad e)^j(x) / j!`. -/
def expAd {n : Nat} {K : Type} [Field K] (M : Nat) (e x : Mat n K) : Mat n K :=
  match M with
  | 0 => matZero
  | m + 1 =>
      matAdd (expAd m e x) (matScale ((natFact m : K)⁻¹) (adPow e m x))

/-- Standard `4 × 4` symplectic form `Ω`. -/
def omega4 {K : Type} [Field K] : Mat 4 K :=
  fun i j =>
    if i.val < 2 ∧ j.val = i.val + 2 then 1
    else if j.val < 2 ∧ i.val = j.val + 2 then -1
    else 0

/-- Symplectic Lie algebra `sp_4(K)` predicate: `X^T Ω + Ω X = 0`. -/
def IsSp4 {K : Type} [Field K] (X : Mat 4 K) : Prop :=
  matAdd (matMul (matTrans X) omega4) (matMul omega4 X) = matZero

/-- Root nilpotent `E_{13}` in `sp_4(K)`. -/
def sp4RootE13 {K : Type} [Field K] : Mat 4 K :=
  fun i j => if i.val = 0 ∧ j.val = 2 then 1 else 0

/-- Cartan element `E_{11} - E_{33}` in `sp_4(K)`. -/
def sp4RootH13 {K : Type} [Field K] : Mat 4 K :=
  fun i j =>
    if i.val = 0 ∧ j.val = 0 then 1
    else if i.val = 2 ∧ j.val = 2 then -1
    else 0

/-- Opposite root nilpotent `E_{31}` in `sp_4(K)`. -/
def sp4RootF13 {K : Type} [Field K] : Mat 4 K :=
  fun i j => if i.val = 2 ∧ j.val = 0 then 1 else 0

/-- Extra nilpotent element `E_{11} + E_{13} + E_{31} + E_{33}` appearing in `sp_4` in char 2. -/
def sp4ExtraNilp {K : Type} [Field K] : Mat 4 K :=
  fun i j => if (i.val = 0 ∨ i.val = 2) ∧ (j.val = 0 ∨ j.val = 2) then 1 else 0

/--
Main theorem for `mo-464508`:
1. Characteristic-independent Jordan classification of nilpotent orbits in `gl_n(K)` and `sl_n(K)`:
   every canonical representative `jordanMat λ` is traceless and nilpotent over every field `K`,
   and every nilpotent matrix over any field `K` is conjugate to `jordanMat λ` for a unique
   partition `λ : Partition n` (giving a canonical bijection between nilpotent orbits in char 0
   and any positive characteristic).
2. Integral Jacobson-Morozov `sl_2`-triples and good-characteristic exponential automorphisms:
   `(jmE λ, jmH λ, jmF λ)` is an `sl_2`-triple in `sl_n(K)` over every field `K`, and when
   `j! ≠ 0` in `K` for all `j < 2m` and `e^m = 0`, `expAd (2m) e` is a Lie algebra automorphism
   preserving `matBracket`, `matTrace`, and `IsNilpotent`.
3. Necessity of large characteristic for general reductive groups (`sp_4`):
   when `2 ≠ 0`, `sp_4(K)` elements are traceless, `sp4RootE13` extends to a nondegenerate
   `sl_2`-triple in `sp_4(K)`, and `sp4ExtraNilp ∉ sp_4(K)`; when `2 = 0` (char 2),
   `sp4ExtraNilp` is a nilpotent element of `sp_4(K)` and no `h` can give `[h, e] = 2e ≠ 0`.
-/
theorem main :
    (∀ (n : Nat) (K : Type) [Field K] [DecidableEq K],
      (∀ lam : Partition n,
        matTrace (jordanMat (K := K) lam) = 0 ∧
        matPow (jordanMat (K := K) lam) n = matZero) ∧
      (∀ X : Mat n K, IsNilpotent X →
        ∃ lam : Partition n, IsConj X (jordanMat (K := K) lam) ∧
          ∀ mu : Partition n, IsConj X (jordanMat (K := K) mu) → mu = lam)) ∧
    (∀ (n : Nat) (K : Type) [Field K] (lam : Partition n),
      IsSL2Triple (matBracket (n := n) (K := K)) (jmE lam) (jmH lam) (jmF lam) ∧
      matTrace (jmE (K := K) lam) = 0 ∧
      matTrace (jmH (K := K) lam) = 0 ∧
      matTrace (jmF (K := K) lam) = 0) ∧
    (∀ (n m : Nat) (K : Type) [Field K],
      (∀ j : Nat, j < 2 * m → (natFact j : K) ≠ 0) →
      ∀ e : Mat n K, matPow e m = matZero →
        (∀ x y : Mat n K,
          expAd (2 * m) e (matBracket x y) =
            matBracket (expAd (2 * m) e x) (expAd (2 * m) e y)) ∧
        (∀ x : Mat n K, expAd (2 * m) e (expAd (2 * m) (matNeg e) x) = x) ∧
        (∀ x : Mat n K, matTrace (expAd (2 * m) e x) = matTrace x) ∧
        (∀ x : Mat n K, IsNilpotent x → IsNilpotent (expAd (2 * m) e x))) ∧
    (∀ (K : Type) [Field K],
      ((2 : K) ≠ 0 →
        (∀ X : Mat 4 K, IsSp4 X → matTrace X = 0) ∧
        IsSp4 (sp4RootE13 (K := K)) ∧ IsSp4 (sp4RootH13 (K := K)) ∧ IsSp4 (sp4RootF13 (K := K)) ∧
        IsSL2Triple (matBracket (n := 4) (K := K)) sp4RootE13 sp4RootH13 sp4RootF13 ∧
        sp4RootH13 (K := K) ≠ matZero ∧
        matBracket (sp4RootH13 (K := K)) sp4RootE13 ≠ matZero ∧
        ¬ IsSp4 (sp4ExtraNilp (K := K))) ∧
      ((2 : K) = 0 →
        IsSp4 (sp4ExtraNilp (K := K)) ∧
        matPow (sp4ExtraNilp (K := K)) 2 = matZero ∧
        ∀ e h : Mat 4 K, matBracket h e = matScale (2 : K) e → matBracket h e = matZero)) := by
  sorry

end OMA.S_mo_464508
