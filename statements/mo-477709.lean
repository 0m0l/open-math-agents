import Mathlib.Init

namespace OMA.S_mo_477709

abbrev PolyIdx (r : Nat) := Fin r → Nat

abbrev ExtIdx (r : Nat) := Fin r → Bool

abbrev BKChain (r : Nat) := PolyIdx r → ExtIdx r → Int

def sumFin : (m : Nat) → (Fin m → Int) → Int
  | 0, _ => 0
  | m + 1, f => sumFin m (fun i => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩

def sumFinNat : (m : Nat) → (Fin m → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => sumFinNat m (fun i => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩

def sumNatRange : Nat → (Nat → Int) → Int
  | 0, f => f 0
  | k + 1, f => sumNatRange k f + f (k + 1)

def extDeg {r : Nat} (deg : Fin r → Nat) (S : ExtIdx r) : Nat :=
  sumFinNat r (fun i => if S i then deg i else 0)

def polyDeg {r : Nat} (deg : Fin r → Nat) (α : PolyIdx r) : Nat :=
  sumFinNat r (fun i => α i * (deg i + 1))

def koszulCount : (m : Nat) → (Fin m → Bool) → Nat → Nat
  | 0, _, _ => 0
  | m + 1, S, bound =>
    koszulCount m (fun i => S i.castSucc) bound +
      (if m < bound && S ⟨m, Nat.lt_succ_self m⟩ then 1 else 0)

def koszulSign {r : Nat} (i : Fin r) (S : ExtIdx r) : Int :=
  if koszulCount r S i.val % 2 = 0 then 1 else -1

def incPoly {r : Nat} (i : Fin r) (α : PolyIdx r) : PolyIdx r :=
  fun j => if j = i then α j + 1 else α j

def decPoly {r : Nat} (i : Fin r) (α : PolyIdx r) : PolyIdx r :=
  fun j => if j = i then α j - 1 else α j

def setExt {r : Nat} (i : Fin r) (b : Bool) (S : ExtIdx r) : ExtIdx r :=
  fun j => if j = i then b else S j

def firstActiveAux {r : Nat} (α : PolyIdx r) (S : ExtIdx r) :
    (m : Nat) → m ≤ r → Option (Fin r)
  | 0, _ => none
  | m + 1, hm =>
    match firstActiveAux α S m (Nat.le_of_succ_le hm) with
    | some j => some j
    | none =>
      let j : Fin r := ⟨m, hm⟩
      if α j > 0 || S j then some j else none

def firstActive (r : Nat) (α : PolyIdx r) (S : ExtIdx r) : Option (Fin r) :=
  firstActiveAux α S r (Nat.le_refl r)

def isZeroBasis {r : Nat} (α : PolyIdx r) (S : ExtIdx r) : Prop :=
  (∀ i : Fin r, α i = 0) ∧ (∀ i : Fin r, S i = false)

def bkZero {r : Nat} : BKChain r := fun _ _ => 0

def bkAdd {r : Nat} (c1 c2 : BKChain r) : BKChain r :=
  fun α S => c1 α S + c2 α S

def borelDiff {r : Nat} (c : BKChain r) : BKChain r :=
  fun α S =>
    sumFin r (fun i =>
      if !S i && decide (α i ≥ 1) then
        koszulSign i S * c (decPoly i α) (setExt i true S)
      else 0)

def borelHomotopy {r : Nat} (c : BKChain r) : BKChain r :=
  fun α S =>
    match firstActive r α S with
    | none => 0
    | some i0 => if S i0 then c (incPoly i0 α) (setExt i0 false S) else 0

def inclExt {r R : Nat} (S : ExtIdx r) : ExtIdx R :=
  fun j => if h : j.val < r then S ⟨j.val, h⟩ else false

def inclPoly {r R : Nat} (α : PolyIdx r) : PolyIdx R :=
  fun j => if h : j.val < r then α ⟨j.val, h⟩ else 0

def extBetti : (m : Nat) → (Fin m → Nat) → Nat → Nat
  | 0, _, q => if q = 0 then 1 else 0
  | m + 1, deg, q =>
    let d := deg ⟨m, Nat.lt_succ_self m⟩
    extBetti m (fun i => deg i.castSucc) q +
      (if q ≥ d then extBetti m (fun i => deg i.castSucc) (q - d) else 0)

def extEulerCoeff : (m : Nat) → (Fin m → Nat) → Nat → Int
  | 0, _, w => if w = 0 then 1 else 0
  | m + 1, deg, w =>
    let e := deg ⟨m, Nat.lt_succ_self m⟩ + 1
    extEulerCoeff m (fun i => deg i.castSucc) w -
      (if w ≥ e then extEulerCoeff m (fun i => deg i.castSucc) (w - e) else 0)

def polyBettiStep (d : Nat) (prev : Nat → Nat) : Nat → Nat
  | 0 => prev 0
  | p + 1 =>
    if p + 1 ≥ d + 1 then
      prev (p + 1) + polyBettiStep d prev (p - d)
    else
      prev (p + 1)

def polyBetti : (m : Nat) → (Fin m → Nat) → Nat → Nat
  | 0, _, p => if p = 0 then 1 else 0
  | m + 1, deg, p =>
    polyBettiStep (deg ⟨m, Nat.lt_succ_self m⟩) (polyBetti m (fun i => deg i.castSucc)) p

def borelConv (m : Nat) (deg : Fin m → Nat) (w : Nat) : Int :=
  sumNatRange w (fun a => (polyBetti m deg a : Int) * extEulerCoeff m deg (w - a))

def unitaryDeg (r : Nat) : Fin r → Nat := fun i => 2 * i.val + 1

def symplecticDeg (r : Nat) : Fin r → Nat := fun i => 4 * i.val + 3

def emDeg (r : Nat) (m : Fin r → Nat) : Fin r → Nat := fun i => 2 * m i + 1

/--
Borel transgression theorem (Mimura–Toda, *Topology of Lie Groups*, Theorem 2.7):
integral acyclicity of the Borel–Koszul complex `ℤ[y₁,…,yᵣ] ⊗ Λ(x₁,…,xᵣ)` via
an explicit contracting homotopy, universal Borel–Hilbert–Poincaré reciprocity,
exact range-`N` bijection/injection and `BG` polynomial isomorphism in degrees
`≤ N + 1` under generator stabilization, and certified non-compact/infinite-rank
families including `U(∞)`, `Sp(∞)`, and Eilenberg–MacLane topological abelian
groups `∏ K(ℤ, 2mᵢ + 1)`.
-/
theorem main :
    (∀ (r : Nat) (c : BKChain r),
      borelDiff (borelDiff c) = bkZero) ∧
    (∀ (r : Nat) (c : BKChain r) (α : PolyIdx r) (S : ExtIdx r),
      (isZeroBasis α S →
        bkAdd (borelDiff (borelHomotopy c)) (borelHomotopy (borelDiff c)) α S = 0) ∧
      (¬ isZeroBasis α S →
        bkAdd (borelDiff (borelHomotopy c)) (borelHomotopy (borelDiff c)) α S = c α S)) ∧
    (∀ (r : Nat) (c : BKChain r),
      borelDiff c = bkZero →
      ∀ (α : PolyIdx r) (S : ExtIdx r),
        ¬ isZeroBasis α S →
        borelDiff (borelHomotopy c) α S = c α S) ∧
    (∀ (m : Nat) (deg : Fin m → Nat) (w : Nat),
      borelConv m deg w = if w = 0 then 1 else 0) ∧
    (∀ (r R N : Nat) (hr : r ≤ R) (deg : Fin r → Nat) (deg' : Fin R → Nat),
      (∀ i : Fin r, deg' ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩ = deg i) →
      (∀ j : Fin R, j.val ≥ r → deg' j > N) →
      (∀ S1 S2 : ExtIdx r, inclExt (R := R) S1 = inclExt (R := R) S2 → S1 = S2) ∧
      (∀ S : ExtIdx r, extDeg deg' (inclExt (R := R) S) = extDeg deg S) ∧
      (∀ S' : ExtIdx R, extDeg deg' S' ≤ N →
        ∃ S : ExtIdx r, inclExt (R := R) S = S') ∧
      (∀ α1 α2 : PolyIdx r, inclPoly (R := R) α1 = inclPoly (R := R) α2 → α1 = α2) ∧
      (∀ α : PolyIdx r, polyDeg deg' (inclPoly (R := R) α) = polyDeg deg α) ∧
      (∀ α' : PolyIdx R, polyDeg deg' α' ≤ N + 1 →
        ∃ α : PolyIdx r, inclPoly (R := R) α = α') ∧
      (∀ q : Nat, extBetti r deg q ≤ extBetti R deg' q) ∧
      (∀ q : Nat, q ≤ N → extBetti R deg' q = extBetti r deg q) ∧
      (∀ p : Nat, polyBetti r deg p ≤ polyBetti R deg' p) ∧
      (∀ p : Nat, p ≤ N + 1 → polyBetti R deg' p = polyBetti r deg p)) ∧
    (∀ (r R N : Nat),
      r ≤ R →
      N < 2 * r + 1 →
      (∀ q : Nat, q ≤ N → extBetti R (unitaryDeg R) q = extBetti r (unitaryDeg r) q) ∧
      (∀ p : Nat, p ≤ N + 1 → polyBetti R (unitaryDeg R) p = polyBetti r (unitaryDeg r) p)) ∧
    (∀ (r R N : Nat),
      r ≤ R →
      N < 4 * r + 3 →
      (∀ q : Nat, q ≤ N → extBetti R (symplecticDeg R) q = extBetti r (symplecticDeg r) q) ∧
      (∀ p : Nat, p ≤ N + 1 → polyBetti R (symplecticDeg R) p = polyBetti r (symplecticDeg r) p)) ∧
    (∀ (r R N : Nat) (hr : r ≤ R) (m : Fin r → Nat) (m' : Fin R → Nat),
      (∀ i : Fin r, m' ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩ = m i) →
      (∀ j : Fin R, j.val ≥ r → 2 * m' j + 1 > N) →
      (∀ q : Nat, q ≤ N → extBetti R (emDeg R m') q = extBetti r (emDeg r m) q) ∧
      (∀ p : Nat, p ≤ N + 1 → polyBetti R (emDeg R m') p = polyBetti r (emDeg r m) p)) ∧
    (extBetti 3 (unitaryDeg 3) 4 = 1 ∧
     extBetti 3 (unitaryDeg 3) 9 = 1 ∧
     polyBetti 3 (unitaryDeg 3) 6 = 3 ∧
     polyBetti 3 (unitaryDeg 3) 12 = 7 ∧
     extBetti 2 (symplecticDeg 2) 10 = 1 ∧
     polyBetti 2 (symplecticDeg 2) 8 = 2 ∧
     polyBetti 2 (symplecticDeg 2) 16 = 3) := by
  sorry

end OMA.S_mo_477709
