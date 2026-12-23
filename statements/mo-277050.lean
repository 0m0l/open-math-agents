import Mathlib.Init

namespace OMA.S_mo_277050

abbrev MultiIdx (n : Nat) := Fin (n + 1) → Nat

abbrev Poly (n : Nat) := MultiIdx n → Int

abbrev NForm (n : Nat) := Fin (n + 1) → Poly n

abbrev NM1Form (n : Nat) := Fin (n + 1) → Fin (n + 1) → Poly n

def sumFin : (m : Nat) → (Fin m → Int) → Int
  | 0, _ => 0
  | m + 1, f => sumFin m (fun i => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩

def sumFinNat : (m : Nat) → (Fin m → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => sumFinNat m (fun i => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩

def sumNatRange : Nat → (Nat → Int) → Int
  | 0, f => f 0
  | k + 1, f => sumNatRange k f + f (k + 1)

def sumBox : (k : Nat) → (Fin k → Nat) → ((Fin k → Nat) → Int) → Int
  | 0, _, f => f Fin.elim0
  | k + 1, γ, f =>
    sumNatRange (γ ⟨k, Nat.lt_succ_self k⟩) (fun a =>
      sumBox k (fun i => γ i.castSucc) (fun β =>
        f (fun i => if h : i.val < k then β ⟨i.val, h⟩ else a)))

def beqFinNat : (m : Nat) → (Fin m → Nat) → (Fin m → Nat) → Bool
  | 0, _, _ => true
  | m + 1, α, β =>
    beqFinNat m (fun i => α i.castSucc) (fun i => β i.castSucc) &&
      (α ⟨m, Nat.lt_succ_self m⟩ == β ⟨m, Nat.lt_succ_self m⟩)

def mdeg {n : Nat} (α : MultiIdx n) : Nat :=
  sumFinNat (n + 1) α

def zeroIdx {n : Nat} : MultiIdx n := fun _ => 0

def singleIdx {n : Nat} (j : Fin (n + 1)) (e : Nat) : MultiIdx n :=
  fun i => if i = j then e else 0

def incIdx {n : Nat} (j : Fin (n + 1)) (α : MultiIdx n) : MultiIdx n :=
  fun i => if i = j then α i + 1 else α i

def decIdx {n : Nat} (j : Fin (n + 1)) (α : MultiIdx n) : MultiIdx n :=
  fun i => if i = j then α i - 1 else α i

def subAtIdx {n : Nat} (j : Fin (n + 1)) (s : Nat) (α : MultiIdx n) : MultiIdx n :=
  fun i => if i = j then α i - s else α i

def polyZero {n : Nat} : Poly n := fun _ => 0

def polyOne {n : Nat} : Poly n := fun α => if beqFinNat (n + 1) α zeroIdx then 1 else 0

def polyMono {n : Nat} (α : MultiIdx n) : Poly n :=
  fun β => if beqFinNat (n + 1) β α then 1 else 0

def polyAdd {n : Nat} (P Q : Poly n) : Poly n := fun α => P α + Q α

def polySub {n : Nat} (P Q : Poly n) : Poly n := fun α => P α - Q α

def polyNeg {n : Nat} (P : Poly n) : Poly n := fun α => -P α

def polySmul {n : Nat} (c : Int) (P : Poly n) : Poly n := fun α => c * P α

def mulVar {n : Nat} (j : Fin (n + 1)) (P : Poly n) : Poly n :=
  fun α => if α j = 0 then 0 else P (decIdx j α)

def pderiv {n : Nat} (j : Fin (n + 1)) (P : Poly n) : Poly n :=
  fun α => ((α j + 1 : Nat) : Int) * P (incIdx j α)

def polyMul {n : Nat} (P Q : Poly n) : Poly n :=
  fun γ => sumBox (n + 1) γ (fun α => P α * Q (fun i => γ i - α i))

def isHomog {n : Nat} (m : Nat) (P : Poly n) : Prop :=
  ∀ α, P α ≠ 0 → mdeg α = m

def eulerOp {n : Nat} (P : Poly n) : Poly n :=
  fun α => sumFin (n + 1) (fun j => mulVar j (pderiv j P) α)

def restrict0 {n : Nat} (P : Poly n) : Poly n :=
  fun α => if α ⟨0, Nat.zero_lt_succ n⟩ = 0 then P α else 0

def eulerForm {n : Nat} : NForm n :=
  fun m => mulVar m polyOne

def scaleNForm {n : Nat} (P : Poly n) (ω : NForm n) : NForm n :=
  fun m => polyMul P (ω m)

def extDerivN {n : Nat} (ω : NForm n) : Poly n :=
  fun α => sumFin (n + 1) (fun m => pderiv m (ω m) α)

def isSkewNM1 {n : Nat} (B : NM1Form n) : Prop :=
  (∀ i, B i i = polyZero) ∧ (∀ i j, B j i = polyNeg (B i j))

def iotaEuler {n : Nat} (A : NForm n) : NM1Form n :=
  fun i j => polySub (mulVar i (A j)) (mulVar j (A i))

def extDerivNM1 {n : Nat} (B : NM1Form n) : NForm n :=
  fun m α => sumFin (n + 1) (fun r => pderiv r (B r m) α)

def ratExtDerivNM1 {n : Nat} (F : Poly n) (k : Nat) (B : NM1Form n) : NForm n :=
  fun m α =>
    sumFin (n + 1) (fun r =>
      polySub (polyMul F (pderiv r (B r m)))
        (polySmul ((k - 1 : Nat) : Int) (polyMul (pderiv r F) (B r m))) α)

def jacComb {n : Nat} (F : Poly n) (A : NForm n) : Poly n :=
  fun α => sumFin (n + 1) (fun r => polyMul (A r) (pderiv r F) α)

def fermatPoly (n d : Nat) : Poly n :=
  fun α => sumFin (n + 1) (fun j => polyMono (singleIdx j d) α)

def fermatStepForm {n : Nat} (d : Nat) (j : Fin (n + 1)) (α : MultiIdx n) : NForm n :=
  fun m => if m = j then polyMono (subAtIdx j (d - 1) α) else polyZero

def reduceOneCoord {n : Nat} (d : Nat) (j : Fin (n + 1)) :
    Nat → Int → Nat → Nat → MultiIdx n → (Int × Nat) × Nat × MultiIdx n
  | 0, num, den, k, α => ((num, den), k, α)
  | fuel + 1, num, den, k, α =>
    if k < 2 || α j < d - 1 then
      ((num, den), k, α)
    else if α j = d - 1 then
      ((0, 1), k, α)
    else
      reduceOneCoord d j fuel
        (num * ((α j - d + 1 : Nat) : Int))
        (den * (d * (k - 1)))
        (k - 1)
        (subAtIdx j d α)

def reduceUpTo {n : Nat} (d : Nat) :
    (m : Nat) → m ≤ n + 1 → Int → Nat → Nat → MultiIdx n → (Int × Nat) × Nat × MultiIdx n
  | 0, _, num, den, k, α => ((num, den), k, α)
  | m + 1, hm, num, den, k, α =>
    let res := reduceUpTo d m (Nat.le_of_succ_le hm) num den k α
    let c := res.1
    let k1 := res.2.1
    let α1 := res.2.2
    let j : Fin (n + 1) := ⟨m, hm⟩
    if c.1 = 0 then ((0, 1), k1, α1)
    else reduceOneCoord d j (α1 j) c.1 c.2 k1 α1

def fermatReduce (n d k : Nat) (α : MultiIdx n) : (Int × Nat) × Nat × MultiIdx n :=
  reduceUpTo d (n + 1) (Nat.le_refl (n + 1)) 1 1 k α

def pochhammer (b d : Nat) : Nat → Int
  | 0 => 1
  | q + 1 => pochhammer b d q * ((b + q * d + 1 : Nat) : Int)

def prodPochhammer : (m : Nat) → Nat → (Fin m → Nat) → Int
  | 0, _, _ => 1
  | m + 1, d, α =>
    prodPochhammer m d (fun i => α i.castSucc) *
      pochhammer (α ⟨m, Nat.lt_succ_self m⟩ % d) d (α ⟨m, Nat.lt_succ_self m⟩ / d)

def fallingFact : Nat → Nat → Nat
  | _, 0 => 1
  | m, q + 1 => fallingFact m q * (m - q)

def fermatReductionSteps {n : Nat} (d : Nat) (α : MultiIdx n) : Nat :=
  sumFinNat (n + 1) (fun j => α j / d)

def vec3 (a b c : Nat) : MultiIdx 2 :=
  fun i => match i.val with
    | 0 => a
    | 1 => b
    | _ => c

def vec4 (a b c e : Nat) : MultiIdx 3 :=
  fun i => match i.val with
    | 0 => a
    | 1 => b
    | 2 => c
    | _ => e

/--
Algorithmic computation of Poincaré residues and Griffiths–Dwork pole-order
reduction on projective hypersurfaces, with an executable exact reduction
algorithm for Fermat hypersurfaces `F_d = ∑ z_i^d = 0` and the canonical
Calabi–Yau test form `Ω / F_{n+1}`.
-/
theorem main :
    (∀ (n : Nat) (m : Nat) (P : Poly n),
      isHomog m P → eulerOp P = polySmul (m : Int) P) ∧
    (∀ (n : Nat) (B : NM1Form n),
      isSkewNM1 B → extDerivN (extDerivNM1 B) = polyZero) ∧
    (∀ (n : Nat) (A : NForm n) (m : Fin (n + 1)),
      extDerivNM1 (iotaEuler A) m =
        polySub (polyAdd (eulerOp (A m)) (polySmul (n : Int) (A m)))
          (mulVar m (extDerivN A))) ∧
    (∀ (n : Nat) (A B : Poly n),
      polyAdd A (mulVar ⟨0, Nat.zero_lt_succ n⟩ B) = polyZero →
        restrict0 A = polyZero) ∧
    (∀ (n : Nat) (U A : Poly n),
      let w0 := mulVar ⟨0, Nat.zero_lt_succ n⟩ (polyOne (n := n))
      let uw0 := polyMul U w0
      polyMul (pderiv ⟨0, Nat.zero_lt_succ n⟩ uw0) A =
        polyAdd (polyMul U A)
          (mulVar ⟨0, Nat.zero_lt_succ n⟩
            (polyMul (pderiv ⟨0, Nat.zero_lt_succ n⟩ U) A))) ∧
    (∀ (n k : Nat) (R : Poly n),
      let w0 := mulVar ⟨0, Nat.zero_lt_succ n⟩ (polyOne (n := n))
      let z0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
      polySub (polyMul w0 (pderiv z0 R))
        (polySmul ((k - 1 : Nat) : Int) (polyMul (pderiv z0 w0) R)) =
      polySub (mulVar z0 (pderiv z0 R))
        (polySmul ((k - 1 : Nat) : Int) R)) ∧
    (∀ (n d k : Nat) (F : Poly n) (A : NForm n),
      n ≤ (k - 1) * d →
      isHomog d F →
      (∀ m, isHomog ((k - 1) * d - n) (A m)) →
      ratExtDerivNM1 F k (iotaEuler A) =
        scaleNForm
          (polySub (polySmul ((k - 1 : Nat) : Int) (jacComb F A))
            (polyMul F (extDerivN A)))
          eulerForm) ∧
    (∀ (n d k : Nat) (α : MultiIdx n) (j : Fin (n + 1)),
      d ≥ 1 →
      mdeg α + (n + 1) = k * d →
      α j ≥ d - 1 →
      ratExtDerivNM1 (fermatPoly n d) k (iotaEuler (fermatStepForm d j α)) =
        scaleNForm
          (polySub
            (polySmul (((k - 1) * d : Nat) : Int) (polyMono α))
            (polyMul (fermatPoly n d)
              (polySmul ((α j - (d - 1) : Nat) : Int)
                (polyMono (subAtIdx j d α)))))
          eulerForm) ∧
    (∀ (n d k : Nat) (α : MultiIdx n),
      n ≥ 1 →
      d ≥ 2 →
      mdeg α + (n + 1) = k * d →
      let res := fermatReduce n d k α
      res.1.2 > 0 ∧
      (res.1.1 = 0 ↔ ∃ j : Fin (n + 1), α j % d = d - 1) ∧
      ((∀ j : Fin (n + 1), α j % d ≠ d - 1) →
        (∀ j : Fin (n + 1), res.2.2 j = α j % d ∧ res.2.2 j ≤ d - 2) ∧
        res.2.1 + fermatReductionSteps d α = k ∧
        res.2.1 ≥ 1 ∧
        mdeg res.2.2 + (n + 1) = res.2.1 * d ∧
        res.1.1 = prodPochhammer (n + 1) d α ∧
        res.1.2 = d ^ fermatReductionSteps d α *
          fallingFact (k - 1) (fermatReductionSteps d α))) ∧
    (∀ (n : Nat),
      n ≥ 1 →
      mdeg (zeroIdx (n := n)) + (n + 1) = 1 * (n + 1) ∧
      (fermatReduce n (n + 1) 1 zeroIdx).1 = (1, 1) ∧
      (fermatReduce n (n + 1) 1 zeroIdx).2.1 = 1 ∧
      (∀ j : Fin (n + 1), (fermatReduce n (n + 1) 1 zeroIdx).2.2 j = 0) ∧
      (∀ r : Fin (n + 1),
        pderiv r (fermatPoly n (n + 1)) =
          polySmul ((n + 1 : Nat) : Int) (polyMono (singleIdx r n)))) ∧
    ((fermatReduce 2 3 1 (vec3 0 0 0)).1 = (1, 1) ∧
     (fermatReduce 2 3 1 (vec3 0 0 0)).2.1 = 1 ∧
     (fermatReduce 2 3 3 (vec3 3 3 0)).1 = (1, 18) ∧
     (fermatReduce 2 3 3 (vec3 3 3 0)).2.1 = 1 ∧
     (fermatReduce 2 3 3 (vec3 2 2 2)).1.1 = 0 ∧
     (fermatReduce 2 3 3 (vec3 4 1 1)).1 = (2, 6) ∧
     (fermatReduce 2 3 3 (vec3 4 1 1)).2.1 = 2 ∧
     (fermatReduce 3 4 3 (vec4 4 4 0 0)).1 = (1, 32) ∧
     (fermatReduce 3 4 3 (vec4 4 4 0 0)).2.1 = 1) := by
  sorry

end OMA.S_mo_277050
