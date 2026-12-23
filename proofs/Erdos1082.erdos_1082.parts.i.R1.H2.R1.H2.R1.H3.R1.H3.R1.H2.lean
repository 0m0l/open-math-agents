import OMAReductions.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H2_R1_H3_R1_H3_R1

/-!
# Proof of `Erdos1082.erdos_1082.parts.i.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2`

We prove the asymmetric diameter-pentagon bound `S.card ≤ 1`: if `p : Fin 5 → ℝ²` is a diameter
pentagon inside a non-trilinear set `A` with pairwise distinct short chords `w : Fin 5 → ℝ` in
`(0, 1)`, and every `x ∈ S` has all five scaled squared distances `s * dist (p i) x^2` in the
range of `w`, then `S.card ≤ 1`.
-/

open EuclideanGeometry

namespace OMA.E1082AsymPent

private def dsq (p q : ℝ²) : ℝ := (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2

private def cross (o e f : ℝ²) : ℝ :=
  (e 0 - o 0) * (f 1 - o 1) - (e 1 - o 1) * (f 0 - o 0)

private def area (a b c : ℝ) : ℝ := 4 * a * b - (a + b - c) ^ 2

private def gram (a b c d0 d1 d2 e0 e1 e2 h : ℝ) : ℝ :=
  let g := a + b - c
  let u := a + d0 - d1
  let v := b + d0 - d2
  let w := a + e0 - e1
  let z := b + e0 - e2
  2 * b * u * w - g * (u * z + v * w) + 2 * a * v * z - area a b c * (d0 + e0 - h)

private structure PentData (p : Fin 5 → ℝ²) (s : ℝ) (w : Fin 5 → ℝ) : Prop where
  hs : 0 < s
  hw0 : ∀ i, 0 < w i
  hw1 : ∀ i, w i < 1
  hinj : Function.Injective w
  hedge : ∀ i : Fin 5, s * dsq (p i) (p (i + 1)) = 1
  hchord : ∀ i : Fin 5, s * dsq (p i) (p (i + 2)) = w i

private structure NormPent (p : Fin 5 → ℝ²) (s : ℝ) (w : Fin 5 → ℝ) : Prop extends PentData p s w where
  h01 : w 1 < w 0
  h14 : w 4 < w 1
  h42 : w 2 < w 4
  h23 : w 3 < w 2

abbrev S : Int := 1048576
abbrev S2 : Int := 2097152
abbrev S3 : Int := 3145728
abbrev S4 : Int := 4194304

def forceNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

def forceInt {α : Type} (x : Int) (k : Int → α) : α :=
  match x with
  | .ofNat n => forceNat n fun n' => k (.ofNat n')
  | .negSucc n => forceNat n fun n' => k (.negSucc n')

structure Iv where
  lo : Int
  hi : Int

def forceIv {α : Type} (x : Iv) (k : Iv → α) : α :=
  match x with
  | ⟨lo, hi⟩ => forceInt lo fun lo' => forceInt hi fun hi' => k ⟨lo', hi'⟩

def forceList {α β : Type} (xs : List α) (k : List α → β) : β :=
  match xs with
  | [] => k []
  | a :: t => forceList t fun t' => k (a :: t')

def ile : Int → Int → Bool
  | .ofNat m, .ofNat n => Nat.ble m n
  | .ofNat _, .negSucc _ => false
  | .negSucc _, .ofNat _ => true
  | .negSucc m, .negSucc n => Nat.ble n m

def ilt : Int → Int → Bool
  | .ofNat m, .ofNat n => Nat.blt m n
  | .ofNat _, .negSucc _ => false
  | .negSucc _, .ofNat _ => true
  | .negSucc m, .negSucc n => Nat.blt n m

def ieq : Int → Int → Bool
  | .ofNat m, .ofNat n => Nat.beq m n
  | .negSucc m, .negSucc n => Nat.beq m n
  | _, _ => false

def imin (a b : Int) : Int := if ile a b then a else b
def imax (a b : Int) : Int := if ile a b then b else a

def fdiv (a b : Int) : Int := Int.ediv a b
def cdiv (a b : Int) : Int := Int.neg (Int.ediv (Int.neg a) b)

def iv0 : Iv := ⟨0, 0⟩
def iv1 : Iv := ⟨S, S⟩
def iv2 : Iv := ⟨S2, S2⟩
def iv3 : Iv := ⟨S3, S3⟩
def iv4 : Iv := ⟨S4, S4⟩
def iv01 : Iv := ⟨0, S⟩

def ic (k : Int) : Iv := ⟨Int.mul k S, Int.mul k S⟩
def iadd (x y : Iv) : Iv := ⟨Int.add x.lo y.lo, Int.add x.hi y.hi⟩
def isub (x y : Iv) : Iv := ⟨Int.sub x.lo y.hi, Int.sub x.hi y.lo⟩
def ineg (x : Iv) : Iv := ⟨Int.neg x.hi, Int.neg x.lo⟩
def iscale (k : Int) (x : Iv) : Iv :=
  if ile 0 k then ⟨Int.mul k x.lo, Int.mul k x.hi⟩
  else ⟨Int.mul k x.hi, Int.mul k x.lo⟩

def imul (x y : Iv) : Iv :=
  if ile 0 x.lo && ile 0 y.lo then
    ⟨fdiv (Int.mul x.lo y.lo) S, cdiv (Int.mul x.hi y.hi) S⟩
  else
    let p1 := Int.mul x.lo y.lo
    let p2 := Int.mul x.lo y.hi
    let p3 := Int.mul x.hi y.lo
    let p4 := Int.mul x.hi y.hi
    ⟨fdiv (imin (imin p1 p2) (imin p3 p4)) S, cdiv (imax (imax p1 p2) (imax p3 p4)) S⟩

def isq (x : Iv) : Iv :=
  if ile 0 x.lo then
    ⟨fdiv (Int.mul x.lo x.lo) S, cdiv (Int.mul x.hi x.hi) S⟩
  else if ile x.hi 0 then
    ⟨fdiv (Int.mul x.hi x.hi) S, cdiv (Int.mul x.lo x.lo) S⟩
  else
    let a := Int.mul x.lo x.lo
    let b := Int.mul x.hi x.hi
    ⟨0, cdiv (imax a b) S⟩

def has0 (x : Iv) : Bool := ile x.lo 0 && ile 0 x.hi

def idivPos (x y : Iv) : Iv :=
  let lo := if ile 0 x.lo then fdiv (Int.mul x.lo S) y.hi else fdiv (Int.mul x.lo S) y.lo
  let hi := if ile 0 x.hi then cdiv (Int.mul x.hi S) y.lo else cdiv (Int.mul x.hi S) y.hi
  ⟨lo, hi⟩

def inter (x y : Iv) : Option Iv :=
  let lo := imax x.lo y.lo
  let hi := imin x.hi y.hi
  if ilt hi lo then none else some ⟨lo, hi⟩

def f4Iv (x : Iv) : Iv :=
  ⟨fdiv (Int.mul x.lo (Int.sub S4 x.lo)) S, cdiv (Int.mul x.hi (Int.sub S4 x.hi)) S⟩

def checkSqrt (r : Iv) (slo shi : Int) : Bool :=
  let al := imax 0 r.lo
  let ah := imax 0 r.hi
  ile 0 slo && ile 0 shi && ile (Int.mul slo slo) (Int.mul al S) && ile (Int.mul ah S) (Int.mul shi shi)

def P_int (t w1 w4 : Int) : Int :=
  Int.sub (Int.mul (Int.mul w1 t) (Int.sub (Int.sub (Int.add S3 w4) w1) t))
    (Int.mul (Int.mul (Int.sub S w4) (Int.sub S w4)) S)

def checkW2 (W1 W4 : Iv) (w2l w2h : Int) : Bool :=
  ile 0 w2l && ile w2l S && ile 0 w2h && ile w2h S &&
  (ieq w2l 0 || ile (P_int w2l W1.hi W4.hi) 0) &&
  (ieq w2h S || ile 0 (P_int w2h W1.lo W4.lo))

private def memIv (x : ℝ) (I : Iv) : Prop :=
  (I.lo : ℝ) ≤ x * (S : ℝ) ∧ x * (S : ℝ) ≤ (I.hi : ℝ)

structure W5 where
  r0 : Nat
  r1 : Nat
  r2 : Nat
  r3 : Nat
  r4 : Nat
  deriving DecidableEq

def w5Get (wd : W5) (i : Nat) : Nat :=
  match i with
  | 0 => wd.r0
  | 1 => wd.r1
  | 2 => wd.r2
  | 3 => wd.r3
  | _ => wd.r4

private def wAt (w : Fin 5 → ℝ) (i : Nat) : ℝ :=
  match i with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | _ => w 4

def ivAt (W0 W1 W2 W3 W4 : Iv) (i : Nat) : Iv :=
  match i with
  | 0 => W0
  | 1 => W1
  | 2 => W2
  | 3 => W3
  | _ => W4

def chordOrder (i : Nat) : Nat :=
  match i with
  | 0 => 4
  | 1 => 3
  | 4 => 2
  | 2 => 1
  | _ => 0

def univKilled (wd : W5) : Bool :=
  -- Killer 1 (5 cyclic copies): wd[(k+4)%5] == wd[(k+1)%5] && wd[(k+2)%5] == k && wd[(k+3)%5] == (k+3)%5
  (Nat.beq wd.r4 wd.r1 && Nat.beq wd.r2 0 && Nat.beq wd.r3 3) ||
  (Nat.beq wd.r0 wd.r2 && Nat.beq wd.r3 1 && Nat.beq wd.r4 4) ||
  (Nat.beq wd.r1 wd.r3 && Nat.beq wd.r4 2 && Nat.beq wd.r0 0) ||
  (Nat.beq wd.r2 wd.r4 && Nat.beq wd.r0 3 && Nat.beq wd.r1 1) ||
  (Nat.beq wd.r3 wd.r0 && Nat.beq wd.r1 4 && Nat.beq wd.r2 2) ||
  -- Killer 2 (5 cyclic copies): wd[i] == i && wd[(i+2)%5] == i && (ord(wd[(i+1)%5]) >= ord(i+2) || >= ord(i+3))
  (Nat.beq wd.r0 0 && Nat.beq wd.r2 0 && (Nat.ble (chordOrder 2) (chordOrder wd.r1) || Nat.ble (chordOrder 3) (chordOrder wd.r1))) ||
  (Nat.beq wd.r1 1 && Nat.beq wd.r3 1 && (Nat.ble (chordOrder 3) (chordOrder wd.r2) || Nat.ble (chordOrder 4) (chordOrder wd.r2))) ||
  (Nat.beq wd.r2 2 && Nat.beq wd.r4 2 && (Nat.ble (chordOrder 4) (chordOrder wd.r3) || Nat.ble (chordOrder 0) (chordOrder wd.r3))) ||
  (Nat.beq wd.r3 3 && Nat.beq wd.r0 3 && (Nat.ble (chordOrder 0) (chordOrder wd.r4) || Nat.ble (chordOrder 1) (chordOrder wd.r4))) ||
  (Nat.beq wd.r4 4 && Nat.beq wd.r1 4 && (Nat.ble (chordOrder 1) (chordOrder wd.r0) || Nat.ble (chordOrder 2) (chordOrder wd.r0))) ||
  -- Killer 3: wd[0] == wd[3] && wd[4] in {0, 1}; and wd[2] == wd[4] && wd[2] != 3 && wd[3] == 0
  (Nat.beq wd.r0 wd.r3 && (Nat.beq wd.r4 0 || Nat.beq wd.r4 1)) ||
  (Nat.beq wd.r2 wd.r4 && !Nat.beq wd.r2 3 && Nat.beq wd.r3 0)

def allWordsAux (r0 r1 r2 r3 r4 : Nat) (acc : List W5) : List W5 :=
  let wd : W5 := ⟨r0, r1, r2, r3, r4⟩
  if univKilled wd then acc else wd :: acc

def allWords : List W5 :=
  ([0, 1, 2, 3, 4] : List Nat).foldr (fun r0 a0 =>
    ([0, 1, 2, 3, 4] : List Nat).foldr (fun r1 a1 =>
      ([0, 1, 2, 3, 4] : List Nat).foldr (fun r2 a2 =>
        ([0, 1, 2, 3, 4] : List Nat).foldr (fun r3 a3 =>
          ([0, 1, 2, 3, 4] : List Nat).foldr (fun r4 a4 =>
            allWordsAux r0 r1 r2 r3 r4 a4) a3) a2) a1) a0) []

private def realizes (p : Fin 5 → ℝ²) (s : ℝ) (w : Fin 5 → ℝ) (x : ℝ²) (wd : W5) : Prop :=
  wd.r0 < 5 ∧ wd.r1 < 5 ∧ wd.r2 < 5 ∧ wd.r3 < 5 ∧ wd.r4 < 5 ∧
  s * dsq (p 0) x = wAt w wd.r0 ∧
  s * dsq (p 1) x = wAt w wd.r1 ∧
  s * dsq (p 2) x = wAt w wd.r2 ∧
  s * dsq (p 3) x = wAt w wd.r3 ∧
  s * dsq (p 4) x = wAt w wd.r4

structure LCoeff where
  c0 : Iv
  c1 : Iv
  c2 : Iv
  c3 : Iv
  cst : Iv

structure BulkCtx where
  U : Iv
  W0 : Iv
  W1 : Iv
  W2 : Iv
  W3 : Iv
  W4 : Iv
  K0 : Iv
  K1 : Iv
  L0 : LCoeff
  L1 : LCoeff
  L2 : LCoeff
  L3 : LCoeff
  L4 : LCoeff
  k4Rhs : Int

inductive BulkBuildRes where
  | bad
  | empty
  | ok (ctx : BulkCtx)

def forceLCoeff {α : Type} (L : LCoeff) (k : LCoeff → α) : α :=
  match L with
  | ⟨c0, c1, c2, c3, cst⟩ =>
    forceIv c0 fun c0' => forceIv c1 fun c1' => forceIv c2 fun c2' =>
      forceIv c3 fun c3' => forceIv cst fun cst' => k ⟨c0', c1', c2', c3', cst'⟩

def mkLCoeff (wi wi1 wi3 : Iv) : LCoeff :=
  forceIv (imul wi wi1) fun ww =>
  let c0 := iadd (isub iv2 (iscale 2 wi3)) ww
  let c1 := imul wi (iadd (isub (isub iv3 wi) (iscale 2 wi1)) wi3)
  let c2 := isub ww (imul (isub iv2 wi) (isub iv1 wi3))
  let f4 := f4Iv wi
  let c3 : Iv := ⟨Int.neg f4.hi, Int.neg f4.lo⟩
  let cst := imul wi (iadd (isub (isub iv1 wi3) (iscale 2 wi1)) ww)
  ⟨c0, c1, c2, c3, cst⟩

def buildBulkCtx (U W4 : Iv) (s1l s1h w2l w2h s0l s0h : Int) : BulkBuildRes :=
  if !(ile 0 U.lo && ile U.hi S && ile 0 W4.lo && ile W4.hi S) then .bad
  else
  forceIv ⟨fdiv (Int.mul U.lo U.lo) S, cdiv (Int.mul U.hi U.hi) S⟩ fun W3 =>
  forceIv (imul ⟨Int.sub S4 W3.hi, Int.sub S4 W3.lo⟩ (f4Iv W4)) fun r1 =>
  if !checkSqrt r1 s1l s1h then .bad
  else
  forceIv (imul U W4) fun uw4 =>
  forceIv ⟨fdiv (Int.sub s1l uw4.hi) 2, cdiv (Int.sub s1h uw4.lo) 2⟩ fun K1 =>
  forceIv (imul U K1) fun uk1 =>
  match inter iv01 ⟨Int.sub S uk1.hi, Int.sub S uk1.lo⟩ with
  | none => .empty
  | some W1raw =>
    if ilt W1raw.hi W4.lo then .empty
    else
    forceIv ⟨imax W1raw.lo W4.lo, W1raw.hi⟩ fun W1 =>
    if !checkW2 W1 W4 w2l w2h then .bad
    else
    let W2raw : Iv := ⟨w2l, w2h⟩
    match inter W2raw ⟨W3.lo, W4.hi⟩ with
    | none => .empty
    | some W2 =>
      forceIv W2 fun W2 =>
      forceIv (imul ⟨Int.sub S4 W3.hi, Int.sub S4 W3.lo⟩ (f4Iv W2)) fun r0 =>
      if !checkSqrt r0 s0l s0h then .bad
      else
      forceIv (imul U W2) fun uw2 =>
      forceIv ⟨fdiv (Int.sub s0l uw2.hi) 2, cdiv (Int.sub s0h uw2.lo) 2⟩ fun K0 =>
      forceIv (imul U K0) fun uk0 =>
      match inter iv01 ⟨Int.sub S uk0.hi, Int.sub S uk0.lo⟩ with
      | none => .empty
      | some W0raw =>
        if ilt W0raw.hi W1.lo then .empty
        else
        forceIv ⟨imax W0raw.lo W1.lo, W0raw.hi⟩ fun W0 =>
        forceLCoeff (mkLCoeff W0 W1 W3) fun L0 =>
        forceLCoeff (mkLCoeff W1 W2 W4) fun L1 =>
        forceLCoeff (mkLCoeff W2 W3 W0) fun L2 =>
        forceLCoeff (mkLCoeff W3 W4 W1) fun L3 =>
        forceLCoeff (mkLCoeff W4 W0 W2) fun L4 =>
        forceInt (fdiv (Int.mul (Int.sub (Int.add S2 W1.lo) W3.hi) W3.lo) S) fun k4Rhs =>
        .ok ⟨U, W0, W1, W2, W3, W4, K0, K1, L0, L1, L2, L3, L4, k4Rhs⟩

def eTriIv (A D0 D1 D2 : Iv) (same02 same01 same12 : Bool) : Iv :=
  if same02 then
    let t1 := imul ⟨Int.sub S4 A.hi, Int.sub S4 A.lo⟩ D1
    let p := if same01 then iv1 else iadd iv1 (isub D1 D0)
    isub t1 (isq p)
  else
    let t1 := imul (f4Iv A) D1
    let t2 := isq (isub D0 D2)
    let p := if same01 then iv1 else iadd iv1 (isub D1 D0)
    let q := if same12 then iv1 else iadd iv1 (isub D1 D2)
    isub (isub t1 t2) (imul A (imul p q))

def e301Iv (W3 U K0 K1 D4 : Iv) : Iv :=
  let t1 := imul ⟨Int.sub S4 W3.hi, Int.sub S4 W3.lo⟩ D4
  let t2 := isq (isub K1 K0)
  let p := iadd D4 (imul U K0)
  let q := iadd D4 (imul U K1)
  isub (isub t1 t2) (imul p q)

def l0DivUIv (W0 U K0 K1 D1 D2 : Iv) (r0 r3 : Nat) : Iv :=
  let kd0 := if Nat.beq r0 0 then K0 else K1
  let kd3 := if Nat.beq r3 0 then K0 else K1
  forceIv (imul K0 K1) fun k0k1 =>
  forceIv (isq K0) fun k0sq =>
  let diff3 :=
    if Nat.beq r0 r3 then iv0
    else if Nat.beq r0 0 then iscale 3 (isub K1 K0)
    else iscale 3 (isub K0 K1)
  let lin03 := iadd diff3 (isub K0 K1)
  let u1_03 := isub (iadd (iadd (isub k0k1 iv2) k0sq) (imul (iadd K0 K1) kd0))
                    (imul (iscale 2 K0) kd3)
  let u2_03 := ineg (iadd (imul kd0 (isub k0k1 iv2)) (imul kd3 k0sq))
  let term03 := iadd lin03 (imul U (iadd u1_03 (imul U u2_03)))
  let c1u := imul W0 (iadd (iadd K0 (iscale 2 K1)) U)
  let c2u := isub (imul U (iadd (iadd iv1 k0k1) (imul U K0))) (iadd (iscale 2 K0) K1)
  let cstu := imul W0 (iadd (isub K1 K0) (imul U (isub k0k1 iv1)))
  isub (iadd (iadd term03 (imul c1u D1)) (imul c2u D2)) cstu

def evalLCoeff (L : LCoeff) (d0 d1 d2 d3 : Iv) : Iv :=
  isub (iadd (iadd (imul L.c0 d0) (imul L.c1 d1)) (iadd (imul L.c2 d2) (imul L.c3 d3))) L.cst

def evalBulkWord (ctx : BulkCtx) (wd : W5) : Bool :=
  let r0 := wd.r0; let r1 := wd.r1; let r2 := wd.r2; let r3 := wd.r3; let r4 := wd.r4
  if ((Nat.beq r0 2 && Nat.beq r3 3) || (Nat.beq r0 3 && Nat.beq r3 2)) &&
     (Nat.beq r4 0 || Nat.beq r4 1) && ilt ctx.W2.hi ctx.k4Rhs then
    false
  else
  let d0 := ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 r0
  let d1 := ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 r1
  let d2 := ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 r2
  let d3 := ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 r3
  let d4 := ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 r4
  if !has0 (eTriIv ctx.W0 d0 d1 d2 (Nat.beq r0 r2) (Nat.beq r0 r1) (Nat.beq r1 r2)) then false
  else if !has0 (eTriIv ctx.W1 d1 d2 d3 (Nat.beq r1 r3) (Nat.beq r1 r2) (Nat.beq r2 r3)) then false
  else if !has0 (eTriIv ctx.W2 d2 d3 d4 (Nat.beq r2 r4) (Nat.beq r2 r3) (Nat.beq r3 r4)) then false
  else
    let e3ok :=
      if (Nat.beq r0 0 || Nat.beq r0 1) && (Nat.beq r3 0 || Nat.beq r3 1) && !Nat.beq r0 r3 then
        has0 (e301Iv ctx.W3 ctx.U ctx.K0 ctx.K1 d4)
      else
        has0 (eTriIv ctx.W3 d3 d4 d0 (Nat.beq r3 r0) (Nat.beq r3 r4) (Nat.beq r4 r0))
    if !e3ok then false
    else if !has0 (eTriIv ctx.W4 d4 d0 d1 (Nat.beq r4 r1) (Nat.beq r4 r0) (Nat.beq r0 r1)) then false
    else
      let l0ok :=
        if (Nat.beq r0 0 || Nat.beq r0 1) && (Nat.beq r3 0 || Nat.beq r3 1) then
          has0 (l0DivUIv ctx.W0 ctx.U ctx.K0 ctx.K1 d1 d2 r0 r3)
        else
          has0 (evalLCoeff ctx.L0 d0 d1 d2 d3)
      if !l0ok then false
      else if !has0 (evalLCoeff ctx.L1 d1 d2 d3 d4) then false
      else if !has0 (evalLCoeff ctx.L2 d2 d3 d4 d0) then false
      else if !has0 (evalLCoeff ctx.L3 d3 d4 d0 d1) then false
      else has0 (evalLCoeff ctx.L4 d4 d0 d1 d2)

def bkK4 (ctx : BulkCtx) (r0 r3 r4 : Nat) : Bool :=
  ((Nat.beq r0 2 && Nat.beq r3 3) || (Nat.beq r0 3 && Nat.beq r3 2)) &&
     (Nat.beq r4 0 || Nat.beq r4 1) && ilt ctx.W2.hi ctx.k4Rhs

def bkD (ctx : BulkCtx) (r : Nat) : Iv := ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 r

def bkE (A : Iv) (ctx : BulkCtx) (a b c : Nat) : Bool :=
  has0 (eTriIv A (bkD ctx a) (bkD ctx b) (bkD ctx c) (Nat.beq a c) (Nat.beq a b) (Nat.beq b c))

def bkE3 (ctx : BulkCtx) (r3 r4 r0 : Nat) : Bool :=
  if (Nat.beq r0 0 || Nat.beq r0 1) && (Nat.beq r3 0 || Nat.beq r3 1) && !Nat.beq r0 r3 then
    has0 (e301Iv ctx.W3 ctx.U ctx.K0 ctx.K1 (bkD ctx r4))
  else
    has0 (eTriIv ctx.W3 (bkD ctx r3) (bkD ctx r4) (bkD ctx r0) (Nat.beq r3 r0) (Nat.beq r3 r4) (Nat.beq r4 r0))

def bkL0 (ctx : BulkCtx) (r0 r1 r2 r3 : Nat) : Bool :=
  if (Nat.beq r0 0 || Nat.beq r0 1) && (Nat.beq r3 0 || Nat.beq r3 1) then
    has0 (l0DivUIv ctx.W0 ctx.U ctx.K0 ctx.K1 (bkD ctx r1) (bkD ctx r2) r0 r3)
  else
    has0 (evalLCoeff ctx.L0 (bkD ctx r0) (bkD ctx r1) (bkD ctx r2) (bkD ctx r3))

def bkL (L : LCoeff) (ctx : BulkCtx) (a b c d : Nat) : Bool :=
  has0 (evalLCoeff L (bkD ctx a) (bkD ctx b) (bkD ctx c) (bkD ctx d))

def bkWord (ctx : BulkCtx) (r0 r1 r2 r3 r4 : Nat) : Bool :=
  if bkK4 ctx r0 r3 r4 then false
  else if !bkE ctx.W0 ctx r0 r1 r2 then false
  else if !bkE ctx.W1 ctx r1 r2 r3 then false
  else if !bkE ctx.W2 ctx r2 r3 r4 then false
  else if !bkE3 ctx r3 r4 r0 then false
  else if !bkE ctx.W4 ctx r4 r0 r1 then false
  else if !bkL0 ctx r0 r1 r2 r3 then false
  else if !bkL ctx.L1 ctx r1 r2 r3 r4 then false
  else if !bkL ctx.L2 ctx r2 r3 r4 r0 then false
  else if !bkL ctx.L3 ctx r3 r4 r0 r1 then false
  else bkL ctx.L4 ctx r4 r0 r1 r2

def evalBulkWordF (ctx : BulkCtx) (wd : W5) : Bool :=
  match wd with
  | ⟨r0, r1, r2, r3, r4⟩ => bkWord ctx r0 r1 r2 r3 r4

def myFilter {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | a :: t => if p a then a :: myFilter p t else myFilter p t

def filterBulk (ctx : BulkCtx) (ws : List W5) : List W5 :=
  myFilter (evalBulkWordF ctx) ws

def agreeCount (a b : W5) : Nat :=
  (if Nat.beq a.r0 b.r0 then 1 else 0) +
  (if Nat.beq a.r1 b.r1 then 1 else 0) +
  (if Nat.beq a.r2 b.r2 then 1 else 0) +
  (if Nat.beq a.r3 b.r3 then 1 else 0) +
  (if Nat.beq a.r4 b.r4 then 1 else 0)

def noCompatListAux : List W5 → Bool
  | [] => true
  | w :: rest => rest.all (fun w' => Nat.ble 3 (agreeCount w w')) && noCompatListAux rest

def noCompatBulk (ws : List W5) : Bool :=
  ws.all (fun wd => Nat.beq wd.r0 3 && Nat.beq wd.r3 3) || noCompatListAux ws

inductive BulkTree where
  | cornerA
  | empty (s1l s1h w2l w2h s0l s0h : Int)
  | leaf (s1l s1h w2l w2h s0l s0h : Int)
  | prune (s1l s1h w2l w2h s0l s0h : Int) (child : BulkTree)
  | splitU (m : Int) (l r : BulkTree)
  | splitW4 (m : Int) (l r : BulkTree)

def checkBulkTree (U W4 : Iv) (ws : List W5) : BulkTree → Bool
  | .cornerA => ile U.hi 32768 && ile W4.hi 305152
  | .empty s1l s1h w2l w2h s0l s0h =>
    match buildBulkCtx U W4 s1l s1h w2l w2h s0l s0h with
    | .empty => true
    | _ => false
  | .leaf s1l s1h w2l w2h s0l s0h =>
    match buildBulkCtx U W4 s1l s1h w2l w2h s0l s0h with
    | .empty => true
    | .bad => false
    | .ok ctx => noCompatBulk (filterBulk ctx ws)
  | .prune s1l s1h w2l w2h s0l s0h child =>
    match buildBulkCtx U W4 s1l s1h w2l w2h s0l s0h with
    | .empty => true
    | .bad => false
    | .ok ctx => forceList (filterBulk ctx ws) fun ws' => checkBulkTree U W4 ws' child
  | .splitU m l r =>
    ile U.lo m && ile m U.hi &&
    checkBulkTree ⟨U.lo, m⟩ W4 ws l && checkBulkTree ⟨m, U.hi⟩ W4 ws r
  | .splitW4 m l r =>
    ile W4.lo m && ile m W4.hi &&
    checkBulkTree U ⟨W4.lo, m⟩ ws l && checkBulkTree U ⟨m, W4.hi⟩ ws r

def pruneThen (U W4 : Iv) (ws : List W5) (s1l s1h w2l w2h s0l s0h : Int) (k : List W5 → Bool) : Bool :=
  match buildBulkCtx U W4 s1l s1h w2l w2h s0l s0h with
  | .empty => true
  | .bad => false
  | .ok ctx => forceList (filterBulk ctx ws) k

def checkPart (U W4 : Iv) (ws : List W5) : BulkTree → List Bool → Bool
  | .prune s1l s1h w2l w2h s0l s0h child, b :: p =>
    pruneThen U W4 ws s1l s1h w2l w2h s0l s0h (fun ws' => checkPart U W4 ws' child (b :: p))
  | .splitU m l _, false :: p => ile U.lo m && ile m U.hi && checkPart ⟨U.lo, m⟩ W4 ws l p
  | .splitU m _ r, true :: p => checkPart ⟨m, U.hi⟩ W4 ws r p
  | .splitW4 m l _, false :: p => ile W4.lo m && ile m W4.hi && checkPart U ⟨W4.lo, m⟩ ws l p
  | .splitW4 m _ r, true :: p => checkPart U ⟨m, W4.hi⟩ ws r p
  | t, _ => checkBulkTree U W4 ws t

private structure BulkCtxValid (ctx : BulkCtx) (p : Fin 5 → ℝ²) (s : ℝ) (w : Fin 5 → ℝ) : Prop where
  hU : memIv (Real.sqrt (w 3)) ctx.U
  hW0 : memIv (w 0) ctx.W0
  hW1 : memIv (w 1) ctx.W1
  hW2 : memIv (w 2) ctx.W2
  hW3 : memIv (w 3) ctx.W3
  hW4 : memIv (w 4) ctx.W4
  hK0 : memIv ((1 - w 0) / Real.sqrt (w 3)) ctx.K0
  hK1 : memIv ((1 - w 1) / Real.sqrt (w 3)) ctx.K1
  h0lo : 0 ≤ ctx.W0.lo
  h0hi : ctx.W0.hi ≤ S
  h1lo : 0 ≤ ctx.W1.lo
  h1hi : ctx.W1.hi ≤ S
  h2lo : 0 ≤ ctx.W2.lo
  h2hi : ctx.W2.hi ≤ S
  h3lo : 0 ≤ ctx.W3.lo
  h3hi : ctx.W3.hi ≤ S
  h4lo : 0 ≤ ctx.W4.lo
  h4hi : ctx.W4.hi ≤ S
  hL0 : ctx.L0 = mkLCoeff ctx.W0 ctx.W1 ctx.W3
  hL1 : ctx.L1 = mkLCoeff ctx.W1 ctx.W2 ctx.W4
  hL2 : ctx.L2 = mkLCoeff ctx.W2 ctx.W3 ctx.W0
  hL3 : ctx.L3 = mkLCoeff ctx.W3 ctx.W4 ctx.W1
  hL4 : ctx.L4 = mkLCoeff ctx.W4 ctx.W0 ctx.W2
  hk4 : ctx.k4Rhs = fdiv (Int.mul (Int.sub (Int.add S2 ctx.W1.lo) ctx.W3.hi) ctx.W3.lo) S

structure V2 where
  c0 : Int
  c10 : Int
  c1a : Int
  c2 : Iv

def forceV2 {α : Type} (z : V2) (k : V2 → α) : α :=
  match z with
  | ⟨c0, c10, c1a, c2⟩ =>
    forceInt c0 fun c0' => forceInt c10 fun c10' => forceInt c1a fun c1a' => forceIv c2 fun c2' =>
      k ⟨c0', c10', c1a', c2'⟩

def v2Add (a b : V2) : V2 :=
  ⟨Int.add a.c0 b.c0, Int.add a.c10 b.c10, Int.add a.c1a b.c1a, iadd a.c2 b.c2⟩

def v2Sub (a b : V2) : V2 :=
  ⟨Int.sub a.c0 b.c0, Int.sub a.c10 b.c10, Int.sub a.c1a b.c1a, isub a.c2 b.c2⟩

def v2Scale (k : Int) (a : V2) : V2 :=
  ⟨Int.mul k a.c0, Int.mul k a.c10, Int.mul k a.c1a, iscale k a.c2⟩

def v2Mul (V V2sq A1 : Iv) (a b : V2) : V2 :=
  forceV2 a fun a => forceV2 b fun b =>
  let c0 := Int.mul a.c0 b.c0
  let c10 := Int.add (Int.mul a.c0 b.c10) (Int.mul a.c10 b.c0)
  let c1a := Int.add (Int.mul a.c0 b.c1a) (Int.mul a.c1a b.c0)
  forceIv (iadd (ic a.c10) (iscale a.c1a A1)) fun la =>
  forceIv (iadd (ic b.c10) (iscale b.c1a A1)) fun lb =>
  let c2a := iadd (iadd (iscale a.c0 b.c2) (iscale b.c0 a.c2)) (imul la lb)
  let rem := iadd (imul la b.c2) (imul lb a.c2)
  let c2 := iadd c2a (iadd (imul V rem) (imul V2sq (imul a.c2 b.c2)))
  ⟨c0, c10, c1a, c2⟩

def v2Has0 (V D1 : Iv) (z : V2) : Bool :=
  forceV2 z fun z =>
  forceIv (isub (ic (Int.add z.c10 z.c1a)) (iscale z.c1a D1)) fun c1_iv =>
  if ieq z.c0 0 then
    if ieq z.c10 0 && ieq z.c1a 0 then
      has0 z.c2
    else if ile 0 c1_iv.lo && ilt 0 z.c2.lo then false
    else if ile c1_iv.hi 0 && ilt z.c2.hi 0 then false
    else if ieq (Int.add z.c10 z.c1a) 0 && ilt z.c1a 0 && ile 0 z.c2.lo then false
    else if ieq (Int.add z.c10 z.c1a) 0 && ilt 0 z.c1a && ile z.c2.hi 0 then false
    else has0 (iadd c1_iv (imul V z.c2))
  else
    has0 (iadd (ic z.c0) (imul V (iadd c1_iv (imul V z.c2))))

private def memV2 (x v a1 : ℝ) (z : V2) : Prop :=
  ∃ r2 : ℝ, memIv r2 z.c2 ∧ x = (z.c0 : ℝ) + v * ((z.c10 : ℝ) + (z.c1a : ℝ) * a1) + v ^ 2 * r2

structure L2Coeff where
  c0 : V2
  c1 : V2
  c2 : V2
  c3 : V2
  cst : V2

structure BCtx where
  V : Iv
  V2sq : Iv
  T : Iv
  U : Iv
  W0 : Iv
  W1 : Iv
  W2 : Iv
  W3 : Iv
  W4 : Iv
  A0 : Iv
  A1 : Iv
  D1 : Iv
  C2 : Iv
  B3 : Iv
  K0p : Iv
  K0 : Iv
  K1 : Iv
  wv0 : V2
  wv1 : V2
  wv2 : V2
  wv3 : V2
  wv4 : V2
  L0 : L2Coeff
  L1 : L2Coeff
  L2 : L2Coeff
  L3 : L2Coeff
  L4 : L2Coeff
  k4Rhs : Int

inductive BBuildRes where
  | bad
  | empty
  | ok (ctx : BCtx)

def forceL2Coeff {α : Type} (L : L2Coeff) (k : L2Coeff → α) : α :=
  match L with
  | ⟨c0, c1, c2, c3, cst⟩ =>
    forceV2 c0 fun c0' => forceV2 c1 fun c1' => forceV2 c2 fun c2' =>
      forceV2 c3 fun c3' => forceV2 cst fun cst' => k ⟨c0', c1', c2', c3', cst'⟩

def mkL2Coeff (V V2sq A1 : Iv) (wi wi1 wi3 : V2) : L2Coeff :=
  let one : V2 := ⟨1, 0, 0, iv0⟩
  let two : V2 := ⟨2, 0, 0, iv0⟩
  let three : V2 := ⟨3, 0, 0, iv0⟩
  let four : V2 := ⟨4, 0, 0, iv0⟩
  let ww := v2Mul V V2sq A1 wi wi1
  let c0 := v2Add (v2Sub two (v2Scale 2 wi3)) ww
  let c1 := v2Mul V V2sq A1 wi (v2Add (v2Sub (v2Sub three wi) (v2Scale 2 wi1)) wi3)
  let c2 := v2Sub ww (v2Mul V V2sq A1 (v2Sub two wi) (v2Sub one wi3))
  let c3 := v2Mul V V2sq A1 wi (v2Sub wi four)
  let cst := v2Mul V V2sq A1 wi (v2Add (v2Sub (v2Sub one wi3) (v2Scale 2 wi1)) ww)
  ⟨c0, c1, c2, c3, cst⟩

def c2Step (V V2sq W1 A1 C2 : Iv) : Option Iv :=
  forceIv (imul C2 V2sq) fun W2 =>
  forceIv (imul W1 (isub (iadd iv3 (imul V (isub A1 iv1))) W2)) fun denom =>
  if ilt 0 denom.lo then inter C2 (idivPos iv1 denom) else none

def buildBCtx (V T : Iv) (s1l s1h s0l s0h : Int) : BBuildRes :=
  if !(ile 0 V.lo && ile V.hi 104858 && ile 0 T.lo && ile T.hi S) then .bad
  else
  forceIv ⟨fdiv (Int.mul T.lo V.lo) S, cdiv (Int.mul T.hi V.hi) S⟩ fun U =>
  forceIv ⟨Int.sub S V.hi, Int.sub S V.lo⟩ fun W4 =>
  forceIv ⟨fdiv (Int.mul U.lo U.lo) S, cdiv (Int.mul U.hi U.hi) S⟩ fun W3 =>
  forceIv (imul ⟨Int.sub S4 W3.hi, Int.sub S4 W3.lo⟩ (f4Iv W4)) fun r1 =>
  if !checkSqrt r1 s1l s1h then .bad
  else
  forceIv (imul U W4) fun uw4 =>
  forceIv ⟨fdiv (Int.sub s1l uw4.hi) 2, cdiv (Int.sub s1h uw4.lo) 2⟩ fun K1 =>
  forceIv (imul T K1) fun A1raw =>
  if ilt S A1raw.lo then .empty
  else
  forceIv ⟨A1raw.lo, imin S A1raw.hi⟩ fun A1 =>
  forceIv ⟨imax 0 (Int.sub S A1.hi), Int.sub S A1.lo⟩ fun D1 =>
  forceIv (imul V A1) fun va1 =>
  match inter iv01 ⟨Int.sub S va1.hi, Int.sub S va1.lo⟩ with
  | none => .empty
  | some W1 =>
    forceIv ⟨fdiv (Int.mul V.lo V.lo) S, cdiv (Int.mul V.hi V.hi) S⟩ fun V2sq =>
    match c2Step V V2sq W1 A1 iv01 with
    | none => .bad
    | some C2a =>
      match c2Step V V2sq W1 A1 C2a with
      | none => .bad
      | some C2b =>
        match c2Step V V2sq W1 A1 C2b with
        | none => .bad
        | some C2 =>
          forceIv C2 fun C2 =>
          forceIv (imul C2 V2sq) fun W2 =>
          forceIv ⟨fdiv (Int.mul T.lo T.lo) S, cdiv (Int.mul T.hi T.hi) S⟩ fun B3 =>
          if ilt C2.hi B3.lo then .empty
          else
          forceIv (imul (imul ⟨Int.sub S4 W3.hi, Int.sub S4 W3.lo⟩ C2) ⟨Int.sub S4 W2.hi, Int.sub S4 W2.lo⟩) fun r0 =>
          if !checkSqrt r0 s0l s0h then .bad
          else
          forceIv (imul T W2) fun tw2 =>
          forceIv ⟨fdiv (Int.sub s0l tw2.hi) 2, cdiv (Int.sub s0h tw2.lo) 2⟩ fun K0p =>
          forceIv (imul V K0p) fun K0 =>
          forceIv (imul T K0) fun A0 =>
          forceIv (imul V A0) fun va0 =>
          match inter iv01 ⟨Int.sub S va0.hi, Int.sub S va0.lo⟩ with
          | none => .empty
          | some W0 =>
            forceIv W0 fun W0 =>
            forceIv (imul T K0p) fun tk0p =>
            let wv0 : V2 := ⟨1, 0, 0, ineg tk0p⟩
            let wv1 : V2 := ⟨1, 0, -1, iv0⟩
            let wv2 : V2 := ⟨0, 0, 0, C2⟩
            let wv3 : V2 := ⟨0, 0, 0, B3⟩
            let wv4 : V2 := ⟨1, -1, 0, iv0⟩
            forceL2Coeff (mkL2Coeff V V2sq A1 wv0 wv1 wv3) fun L0 =>
            forceL2Coeff (mkL2Coeff V V2sq A1 wv1 wv2 wv4) fun L1 =>
            forceL2Coeff (mkL2Coeff V V2sq A1 wv2 wv3 wv0) fun L2 =>
            forceL2Coeff (mkL2Coeff V V2sq A1 wv3 wv4 wv1) fun L3 =>
            forceL2Coeff (mkL2Coeff V V2sq A1 wv4 wv0 wv2) fun L4 =>
            forceInt (fdiv (Int.mul (Int.sub (Int.add S2 W1.lo) W3.hi) B3.lo) S) fun k4Rhs =>
            .ok ⟨V, V2sq, T, U, W0, W1, W2, W3, W4, A0, A1, D1, C2, B3, K0p, K0, K1,
                 wv0, wv1, wv2, wv3, wv4, L0, L1, L2, L3, L4, k4Rhs⟩

def aAt (ctx : BCtx) (r : Nat) : Iv :=
  if Nat.beq r 0 then ctx.A0 else if Nat.beq r 1 then ctx.A1 else iv1

def bAt (ctx : BCtx) (r : Nat) : Iv :=
  if Nat.beq r 2 then ctx.C2 else ctx.B3

def wvAt (ctx : BCtx) (r : Nat) : V2 :=
  match r with
  | 0 => ctx.wv0
  | 1 => ctx.wv1
  | 2 => ctx.wv2
  | 3 => ctx.wv3
  | _ => ctx.wv4

def is014 (r : Nat) : Bool := Nat.beq r 0 || Nat.beq r 1 || Nat.beq r 4
def is23 (r : Nat) : Bool := Nat.beq r 2 || Nat.beq r 3

def l0DivUVIv (ctx : BCtx) (r1 r2 : Nat) : Iv :=
  let b1 := bAt ctx r1
  let a2 := aAt ctx r2
  let D2w := ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 r2
  forceIv (imul ctx.K0 ctx.K1) fun k0k1 =>
  forceIv (isq ctx.K0) fun k0sq =>
  let p1 := imul ctx.K1 (iadd a2 (imul ctx.T ctx.K0))
  let p2 := imul ctx.K0p (isub (iadd (ic (-3)) (imul (iscale 2 ctx.V) a2)) (imul ctx.U ctx.K0))
  let p3 := imul ctx.T (isub (iscale 2 k0sq) iv2)
  let p4 := imul (imul ctx.T ctx.U) (isub (iscale 2 ctx.K0) (imul (iscale 2 k0sq) ctx.K1))
  let p5 := imul (imul ctx.W0 (iadd (iadd ctx.K0 (iscale 2 ctx.K1)) ctx.U)) (imul ctx.V b1)
  let p6 := imul (imul ctx.T (iadd (iadd iv1 k0k1) (imul ctx.U ctx.K0))) D2w
  let p7 := imul (imul ctx.W0 ctx.T) (isub iv1 k0k1)
  iadd (iadd (iadd p1 p2) (iadd p3 p4)) (iadd (iadd p5 p6) p7)

def caseBCheck (ctx : BCtx) (bi r0 r1 r2 : Nat) : Bool :=
  if is23 r0 && is23 r2 && is014 r1 then
    let bi_iv := bAt ctx bi
    let ba := bAt ctx r0
    let bc := bAt ctx r2
    let ab := aAt ctx r1
    forceIv (isub iv2 (imul ctx.V ab)) fun two_me =>
    if Nat.beq r0 r2 then
      has0 (isub (isub (isub (imul two_me (iscale 2 ba)) (imul bi_iv (isub iv1 (imul ctx.V ab))))
                  (isq ab)) (imul ctx.V2sq (isq ba)))
    else
      let inner := isub (isub (isub (imul two_me (iadd ba bc)) (imul bi_iv (isub iv1 (imul ctx.V ab))))
                          (isq ab)) (imul ctx.V2sq (imul ba bc))
      has0 (isub (imul bi_iv inner) (isq (isub ba bc)))
  else true

def evalL2 (V V2sq A1 D1 : Iv) (L : L2Coeff) (d0 d1 d2 d3 : V2) : Bool :=
  let v := v2Sub (v2Add (v2Add (v2Mul V V2sq A1 L.c0 d0) (v2Mul V V2sq A1 L.c1 d1))
                        (v2Add (v2Mul V V2sq A1 L.c2 d2) (v2Mul V V2sq A1 L.c3 d3))) L.cst
  v2Has0 V D1 v

def evalE2 (V V2sq A1 D1 : Iv) (wi d0 d1 d2 : V2) (r0 r1 r2 : Nat) : Bool :=
  let one : V2 := ⟨1, 0, 0, iv0⟩
  let four : V2 := ⟨4, 0, 0, iv0⟩
  if Nat.beq r0 r2 then
    let p := if Nat.beq r0 r1 then one else v2Add one (v2Sub d1 d0)
    v2Has0 V D1 (v2Sub (v2Mul V V2sq A1 (v2Sub four wi) d1) (v2Mul V V2sq A1 p p))
  else
    let p := if Nat.beq r0 r1 then one else v2Add one (v2Sub d1 d0)
    let q := if Nat.beq r1 r2 then one else v2Add one (v2Sub d1 d2)
    let diff := v2Sub d0 d2
    let t1 := v2Mul V V2sq A1 (v2Mul V V2sq A1 wi (v2Sub four wi)) d1
    let t2 := v2Mul V V2sq A1 diff diff
    let t3 := v2Mul V V2sq A1 wi (v2Mul V V2sq A1 p q)
    v2Has0 V D1 (v2Sub (v2Sub t1 t2) t3)

def evalBWord (ctx : BCtx) (wd : W5) : Bool :=
  let r0 := wd.r0; let r1 := wd.r1; let r2 := wd.r2; let r3 := wd.r3; let r4 := wd.r4
  if ((Nat.beq r0 2 && Nat.beq r3 3) || (Nat.beq r0 3 && Nat.beq r3 2)) &&
     (Nat.beq r4 0 || Nat.beq r4 1) && ilt ctx.C2.hi ctx.k4Rhs then
    false
  else
    let e3ok :=
      if (Nat.beq r0 0 || Nat.beq r0 1) && (Nat.beq r3 0 || Nat.beq r3 1) && !Nat.beq r0 r3 then
        has0 (e301Iv ctx.W3 ctx.U ctx.K0 ctx.K1 (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 r4))
      else true
    if !e3ok then false
    else
      let l0ok :=
        if (Nat.beq r0 0 || Nat.beq r0 1) && (Nat.beq r3 0 || Nat.beq r3 1) then
          if Nat.beq r0 0 && Nat.beq r3 1 && is23 r1 && is014 r2 then
            has0 (l0DivUVIv ctx r1 r2)
          else
            has0 (l0DivUIv ctx.W0 ctx.U ctx.K0 ctx.K1
              (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 r1)
              (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 r2) r0 r3)
        else true
      if !l0ok then false
      else if !caseBCheck ctx 2 r2 r3 r4 then false
      else if !caseBCheck ctx 3 r3 r4 r0 then false
      else
        let d0 := wvAt ctx r0; let d1 := wvAt ctx r1; let d2 := wvAt ctx r2
        let d3 := wvAt ctx r3; let d4 := wvAt ctx r4
        if !evalL2 ctx.V ctx.V2sq ctx.A1 ctx.D1 ctx.L0 d0 d1 d2 d3 then false
        else if !evalL2 ctx.V ctx.V2sq ctx.A1 ctx.D1 ctx.L1 d1 d2 d3 d4 then false
        else if !evalL2 ctx.V ctx.V2sq ctx.A1 ctx.D1 ctx.L2 d2 d3 d4 d0 then false
        else if !evalL2 ctx.V ctx.V2sq ctx.A1 ctx.D1 ctx.L3 d3 d4 d0 d1 then false
        else if !evalL2 ctx.V ctx.V2sq ctx.A1 ctx.D1 ctx.L4 d4 d0 d1 d2 then false
        else if !evalE2 ctx.V ctx.V2sq ctx.A1 ctx.D1 ctx.wv0 d0 d1 d2 r0 r1 r2 then false
        else if !evalE2 ctx.V ctx.V2sq ctx.A1 ctx.D1 ctx.wv1 d1 d2 d3 r1 r2 r3 then false
        else if !evalE2 ctx.V ctx.V2sq ctx.A1 ctx.D1 ctx.wv2 d2 d3 d4 r2 r3 r4 then false
        else if !evalE2 ctx.V ctx.V2sq ctx.A1 ctx.D1 ctx.wv3 d3 d4 d0 r3 r4 r0 then false
        else evalE2 ctx.V ctx.V2sq ctx.A1 ctx.D1 ctx.wv4 d4 d0 d1 r4 r0 r1

def evalBWordF (ctx : BCtx) (wd : W5) : Bool :=
  match wd with
  | ⟨r0, r1, r2, r3, r4⟩ =>
  if ((Nat.beq r0 2 && Nat.beq r3 3) || (Nat.beq r0 3 && Nat.beq r3 2)) &&
     (Nat.beq r4 0 || Nat.beq r4 1) && ilt ctx.C2.hi ctx.k4Rhs then
    false
  else
    let e3ok :=
      if (Nat.beq r0 0 || Nat.beq r0 1) && (Nat.beq r3 0 || Nat.beq r3 1) && !Nat.beq r0 r3 then
        has0 (e301Iv ctx.W3 ctx.U ctx.K0 ctx.K1 (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 r4))
      else true
    if !e3ok then false
    else
      let l0ok :=
        if (Nat.beq r0 0 || Nat.beq r0 1) && (Nat.beq r3 0 || Nat.beq r3 1) then
          if Nat.beq r0 0 && Nat.beq r3 1 && is23 r1 && is014 r2 then
            has0 (l0DivUVIv ctx r1 r2)
          else
            has0 (l0DivUIv ctx.W0 ctx.U ctx.K0 ctx.K1
              (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 r1)
              (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 r2) r0 r3)
        else true
      if !l0ok then false
      else if !caseBCheck ctx 2 r2 r3 r4 then false
      else if !caseBCheck ctx 3 r3 r4 r0 then false
      else
        let d0 := wvAt ctx r0; let d1 := wvAt ctx r1; let d2 := wvAt ctx r2
        let d3 := wvAt ctx r3; let d4 := wvAt ctx r4
        if !evalL2 ctx.V ctx.V2sq ctx.A1 ctx.D1 ctx.L0 d0 d1 d2 d3 then false
        else if !evalL2 ctx.V ctx.V2sq ctx.A1 ctx.D1 ctx.L1 d1 d2 d3 d4 then false
        else if !evalL2 ctx.V ctx.V2sq ctx.A1 ctx.D1 ctx.L2 d2 d3 d4 d0 then false
        else if !evalL2 ctx.V ctx.V2sq ctx.A1 ctx.D1 ctx.L3 d3 d4 d0 d1 then false
        else if !evalL2 ctx.V ctx.V2sq ctx.A1 ctx.D1 ctx.L4 d4 d0 d1 d2 then false
        else if !evalE2 ctx.V ctx.V2sq ctx.A1 ctx.D1 ctx.wv0 d0 d1 d2 r0 r1 r2 then false
        else if !evalE2 ctx.V ctx.V2sq ctx.A1 ctx.D1 ctx.wv1 d1 d2 d3 r1 r2 r3 then false
        else if !evalE2 ctx.V ctx.V2sq ctx.A1 ctx.D1 ctx.wv2 d2 d3 d4 r2 r3 r4 then false
        else if !evalE2 ctx.V ctx.V2sq ctx.A1 ctx.D1 ctx.wv3 d3 d4 d0 r3 r4 r0 then false
        else evalE2 ctx.V ctx.V2sq ctx.A1 ctx.D1 ctx.wv4 d4 d0 d1 r4 r0 r1

def filterB (ctx : BCtx) (ws : List W5) : List W5 :=
  myFilter (evalBWordF ctx) ws

inductive BTree where
  | empty (s1l s1h s0l s0h : Int)
  | leaf (s1l s1h s0l s0h : Int)
  | prune (s1l s1h s0l s0h : Int) (child : BTree)
  | splitV (m : Int) (l r : BTree)
  | splitT (m : Int) (l r : BTree)

def checkBTree (V T : Iv) (ws : List W5) : BTree → Bool
  | .empty s1l s1h s0l s0h =>
    match buildBCtx V T s1l s1h s0l s0h with
    | .empty => true
    | _ => false
  | .leaf s1l s1h s0l s0h =>
    match buildBCtx V T s1l s1h s0l s0h with
    | .empty => true
    | .bad => false
    | .ok ctx => noCompatListAux (filterB ctx ws)
  | .prune s1l s1h s0l s0h child =>
    match buildBCtx V T s1l s1h s0l s0h with
    | .empty => true
    | .bad => false
    | .ok ctx => forceList (filterB ctx ws) fun ws' => checkBTree V T ws' child
  | .splitV m l r =>
    ile V.lo m && ile m V.hi &&
    checkBTree ⟨V.lo, m⟩ T ws l && checkBTree ⟨m, V.hi⟩ T ws r
  | .splitT m l r =>
    ile T.lo m && ile m T.hi &&
    checkBTree V ⟨T.lo, m⟩ ws l && checkBTree V ⟨m, T.hi⟩ ws r

private structure BCtxValid (ctx : BCtx) (p : Fin 5 → ℝ²) (s : ℝ) (w : Fin 5 → ℝ) : Prop where
  hV : memIv (1 - w 4) ctx.V
  hV2sq : memIv ((1 - w 4) ^ 2) ctx.V2sq
  hT : memIv (Real.sqrt (w 3) / (1 - w 4)) ctx.T
  hU : memIv (Real.sqrt (w 3)) ctx.U
  hW0 : memIv (w 0) ctx.W0
  hW1 : memIv (w 1) ctx.W1
  hW2 : memIv (w 2) ctx.W2
  hW3 : memIv (w 3) ctx.W3
  hW4 : memIv (w 4) ctx.W4
  hA0 : memIv ((1 - w 0) / (1 - w 4)) ctx.A0
  hA1 : memIv ((1 - w 1) / (1 - w 4)) ctx.A1
  hD1 : memIv (1 - (1 - w 1) / (1 - w 4)) ctx.D1
  hC2 : memIv (w 2 / (1 - w 4) ^ 2) ctx.C2
  hB3 : memIv (w 3 / (1 - w 4) ^ 2) ctx.B3
  hK0p : memIv ((1 - w 0) / (Real.sqrt (w 3) * (1 - w 4))) ctx.K0p
  hK0 : memIv ((1 - w 0) / Real.sqrt (w 3)) ctx.K0
  hK1 : memIv ((1 - w 1) / Real.sqrt (w 3)) ctx.K1
  h1lo : 0 ≤ ctx.W1.lo
  h3hi : ctx.W3.hi ≤ S
  hB3lo : 0 ≤ ctx.B3.lo
  hwv0 : memV2 (w 0) (1 - w 4) ((1 - w 1) / (1 - w 4)) ctx.wv0
  hwv1 : memV2 (w 1) (1 - w 4) ((1 - w 1) / (1 - w 4)) ctx.wv1
  hwv2 : memV2 (w 2) (1 - w 4) ((1 - w 1) / (1 - w 4)) ctx.wv2
  hwv3 : memV2 (w 3) (1 - w 4) ((1 - w 1) / (1 - w 4)) ctx.wv3
  hwv4 : memV2 (w 4) (1 - w 4) ((1 - w 1) / (1 - w 4)) ctx.wv4
  hL0 : ctx.L0 = mkL2Coeff ctx.V ctx.V2sq ctx.A1 ctx.wv0 ctx.wv1 ctx.wv3
  hL1 : ctx.L1 = mkL2Coeff ctx.V ctx.V2sq ctx.A1 ctx.wv1 ctx.wv2 ctx.wv4
  hL2 : ctx.L2 = mkL2Coeff ctx.V ctx.V2sq ctx.A1 ctx.wv2 ctx.wv3 ctx.wv0
  hL3 : ctx.L3 = mkL2Coeff ctx.V ctx.V2sq ctx.A1 ctx.wv3 ctx.wv4 ctx.wv1
  hL4 : ctx.L4 = mkL2Coeff ctx.V ctx.V2sq ctx.A1 ctx.wv4 ctx.wv0 ctx.wv2
  hk4 : ctx.k4Rhs = fdiv (Int.mul (Int.sub (Int.add S2 ctx.W1.lo) ctx.W3.hi) ctx.B3.lo) S

def isCornerAWord (wd : W5) : Bool :=
  (Nat.beq wd.r0 0 || Nat.beq wd.r0 1) &&
  (Nat.beq wd.r3 0 || Nat.beq wd.r3 1) &&
  (Nat.beq wd.r1 2 || Nat.beq wd.r1 4) &&
  (Nat.beq wd.r2 2 || Nat.beq wd.r2 4) &&
  Nat.beq wd.r4 3

def checkCornerABox (s1l s1h w2l w2h s0l s0h : Int) : Bool :=
  match buildBulkCtx ⟨0, 32768⟩ ⟨280576, 305152⟩ s1l s1h w2l w2h s0l s0h with
  | .ok ctx => (filterBulk ctx allWords).all isCornerAWord
  | .empty => true
  | .bad => false

set_option maxRecDepth 20000 in
def allWordsL : List W5 :=
  -- `allWords` written out; the kernel checks `allWords = allWordsL` once (in `ok_all`)
  [
  ⟨0, 0, 1, 0, 3⟩, ⟨0, 0, 1, 0, 4⟩, ⟨0, 0, 1, 1, 0⟩, ⟨0, 0, 1, 1, 1⟩, ⟨0, 0, 1, 1, 2⟩, ⟨0, 0, 1, 1, 3⟩, ⟨0, 0, 1, 1, 4⟩, ⟨0, 0, 1, 2, 0⟩,
  ⟨0, 0, 1, 2, 1⟩, ⟨0, 0, 1, 2, 2⟩, ⟨0, 0, 1, 2, 3⟩, ⟨0, 0, 1, 2, 4⟩, ⟨0, 0, 1, 3, 0⟩, ⟨0, 0, 1, 3, 1⟩, ⟨0, 0, 1, 3, 2⟩, ⟨0, 0, 1, 3, 3⟩,
  ⟨0, 0, 1, 3, 4⟩, ⟨0, 0, 1, 4, 0⟩, ⟨0, 0, 1, 4, 1⟩, ⟨0, 0, 1, 4, 2⟩, ⟨0, 0, 1, 4, 3⟩, ⟨0, 0, 1, 4, 4⟩, ⟨0, 0, 2, 0, 3⟩, ⟨0, 0, 2, 0, 4⟩,
  ⟨0, 0, 2, 1, 0⟩, ⟨0, 0, 2, 1, 1⟩, ⟨0, 0, 2, 1, 3⟩, ⟨0, 0, 2, 1, 4⟩, ⟨0, 0, 2, 2, 0⟩, ⟨0, 0, 2, 2, 1⟩, ⟨0, 0, 2, 2, 2⟩, ⟨0, 0, 2, 2, 3⟩,
  ⟨0, 0, 2, 2, 4⟩, ⟨0, 0, 2, 3, 0⟩, ⟨0, 0, 2, 3, 1⟩, ⟨0, 0, 2, 3, 2⟩, ⟨0, 0, 2, 3, 3⟩, ⟨0, 0, 2, 3, 4⟩, ⟨0, 0, 2, 4, 0⟩, ⟨0, 0, 2, 4, 1⟩,
  ⟨0, 0, 2, 4, 3⟩, ⟨0, 0, 2, 4, 4⟩, ⟨0, 0, 3, 0, 3⟩, ⟨0, 0, 3, 0, 4⟩, ⟨0, 0, 3, 1, 0⟩, ⟨0, 0, 3, 1, 1⟩, ⟨0, 0, 3, 1, 2⟩, ⟨0, 0, 3, 1, 3⟩,
  ⟨0, 0, 3, 1, 4⟩, ⟨0, 0, 3, 2, 0⟩, ⟨0, 0, 3, 2, 1⟩, ⟨0, 0, 3, 2, 2⟩, ⟨0, 0, 3, 2, 3⟩, ⟨0, 0, 3, 2, 4⟩, ⟨0, 0, 3, 3, 0⟩, ⟨0, 0, 3, 3, 1⟩,
  ⟨0, 0, 3, 3, 2⟩, ⟨0, 0, 3, 3, 3⟩, ⟨0, 0, 3, 3, 4⟩, ⟨0, 0, 3, 4, 0⟩, ⟨0, 0, 3, 4, 1⟩, ⟨0, 0, 3, 4, 2⟩, ⟨0, 0, 3, 4, 3⟩, ⟨0, 0, 3, 4, 4⟩,
  ⟨0, 0, 4, 0, 3⟩, ⟨0, 0, 4, 1, 0⟩, ⟨0, 0, 4, 1, 1⟩, ⟨0, 0, 4, 1, 2⟩, ⟨0, 0, 4, 1, 3⟩, ⟨0, 0, 4, 1, 4⟩, ⟨0, 0, 4, 2, 0⟩, ⟨0, 0, 4, 2, 1⟩,
  ⟨0, 0, 4, 2, 2⟩, ⟨0, 0, 4, 2, 3⟩, ⟨0, 0, 4, 2, 4⟩, ⟨0, 0, 4, 3, 0⟩, ⟨0, 0, 4, 3, 1⟩, ⟨0, 0, 4, 3, 2⟩, ⟨0, 0, 4, 3, 3⟩, ⟨0, 0, 4, 3, 4⟩,
  ⟨0, 0, 4, 4, 0⟩, ⟨0, 0, 4, 4, 1⟩, ⟨0, 0, 4, 4, 2⟩, ⟨0, 0, 4, 4, 3⟩, ⟨0, 0, 4, 4, 4⟩, ⟨0, 1, 1, 0, 2⟩, ⟨0, 1, 1, 0, 3⟩, ⟨0, 1, 1, 0, 4⟩,
  ⟨0, 1, 1, 2, 0⟩, ⟨0, 1, 1, 2, 1⟩, ⟨0, 1, 1, 2, 2⟩, ⟨0, 1, 1, 2, 3⟩, ⟨0, 1, 1, 2, 4⟩, ⟨0, 1, 1, 3, 0⟩, ⟨0, 1, 1, 3, 1⟩, ⟨0, 1, 1, 3, 2⟩,
  ⟨0, 1, 1, 3, 3⟩, ⟨0, 1, 1, 3, 4⟩, ⟨0, 1, 1, 4, 0⟩, ⟨0, 1, 1, 4, 1⟩, ⟨0, 1, 1, 4, 2⟩, ⟨0, 1, 1, 4, 3⟩, ⟨0, 1, 1, 4, 4⟩, ⟨0, 1, 2, 0, 3⟩,
  ⟨0, 1, 2, 0, 4⟩, ⟨0, 1, 2, 2, 0⟩, ⟨0, 1, 2, 2, 1⟩, ⟨0, 1, 2, 2, 2⟩, ⟨0, 1, 2, 2, 3⟩, ⟨0, 1, 2, 2, 4⟩, ⟨0, 1, 2, 3, 0⟩, ⟨0, 1, 2, 3, 1⟩,
  ⟨0, 1, 2, 3, 2⟩, ⟨0, 1, 2, 3, 3⟩, ⟨0, 1, 2, 3, 4⟩, ⟨0, 1, 2, 4, 0⟩, ⟨0, 1, 2, 4, 1⟩, ⟨0, 1, 2, 4, 3⟩, ⟨0, 1, 2, 4, 4⟩, ⟨0, 1, 3, 0, 2⟩,
  ⟨0, 1, 3, 0, 3⟩, ⟨0, 1, 3, 0, 4⟩, ⟨0, 1, 3, 2, 0⟩, ⟨0, 1, 3, 2, 1⟩, ⟨0, 1, 3, 2, 2⟩, ⟨0, 1, 3, 2, 3⟩, ⟨0, 1, 3, 2, 4⟩, ⟨0, 1, 3, 3, 0⟩,
  ⟨0, 1, 3, 3, 1⟩, ⟨0, 1, 3, 3, 2⟩, ⟨0, 1, 3, 3, 3⟩, ⟨0, 1, 3, 3, 4⟩, ⟨0, 1, 3, 4, 0⟩, ⟨0, 1, 3, 4, 1⟩, ⟨0, 1, 3, 4, 2⟩, ⟨0, 1, 3, 4, 3⟩,
  ⟨0, 1, 3, 4, 4⟩, ⟨0, 1, 4, 0, 2⟩, ⟨0, 1, 4, 0, 3⟩, ⟨0, 1, 4, 2, 0⟩, ⟨0, 1, 4, 2, 1⟩, ⟨0, 1, 4, 2, 2⟩, ⟨0, 1, 4, 2, 3⟩, ⟨0, 1, 4, 2, 4⟩,
  ⟨0, 1, 4, 3, 0⟩, ⟨0, 1, 4, 3, 1⟩, ⟨0, 1, 4, 3, 2⟩, ⟨0, 1, 4, 3, 3⟩, ⟨0, 1, 4, 3, 4⟩, ⟨0, 1, 4, 4, 0⟩, ⟨0, 1, 4, 4, 1⟩, ⟨0, 1, 4, 4, 2⟩,
  ⟨0, 1, 4, 4, 3⟩, ⟨0, 1, 4, 4, 4⟩, ⟨0, 2, 1, 0, 2⟩, ⟨0, 2, 1, 0, 3⟩, ⟨0, 2, 1, 0, 4⟩, ⟨0, 2, 1, 1, 0⟩, ⟨0, 2, 1, 1, 1⟩, ⟨0, 2, 1, 1, 2⟩,
  ⟨0, 2, 1, 1, 3⟩, ⟨0, 2, 1, 1, 4⟩, ⟨0, 2, 1, 2, 0⟩, ⟨0, 2, 1, 2, 1⟩, ⟨0, 2, 1, 2, 3⟩, ⟨0, 2, 1, 2, 4⟩, ⟨0, 2, 1, 3, 0⟩, ⟨0, 2, 1, 3, 1⟩,
  ⟨0, 2, 1, 3, 2⟩, ⟨0, 2, 1, 3, 3⟩, ⟨0, 2, 1, 3, 4⟩, ⟨0, 2, 1, 4, 0⟩, ⟨0, 2, 1, 4, 1⟩, ⟨0, 2, 1, 4, 2⟩, ⟨0, 2, 1, 4, 3⟩, ⟨0, 2, 1, 4, 4⟩,
  ⟨0, 2, 2, 0, 3⟩, ⟨0, 2, 2, 0, 4⟩, ⟨0, 2, 2, 1, 0⟩, ⟨0, 2, 2, 1, 1⟩, ⟨0, 2, 2, 1, 3⟩, ⟨0, 2, 2, 1, 4⟩, ⟨0, 2, 2, 2, 0⟩, ⟨0, 2, 2, 2, 1⟩,
  ⟨0, 2, 2, 2, 3⟩, ⟨0, 2, 2, 2, 4⟩, ⟨0, 2, 2, 3, 0⟩, ⟨0, 2, 2, 3, 1⟩, ⟨0, 2, 2, 3, 2⟩, ⟨0, 2, 2, 3, 3⟩, ⟨0, 2, 2, 3, 4⟩, ⟨0, 2, 2, 4, 0⟩,
  ⟨0, 2, 2, 4, 1⟩, ⟨0, 2, 2, 4, 3⟩, ⟨0, 2, 2, 4, 4⟩, ⟨0, 2, 3, 0, 2⟩, ⟨0, 2, 3, 0, 3⟩, ⟨0, 2, 3, 0, 4⟩, ⟨0, 2, 3, 1, 0⟩, ⟨0, 2, 3, 1, 1⟩,
  ⟨0, 2, 3, 1, 2⟩, ⟨0, 2, 3, 1, 3⟩, ⟨0, 2, 3, 1, 4⟩, ⟨0, 2, 3, 2, 0⟩, ⟨0, 2, 3, 2, 1⟩, ⟨0, 2, 3, 2, 3⟩, ⟨0, 2, 3, 2, 4⟩, ⟨0, 2, 3, 3, 0⟩,
  ⟨0, 2, 3, 3, 1⟩, ⟨0, 2, 3, 3, 2⟩, ⟨0, 2, 3, 3, 3⟩, ⟨0, 2, 3, 3, 4⟩, ⟨0, 2, 3, 4, 0⟩, ⟨0, 2, 3, 4, 1⟩, ⟨0, 2, 3, 4, 2⟩, ⟨0, 2, 3, 4, 3⟩,
  ⟨0, 2, 3, 4, 4⟩, ⟨0, 2, 4, 0, 2⟩, ⟨0, 2, 4, 0, 3⟩, ⟨0, 2, 4, 1, 0⟩, ⟨0, 2, 4, 1, 1⟩, ⟨0, 2, 4, 1, 2⟩, ⟨0, 2, 4, 1, 3⟩, ⟨0, 2, 4, 1, 4⟩,
  ⟨0, 2, 4, 2, 0⟩, ⟨0, 2, 4, 2, 1⟩, ⟨0, 2, 4, 2, 3⟩, ⟨0, 2, 4, 2, 4⟩, ⟨0, 2, 4, 3, 0⟩, ⟨0, 2, 4, 3, 1⟩, ⟨0, 2, 4, 3, 2⟩, ⟨0, 2, 4, 3, 3⟩,
  ⟨0, 2, 4, 3, 4⟩, ⟨0, 2, 4, 4, 0⟩, ⟨0, 2, 4, 4, 1⟩, ⟨0, 2, 4, 4, 2⟩, ⟨0, 2, 4, 4, 3⟩, ⟨0, 2, 4, 4, 4⟩, ⟨0, 3, 1, 0, 2⟩, ⟨0, 3, 1, 0, 3⟩,
  ⟨0, 3, 1, 0, 4⟩, ⟨0, 3, 1, 1, 0⟩, ⟨0, 3, 1, 1, 1⟩, ⟨0, 3, 1, 1, 2⟩, ⟨0, 3, 1, 1, 3⟩, ⟨0, 3, 1, 1, 4⟩, ⟨0, 3, 1, 2, 0⟩, ⟨0, 3, 1, 2, 1⟩,
  ⟨0, 3, 1, 2, 2⟩, ⟨0, 3, 1, 2, 3⟩, ⟨0, 3, 1, 2, 4⟩, ⟨0, 3, 1, 3, 0⟩, ⟨0, 3, 1, 3, 1⟩, ⟨0, 3, 1, 3, 3⟩, ⟨0, 3, 1, 3, 4⟩, ⟨0, 3, 1, 4, 0⟩,
  ⟨0, 3, 1, 4, 1⟩, ⟨0, 3, 1, 4, 2⟩, ⟨0, 3, 1, 4, 3⟩, ⟨0, 3, 1, 4, 4⟩, ⟨0, 3, 2, 0, 3⟩, ⟨0, 3, 2, 0, 4⟩, ⟨0, 3, 2, 1, 0⟩, ⟨0, 3, 2, 1, 1⟩,
  ⟨0, 3, 2, 1, 3⟩, ⟨0, 3, 2, 1, 4⟩, ⟨0, 3, 2, 2, 0⟩, ⟨0, 3, 2, 2, 1⟩, ⟨0, 3, 2, 2, 2⟩, ⟨0, 3, 2, 2, 3⟩, ⟨0, 3, 2, 2, 4⟩, ⟨0, 3, 2, 3, 0⟩,
  ⟨0, 3, 2, 3, 1⟩, ⟨0, 3, 2, 3, 3⟩, ⟨0, 3, 2, 3, 4⟩, ⟨0, 3, 2, 4, 0⟩, ⟨0, 3, 2, 4, 1⟩, ⟨0, 3, 2, 4, 3⟩, ⟨0, 3, 2, 4, 4⟩, ⟨0, 3, 3, 0, 2⟩,
  ⟨0, 3, 3, 0, 3⟩, ⟨0, 3, 3, 0, 4⟩, ⟨0, 3, 3, 1, 0⟩, ⟨0, 3, 3, 1, 1⟩, ⟨0, 3, 3, 1, 2⟩, ⟨0, 3, 3, 1, 3⟩, ⟨0, 3, 3, 1, 4⟩, ⟨0, 3, 3, 2, 0⟩,
  ⟨0, 3, 3, 2, 1⟩, ⟨0, 3, 3, 2, 2⟩, ⟨0, 3, 3, 2, 3⟩, ⟨0, 3, 3, 2, 4⟩, ⟨0, 3, 3, 3, 0⟩, ⟨0, 3, 3, 3, 1⟩, ⟨0, 3, 3, 3, 3⟩, ⟨0, 3, 3, 3, 4⟩,
  ⟨0, 3, 3, 4, 0⟩, ⟨0, 3, 3, 4, 1⟩, ⟨0, 3, 3, 4, 2⟩, ⟨0, 3, 3, 4, 3⟩, ⟨0, 3, 3, 4, 4⟩, ⟨0, 3, 4, 0, 2⟩, ⟨0, 3, 4, 0, 3⟩, ⟨0, 3, 4, 1, 0⟩,
  ⟨0, 3, 4, 1, 1⟩, ⟨0, 3, 4, 1, 2⟩, ⟨0, 3, 4, 1, 3⟩, ⟨0, 3, 4, 1, 4⟩, ⟨0, 3, 4, 2, 0⟩, ⟨0, 3, 4, 2, 1⟩, ⟨0, 3, 4, 2, 2⟩, ⟨0, 3, 4, 2, 3⟩,
  ⟨0, 3, 4, 2, 4⟩, ⟨0, 3, 4, 3, 0⟩, ⟨0, 3, 4, 3, 1⟩, ⟨0, 3, 4, 3, 3⟩, ⟨0, 3, 4, 3, 4⟩, ⟨0, 3, 4, 4, 0⟩, ⟨0, 3, 4, 4, 1⟩, ⟨0, 3, 4, 4, 2⟩,
  ⟨0, 3, 4, 4, 3⟩, ⟨0, 3, 4, 4, 4⟩, ⟨0, 4, 1, 0, 2⟩, ⟨0, 4, 1, 0, 3⟩, ⟨0, 4, 1, 1, 0⟩, ⟨0, 4, 1, 1, 1⟩, ⟨0, 4, 1, 1, 2⟩, ⟨0, 4, 1, 1, 3⟩,
  ⟨0, 4, 1, 2, 0⟩, ⟨0, 4, 1, 2, 1⟩, ⟨0, 4, 1, 2, 2⟩, ⟨0, 4, 1, 2, 3⟩, ⟨0, 4, 1, 3, 0⟩, ⟨0, 4, 1, 3, 1⟩, ⟨0, 4, 1, 3, 2⟩, ⟨0, 4, 1, 3, 3⟩,
  ⟨0, 4, 1, 4, 0⟩, ⟨0, 4, 1, 4, 1⟩, ⟨0, 4, 1, 4, 3⟩, ⟨0, 4, 2, 1, 0⟩, ⟨0, 4, 2, 1, 1⟩, ⟨0, 4, 2, 1, 3⟩, ⟨0, 4, 2, 2, 0⟩, ⟨0, 4, 2, 2, 1⟩,
  ⟨0, 4, 2, 2, 2⟩, ⟨0, 4, 2, 2, 3⟩, ⟨0, 4, 2, 3, 0⟩, ⟨0, 4, 2, 3, 1⟩, ⟨0, 4, 2, 3, 2⟩, ⟨0, 4, 2, 3, 3⟩, ⟨0, 4, 2, 4, 0⟩, ⟨0, 4, 2, 4, 1⟩,
  ⟨0, 4, 2, 4, 3⟩, ⟨0, 4, 3, 0, 2⟩, ⟨0, 4, 3, 0, 3⟩, ⟨0, 4, 3, 1, 0⟩, ⟨0, 4, 3, 1, 1⟩, ⟨0, 4, 3, 1, 2⟩, ⟨0, 4, 3, 1, 3⟩, ⟨0, 4, 3, 2, 0⟩,
  ⟨0, 4, 3, 2, 1⟩, ⟨0, 4, 3, 2, 2⟩, ⟨0, 4, 3, 2, 3⟩, ⟨0, 4, 3, 3, 0⟩, ⟨0, 4, 3, 3, 1⟩, ⟨0, 4, 3, 3, 2⟩, ⟨0, 4, 3, 3, 3⟩, ⟨0, 4, 3, 4, 0⟩,
  ⟨0, 4, 3, 4, 1⟩, ⟨0, 4, 3, 4, 3⟩, ⟨0, 4, 4, 0, 2⟩, ⟨0, 4, 4, 0, 3⟩, ⟨0, 4, 4, 1, 0⟩, ⟨0, 4, 4, 1, 1⟩, ⟨0, 4, 4, 1, 2⟩, ⟨0, 4, 4, 1, 3⟩,
  ⟨0, 4, 4, 2, 0⟩, ⟨0, 4, 4, 2, 1⟩, ⟨0, 4, 4, 2, 2⟩, ⟨0, 4, 4, 2, 3⟩, ⟨0, 4, 4, 3, 0⟩, ⟨0, 4, 4, 3, 1⟩, ⟨0, 4, 4, 3, 2⟩, ⟨0, 4, 4, 3, 3⟩,
  ⟨0, 4, 4, 4, 0⟩, ⟨0, 4, 4, 4, 1⟩, ⟨0, 4, 4, 4, 3⟩, ⟨1, 0, 0, 0, 1⟩, ⟨1, 0, 0, 0, 2⟩, ⟨1, 0, 0, 0, 3⟩, ⟨1, 0, 0, 0, 4⟩, ⟨1, 0, 0, 1, 2⟩,
  ⟨1, 0, 0, 1, 3⟩, ⟨1, 0, 0, 1, 4⟩, ⟨1, 0, 0, 2, 0⟩, ⟨1, 0, 0, 2, 1⟩, ⟨1, 0, 0, 2, 2⟩, ⟨1, 0, 0, 2, 3⟩, ⟨1, 0, 0, 2, 4⟩, ⟨1, 0, 0, 3, 1⟩,
  ⟨1, 0, 0, 3, 2⟩, ⟨1, 0, 0, 3, 3⟩, ⟨1, 0, 0, 3, 4⟩, ⟨1, 0, 0, 4, 0⟩, ⟨1, 0, 0, 4, 1⟩, ⟨1, 0, 0, 4, 2⟩, ⟨1, 0, 0, 4, 3⟩, ⟨1, 0, 0, 4, 4⟩,
  ⟨1, 0, 1, 0, 0⟩, ⟨1, 0, 1, 0, 2⟩, ⟨1, 0, 1, 0, 3⟩, ⟨1, 0, 1, 0, 4⟩, ⟨1, 0, 1, 1, 2⟩, ⟨1, 0, 1, 1, 3⟩, ⟨1, 0, 1, 2, 0⟩, ⟨1, 0, 1, 2, 1⟩,
  ⟨1, 0, 1, 2, 2⟩, ⟨1, 0, 1, 2, 3⟩, ⟨1, 0, 1, 2, 4⟩, ⟨1, 0, 1, 3, 0⟩, ⟨1, 0, 1, 3, 1⟩, ⟨1, 0, 1, 3, 2⟩, ⟨1, 0, 1, 3, 3⟩, ⟨1, 0, 1, 3, 4⟩,
  ⟨1, 0, 1, 4, 0⟩, ⟨1, 0, 1, 4, 1⟩, ⟨1, 0, 1, 4, 2⟩, ⟨1, 0, 1, 4, 3⟩, ⟨1, 0, 1, 4, 4⟩, ⟨1, 0, 2, 0, 0⟩, ⟨1, 0, 2, 0, 1⟩, ⟨1, 0, 2, 0, 3⟩,
  ⟨1, 0, 2, 0, 4⟩, ⟨1, 0, 2, 1, 3⟩, ⟨1, 0, 2, 1, 4⟩, ⟨1, 0, 2, 2, 0⟩, ⟨1, 0, 2, 2, 1⟩, ⟨1, 0, 2, 2, 2⟩, ⟨1, 0, 2, 2, 3⟩, ⟨1, 0, 2, 2, 4⟩,
  ⟨1, 0, 2, 3, 0⟩, ⟨1, 0, 2, 3, 1⟩, ⟨1, 0, 2, 3, 2⟩, ⟨1, 0, 2, 3, 3⟩, ⟨1, 0, 2, 3, 4⟩, ⟨1, 0, 2, 4, 0⟩, ⟨1, 0, 2, 4, 1⟩, ⟨1, 0, 2, 4, 3⟩,
  ⟨1, 0, 2, 4, 4⟩, ⟨1, 0, 3, 0, 0⟩, ⟨1, 0, 3, 0, 1⟩, ⟨1, 0, 3, 0, 2⟩, ⟨1, 0, 3, 0, 3⟩, ⟨1, 0, 3, 0, 4⟩, ⟨1, 0, 3, 1, 2⟩, ⟨1, 0, 3, 1, 3⟩,
  ⟨1, 0, 3, 1, 4⟩, ⟨1, 0, 3, 2, 0⟩, ⟨1, 0, 3, 2, 1⟩, ⟨1, 0, 3, 2, 2⟩, ⟨1, 0, 3, 2, 3⟩, ⟨1, 0, 3, 2, 4⟩, ⟨1, 0, 3, 3, 0⟩, ⟨1, 0, 3, 3, 1⟩,
  ⟨1, 0, 3, 3, 2⟩, ⟨1, 0, 3, 3, 3⟩, ⟨1, 0, 3, 3, 4⟩, ⟨1, 0, 3, 4, 0⟩, ⟨1, 0, 3, 4, 1⟩, ⟨1, 0, 3, 4, 2⟩, ⟨1, 0, 3, 4, 3⟩, ⟨1, 0, 3, 4, 4⟩,
  ⟨1, 0, 4, 0, 0⟩, ⟨1, 0, 4, 0, 1⟩, ⟨1, 0, 4, 0, 2⟩, ⟨1, 0, 4, 0, 3⟩, ⟨1, 0, 4, 1, 2⟩, ⟨1, 0, 4, 1, 3⟩, ⟨1, 0, 4, 1, 4⟩, ⟨1, 0, 4, 2, 0⟩,
  ⟨1, 0, 4, 2, 1⟩, ⟨1, 0, 4, 2, 2⟩, ⟨1, 0, 4, 2, 3⟩, ⟨1, 0, 4, 2, 4⟩, ⟨1, 0, 4, 3, 0⟩, ⟨1, 0, 4, 3, 1⟩, ⟨1, 0, 4, 3, 2⟩, ⟨1, 0, 4, 3, 3⟩,
  ⟨1, 0, 4, 3, 4⟩, ⟨1, 0, 4, 4, 0⟩, ⟨1, 0, 4, 4, 1⟩, ⟨1, 0, 4, 4, 2⟩, ⟨1, 0, 4, 4, 3⟩, ⟨1, 0, 4, 4, 4⟩, ⟨1, 1, 0, 0, 1⟩, ⟨1, 1, 0, 0, 2⟩,
  ⟨1, 1, 0, 0, 3⟩, ⟨1, 1, 0, 0, 4⟩, ⟨1, 1, 0, 2, 0⟩, ⟨1, 1, 0, 2, 1⟩, ⟨1, 1, 0, 2, 2⟩, ⟨1, 1, 0, 2, 3⟩, ⟨1, 1, 0, 2, 4⟩, ⟨1, 1, 0, 3, 0⟩,
  ⟨1, 1, 0, 3, 2⟩, ⟨1, 1, 0, 3, 3⟩, ⟨1, 1, 0, 3, 4⟩, ⟨1, 1, 0, 4, 0⟩, ⟨1, 1, 0, 4, 1⟩, ⟨1, 1, 0, 4, 2⟩, ⟨1, 1, 0, 4, 3⟩, ⟨1, 1, 0, 4, 4⟩,
  ⟨1, 1, 1, 0, 0⟩, ⟨1, 1, 1, 0, 2⟩, ⟨1, 1, 1, 0, 3⟩, ⟨1, 1, 1, 0, 4⟩, ⟨1, 1, 1, 2, 0⟩, ⟨1, 1, 1, 2, 1⟩, ⟨1, 1, 1, 2, 2⟩, ⟨1, 1, 1, 2, 3⟩,
  ⟨1, 1, 1, 2, 4⟩, ⟨1, 1, 1, 3, 0⟩, ⟨1, 1, 1, 3, 1⟩, ⟨1, 1, 1, 3, 2⟩, ⟨1, 1, 1, 3, 3⟩, ⟨1, 1, 1, 3, 4⟩, ⟨1, 1, 1, 4, 0⟩, ⟨1, 1, 1, 4, 1⟩,
  ⟨1, 1, 1, 4, 2⟩, ⟨1, 1, 1, 4, 3⟩, ⟨1, 1, 1, 4, 4⟩, ⟨1, 1, 2, 0, 0⟩, ⟨1, 1, 2, 0, 1⟩, ⟨1, 1, 2, 0, 3⟩, ⟨1, 1, 2, 0, 4⟩, ⟨1, 1, 2, 2, 0⟩,
  ⟨1, 1, 2, 2, 1⟩, ⟨1, 1, 2, 2, 2⟩, ⟨1, 1, 2, 2, 3⟩, ⟨1, 1, 2, 2, 4⟩, ⟨1, 1, 2, 3, 0⟩, ⟨1, 1, 2, 3, 1⟩, ⟨1, 1, 2, 3, 2⟩, ⟨1, 1, 2, 3, 3⟩,
  ⟨1, 1, 2, 3, 4⟩, ⟨1, 1, 2, 4, 0⟩, ⟨1, 1, 2, 4, 1⟩, ⟨1, 1, 2, 4, 3⟩, ⟨1, 1, 2, 4, 4⟩, ⟨1, 1, 3, 0, 0⟩, ⟨1, 1, 3, 0, 1⟩, ⟨1, 1, 3, 0, 2⟩,
  ⟨1, 1, 3, 0, 3⟩, ⟨1, 1, 3, 0, 4⟩, ⟨1, 1, 3, 2, 0⟩, ⟨1, 1, 3, 2, 1⟩, ⟨1, 1, 3, 2, 2⟩, ⟨1, 1, 3, 2, 3⟩, ⟨1, 1, 3, 2, 4⟩, ⟨1, 1, 3, 3, 0⟩,
  ⟨1, 1, 3, 3, 1⟩, ⟨1, 1, 3, 3, 2⟩, ⟨1, 1, 3, 3, 3⟩, ⟨1, 1, 3, 3, 4⟩, ⟨1, 1, 3, 4, 0⟩, ⟨1, 1, 3, 4, 1⟩, ⟨1, 1, 3, 4, 2⟩, ⟨1, 1, 3, 4, 3⟩,
  ⟨1, 1, 3, 4, 4⟩, ⟨1, 1, 4, 0, 0⟩, ⟨1, 1, 4, 0, 1⟩, ⟨1, 1, 4, 0, 2⟩, ⟨1, 1, 4, 0, 3⟩, ⟨1, 1, 4, 2, 0⟩, ⟨1, 1, 4, 2, 1⟩, ⟨1, 1, 4, 2, 2⟩,
  ⟨1, 1, 4, 2, 3⟩, ⟨1, 1, 4, 2, 4⟩, ⟨1, 1, 4, 3, 0⟩, ⟨1, 1, 4, 3, 1⟩, ⟨1, 1, 4, 3, 2⟩, ⟨1, 1, 4, 3, 3⟩, ⟨1, 1, 4, 3, 4⟩, ⟨1, 1, 4, 4, 0⟩,
  ⟨1, 1, 4, 4, 1⟩, ⟨1, 1, 4, 4, 2⟩, ⟨1, 1, 4, 4, 3⟩, ⟨1, 1, 4, 4, 4⟩, ⟨1, 2, 0, 0, 1⟩, ⟨1, 2, 0, 0, 2⟩, ⟨1, 2, 0, 0, 3⟩, ⟨1, 2, 0, 0, 4⟩,
  ⟨1, 2, 0, 1, 2⟩, ⟨1, 2, 0, 1, 3⟩, ⟨1, 2, 0, 1, 4⟩, ⟨1, 2, 0, 2, 0⟩, ⟨1, 2, 0, 2, 1⟩, ⟨1, 2, 0, 2, 2⟩, ⟨1, 2, 0, 2, 3⟩, ⟨1, 2, 0, 2, 4⟩,
  ⟨1, 2, 0, 3, 0⟩, ⟨1, 2, 0, 3, 1⟩, ⟨1, 2, 0, 3, 3⟩, ⟨1, 2, 0, 3, 4⟩, ⟨1, 2, 0, 4, 0⟩, ⟨1, 2, 0, 4, 1⟩, ⟨1, 2, 0, 4, 2⟩, ⟨1, 2, 0, 4, 3⟩,
  ⟨1, 2, 0, 4, 4⟩, ⟨1, 2, 1, 0, 0⟩, ⟨1, 2, 1, 0, 2⟩, ⟨1, 2, 1, 0, 3⟩, ⟨1, 2, 1, 0, 4⟩, ⟨1, 2, 1, 1, 2⟩, ⟨1, 2, 1, 1, 3⟩, ⟨1, 2, 1, 2, 0⟩,
  ⟨1, 2, 1, 2, 1⟩, ⟨1, 2, 1, 2, 2⟩, ⟨1, 2, 1, 2, 3⟩, ⟨1, 2, 1, 2, 4⟩, ⟨1, 2, 1, 3, 0⟩, ⟨1, 2, 1, 3, 1⟩, ⟨1, 2, 1, 3, 2⟩, ⟨1, 2, 1, 3, 3⟩,
  ⟨1, 2, 1, 3, 4⟩, ⟨1, 2, 1, 4, 0⟩, ⟨1, 2, 1, 4, 1⟩, ⟨1, 2, 1, 4, 2⟩, ⟨1, 2, 1, 4, 3⟩, ⟨1, 2, 1, 4, 4⟩, ⟨1, 2, 2, 0, 0⟩, ⟨1, 2, 2, 0, 1⟩,
  ⟨1, 2, 2, 0, 3⟩, ⟨1, 2, 2, 0, 4⟩, ⟨1, 2, 2, 1, 3⟩, ⟨1, 2, 2, 1, 4⟩, ⟨1, 2, 2, 2, 0⟩, ⟨1, 2, 2, 2, 1⟩, ⟨1, 2, 2, 2, 2⟩, ⟨1, 2, 2, 2, 3⟩,
  ⟨1, 2, 2, 2, 4⟩, ⟨1, 2, 2, 3, 0⟩, ⟨1, 2, 2, 3, 1⟩, ⟨1, 2, 2, 3, 2⟩, ⟨1, 2, 2, 3, 3⟩, ⟨1, 2, 2, 3, 4⟩, ⟨1, 2, 2, 4, 0⟩, ⟨1, 2, 2, 4, 1⟩,
  ⟨1, 2, 2, 4, 3⟩, ⟨1, 2, 2, 4, 4⟩, ⟨1, 2, 3, 0, 0⟩, ⟨1, 2, 3, 0, 1⟩, ⟨1, 2, 3, 0, 2⟩, ⟨1, 2, 3, 0, 3⟩, ⟨1, 2, 3, 0, 4⟩, ⟨1, 2, 3, 1, 2⟩,
  ⟨1, 2, 3, 1, 3⟩, ⟨1, 2, 3, 1, 4⟩, ⟨1, 2, 3, 2, 0⟩, ⟨1, 2, 3, 2, 1⟩, ⟨1, 2, 3, 2, 2⟩, ⟨1, 2, 3, 2, 3⟩, ⟨1, 2, 3, 2, 4⟩, ⟨1, 2, 3, 3, 0⟩,
  ⟨1, 2, 3, 3, 1⟩, ⟨1, 2, 3, 3, 2⟩, ⟨1, 2, 3, 3, 3⟩, ⟨1, 2, 3, 3, 4⟩, ⟨1, 2, 3, 4, 0⟩, ⟨1, 2, 3, 4, 1⟩, ⟨1, 2, 3, 4, 2⟩, ⟨1, 2, 3, 4, 3⟩,
  ⟨1, 2, 3, 4, 4⟩, ⟨1, 2, 4, 0, 0⟩, ⟨1, 2, 4, 0, 1⟩, ⟨1, 2, 4, 0, 2⟩, ⟨1, 2, 4, 0, 3⟩, ⟨1, 2, 4, 1, 2⟩, ⟨1, 2, 4, 1, 3⟩, ⟨1, 2, 4, 1, 4⟩,
  ⟨1, 2, 4, 2, 0⟩, ⟨1, 2, 4, 2, 1⟩, ⟨1, 2, 4, 2, 2⟩, ⟨1, 2, 4, 2, 3⟩, ⟨1, 2, 4, 2, 4⟩, ⟨1, 2, 4, 3, 0⟩, ⟨1, 2, 4, 3, 1⟩, ⟨1, 2, 4, 3, 2⟩,
  ⟨1, 2, 4, 3, 3⟩, ⟨1, 2, 4, 3, 4⟩, ⟨1, 2, 4, 4, 0⟩, ⟨1, 2, 4, 4, 1⟩, ⟨1, 2, 4, 4, 2⟩, ⟨1, 2, 4, 4, 3⟩, ⟨1, 2, 4, 4, 4⟩, ⟨1, 3, 0, 0, 1⟩,
  ⟨1, 3, 0, 0, 2⟩, ⟨1, 3, 0, 0, 3⟩, ⟨1, 3, 0, 0, 4⟩, ⟨1, 3, 0, 1, 2⟩, ⟨1, 3, 0, 1, 3⟩, ⟨1, 3, 0, 1, 4⟩, ⟨1, 3, 0, 2, 0⟩, ⟨1, 3, 0, 2, 1⟩,
  ⟨1, 3, 0, 2, 2⟩, ⟨1, 3, 0, 2, 3⟩, ⟨1, 3, 0, 2, 4⟩, ⟨1, 3, 0, 3, 0⟩, ⟨1, 3, 0, 3, 1⟩, ⟨1, 3, 0, 3, 2⟩, ⟨1, 3, 0, 3, 4⟩, ⟨1, 3, 0, 4, 0⟩,
  ⟨1, 3, 0, 4, 1⟩, ⟨1, 3, 0, 4, 2⟩, ⟨1, 3, 0, 4, 3⟩, ⟨1, 3, 0, 4, 4⟩, ⟨1, 3, 1, 0, 0⟩, ⟨1, 3, 1, 0, 2⟩, ⟨1, 3, 1, 0, 3⟩, ⟨1, 3, 1, 0, 4⟩,
  ⟨1, 3, 1, 1, 2⟩, ⟨1, 3, 1, 1, 3⟩, ⟨1, 3, 1, 2, 0⟩, ⟨1, 3, 1, 2, 1⟩, ⟨1, 3, 1, 2, 2⟩, ⟨1, 3, 1, 2, 3⟩, ⟨1, 3, 1, 2, 4⟩, ⟨1, 3, 1, 3, 0⟩,
  ⟨1, 3, 1, 3, 1⟩, ⟨1, 3, 1, 3, 2⟩, ⟨1, 3, 1, 3, 3⟩, ⟨1, 3, 1, 3, 4⟩, ⟨1, 3, 1, 4, 0⟩, ⟨1, 3, 1, 4, 1⟩, ⟨1, 3, 1, 4, 2⟩, ⟨1, 3, 1, 4, 3⟩,
  ⟨1, 3, 1, 4, 4⟩, ⟨1, 3, 2, 0, 0⟩, ⟨1, 3, 2, 0, 1⟩, ⟨1, 3, 2, 0, 3⟩, ⟨1, 3, 2, 0, 4⟩, ⟨1, 3, 2, 1, 3⟩, ⟨1, 3, 2, 1, 4⟩, ⟨1, 3, 2, 2, 0⟩,
  ⟨1, 3, 2, 2, 1⟩, ⟨1, 3, 2, 2, 2⟩, ⟨1, 3, 2, 2, 3⟩, ⟨1, 3, 2, 2, 4⟩, ⟨1, 3, 2, 3, 0⟩, ⟨1, 3, 2, 3, 1⟩, ⟨1, 3, 2, 3, 2⟩, ⟨1, 3, 2, 3, 3⟩,
  ⟨1, 3, 2, 3, 4⟩, ⟨1, 3, 2, 4, 0⟩, ⟨1, 3, 2, 4, 1⟩, ⟨1, 3, 2, 4, 3⟩, ⟨1, 3, 2, 4, 4⟩, ⟨1, 3, 3, 0, 0⟩, ⟨1, 3, 3, 0, 1⟩, ⟨1, 3, 3, 0, 2⟩,
  ⟨1, 3, 3, 0, 3⟩, ⟨1, 3, 3, 0, 4⟩, ⟨1, 3, 3, 1, 2⟩, ⟨1, 3, 3, 1, 3⟩, ⟨1, 3, 3, 1, 4⟩, ⟨1, 3, 3, 2, 0⟩, ⟨1, 3, 3, 2, 1⟩, ⟨1, 3, 3, 2, 2⟩,
  ⟨1, 3, 3, 2, 3⟩, ⟨1, 3, 3, 2, 4⟩, ⟨1, 3, 3, 3, 0⟩, ⟨1, 3, 3, 3, 1⟩, ⟨1, 3, 3, 3, 2⟩, ⟨1, 3, 3, 3, 3⟩, ⟨1, 3, 3, 3, 4⟩, ⟨1, 3, 3, 4, 0⟩,
  ⟨1, 3, 3, 4, 1⟩, ⟨1, 3, 3, 4, 2⟩, ⟨1, 3, 3, 4, 3⟩, ⟨1, 3, 3, 4, 4⟩, ⟨1, 3, 4, 0, 0⟩, ⟨1, 3, 4, 0, 1⟩, ⟨1, 3, 4, 0, 2⟩, ⟨1, 3, 4, 0, 3⟩,
  ⟨1, 3, 4, 1, 2⟩, ⟨1, 3, 4, 1, 3⟩, ⟨1, 3, 4, 1, 4⟩, ⟨1, 3, 4, 2, 0⟩, ⟨1, 3, 4, 2, 1⟩, ⟨1, 3, 4, 2, 2⟩, ⟨1, 3, 4, 2, 3⟩, ⟨1, 3, 4, 2, 4⟩,
  ⟨1, 3, 4, 3, 0⟩, ⟨1, 3, 4, 3, 1⟩, ⟨1, 3, 4, 3, 2⟩, ⟨1, 3, 4, 3, 3⟩, ⟨1, 3, 4, 3, 4⟩, ⟨1, 3, 4, 4, 0⟩, ⟨1, 3, 4, 4, 1⟩, ⟨1, 3, 4, 4, 2⟩,
  ⟨1, 3, 4, 4, 3⟩, ⟨1, 3, 4, 4, 4⟩, ⟨1, 4, 0, 0, 1⟩, ⟨1, 4, 0, 0, 2⟩, ⟨1, 4, 0, 0, 3⟩, ⟨1, 4, 0, 1, 2⟩, ⟨1, 4, 0, 1, 3⟩, ⟨1, 4, 0, 2, 0⟩,
  ⟨1, 4, 0, 2, 1⟩, ⟨1, 4, 0, 2, 2⟩, ⟨1, 4, 0, 2, 3⟩, ⟨1, 4, 0, 3, 0⟩, ⟨1, 4, 0, 3, 1⟩, ⟨1, 4, 0, 3, 2⟩, ⟨1, 4, 0, 3, 3⟩, ⟨1, 4, 0, 4, 0⟩,
  ⟨1, 4, 0, 4, 1⟩, ⟨1, 4, 0, 4, 2⟩, ⟨1, 4, 0, 4, 3⟩, ⟨1, 4, 1, 0, 0⟩, ⟨1, 4, 1, 0, 2⟩, ⟨1, 4, 1, 0, 3⟩, ⟨1, 4, 1, 1, 2⟩, ⟨1, 4, 1, 1, 3⟩,
  ⟨1, 4, 1, 2, 0⟩, ⟨1, 4, 1, 2, 1⟩, ⟨1, 4, 1, 2, 2⟩, ⟨1, 4, 1, 2, 3⟩, ⟨1, 4, 1, 3, 0⟩, ⟨1, 4, 1, 3, 1⟩, ⟨1, 4, 1, 3, 2⟩, ⟨1, 4, 1, 3, 3⟩,
  ⟨1, 4, 1, 4, 0⟩, ⟨1, 4, 1, 4, 1⟩, ⟨1, 4, 1, 4, 2⟩, ⟨1, 4, 1, 4, 3⟩, ⟨1, 4, 2, 0, 0⟩, ⟨1, 4, 2, 0, 1⟩, ⟨1, 4, 2, 0, 3⟩, ⟨1, 4, 2, 2, 0⟩,
  ⟨1, 4, 2, 2, 1⟩, ⟨1, 4, 2, 2, 2⟩, ⟨1, 4, 2, 2, 3⟩, ⟨1, 4, 2, 3, 0⟩, ⟨1, 4, 2, 3, 1⟩, ⟨1, 4, 2, 3, 2⟩, ⟨1, 4, 2, 3, 3⟩, ⟨1, 4, 2, 4, 0⟩,
  ⟨1, 4, 2, 4, 1⟩, ⟨1, 4, 2, 4, 3⟩, ⟨1, 4, 3, 0, 0⟩, ⟨1, 4, 3, 0, 1⟩, ⟨1, 4, 3, 0, 2⟩, ⟨1, 4, 3, 0, 3⟩, ⟨1, 4, 3, 1, 2⟩, ⟨1, 4, 3, 1, 3⟩,
  ⟨1, 4, 3, 2, 0⟩, ⟨1, 4, 3, 2, 1⟩, ⟨1, 4, 3, 2, 2⟩, ⟨1, 4, 3, 2, 3⟩, ⟨1, 4, 3, 3, 0⟩, ⟨1, 4, 3, 3, 1⟩, ⟨1, 4, 3, 3, 2⟩, ⟨1, 4, 3, 3, 3⟩,
  ⟨1, 4, 3, 4, 0⟩, ⟨1, 4, 3, 4, 1⟩, ⟨1, 4, 3, 4, 2⟩, ⟨1, 4, 3, 4, 3⟩, ⟨1, 4, 4, 0, 0⟩, ⟨1, 4, 4, 0, 1⟩, ⟨1, 4, 4, 0, 2⟩, ⟨1, 4, 4, 0, 3⟩,
  ⟨1, 4, 4, 1, 2⟩, ⟨1, 4, 4, 1, 3⟩, ⟨1, 4, 4, 2, 0⟩, ⟨1, 4, 4, 2, 1⟩, ⟨1, 4, 4, 2, 2⟩, ⟨1, 4, 4, 2, 3⟩, ⟨1, 4, 4, 3, 0⟩, ⟨1, 4, 4, 3, 1⟩,
  ⟨1, 4, 4, 3, 2⟩, ⟨1, 4, 4, 3, 3⟩, ⟨1, 4, 4, 4, 0⟩, ⟨1, 4, 4, 4, 1⟩, ⟨1, 4, 4, 4, 2⟩, ⟨1, 4, 4, 4, 3⟩, ⟨2, 0, 0, 0, 1⟩, ⟨2, 0, 0, 0, 2⟩,
  ⟨2, 0, 0, 0, 3⟩, ⟨2, 0, 0, 0, 4⟩, ⟨2, 0, 0, 1, 0⟩, ⟨2, 0, 0, 1, 1⟩, ⟨2, 0, 0, 1, 2⟩, ⟨2, 0, 0, 1, 3⟩, ⟨2, 0, 0, 1, 4⟩, ⟨2, 0, 0, 2, 2⟩,
  ⟨2, 0, 0, 2, 3⟩, ⟨2, 0, 0, 2, 4⟩, ⟨2, 0, 0, 3, 1⟩, ⟨2, 0, 0, 3, 2⟩, ⟨2, 0, 0, 3, 3⟩, ⟨2, 0, 0, 3, 4⟩, ⟨2, 0, 0, 4, 0⟩, ⟨2, 0, 0, 4, 1⟩,
  ⟨2, 0, 0, 4, 2⟩, ⟨2, 0, 0, 4, 3⟩, ⟨2, 0, 0, 4, 4⟩, ⟨2, 0, 1, 0, 0⟩, ⟨2, 0, 1, 0, 2⟩, ⟨2, 0, 1, 0, 3⟩, ⟨2, 0, 1, 0, 4⟩, ⟨2, 0, 1, 1, 0⟩,
  ⟨2, 0, 1, 1, 1⟩, ⟨2, 0, 1, 1, 2⟩, ⟨2, 0, 1, 1, 3⟩, ⟨2, 0, 1, 1, 4⟩, ⟨2, 0, 1, 2, 2⟩, ⟨2, 0, 1, 2, 3⟩, ⟨2, 0, 1, 2, 4⟩, ⟨2, 0, 1, 3, 0⟩,
  ⟨2, 0, 1, 3, 1⟩, ⟨2, 0, 1, 3, 2⟩, ⟨2, 0, 1, 3, 3⟩, ⟨2, 0, 1, 3, 4⟩, ⟨2, 0, 1, 4, 0⟩, ⟨2, 0, 1, 4, 1⟩, ⟨2, 0, 1, 4, 2⟩, ⟨2, 0, 1, 4, 3⟩,
  ⟨2, 0, 1, 4, 4⟩, ⟨2, 0, 2, 0, 0⟩, ⟨2, 0, 2, 0, 1⟩, ⟨2, 0, 2, 0, 3⟩, ⟨2, 0, 2, 0, 4⟩, ⟨2, 0, 2, 1, 0⟩, ⟨2, 0, 2, 1, 1⟩, ⟨2, 0, 2, 1, 3⟩,
  ⟨2, 0, 2, 2, 2⟩, ⟨2, 0, 2, 2, 3⟩, ⟨2, 0, 2, 2, 4⟩, ⟨2, 0, 2, 3, 0⟩, ⟨2, 0, 2, 3, 1⟩, ⟨2, 0, 2, 3, 2⟩, ⟨2, 0, 2, 3, 3⟩, ⟨2, 0, 2, 3, 4⟩,
  ⟨2, 0, 2, 4, 0⟩, ⟨2, 0, 2, 4, 1⟩, ⟨2, 0, 2, 4, 3⟩, ⟨2, 0, 2, 4, 4⟩, ⟨2, 0, 3, 0, 0⟩, ⟨2, 0, 3, 0, 1⟩, ⟨2, 0, 3, 0, 2⟩, ⟨2, 0, 3, 0, 3⟩,
  ⟨2, 0, 3, 0, 4⟩, ⟨2, 0, 3, 1, 0⟩, ⟨2, 0, 3, 1, 1⟩, ⟨2, 0, 3, 1, 2⟩, ⟨2, 0, 3, 1, 3⟩, ⟨2, 0, 3, 1, 4⟩, ⟨2, 0, 3, 2, 2⟩, ⟨2, 0, 3, 2, 3⟩,
  ⟨2, 0, 3, 2, 4⟩, ⟨2, 0, 3, 3, 0⟩, ⟨2, 0, 3, 3, 1⟩, ⟨2, 0, 3, 3, 2⟩, ⟨2, 0, 3, 3, 3⟩, ⟨2, 0, 3, 3, 4⟩, ⟨2, 0, 3, 4, 0⟩, ⟨2, 0, 3, 4, 1⟩,
  ⟨2, 0, 3, 4, 2⟩, ⟨2, 0, 3, 4, 3⟩, ⟨2, 0, 3, 4, 4⟩, ⟨2, 0, 4, 0, 0⟩, ⟨2, 0, 4, 0, 1⟩, ⟨2, 0, 4, 0, 2⟩, ⟨2, 0, 4, 0, 3⟩, ⟨2, 0, 4, 1, 0⟩,
  ⟨2, 0, 4, 1, 1⟩, ⟨2, 0, 4, 1, 2⟩, ⟨2, 0, 4, 1, 3⟩, ⟨2, 0, 4, 1, 4⟩, ⟨2, 0, 4, 2, 2⟩, ⟨2, 0, 4, 2, 3⟩, ⟨2, 0, 4, 2, 4⟩, ⟨2, 0, 4, 3, 0⟩,
  ⟨2, 0, 4, 3, 1⟩, ⟨2, 0, 4, 3, 2⟩, ⟨2, 0, 4, 3, 3⟩, ⟨2, 0, 4, 3, 4⟩, ⟨2, 0, 4, 4, 0⟩, ⟨2, 0, 4, 4, 1⟩, ⟨2, 0, 4, 4, 2⟩, ⟨2, 0, 4, 4, 3⟩,
  ⟨2, 0, 4, 4, 4⟩, ⟨2, 1, 0, 0, 1⟩, ⟨2, 1, 0, 0, 2⟩, ⟨2, 1, 0, 0, 3⟩, ⟨2, 1, 0, 0, 4⟩, ⟨2, 1, 0, 2, 2⟩, ⟨2, 1, 0, 2, 3⟩, ⟨2, 1, 0, 2, 4⟩,
  ⟨2, 1, 0, 3, 0⟩, ⟨2, 1, 0, 3, 2⟩, ⟨2, 1, 0, 3, 3⟩, ⟨2, 1, 0, 3, 4⟩, ⟨2, 1, 0, 4, 0⟩, ⟨2, 1, 0, 4, 1⟩, ⟨2, 1, 0, 4, 2⟩, ⟨2, 1, 0, 4, 3⟩,
  ⟨2, 1, 0, 4, 4⟩, ⟨2, 1, 1, 0, 0⟩, ⟨2, 1, 1, 0, 2⟩, ⟨2, 1, 1, 0, 3⟩, ⟨2, 1, 1, 0, 4⟩, ⟨2, 1, 1, 2, 2⟩, ⟨2, 1, 1, 2, 3⟩, ⟨2, 1, 1, 2, 4⟩,
  ⟨2, 1, 1, 3, 0⟩, ⟨2, 1, 1, 3, 1⟩, ⟨2, 1, 1, 3, 2⟩, ⟨2, 1, 1, 3, 3⟩, ⟨2, 1, 1, 3, 4⟩, ⟨2, 1, 1, 4, 0⟩, ⟨2, 1, 1, 4, 1⟩, ⟨2, 1, 1, 4, 2⟩,
  ⟨2, 1, 1, 4, 3⟩, ⟨2, 1, 1, 4, 4⟩, ⟨2, 1, 2, 0, 0⟩, ⟨2, 1, 2, 0, 1⟩, ⟨2, 1, 2, 0, 3⟩, ⟨2, 1, 2, 0, 4⟩, ⟨2, 1, 2, 2, 2⟩, ⟨2, 1, 2, 2, 3⟩,
  ⟨2, 1, 2, 2, 4⟩, ⟨2, 1, 2, 3, 0⟩, ⟨2, 1, 2, 3, 1⟩, ⟨2, 1, 2, 3, 2⟩, ⟨2, 1, 2, 3, 3⟩, ⟨2, 1, 2, 3, 4⟩, ⟨2, 1, 2, 4, 0⟩, ⟨2, 1, 2, 4, 1⟩,
  ⟨2, 1, 2, 4, 3⟩, ⟨2, 1, 2, 4, 4⟩, ⟨2, 1, 3, 0, 0⟩, ⟨2, 1, 3, 0, 1⟩, ⟨2, 1, 3, 0, 2⟩, ⟨2, 1, 3, 0, 3⟩, ⟨2, 1, 3, 0, 4⟩, ⟨2, 1, 3, 2, 2⟩,
  ⟨2, 1, 3, 2, 3⟩, ⟨2, 1, 3, 2, 4⟩, ⟨2, 1, 3, 3, 0⟩, ⟨2, 1, 3, 3, 1⟩, ⟨2, 1, 3, 3, 2⟩, ⟨2, 1, 3, 3, 3⟩, ⟨2, 1, 3, 3, 4⟩, ⟨2, 1, 3, 4, 0⟩,
  ⟨2, 1, 3, 4, 1⟩, ⟨2, 1, 3, 4, 2⟩, ⟨2, 1, 3, 4, 3⟩, ⟨2, 1, 3, 4, 4⟩, ⟨2, 1, 4, 0, 0⟩, ⟨2, 1, 4, 0, 1⟩, ⟨2, 1, 4, 0, 2⟩, ⟨2, 1, 4, 0, 3⟩,
  ⟨2, 1, 4, 2, 2⟩, ⟨2, 1, 4, 2, 3⟩, ⟨2, 1, 4, 2, 4⟩, ⟨2, 1, 4, 3, 0⟩, ⟨2, 1, 4, 3, 1⟩, ⟨2, 1, 4, 3, 2⟩, ⟨2, 1, 4, 3, 3⟩, ⟨2, 1, 4, 3, 4⟩,
  ⟨2, 1, 4, 4, 0⟩, ⟨2, 1, 4, 4, 1⟩, ⟨2, 1, 4, 4, 2⟩, ⟨2, 1, 4, 4, 3⟩, ⟨2, 1, 4, 4, 4⟩, ⟨2, 2, 0, 0, 1⟩, ⟨2, 2, 0, 0, 2⟩, ⟨2, 2, 0, 0, 3⟩,
  ⟨2, 2, 0, 0, 4⟩, ⟨2, 2, 0, 1, 0⟩, ⟨2, 2, 0, 1, 1⟩, ⟨2, 2, 0, 1, 2⟩, ⟨2, 2, 0, 1, 3⟩, ⟨2, 2, 0, 1, 4⟩, ⟨2, 2, 0, 2, 2⟩, ⟨2, 2, 0, 2, 3⟩,
  ⟨2, 2, 0, 2, 4⟩, ⟨2, 2, 0, 3, 0⟩, ⟨2, 2, 0, 3, 1⟩, ⟨2, 2, 0, 3, 3⟩, ⟨2, 2, 0, 3, 4⟩, ⟨2, 2, 0, 4, 0⟩, ⟨2, 2, 0, 4, 1⟩, ⟨2, 2, 0, 4, 2⟩,
  ⟨2, 2, 0, 4, 3⟩, ⟨2, 2, 0, 4, 4⟩, ⟨2, 2, 1, 0, 0⟩, ⟨2, 2, 1, 0, 2⟩, ⟨2, 2, 1, 0, 3⟩, ⟨2, 2, 1, 0, 4⟩, ⟨2, 2, 1, 1, 0⟩, ⟨2, 2, 1, 1, 1⟩,
  ⟨2, 2, 1, 1, 2⟩, ⟨2, 2, 1, 1, 3⟩, ⟨2, 2, 1, 1, 4⟩, ⟨2, 2, 1, 2, 2⟩, ⟨2, 2, 1, 2, 3⟩, ⟨2, 2, 1, 2, 4⟩, ⟨2, 2, 1, 3, 0⟩, ⟨2, 2, 1, 3, 1⟩,
  ⟨2, 2, 1, 3, 2⟩, ⟨2, 2, 1, 3, 3⟩, ⟨2, 2, 1, 3, 4⟩, ⟨2, 2, 1, 4, 0⟩, ⟨2, 2, 1, 4, 1⟩, ⟨2, 2, 1, 4, 2⟩, ⟨2, 2, 1, 4, 3⟩, ⟨2, 2, 1, 4, 4⟩,
  ⟨2, 2, 2, 0, 0⟩, ⟨2, 2, 2, 0, 1⟩, ⟨2, 2, 2, 0, 3⟩, ⟨2, 2, 2, 0, 4⟩, ⟨2, 2, 2, 1, 0⟩, ⟨2, 2, 2, 1, 1⟩, ⟨2, 2, 2, 1, 3⟩, ⟨2, 2, 2, 2, 2⟩,
  ⟨2, 2, 2, 2, 3⟩, ⟨2, 2, 2, 2, 4⟩, ⟨2, 2, 2, 3, 0⟩, ⟨2, 2, 2, 3, 1⟩, ⟨2, 2, 2, 3, 2⟩, ⟨2, 2, 2, 3, 3⟩, ⟨2, 2, 2, 3, 4⟩, ⟨2, 2, 2, 4, 0⟩,
  ⟨2, 2, 2, 4, 1⟩, ⟨2, 2, 2, 4, 3⟩, ⟨2, 2, 2, 4, 4⟩, ⟨2, 2, 3, 0, 0⟩, ⟨2, 2, 3, 0, 1⟩, ⟨2, 2, 3, 0, 2⟩, ⟨2, 2, 3, 0, 3⟩, ⟨2, 2, 3, 0, 4⟩,
  ⟨2, 2, 3, 1, 0⟩, ⟨2, 2, 3, 1, 1⟩, ⟨2, 2, 3, 1, 2⟩, ⟨2, 2, 3, 1, 3⟩, ⟨2, 2, 3, 1, 4⟩, ⟨2, 2, 3, 2, 2⟩, ⟨2, 2, 3, 2, 3⟩, ⟨2, 2, 3, 2, 4⟩,
  ⟨2, 2, 3, 3, 0⟩, ⟨2, 2, 3, 3, 1⟩, ⟨2, 2, 3, 3, 2⟩, ⟨2, 2, 3, 3, 3⟩, ⟨2, 2, 3, 3, 4⟩, ⟨2, 2, 3, 4, 0⟩, ⟨2, 2, 3, 4, 1⟩, ⟨2, 2, 3, 4, 2⟩,
  ⟨2, 2, 3, 4, 3⟩, ⟨2, 2, 3, 4, 4⟩, ⟨2, 2, 4, 0, 0⟩, ⟨2, 2, 4, 0, 1⟩, ⟨2, 2, 4, 0, 2⟩, ⟨2, 2, 4, 0, 3⟩, ⟨2, 2, 4, 1, 0⟩, ⟨2, 2, 4, 1, 1⟩,
  ⟨2, 2, 4, 1, 2⟩, ⟨2, 2, 4, 1, 3⟩, ⟨2, 2, 4, 1, 4⟩, ⟨2, 2, 4, 2, 2⟩, ⟨2, 2, 4, 2, 3⟩, ⟨2, 2, 4, 2, 4⟩, ⟨2, 2, 4, 3, 0⟩, ⟨2, 2, 4, 3, 1⟩,
  ⟨2, 2, 4, 3, 2⟩, ⟨2, 2, 4, 3, 3⟩, ⟨2, 2, 4, 3, 4⟩, ⟨2, 2, 4, 4, 0⟩, ⟨2, 2, 4, 4, 1⟩, ⟨2, 2, 4, 4, 2⟩, ⟨2, 2, 4, 4, 3⟩, ⟨2, 2, 4, 4, 4⟩,
  ⟨2, 3, 0, 0, 1⟩, ⟨2, 3, 0, 0, 2⟩, ⟨2, 3, 0, 0, 3⟩, ⟨2, 3, 0, 0, 4⟩, ⟨2, 3, 0, 1, 0⟩, ⟨2, 3, 0, 1, 1⟩, ⟨2, 3, 0, 1, 2⟩, ⟨2, 3, 0, 1, 3⟩,
  ⟨2, 3, 0, 1, 4⟩, ⟨2, 3, 0, 2, 2⟩, ⟨2, 3, 0, 2, 3⟩, ⟨2, 3, 0, 2, 4⟩, ⟨2, 3, 0, 3, 0⟩, ⟨2, 3, 0, 3, 1⟩, ⟨2, 3, 0, 3, 2⟩, ⟨2, 3, 0, 3, 4⟩,
  ⟨2, 3, 0, 4, 0⟩, ⟨2, 3, 0, 4, 1⟩, ⟨2, 3, 0, 4, 2⟩, ⟨2, 3, 0, 4, 3⟩, ⟨2, 3, 0, 4, 4⟩, ⟨2, 3, 1, 0, 0⟩, ⟨2, 3, 1, 0, 2⟩, ⟨2, 3, 1, 0, 3⟩,
  ⟨2, 3, 1, 0, 4⟩, ⟨2, 3, 1, 1, 0⟩, ⟨2, 3, 1, 1, 1⟩, ⟨2, 3, 1, 1, 2⟩, ⟨2, 3, 1, 1, 3⟩, ⟨2, 3, 1, 1, 4⟩, ⟨2, 3, 1, 2, 2⟩, ⟨2, 3, 1, 2, 3⟩,
  ⟨2, 3, 1, 2, 4⟩, ⟨2, 3, 1, 3, 0⟩, ⟨2, 3, 1, 3, 1⟩, ⟨2, 3, 1, 3, 2⟩, ⟨2, 3, 1, 3, 3⟩, ⟨2, 3, 1, 3, 4⟩, ⟨2, 3, 1, 4, 0⟩, ⟨2, 3, 1, 4, 1⟩,
  ⟨2, 3, 1, 4, 2⟩, ⟨2, 3, 1, 4, 3⟩, ⟨2, 3, 1, 4, 4⟩, ⟨2, 3, 2, 0, 0⟩, ⟨2, 3, 2, 0, 1⟩, ⟨2, 3, 2, 0, 3⟩, ⟨2, 3, 2, 0, 4⟩, ⟨2, 3, 2, 1, 0⟩,
  ⟨2, 3, 2, 1, 1⟩, ⟨2, 3, 2, 1, 3⟩, ⟨2, 3, 2, 2, 2⟩, ⟨2, 3, 2, 2, 3⟩, ⟨2, 3, 2, 2, 4⟩, ⟨2, 3, 2, 3, 0⟩, ⟨2, 3, 2, 3, 1⟩, ⟨2, 3, 2, 3, 2⟩,
  ⟨2, 3, 2, 3, 3⟩, ⟨2, 3, 2, 3, 4⟩, ⟨2, 3, 2, 4, 0⟩, ⟨2, 3, 2, 4, 1⟩, ⟨2, 3, 2, 4, 3⟩, ⟨2, 3, 2, 4, 4⟩, ⟨2, 3, 3, 0, 0⟩, ⟨2, 3, 3, 0, 1⟩,
  ⟨2, 3, 3, 0, 2⟩, ⟨2, 3, 3, 0, 3⟩, ⟨2, 3, 3, 0, 4⟩, ⟨2, 3, 3, 1, 0⟩, ⟨2, 3, 3, 1, 1⟩, ⟨2, 3, 3, 1, 2⟩, ⟨2, 3, 3, 1, 3⟩, ⟨2, 3, 3, 1, 4⟩,
  ⟨2, 3, 3, 2, 2⟩, ⟨2, 3, 3, 2, 3⟩, ⟨2, 3, 3, 2, 4⟩, ⟨2, 3, 3, 3, 0⟩, ⟨2, 3, 3, 3, 1⟩, ⟨2, 3, 3, 3, 2⟩, ⟨2, 3, 3, 3, 3⟩, ⟨2, 3, 3, 3, 4⟩,
  ⟨2, 3, 3, 4, 0⟩, ⟨2, 3, 3, 4, 1⟩, ⟨2, 3, 3, 4, 2⟩, ⟨2, 3, 3, 4, 3⟩, ⟨2, 3, 3, 4, 4⟩, ⟨2, 3, 4, 0, 0⟩, ⟨2, 3, 4, 0, 1⟩, ⟨2, 3, 4, 0, 2⟩,
  ⟨2, 3, 4, 0, 3⟩, ⟨2, 3, 4, 1, 0⟩, ⟨2, 3, 4, 1, 1⟩, ⟨2, 3, 4, 1, 2⟩, ⟨2, 3, 4, 1, 3⟩, ⟨2, 3, 4, 1, 4⟩, ⟨2, 3, 4, 2, 2⟩, ⟨2, 3, 4, 2, 3⟩,
  ⟨2, 3, 4, 2, 4⟩, ⟨2, 3, 4, 3, 0⟩, ⟨2, 3, 4, 3, 1⟩, ⟨2, 3, 4, 3, 2⟩, ⟨2, 3, 4, 3, 3⟩, ⟨2, 3, 4, 3, 4⟩, ⟨2, 3, 4, 4, 0⟩, ⟨2, 3, 4, 4, 1⟩,
  ⟨2, 3, 4, 4, 2⟩, ⟨2, 3, 4, 4, 3⟩, ⟨2, 3, 4, 4, 4⟩, ⟨2, 4, 0, 0, 1⟩, ⟨2, 4, 0, 0, 2⟩, ⟨2, 4, 0, 0, 3⟩, ⟨2, 4, 0, 1, 0⟩, ⟨2, 4, 0, 1, 1⟩,
  ⟨2, 4, 0, 1, 2⟩, ⟨2, 4, 0, 1, 3⟩, ⟨2, 4, 0, 2, 2⟩, ⟨2, 4, 0, 2, 3⟩, ⟨2, 4, 0, 3, 0⟩, ⟨2, 4, 0, 3, 1⟩, ⟨2, 4, 0, 3, 2⟩, ⟨2, 4, 0, 3, 3⟩,
  ⟨2, 4, 0, 4, 0⟩, ⟨2, 4, 0, 4, 1⟩, ⟨2, 4, 0, 4, 2⟩, ⟨2, 4, 0, 4, 3⟩, ⟨2, 4, 1, 0, 0⟩, ⟨2, 4, 1, 0, 2⟩, ⟨2, 4, 1, 0, 3⟩, ⟨2, 4, 1, 1, 0⟩,
  ⟨2, 4, 1, 1, 1⟩, ⟨2, 4, 1, 1, 2⟩, ⟨2, 4, 1, 1, 3⟩, ⟨2, 4, 1, 2, 2⟩, ⟨2, 4, 1, 2, 3⟩, ⟨2, 4, 1, 3, 0⟩, ⟨2, 4, 1, 3, 1⟩, ⟨2, 4, 1, 3, 2⟩,
  ⟨2, 4, 1, 3, 3⟩, ⟨2, 4, 1, 4, 0⟩, ⟨2, 4, 1, 4, 1⟩, ⟨2, 4, 1, 4, 2⟩, ⟨2, 4, 1, 4, 3⟩, ⟨2, 4, 2, 0, 0⟩, ⟨2, 4, 2, 0, 1⟩, ⟨2, 4, 2, 0, 3⟩,
  ⟨2, 4, 2, 1, 0⟩, ⟨2, 4, 2, 1, 1⟩, ⟨2, 4, 2, 1, 3⟩, ⟨2, 4, 2, 3, 0⟩, ⟨2, 4, 2, 3, 1⟩, ⟨2, 4, 2, 3, 2⟩, ⟨2, 4, 2, 3, 3⟩, ⟨2, 4, 2, 4, 0⟩,
  ⟨2, 4, 2, 4, 1⟩, ⟨2, 4, 2, 4, 3⟩, ⟨2, 4, 3, 0, 0⟩, ⟨2, 4, 3, 0, 1⟩, ⟨2, 4, 3, 0, 2⟩, ⟨2, 4, 3, 0, 3⟩, ⟨2, 4, 3, 1, 0⟩, ⟨2, 4, 3, 1, 1⟩,
  ⟨2, 4, 3, 1, 2⟩, ⟨2, 4, 3, 1, 3⟩, ⟨2, 4, 3, 2, 2⟩, ⟨2, 4, 3, 2, 3⟩, ⟨2, 4, 3, 3, 0⟩, ⟨2, 4, 3, 3, 1⟩, ⟨2, 4, 3, 3, 2⟩, ⟨2, 4, 3, 3, 3⟩,
  ⟨2, 4, 3, 4, 0⟩, ⟨2, 4, 3, 4, 1⟩, ⟨2, 4, 3, 4, 2⟩, ⟨2, 4, 3, 4, 3⟩, ⟨2, 4, 4, 0, 0⟩, ⟨2, 4, 4, 0, 1⟩, ⟨2, 4, 4, 0, 2⟩, ⟨2, 4, 4, 0, 3⟩,
  ⟨2, 4, 4, 1, 0⟩, ⟨2, 4, 4, 1, 1⟩, ⟨2, 4, 4, 1, 2⟩, ⟨2, 4, 4, 1, 3⟩, ⟨2, 4, 4, 2, 2⟩, ⟨2, 4, 4, 2, 3⟩, ⟨2, 4, 4, 3, 0⟩, ⟨2, 4, 4, 3, 1⟩,
  ⟨2, 4, 4, 3, 2⟩, ⟨2, 4, 4, 3, 3⟩, ⟨2, 4, 4, 4, 0⟩, ⟨2, 4, 4, 4, 1⟩, ⟨2, 4, 4, 4, 2⟩, ⟨2, 4, 4, 4, 3⟩, ⟨3, 0, 0, 0, 1⟩, ⟨3, 0, 0, 0, 2⟩,
  ⟨3, 0, 0, 0, 3⟩, ⟨3, 0, 0, 0, 4⟩, ⟨3, 0, 0, 1, 0⟩, ⟨3, 0, 0, 1, 1⟩, ⟨3, 0, 0, 1, 2⟩, ⟨3, 0, 0, 1, 3⟩, ⟨3, 0, 0, 1, 4⟩, ⟨3, 0, 0, 2, 0⟩,
  ⟨3, 0, 0, 2, 1⟩, ⟨3, 0, 0, 2, 2⟩, ⟨3, 0, 0, 2, 3⟩, ⟨3, 0, 0, 2, 4⟩, ⟨3, 0, 0, 3, 2⟩, ⟨3, 0, 0, 3, 3⟩, ⟨3, 0, 0, 3, 4⟩, ⟨3, 0, 0, 4, 0⟩,
  ⟨3, 0, 0, 4, 1⟩, ⟨3, 0, 0, 4, 2⟩, ⟨3, 0, 0, 4, 3⟩, ⟨3, 0, 0, 4, 4⟩, ⟨3, 0, 1, 0, 0⟩, ⟨3, 0, 1, 0, 2⟩, ⟨3, 0, 1, 0, 3⟩, ⟨3, 0, 1, 0, 4⟩,
  ⟨3, 0, 1, 1, 0⟩, ⟨3, 0, 1, 1, 1⟩, ⟨3, 0, 1, 1, 2⟩, ⟨3, 0, 1, 1, 3⟩, ⟨3, 0, 1, 1, 4⟩, ⟨3, 0, 1, 2, 0⟩, ⟨3, 0, 1, 2, 1⟩, ⟨3, 0, 1, 2, 2⟩,
  ⟨3, 0, 1, 2, 3⟩, ⟨3, 0, 1, 2, 4⟩, ⟨3, 0, 1, 3, 2⟩, ⟨3, 0, 1, 3, 3⟩, ⟨3, 0, 1, 3, 4⟩, ⟨3, 0, 1, 4, 0⟩, ⟨3, 0, 1, 4, 1⟩, ⟨3, 0, 1, 4, 2⟩,
  ⟨3, 0, 1, 4, 3⟩, ⟨3, 0, 1, 4, 4⟩, ⟨3, 0, 2, 0, 0⟩, ⟨3, 0, 2, 0, 1⟩, ⟨3, 0, 2, 0, 3⟩, ⟨3, 0, 2, 0, 4⟩, ⟨3, 0, 2, 1, 0⟩, ⟨3, 0, 2, 1, 1⟩,
  ⟨3, 0, 2, 1, 3⟩, ⟨3, 0, 2, 1, 4⟩, ⟨3, 0, 2, 2, 0⟩, ⟨3, 0, 2, 2, 1⟩, ⟨3, 0, 2, 2, 2⟩, ⟨3, 0, 2, 2, 3⟩, ⟨3, 0, 2, 2, 4⟩, ⟨3, 0, 2, 3, 2⟩,
  ⟨3, 0, 2, 3, 3⟩, ⟨3, 0, 2, 3, 4⟩, ⟨3, 0, 2, 4, 0⟩, ⟨3, 0, 2, 4, 1⟩, ⟨3, 0, 2, 4, 3⟩, ⟨3, 0, 2, 4, 4⟩, ⟨3, 0, 3, 0, 0⟩, ⟨3, 0, 3, 0, 1⟩,
  ⟨3, 0, 3, 0, 2⟩, ⟨3, 0, 3, 0, 3⟩, ⟨3, 0, 3, 0, 4⟩, ⟨3, 0, 3, 1, 0⟩, ⟨3, 0, 3, 1, 1⟩, ⟨3, 0, 3, 1, 2⟩, ⟨3, 0, 3, 1, 3⟩, ⟨3, 0, 3, 2, 0⟩,
  ⟨3, 0, 3, 2, 1⟩, ⟨3, 0, 3, 2, 2⟩, ⟨3, 0, 3, 2, 3⟩, ⟨3, 0, 3, 2, 4⟩, ⟨3, 0, 3, 3, 2⟩, ⟨3, 0, 3, 3, 3⟩, ⟨3, 0, 3, 3, 4⟩, ⟨3, 0, 3, 4, 0⟩,
  ⟨3, 0, 3, 4, 1⟩, ⟨3, 0, 3, 4, 2⟩, ⟨3, 0, 3, 4, 3⟩, ⟨3, 0, 3, 4, 4⟩, ⟨3, 0, 4, 0, 0⟩, ⟨3, 0, 4, 0, 1⟩, ⟨3, 0, 4, 0, 2⟩, ⟨3, 0, 4, 0, 3⟩,
  ⟨3, 0, 4, 1, 0⟩, ⟨3, 0, 4, 1, 1⟩, ⟨3, 0, 4, 1, 2⟩, ⟨3, 0, 4, 1, 3⟩, ⟨3, 0, 4, 1, 4⟩, ⟨3, 0, 4, 2, 0⟩, ⟨3, 0, 4, 2, 1⟩, ⟨3, 0, 4, 2, 2⟩,
  ⟨3, 0, 4, 2, 3⟩, ⟨3, 0, 4, 2, 4⟩, ⟨3, 0, 4, 3, 2⟩, ⟨3, 0, 4, 3, 3⟩, ⟨3, 0, 4, 3, 4⟩, ⟨3, 0, 4, 4, 0⟩, ⟨3, 0, 4, 4, 1⟩, ⟨3, 0, 4, 4, 2⟩,
  ⟨3, 0, 4, 4, 3⟩, ⟨3, 0, 4, 4, 4⟩, ⟨3, 1, 0, 0, 1⟩, ⟨3, 1, 0, 0, 2⟩, ⟨3, 1, 0, 0, 3⟩, ⟨3, 1, 0, 0, 4⟩, ⟨3, 1, 0, 2, 1⟩, ⟨3, 1, 0, 2, 2⟩,
  ⟨3, 1, 0, 2, 3⟩, ⟨3, 1, 0, 2, 4⟩, ⟨3, 1, 0, 3, 2⟩, ⟨3, 1, 0, 3, 3⟩, ⟨3, 1, 0, 3, 4⟩, ⟨3, 1, 0, 4, 1⟩, ⟨3, 1, 0, 4, 2⟩, ⟨3, 1, 0, 4, 3⟩,
  ⟨3, 1, 0, 4, 4⟩, ⟨3, 1, 1, 0, 0⟩, ⟨3, 1, 1, 0, 2⟩, ⟨3, 1, 1, 0, 3⟩, ⟨3, 1, 1, 0, 4⟩, ⟨3, 1, 1, 2, 0⟩, ⟨3, 1, 1, 2, 2⟩, ⟨3, 1, 1, 2, 3⟩,
  ⟨3, 1, 1, 2, 4⟩, ⟨3, 1, 1, 3, 2⟩, ⟨3, 1, 1, 3, 3⟩, ⟨3, 1, 1, 3, 4⟩, ⟨3, 1, 1, 4, 0⟩, ⟨3, 1, 1, 4, 2⟩, ⟨3, 1, 1, 4, 3⟩, ⟨3, 1, 1, 4, 4⟩,
  ⟨3, 1, 2, 0, 0⟩, ⟨3, 1, 2, 0, 1⟩, ⟨3, 1, 2, 0, 3⟩, ⟨3, 1, 2, 0, 4⟩, ⟨3, 1, 2, 2, 0⟩, ⟨3, 1, 2, 2, 1⟩, ⟨3, 1, 2, 2, 3⟩, ⟨3, 1, 2, 2, 4⟩,
  ⟨3, 1, 2, 3, 3⟩, ⟨3, 1, 2, 3, 4⟩, ⟨3, 1, 2, 4, 0⟩, ⟨3, 1, 2, 4, 1⟩, ⟨3, 1, 2, 4, 3⟩, ⟨3, 1, 2, 4, 4⟩, ⟨3, 1, 3, 0, 0⟩, ⟨3, 1, 3, 0, 1⟩,
  ⟨3, 1, 3, 0, 2⟩, ⟨3, 1, 3, 0, 4⟩, ⟨3, 1, 3, 2, 0⟩, ⟨3, 1, 3, 2, 1⟩, ⟨3, 1, 3, 2, 2⟩, ⟨3, 1, 3, 2, 4⟩, ⟨3, 1, 3, 3, 2⟩, ⟨3, 1, 3, 3, 4⟩,
  ⟨3, 1, 3, 4, 0⟩, ⟨3, 1, 3, 4, 1⟩, ⟨3, 1, 3, 4, 2⟩, ⟨3, 1, 3, 4, 4⟩, ⟨3, 1, 4, 0, 0⟩, ⟨3, 1, 4, 0, 1⟩, ⟨3, 1, 4, 0, 2⟩, ⟨3, 1, 4, 0, 3⟩,
  ⟨3, 1, 4, 2, 0⟩, ⟨3, 1, 4, 2, 1⟩, ⟨3, 1, 4, 2, 2⟩, ⟨3, 1, 4, 2, 3⟩, ⟨3, 1, 4, 3, 2⟩, ⟨3, 1, 4, 3, 3⟩, ⟨3, 1, 4, 4, 0⟩, ⟨3, 1, 4, 4, 1⟩,
  ⟨3, 1, 4, 4, 2⟩, ⟨3, 1, 4, 4, 3⟩, ⟨3, 2, 0, 0, 1⟩, ⟨3, 2, 0, 0, 2⟩, ⟨3, 2, 0, 0, 3⟩, ⟨3, 2, 0, 0, 4⟩, ⟨3, 2, 0, 1, 0⟩, ⟨3, 2, 0, 1, 1⟩,
  ⟨3, 2, 0, 1, 2⟩, ⟨3, 2, 0, 1, 3⟩, ⟨3, 2, 0, 1, 4⟩, ⟨3, 2, 0, 2, 0⟩, ⟨3, 2, 0, 2, 1⟩, ⟨3, 2, 0, 2, 2⟩, ⟨3, 2, 0, 2, 3⟩, ⟨3, 2, 0, 2, 4⟩,
  ⟨3, 2, 0, 3, 3⟩, ⟨3, 2, 0, 3, 4⟩, ⟨3, 2, 0, 4, 0⟩, ⟨3, 2, 0, 4, 1⟩, ⟨3, 2, 0, 4, 2⟩, ⟨3, 2, 0, 4, 3⟩, ⟨3, 2, 0, 4, 4⟩, ⟨3, 2, 1, 0, 0⟩,
  ⟨3, 2, 1, 0, 2⟩, ⟨3, 2, 1, 0, 3⟩, ⟨3, 2, 1, 0, 4⟩, ⟨3, 2, 1, 1, 0⟩, ⟨3, 2, 1, 1, 1⟩, ⟨3, 2, 1, 1, 2⟩, ⟨3, 2, 1, 1, 3⟩, ⟨3, 2, 1, 1, 4⟩,
  ⟨3, 2, 1, 2, 0⟩, ⟨3, 2, 1, 2, 1⟩, ⟨3, 2, 1, 2, 2⟩, ⟨3, 2, 1, 2, 3⟩, ⟨3, 2, 1, 2, 4⟩, ⟨3, 2, 1, 3, 2⟩, ⟨3, 2, 1, 3, 3⟩, ⟨3, 2, 1, 3, 4⟩,
  ⟨3, 2, 1, 4, 0⟩, ⟨3, 2, 1, 4, 1⟩, ⟨3, 2, 1, 4, 2⟩, ⟨3, 2, 1, 4, 3⟩, ⟨3, 2, 1, 4, 4⟩, ⟨3, 2, 2, 0, 0⟩, ⟨3, 2, 2, 0, 1⟩, ⟨3, 2, 2, 0, 3⟩,
  ⟨3, 2, 2, 0, 4⟩, ⟨3, 2, 2, 1, 0⟩, ⟨3, 2, 2, 1, 1⟩, ⟨3, 2, 2, 1, 3⟩, ⟨3, 2, 2, 1, 4⟩, ⟨3, 2, 2, 2, 0⟩, ⟨3, 2, 2, 2, 1⟩, ⟨3, 2, 2, 2, 2⟩,
  ⟨3, 2, 2, 2, 3⟩, ⟨3, 2, 2, 2, 4⟩, ⟨3, 2, 2, 3, 2⟩, ⟨3, 2, 2, 3, 3⟩, ⟨3, 2, 2, 3, 4⟩, ⟨3, 2, 2, 4, 0⟩, ⟨3, 2, 2, 4, 1⟩, ⟨3, 2, 2, 4, 3⟩,
  ⟨3, 2, 2, 4, 4⟩, ⟨3, 2, 3, 0, 0⟩, ⟨3, 2, 3, 0, 1⟩, ⟨3, 2, 3, 0, 2⟩, ⟨3, 2, 3, 0, 3⟩, ⟨3, 2, 3, 0, 4⟩, ⟨3, 2, 3, 1, 0⟩, ⟨3, 2, 3, 1, 1⟩,
  ⟨3, 2, 3, 1, 2⟩, ⟨3, 2, 3, 1, 3⟩, ⟨3, 2, 3, 2, 0⟩, ⟨3, 2, 3, 2, 1⟩, ⟨3, 2, 3, 2, 2⟩, ⟨3, 2, 3, 2, 3⟩, ⟨3, 2, 3, 2, 4⟩, ⟨3, 2, 3, 3, 2⟩,
  ⟨3, 2, 3, 3, 3⟩, ⟨3, 2, 3, 3, 4⟩, ⟨3, 2, 3, 4, 0⟩, ⟨3, 2, 3, 4, 1⟩, ⟨3, 2, 3, 4, 2⟩, ⟨3, 2, 3, 4, 3⟩, ⟨3, 2, 3, 4, 4⟩, ⟨3, 2, 4, 0, 0⟩,
  ⟨3, 2, 4, 0, 1⟩, ⟨3, 2, 4, 0, 2⟩, ⟨3, 2, 4, 0, 3⟩, ⟨3, 2, 4, 1, 0⟩, ⟨3, 2, 4, 1, 1⟩, ⟨3, 2, 4, 1, 2⟩, ⟨3, 2, 4, 1, 3⟩, ⟨3, 2, 4, 1, 4⟩,
  ⟨3, 2, 4, 2, 0⟩, ⟨3, 2, 4, 2, 1⟩, ⟨3, 2, 4, 2, 2⟩, ⟨3, 2, 4, 2, 3⟩, ⟨3, 2, 4, 2, 4⟩, ⟨3, 2, 4, 3, 2⟩, ⟨3, 2, 4, 3, 3⟩, ⟨3, 2, 4, 3, 4⟩,
  ⟨3, 2, 4, 4, 0⟩, ⟨3, 2, 4, 4, 1⟩, ⟨3, 2, 4, 4, 2⟩, ⟨3, 2, 4, 4, 3⟩, ⟨3, 2, 4, 4, 4⟩, ⟨3, 3, 0, 0, 1⟩, ⟨3, 3, 0, 0, 2⟩, ⟨3, 3, 0, 0, 3⟩,
  ⟨3, 3, 0, 0, 4⟩, ⟨3, 3, 0, 1, 0⟩, ⟨3, 3, 0, 1, 1⟩, ⟨3, 3, 0, 1, 2⟩, ⟨3, 3, 0, 1, 3⟩, ⟨3, 3, 0, 1, 4⟩, ⟨3, 3, 0, 2, 0⟩, ⟨3, 3, 0, 2, 1⟩,
  ⟨3, 3, 0, 2, 2⟩, ⟨3, 3, 0, 2, 3⟩, ⟨3, 3, 0, 2, 4⟩, ⟨3, 3, 0, 3, 2⟩, ⟨3, 3, 0, 3, 4⟩, ⟨3, 3, 0, 4, 0⟩, ⟨3, 3, 0, 4, 1⟩, ⟨3, 3, 0, 4, 2⟩,
  ⟨3, 3, 0, 4, 3⟩, ⟨3, 3, 0, 4, 4⟩, ⟨3, 3, 1, 0, 0⟩, ⟨3, 3, 1, 0, 2⟩, ⟨3, 3, 1, 0, 3⟩, ⟨3, 3, 1, 0, 4⟩, ⟨3, 3, 1, 1, 0⟩, ⟨3, 3, 1, 1, 1⟩,
  ⟨3, 3, 1, 1, 2⟩, ⟨3, 3, 1, 1, 3⟩, ⟨3, 3, 1, 1, 4⟩, ⟨3, 3, 1, 2, 0⟩, ⟨3, 3, 1, 2, 1⟩, ⟨3, 3, 1, 2, 2⟩, ⟨3, 3, 1, 2, 3⟩, ⟨3, 3, 1, 2, 4⟩,
  ⟨3, 3, 1, 3, 2⟩, ⟨3, 3, 1, 3, 3⟩, ⟨3, 3, 1, 3, 4⟩, ⟨3, 3, 1, 4, 0⟩, ⟨3, 3, 1, 4, 1⟩, ⟨3, 3, 1, 4, 2⟩, ⟨3, 3, 1, 4, 3⟩, ⟨3, 3, 1, 4, 4⟩,
  ⟨3, 3, 2, 0, 0⟩, ⟨3, 3, 2, 0, 1⟩, ⟨3, 3, 2, 0, 3⟩, ⟨3, 3, 2, 0, 4⟩, ⟨3, 3, 2, 1, 0⟩, ⟨3, 3, 2, 1, 1⟩, ⟨3, 3, 2, 1, 3⟩, ⟨3, 3, 2, 1, 4⟩,
  ⟨3, 3, 2, 2, 0⟩, ⟨3, 3, 2, 2, 1⟩, ⟨3, 3, 2, 2, 2⟩, ⟨3, 3, 2, 2, 3⟩, ⟨3, 3, 2, 2, 4⟩, ⟨3, 3, 2, 3, 2⟩, ⟨3, 3, 2, 3, 3⟩, ⟨3, 3, 2, 3, 4⟩,
  ⟨3, 3, 2, 4, 0⟩, ⟨3, 3, 2, 4, 1⟩, ⟨3, 3, 2, 4, 3⟩, ⟨3, 3, 2, 4, 4⟩, ⟨3, 3, 3, 0, 0⟩, ⟨3, 3, 3, 0, 1⟩, ⟨3, 3, 3, 0, 2⟩, ⟨3, 3, 3, 0, 3⟩,
  ⟨3, 3, 3, 0, 4⟩, ⟨3, 3, 3, 1, 0⟩, ⟨3, 3, 3, 1, 1⟩, ⟨3, 3, 3, 1, 2⟩, ⟨3, 3, 3, 1, 3⟩, ⟨3, 3, 3, 2, 0⟩, ⟨3, 3, 3, 2, 1⟩, ⟨3, 3, 3, 2, 2⟩,
  ⟨3, 3, 3, 2, 3⟩, ⟨3, 3, 3, 2, 4⟩, ⟨3, 3, 3, 3, 2⟩, ⟨3, 3, 3, 3, 3⟩, ⟨3, 3, 3, 3, 4⟩, ⟨3, 3, 3, 4, 0⟩, ⟨3, 3, 3, 4, 1⟩, ⟨3, 3, 3, 4, 2⟩,
  ⟨3, 3, 3, 4, 3⟩, ⟨3, 3, 3, 4, 4⟩, ⟨3, 3, 4, 0, 0⟩, ⟨3, 3, 4, 0, 1⟩, ⟨3, 3, 4, 0, 2⟩, ⟨3, 3, 4, 0, 3⟩, ⟨3, 3, 4, 1, 0⟩, ⟨3, 3, 4, 1, 1⟩,
  ⟨3, 3, 4, 1, 2⟩, ⟨3, 3, 4, 1, 3⟩, ⟨3, 3, 4, 1, 4⟩, ⟨3, 3, 4, 2, 0⟩, ⟨3, 3, 4, 2, 1⟩, ⟨3, 3, 4, 2, 2⟩, ⟨3, 3, 4, 2, 3⟩, ⟨3, 3, 4, 2, 4⟩,
  ⟨3, 3, 4, 3, 2⟩, ⟨3, 3, 4, 3, 3⟩, ⟨3, 3, 4, 3, 4⟩, ⟨3, 3, 4, 4, 0⟩, ⟨3, 3, 4, 4, 1⟩, ⟨3, 3, 4, 4, 2⟩, ⟨3, 3, 4, 4, 3⟩, ⟨3, 3, 4, 4, 4⟩,
  ⟨3, 4, 0, 0, 1⟩, ⟨3, 4, 0, 0, 2⟩, ⟨3, 4, 0, 0, 3⟩, ⟨3, 4, 0, 0, 4⟩, ⟨3, 4, 0, 1, 0⟩, ⟨3, 4, 0, 1, 1⟩, ⟨3, 4, 0, 1, 2⟩, ⟨3, 4, 0, 1, 3⟩,
  ⟨3, 4, 0, 1, 4⟩, ⟨3, 4, 0, 2, 0⟩, ⟨3, 4, 0, 2, 1⟩, ⟨3, 4, 0, 2, 2⟩, ⟨3, 4, 0, 2, 3⟩, ⟨3, 4, 0, 2, 4⟩, ⟨3, 4, 0, 3, 2⟩, ⟨3, 4, 0, 3, 3⟩,
  ⟨3, 4, 0, 4, 0⟩, ⟨3, 4, 0, 4, 1⟩, ⟨3, 4, 0, 4, 2⟩, ⟨3, 4, 0, 4, 3⟩, ⟨3, 4, 0, 4, 4⟩, ⟨3, 4, 1, 0, 0⟩, ⟨3, 4, 1, 0, 2⟩, ⟨3, 4, 1, 0, 3⟩,
  ⟨3, 4, 1, 0, 4⟩, ⟨3, 4, 1, 1, 0⟩, ⟨3, 4, 1, 1, 1⟩, ⟨3, 4, 1, 1, 2⟩, ⟨3, 4, 1, 1, 3⟩, ⟨3, 4, 1, 1, 4⟩, ⟨3, 4, 1, 2, 0⟩, ⟨3, 4, 1, 2, 1⟩,
  ⟨3, 4, 1, 2, 2⟩, ⟨3, 4, 1, 2, 3⟩, ⟨3, 4, 1, 2, 4⟩, ⟨3, 4, 1, 3, 2⟩, ⟨3, 4, 1, 3, 3⟩, ⟨3, 4, 1, 3, 4⟩, ⟨3, 4, 1, 4, 0⟩, ⟨3, 4, 1, 4, 1⟩,
  ⟨3, 4, 1, 4, 2⟩, ⟨3, 4, 1, 4, 3⟩, ⟨3, 4, 1, 4, 4⟩, ⟨3, 4, 2, 0, 0⟩, ⟨3, 4, 2, 0, 1⟩, ⟨3, 4, 2, 0, 3⟩, ⟨3, 4, 2, 0, 4⟩, ⟨3, 4, 2, 1, 0⟩,
  ⟨3, 4, 2, 1, 1⟩, ⟨3, 4, 2, 1, 3⟩, ⟨3, 4, 2, 1, 4⟩, ⟨3, 4, 2, 2, 0⟩, ⟨3, 4, 2, 2, 1⟩, ⟨3, 4, 2, 2, 2⟩, ⟨3, 4, 2, 2, 3⟩, ⟨3, 4, 2, 2, 4⟩,
  ⟨3, 4, 2, 4, 0⟩, ⟨3, 4, 2, 4, 1⟩, ⟨3, 4, 2, 4, 3⟩, ⟨3, 4, 2, 4, 4⟩, ⟨3, 4, 3, 0, 0⟩, ⟨3, 4, 3, 0, 1⟩, ⟨3, 4, 3, 0, 2⟩, ⟨3, 4, 3, 0, 3⟩,
  ⟨3, 4, 3, 0, 4⟩, ⟨3, 4, 3, 1, 0⟩, ⟨3, 4, 3, 1, 1⟩, ⟨3, 4, 3, 1, 2⟩, ⟨3, 4, 3, 1, 3⟩, ⟨3, 4, 3, 2, 0⟩, ⟨3, 4, 3, 2, 1⟩, ⟨3, 4, 3, 2, 2⟩,
  ⟨3, 4, 3, 2, 3⟩, ⟨3, 4, 3, 2, 4⟩, ⟨3, 4, 3, 3, 2⟩, ⟨3, 4, 3, 3, 3⟩, ⟨3, 4, 3, 3, 4⟩, ⟨3, 4, 3, 4, 0⟩, ⟨3, 4, 3, 4, 1⟩, ⟨3, 4, 3, 4, 2⟩,
  ⟨3, 4, 3, 4, 3⟩, ⟨3, 4, 3, 4, 4⟩, ⟨3, 4, 4, 0, 0⟩, ⟨3, 4, 4, 0, 1⟩, ⟨3, 4, 4, 0, 2⟩, ⟨3, 4, 4, 0, 3⟩, ⟨3, 4, 4, 1, 0⟩, ⟨3, 4, 4, 1, 1⟩,
  ⟨3, 4, 4, 1, 2⟩, ⟨3, 4, 4, 1, 3⟩, ⟨3, 4, 4, 1, 4⟩, ⟨3, 4, 4, 2, 0⟩, ⟨3, 4, 4, 2, 1⟩, ⟨3, 4, 4, 2, 2⟩, ⟨3, 4, 4, 2, 3⟩, ⟨3, 4, 4, 2, 4⟩,
  ⟨3, 4, 4, 3, 2⟩, ⟨3, 4, 4, 3, 3⟩, ⟨3, 4, 4, 3, 4⟩, ⟨3, 4, 4, 4, 0⟩, ⟨3, 4, 4, 4, 1⟩, ⟨3, 4, 4, 4, 2⟩, ⟨3, 4, 4, 4, 3⟩, ⟨3, 4, 4, 4, 4⟩,
  ⟨4, 0, 0, 0, 1⟩, ⟨4, 0, 0, 0, 2⟩, ⟨4, 0, 0, 0, 3⟩, ⟨4, 0, 0, 0, 4⟩, ⟨4, 0, 0, 1, 0⟩, ⟨4, 0, 0, 1, 1⟩, ⟨4, 0, 0, 1, 2⟩, ⟨4, 0, 0, 1, 3⟩,
  ⟨4, 0, 0, 1, 4⟩, ⟨4, 0, 0, 2, 0⟩, ⟨4, 0, 0, 2, 1⟩, ⟨4, 0, 0, 2, 2⟩, ⟨4, 0, 0, 2, 3⟩, ⟨4, 0, 0, 2, 4⟩, ⟨4, 0, 0, 3, 1⟩, ⟨4, 0, 0, 3, 2⟩,
  ⟨4, 0, 0, 3, 3⟩, ⟨4, 0, 0, 3, 4⟩, ⟨4, 0, 0, 4, 2⟩, ⟨4, 0, 0, 4, 3⟩, ⟨4, 0, 0, 4, 4⟩, ⟨4, 0, 1, 0, 0⟩, ⟨4, 0, 1, 0, 2⟩, ⟨4, 0, 1, 0, 3⟩,
  ⟨4, 0, 1, 0, 4⟩, ⟨4, 0, 1, 1, 0⟩, ⟨4, 0, 1, 1, 1⟩, ⟨4, 0, 1, 1, 2⟩, ⟨4, 0, 1, 1, 3⟩, ⟨4, 0, 1, 1, 4⟩, ⟨4, 0, 1, 2, 0⟩, ⟨4, 0, 1, 2, 1⟩,
  ⟨4, 0, 1, 2, 2⟩, ⟨4, 0, 1, 2, 3⟩, ⟨4, 0, 1, 2, 4⟩, ⟨4, 0, 1, 3, 0⟩, ⟨4, 0, 1, 3, 1⟩, ⟨4, 0, 1, 3, 2⟩, ⟨4, 0, 1, 3, 3⟩, ⟨4, 0, 1, 3, 4⟩,
  ⟨4, 0, 1, 4, 2⟩, ⟨4, 0, 1, 4, 3⟩, ⟨4, 0, 1, 4, 4⟩, ⟨4, 0, 2, 0, 0⟩, ⟨4, 0, 2, 0, 1⟩, ⟨4, 0, 2, 0, 3⟩, ⟨4, 0, 2, 0, 4⟩, ⟨4, 0, 2, 1, 0⟩,
  ⟨4, 0, 2, 1, 1⟩, ⟨4, 0, 2, 1, 3⟩, ⟨4, 0, 2, 1, 4⟩, ⟨4, 0, 2, 2, 0⟩, ⟨4, 0, 2, 2, 1⟩, ⟨4, 0, 2, 2, 2⟩, ⟨4, 0, 2, 2, 3⟩, ⟨4, 0, 2, 2, 4⟩,
  ⟨4, 0, 2, 3, 0⟩, ⟨4, 0, 2, 3, 1⟩, ⟨4, 0, 2, 3, 2⟩, ⟨4, 0, 2, 3, 3⟩, ⟨4, 0, 2, 3, 4⟩, ⟨4, 0, 2, 4, 3⟩, ⟨4, 0, 2, 4, 4⟩, ⟨4, 0, 3, 0, 0⟩,
  ⟨4, 0, 3, 0, 1⟩, ⟨4, 0, 3, 0, 2⟩, ⟨4, 0, 3, 0, 3⟩, ⟨4, 0, 3, 0, 4⟩, ⟨4, 0, 3, 1, 0⟩, ⟨4, 0, 3, 1, 1⟩, ⟨4, 0, 3, 1, 2⟩, ⟨4, 0, 3, 1, 3⟩,
  ⟨4, 0, 3, 1, 4⟩, ⟨4, 0, 3, 2, 0⟩, ⟨4, 0, 3, 2, 1⟩, ⟨4, 0, 3, 2, 2⟩, ⟨4, 0, 3, 2, 3⟩, ⟨4, 0, 3, 2, 4⟩, ⟨4, 0, 3, 3, 0⟩, ⟨4, 0, 3, 3, 1⟩,
  ⟨4, 0, 3, 3, 2⟩, ⟨4, 0, 3, 3, 3⟩, ⟨4, 0, 3, 3, 4⟩, ⟨4, 0, 3, 4, 2⟩, ⟨4, 0, 3, 4, 3⟩, ⟨4, 0, 3, 4, 4⟩, ⟨4, 0, 4, 0, 0⟩, ⟨4, 0, 4, 0, 1⟩,
  ⟨4, 0, 4, 0, 2⟩, ⟨4, 0, 4, 0, 3⟩, ⟨4, 0, 4, 1, 0⟩, ⟨4, 0, 4, 1, 1⟩, ⟨4, 0, 4, 1, 2⟩, ⟨4, 0, 4, 1, 3⟩, ⟨4, 0, 4, 2, 0⟩, ⟨4, 0, 4, 2, 1⟩,
  ⟨4, 0, 4, 2, 2⟩, ⟨4, 0, 4, 2, 3⟩, ⟨4, 0, 4, 2, 4⟩, ⟨4, 0, 4, 3, 0⟩, ⟨4, 0, 4, 3, 1⟩, ⟨4, 0, 4, 3, 2⟩, ⟨4, 0, 4, 3, 3⟩, ⟨4, 0, 4, 3, 4⟩,
  ⟨4, 0, 4, 4, 2⟩, ⟨4, 0, 4, 4, 3⟩, ⟨4, 0, 4, 4, 4⟩, ⟨4, 1, 0, 0, 1⟩, ⟨4, 1, 0, 0, 2⟩, ⟨4, 1, 0, 0, 3⟩, ⟨4, 1, 0, 0, 4⟩, ⟨4, 1, 0, 2, 0⟩,
  ⟨4, 1, 0, 2, 1⟩, ⟨4, 1, 0, 2, 2⟩, ⟨4, 1, 0, 2, 3⟩, ⟨4, 1, 0, 2, 4⟩, ⟨4, 1, 0, 3, 0⟩, ⟨4, 1, 0, 3, 2⟩, ⟨4, 1, 0, 3, 3⟩, ⟨4, 1, 0, 3, 4⟩,
  ⟨4, 1, 0, 4, 2⟩, ⟨4, 1, 0, 4, 3⟩, ⟨4, 1, 0, 4, 4⟩, ⟨4, 1, 1, 0, 0⟩, ⟨4, 1, 1, 0, 2⟩, ⟨4, 1, 1, 0, 3⟩, ⟨4, 1, 1, 0, 4⟩, ⟨4, 1, 1, 2, 0⟩,
  ⟨4, 1, 1, 2, 1⟩, ⟨4, 1, 1, 2, 2⟩, ⟨4, 1, 1, 2, 3⟩, ⟨4, 1, 1, 2, 4⟩, ⟨4, 1, 1, 3, 0⟩, ⟨4, 1, 1, 3, 1⟩, ⟨4, 1, 1, 3, 2⟩, ⟨4, 1, 1, 3, 3⟩,
  ⟨4, 1, 1, 3, 4⟩, ⟨4, 1, 1, 4, 2⟩, ⟨4, 1, 1, 4, 3⟩, ⟨4, 1, 1, 4, 4⟩, ⟨4, 1, 2, 0, 0⟩, ⟨4, 1, 2, 0, 1⟩, ⟨4, 1, 2, 0, 3⟩, ⟨4, 1, 2, 0, 4⟩,
  ⟨4, 1, 2, 2, 0⟩, ⟨4, 1, 2, 2, 1⟩, ⟨4, 1, 2, 2, 2⟩, ⟨4, 1, 2, 2, 3⟩, ⟨4, 1, 2, 2, 4⟩, ⟨4, 1, 2, 3, 0⟩, ⟨4, 1, 2, 3, 1⟩, ⟨4, 1, 2, 3, 2⟩,
  ⟨4, 1, 2, 3, 3⟩, ⟨4, 1, 2, 3, 4⟩, ⟨4, 1, 2, 4, 3⟩, ⟨4, 1, 2, 4, 4⟩, ⟨4, 1, 3, 0, 0⟩, ⟨4, 1, 3, 0, 1⟩, ⟨4, 1, 3, 0, 2⟩, ⟨4, 1, 3, 0, 3⟩,
  ⟨4, 1, 3, 0, 4⟩, ⟨4, 1, 3, 2, 0⟩, ⟨4, 1, 3, 2, 1⟩, ⟨4, 1, 3, 2, 2⟩, ⟨4, 1, 3, 2, 3⟩, ⟨4, 1, 3, 2, 4⟩, ⟨4, 1, 3, 3, 0⟩, ⟨4, 1, 3, 3, 1⟩,
  ⟨4, 1, 3, 3, 2⟩, ⟨4, 1, 3, 3, 3⟩, ⟨4, 1, 3, 3, 4⟩, ⟨4, 1, 3, 4, 2⟩, ⟨4, 1, 3, 4, 3⟩, ⟨4, 1, 3, 4, 4⟩, ⟨4, 1, 4, 0, 0⟩, ⟨4, 1, 4, 0, 1⟩,
  ⟨4, 1, 4, 0, 2⟩, ⟨4, 1, 4, 0, 3⟩, ⟨4, 1, 4, 2, 0⟩, ⟨4, 1, 4, 2, 1⟩, ⟨4, 1, 4, 2, 2⟩, ⟨4, 1, 4, 2, 3⟩, ⟨4, 1, 4, 2, 4⟩, ⟨4, 1, 4, 3, 0⟩,
  ⟨4, 1, 4, 3, 1⟩, ⟨4, 1, 4, 3, 2⟩, ⟨4, 1, 4, 3, 3⟩, ⟨4, 1, 4, 3, 4⟩, ⟨4, 1, 4, 4, 2⟩, ⟨4, 1, 4, 4, 3⟩, ⟨4, 1, 4, 4, 4⟩, ⟨4, 2, 0, 0, 1⟩,
  ⟨4, 2, 0, 0, 2⟩, ⟨4, 2, 0, 0, 3⟩, ⟨4, 2, 0, 0, 4⟩, ⟨4, 2, 0, 1, 0⟩, ⟨4, 2, 0, 1, 1⟩, ⟨4, 2, 0, 1, 2⟩, ⟨4, 2, 0, 1, 3⟩, ⟨4, 2, 0, 1, 4⟩,
  ⟨4, 2, 0, 2, 0⟩, ⟨4, 2, 0, 2, 1⟩, ⟨4, 2, 0, 2, 2⟩, ⟨4, 2, 0, 2, 3⟩, ⟨4, 2, 0, 2, 4⟩, ⟨4, 2, 0, 3, 0⟩, ⟨4, 2, 0, 3, 1⟩, ⟨4, 2, 0, 3, 3⟩,
  ⟨4, 2, 0, 3, 4⟩, ⟨4, 2, 0, 4, 2⟩, ⟨4, 2, 0, 4, 3⟩, ⟨4, 2, 0, 4, 4⟩, ⟨4, 2, 1, 0, 0⟩, ⟨4, 2, 1, 0, 2⟩, ⟨4, 2, 1, 0, 3⟩, ⟨4, 2, 1, 0, 4⟩,
  ⟨4, 2, 1, 1, 0⟩, ⟨4, 2, 1, 1, 1⟩, ⟨4, 2, 1, 1, 2⟩, ⟨4, 2, 1, 1, 3⟩, ⟨4, 2, 1, 1, 4⟩, ⟨4, 2, 1, 2, 0⟩, ⟨4, 2, 1, 2, 1⟩, ⟨4, 2, 1, 2, 2⟩,
  ⟨4, 2, 1, 2, 3⟩, ⟨4, 2, 1, 2, 4⟩, ⟨4, 2, 1, 3, 0⟩, ⟨4, 2, 1, 3, 1⟩, ⟨4, 2, 1, 3, 2⟩, ⟨4, 2, 1, 3, 3⟩, ⟨4, 2, 1, 3, 4⟩, ⟨4, 2, 1, 4, 2⟩,
  ⟨4, 2, 1, 4, 3⟩, ⟨4, 2, 1, 4, 4⟩, ⟨4, 2, 2, 0, 0⟩, ⟨4, 2, 2, 0, 1⟩, ⟨4, 2, 2, 0, 3⟩, ⟨4, 2, 2, 0, 4⟩, ⟨4, 2, 2, 1, 0⟩, ⟨4, 2, 2, 1, 1⟩,
  ⟨4, 2, 2, 1, 3⟩, ⟨4, 2, 2, 1, 4⟩, ⟨4, 2, 2, 2, 0⟩, ⟨4, 2, 2, 2, 1⟩, ⟨4, 2, 2, 2, 2⟩, ⟨4, 2, 2, 2, 3⟩, ⟨4, 2, 2, 2, 4⟩, ⟨4, 2, 2, 3, 0⟩,
  ⟨4, 2, 2, 3, 1⟩, ⟨4, 2, 2, 3, 2⟩, ⟨4, 2, 2, 3, 3⟩, ⟨4, 2, 2, 3, 4⟩, ⟨4, 2, 2, 4, 3⟩, ⟨4, 2, 2, 4, 4⟩, ⟨4, 2, 3, 0, 0⟩, ⟨4, 2, 3, 0, 1⟩,
  ⟨4, 2, 3, 0, 2⟩, ⟨4, 2, 3, 0, 3⟩, ⟨4, 2, 3, 0, 4⟩, ⟨4, 2, 3, 1, 0⟩, ⟨4, 2, 3, 1, 1⟩, ⟨4, 2, 3, 1, 2⟩, ⟨4, 2, 3, 1, 3⟩, ⟨4, 2, 3, 1, 4⟩,
  ⟨4, 2, 3, 2, 0⟩, ⟨4, 2, 3, 2, 1⟩, ⟨4, 2, 3, 2, 2⟩, ⟨4, 2, 3, 2, 3⟩, ⟨4, 2, 3, 2, 4⟩, ⟨4, 2, 3, 3, 0⟩, ⟨4, 2, 3, 3, 1⟩, ⟨4, 2, 3, 3, 2⟩,
  ⟨4, 2, 3, 3, 3⟩, ⟨4, 2, 3, 3, 4⟩, ⟨4, 2, 3, 4, 2⟩, ⟨4, 2, 3, 4, 3⟩, ⟨4, 2, 3, 4, 4⟩, ⟨4, 2, 4, 0, 0⟩, ⟨4, 2, 4, 0, 1⟩, ⟨4, 2, 4, 0, 2⟩,
  ⟨4, 2, 4, 0, 3⟩, ⟨4, 2, 4, 1, 0⟩, ⟨4, 2, 4, 1, 1⟩, ⟨4, 2, 4, 1, 2⟩, ⟨4, 2, 4, 1, 3⟩, ⟨4, 2, 4, 2, 0⟩, ⟨4, 2, 4, 2, 1⟩, ⟨4, 2, 4, 2, 2⟩,
  ⟨4, 2, 4, 2, 3⟩, ⟨4, 2, 4, 2, 4⟩, ⟨4, 2, 4, 3, 0⟩, ⟨4, 2, 4, 3, 1⟩, ⟨4, 2, 4, 3, 2⟩, ⟨4, 2, 4, 3, 3⟩, ⟨4, 2, 4, 3, 4⟩, ⟨4, 2, 4, 4, 2⟩,
  ⟨4, 2, 4, 4, 3⟩, ⟨4, 2, 4, 4, 4⟩, ⟨4, 3, 0, 0, 1⟩, ⟨4, 3, 0, 0, 2⟩, ⟨4, 3, 0, 0, 3⟩, ⟨4, 3, 0, 0, 4⟩, ⟨4, 3, 0, 1, 0⟩, ⟨4, 3, 0, 1, 1⟩,
  ⟨4, 3, 0, 1, 2⟩, ⟨4, 3, 0, 1, 3⟩, ⟨4, 3, 0, 1, 4⟩, ⟨4, 3, 0, 2, 0⟩, ⟨4, 3, 0, 2, 1⟩, ⟨4, 3, 0, 2, 2⟩, ⟨4, 3, 0, 2, 3⟩, ⟨4, 3, 0, 2, 4⟩,
  ⟨4, 3, 0, 3, 0⟩, ⟨4, 3, 0, 3, 1⟩, ⟨4, 3, 0, 3, 2⟩, ⟨4, 3, 0, 3, 4⟩, ⟨4, 3, 0, 4, 2⟩, ⟨4, 3, 0, 4, 3⟩, ⟨4, 3, 0, 4, 4⟩, ⟨4, 3, 1, 0, 0⟩,
  ⟨4, 3, 1, 0, 2⟩, ⟨4, 3, 1, 0, 3⟩, ⟨4, 3, 1, 0, 4⟩, ⟨4, 3, 1, 1, 0⟩, ⟨4, 3, 1, 1, 1⟩, ⟨4, 3, 1, 1, 2⟩, ⟨4, 3, 1, 1, 3⟩, ⟨4, 3, 1, 1, 4⟩,
  ⟨4, 3, 1, 2, 0⟩, ⟨4, 3, 1, 2, 1⟩, ⟨4, 3, 1, 2, 2⟩, ⟨4, 3, 1, 2, 3⟩, ⟨4, 3, 1, 2, 4⟩, ⟨4, 3, 1, 3, 0⟩, ⟨4, 3, 1, 3, 1⟩, ⟨4, 3, 1, 3, 2⟩,
  ⟨4, 3, 1, 3, 3⟩, ⟨4, 3, 1, 3, 4⟩, ⟨4, 3, 1, 4, 2⟩, ⟨4, 3, 1, 4, 3⟩, ⟨4, 3, 1, 4, 4⟩, ⟨4, 3, 2, 0, 0⟩, ⟨4, 3, 2, 0, 1⟩, ⟨4, 3, 2, 0, 3⟩,
  ⟨4, 3, 2, 0, 4⟩, ⟨4, 3, 2, 1, 0⟩, ⟨4, 3, 2, 1, 1⟩, ⟨4, 3, 2, 1, 3⟩, ⟨4, 3, 2, 1, 4⟩, ⟨4, 3, 2, 2, 0⟩, ⟨4, 3, 2, 2, 1⟩, ⟨4, 3, 2, 2, 2⟩,
  ⟨4, 3, 2, 2, 3⟩, ⟨4, 3, 2, 2, 4⟩, ⟨4, 3, 2, 3, 0⟩, ⟨4, 3, 2, 3, 1⟩, ⟨4, 3, 2, 3, 2⟩, ⟨4, 3, 2, 3, 3⟩, ⟨4, 3, 2, 3, 4⟩, ⟨4, 3, 2, 4, 3⟩,
  ⟨4, 3, 2, 4, 4⟩, ⟨4, 3, 3, 0, 0⟩, ⟨4, 3, 3, 0, 1⟩, ⟨4, 3, 3, 0, 2⟩, ⟨4, 3, 3, 0, 3⟩, ⟨4, 3, 3, 0, 4⟩, ⟨4, 3, 3, 1, 0⟩, ⟨4, 3, 3, 1, 1⟩,
  ⟨4, 3, 3, 1, 2⟩, ⟨4, 3, 3, 1, 3⟩, ⟨4, 3, 3, 1, 4⟩, ⟨4, 3, 3, 2, 0⟩, ⟨4, 3, 3, 2, 1⟩, ⟨4, 3, 3, 2, 2⟩, ⟨4, 3, 3, 2, 3⟩, ⟨4, 3, 3, 2, 4⟩,
  ⟨4, 3, 3, 3, 0⟩, ⟨4, 3, 3, 3, 1⟩, ⟨4, 3, 3, 3, 2⟩, ⟨4, 3, 3, 3, 3⟩, ⟨4, 3, 3, 3, 4⟩, ⟨4, 3, 3, 4, 2⟩, ⟨4, 3, 3, 4, 3⟩, ⟨4, 3, 3, 4, 4⟩,
  ⟨4, 3, 4, 0, 0⟩, ⟨4, 3, 4, 0, 1⟩, ⟨4, 3, 4, 0, 2⟩, ⟨4, 3, 4, 0, 3⟩, ⟨4, 3, 4, 1, 0⟩, ⟨4, 3, 4, 1, 1⟩, ⟨4, 3, 4, 1, 2⟩, ⟨4, 3, 4, 1, 3⟩,
  ⟨4, 3, 4, 2, 0⟩, ⟨4, 3, 4, 2, 1⟩, ⟨4, 3, 4, 2, 2⟩, ⟨4, 3, 4, 2, 3⟩, ⟨4, 3, 4, 2, 4⟩, ⟨4, 3, 4, 3, 0⟩, ⟨4, 3, 4, 3, 1⟩, ⟨4, 3, 4, 3, 2⟩,
  ⟨4, 3, 4, 3, 3⟩, ⟨4, 3, 4, 3, 4⟩, ⟨4, 3, 4, 4, 2⟩, ⟨4, 3, 4, 4, 3⟩, ⟨4, 3, 4, 4, 4⟩, ⟨4, 4, 0, 0, 1⟩, ⟨4, 4, 0, 0, 2⟩, ⟨4, 4, 0, 0, 3⟩,
  ⟨4, 4, 0, 1, 0⟩, ⟨4, 4, 0, 1, 1⟩, ⟨4, 4, 0, 1, 2⟩, ⟨4, 4, 0, 1, 3⟩, ⟨4, 4, 0, 2, 0⟩, ⟨4, 4, 0, 2, 1⟩, ⟨4, 4, 0, 2, 2⟩, ⟨4, 4, 0, 2, 3⟩,
  ⟨4, 4, 0, 3, 0⟩, ⟨4, 4, 0, 3, 1⟩, ⟨4, 4, 0, 3, 2⟩, ⟨4, 4, 0, 3, 3⟩, ⟨4, 4, 0, 4, 2⟩, ⟨4, 4, 0, 4, 3⟩, ⟨4, 4, 1, 0, 0⟩, ⟨4, 4, 1, 0, 2⟩,
  ⟨4, 4, 1, 0, 3⟩, ⟨4, 4, 1, 1, 0⟩, ⟨4, 4, 1, 1, 1⟩, ⟨4, 4, 1, 1, 2⟩, ⟨4, 4, 1, 1, 3⟩, ⟨4, 4, 1, 2, 0⟩, ⟨4, 4, 1, 2, 1⟩, ⟨4, 4, 1, 2, 2⟩,
  ⟨4, 4, 1, 2, 3⟩, ⟨4, 4, 1, 3, 0⟩, ⟨4, 4, 1, 3, 1⟩, ⟨4, 4, 1, 3, 2⟩, ⟨4, 4, 1, 3, 3⟩, ⟨4, 4, 1, 4, 2⟩, ⟨4, 4, 1, 4, 3⟩, ⟨4, 4, 2, 0, 0⟩,
  ⟨4, 4, 2, 0, 1⟩, ⟨4, 4, 2, 0, 3⟩, ⟨4, 4, 2, 1, 0⟩, ⟨4, 4, 2, 1, 1⟩, ⟨4, 4, 2, 1, 3⟩, ⟨4, 4, 2, 2, 0⟩, ⟨4, 4, 2, 2, 1⟩, ⟨4, 4, 2, 2, 2⟩,
  ⟨4, 4, 2, 2, 3⟩, ⟨4, 4, 2, 3, 0⟩, ⟨4, 4, 2, 3, 1⟩, ⟨4, 4, 2, 3, 2⟩, ⟨4, 4, 2, 3, 3⟩, ⟨4, 4, 3, 0, 0⟩, ⟨4, 4, 3, 0, 1⟩, ⟨4, 4, 3, 0, 2⟩,
  ⟨4, 4, 3, 0, 3⟩, ⟨4, 4, 3, 1, 0⟩, ⟨4, 4, 3, 1, 1⟩, ⟨4, 4, 3, 1, 2⟩, ⟨4, 4, 3, 1, 3⟩, ⟨4, 4, 3, 2, 0⟩, ⟨4, 4, 3, 2, 1⟩, ⟨4, 4, 3, 2, 2⟩,
  ⟨4, 4, 3, 2, 3⟩, ⟨4, 4, 3, 3, 0⟩, ⟨4, 4, 3, 3, 1⟩, ⟨4, 4, 3, 3, 2⟩, ⟨4, 4, 3, 3, 3⟩, ⟨4, 4, 3, 4, 2⟩, ⟨4, 4, 3, 4, 3⟩, ⟨4, 4, 4, 0, 0⟩,
  ⟨4, 4, 4, 0, 1⟩, ⟨4, 4, 4, 0, 2⟩, ⟨4, 4, 4, 0, 3⟩, ⟨4, 4, 4, 1, 0⟩, ⟨4, 4, 4, 1, 1⟩, ⟨4, 4, 4, 1, 2⟩, ⟨4, 4, 4, 1, 3⟩, ⟨4, 4, 4, 2, 0⟩,
  ⟨4, 4, 4, 2, 1⟩, ⟨4, 4, 4, 2, 2⟩, ⟨4, 4, 4, 2, 3⟩, ⟨4, 4, 4, 3, 0⟩, ⟨4, 4, 4, 3, 1⟩, ⟨4, 4, 4, 3, 2⟩, ⟨4, 4, 4, 3, 3⟩, ⟨4, 4, 4, 4, 2⟩,
  ⟨4, 4, 4, 4, 3⟩]

def tree_bulk0 : BulkTree :=
  (.prune 2089397 2831514 97494 329369 1260120 2256538 (.splitW4 415288 (.prune 2089397 2505499 171307 322118 1655247 2233653 (.splitU 81920 (.prune 2094203 2505499 171307 298863 1659054 2157966 (.splitW4 347932 (.prune 2094203 2313679 220690 297341 1871468 2152885 (.splitU 40960 (.splitW4 314254 (.prune 2095403 2208459 249412 288469 1983459 2122935 (.splitU 20480 (.splitW4 297415 .cornerA (.leaf 2153028 2208459 249412 268209 1983743 2052331)) (.splitW4 297415 (.splitU 30720 .cornerA (.splitW4 288995 (.leaf 2095403 2124498 277845 288154 2085907 2121633) (.prune 2124319 2152902 269688 279743 2057199 2092690 (.splitU 35840 (.leaf 2124414 2152902 269692 278861 2057305 2089623) (.leaf 2124319 2152818 270519 279738 2060148 2092591))))) (.prune 2152720 2208354 252393 271653 1994522 2064461 (.splitU 30720 (.splitW4 305834 (.leaf 2152899 2180930 260149 269836 2023112 2058021) (.leaf 2180798 2208354 252438 261889 1994856 2029541)) (.splitW4 305834 (.leaf 2152720 2180800 261747 271555 2028735 2063992) (.leaf 2180616 2208222 254012 263582 2000498 2035531))))))) (.prune 2208035 2313679 220690 256084 1872540 2008498 (.splitU 20480 (.leaf 2208351 2313679 220690 252643 1872808 1995830) (.leaf 2208035 2313568 223416 256065 1883423 2008333)))) (.splitW4 314254 (.prune 2094203 2208038 255338 296432 2004227 2149432 (.splitU 61440 (.splitW4 297415 (.leaf 2094903 2152722 271249 292006 2062242 2134536) (.prune 2152206 2208038 255533 275292 2005613 2076981 (.splitU 51200 (.splitW4 305834 (.leaf 2152488 2180618 263388 273321 2034441 2070053) (.leaf 2180382 2208038 255628 265322 2006225 2041616)) (.splitW4 305834 (.leaf 2152206 2180384 265071 275135 2040226 2076207) (.leaf 2180096 2207801 257287 267109 2012037 2047793))))) (.splitW4 297415 (.leaf 2094203 2152208 274648 295959 2073530 2147335) (.prune 2151487 2207511 258839 279134 2017024 2089899 (.splitU 71680 (.splitW4 305834 (.leaf 2151872 2180098 266799 276998 2046098 2082456) (.leaf 2179758 2207511 258990 268945 2017935 2054070)) (.leaf 2151487 2207169 260576 279110 2023334 2089492)))))) (.prune 2206771 2313237 226265 263565 1893628 2035300 (.splitU 61440 (.prune 2207509 2313237 226286 259686 1894344 2021264 (.splitW4 331093 (.leaf 2207509 2261500 240612 259433 1949859 2020344) (.leaf 2260958 2313237 226431 244369 1894917 1964561))) (.prune 2206771 2312686 229306 263518 1905580 2034645 (.splitW4 331093 (.leaf 2206771 2260960 243819 263160 1961359 2033355) (.leaf 2260202 2312686 229537 247977 1906485 1977635)))))))) (.prune 2311911 2505499 171307 234552 1659054 1927453 (.splitU 40960 (.leaf 2313235 2505499 171307 227157 1660005 1898596) (.leaf 2311911 2505021 175903 234463 1680201 1926741))))) (.splitW4 347932 (.prune 2089397 2311913 231656 317623 1910358 2217607 (.splitU 122880 (.prune 2092202 2311913 231755 306721 1913307 2182279 (.splitW4 314254 (.prune 2092202 2206773 261878 305328 2026108 2177708 (.splitU 102400 (.leaf 2093303 2206773 261927 300694 2027352 2162406) (.leaf 2092202 2205825 265458 305244 2038982 2176496))) (.prune 2204662 2311913 232434 271940 1915945 2063997 (.splitU 102400 (.splitW4 331093 (.prune 2205822 2260205 247196 267094 1973202 2046787 (.splitU 92160 (.leaf 2206323 2260205 247220 265072 1973740 2039550) (.leaf 2205822 2259746 248978 267062 1979855 2046257))) (.leaf 2259231 2311913 232809 251788 1918407 1991145)) (.splitW4 331093 (.leaf 2204662 2259233 250749 271247 1985393 2060662) (.leaf 2258043 2310919 236254 255814 1930693 2005113)))))) (.splitW4 314254 (.leaf 2089397 2204664 269076 315252 2049134 2204664) (.prune 2201707 2309703 239244 281306 1939534 2094728 (.splitU 143360 (.splitW4 331093 (.leaf 2203291 2258045 254486 275630 1997942 2074991) (.leaf 2256638 2309703 239879 260064 1943347 2019547)) (.leaf 2201707 2308266 243015 281170 1953828 2092955)))))) (.prune 2306605 2503587 180891 252262 1698892 1992898 (.splitU 122880 (.prune 2309701 2503587 180984 242704 1701590 1957148 (.splitW4 381610 (.prune 2309701 2410596 205731 241708 1808596 1953374 (.splitU 102400 (.splitW4 364771 (.leaf 2310917 2362010 219108 237217 1864317 1936240) (.leaf 2360992 2410596 206052 223334 1810886 1882021)) (.splitW4 364771 (.leaf 2309701 2360995 222441 241111 1876668 1950269) (.leaf 2359751 2409560 209270 227094 1823276 1896083)))) (.leaf 2408291 2503587 181459 214238 1703721 1845407))) (.splitW4 381610 (.prune 2306605 2408293 212115 250483 1832512 1984409 (.splitU 143360 (.prune 2308264 2408293 212199 245864 1834174 1967178 (.splitW4 364771 (.leaf 2308264 2359753 225951 245226 1889405 1964783) (.leaf 2358282 2408293 212661 231070 1836063 1910646))) (.splitW4 364771 (.leaf 2306605 2358285 229646 249573 1902534 1979797) (.leaf 2356587 2406794 216233 235273 1849258 1925722)))) (.prune 2405062 2501194 187390 222402 1727740 1876515 (.splitU 143360 (.leaf 2406792 2501194 187471 218097 1729339 1859272) (.leaf 2405062 2499638 190696 222271 1742195 1874826))))))))) (.prune 2497839 2831514 97494 200666 1260120 1790406 (.splitU 81920 (.prune 2503585 2831514 97494 183806 1263019 1717154 (.splitW4 482644 (.prune 2503585 2676873 130778 183025 1456857 1713669 (.splitU 40960 (.prune 2505019 2676873 130778 176762 1457691 1685407 (.splitW4 448966 (.leaf 2505019 2593477 150050 176581 1557701 1684582) (.leaf 2592980 2676873 130778 154857 1457691 1581819))) (.splitW4 448966 (.leaf 2503585 2592982 154458 182525 1578649 1711106) (.leaf 2591496 2676362 134785 160285 1478278 1607914)))) (.splitU 40960 (.splitW4 516322 (.prune 2676360 2756102 113310 135126 1359765 1481217 (.splitU 20480 (.splitW4 499483 (.leaf 2676743 2716985 121828 132847 1408678 1469086) (.leaf 2716853 2756102 113310 123791 1359959 1419709)) (.splitW4 499483 (.leaf 2676360 2716855 123717 135044 1419025 1480712) (.leaf 2716465 2755971 115099 125875 1370156 1431175)))) (.prune 2755574 2831514 97494 117210 1263742 1382573 (.splitU 20480 (.leaf 2755969 2831514 97494 115193 1263923 1370965) (.leaf 2755574 2831379 99065 117195 1273639 1382421)))) (.splitW4 516322 (.prune 2674828 2755576 116919 140042 1379849 1506720 (.splitU 61440 (.splitW4 499483 (.leaf 2675722 2716467 125717 137376 1429756 1492800) (.leaf 2715817 2755576 116994 128089 1380740 1443108)) (.splitW4 499483 (.leaf 2674828 2715819 127835 139852 1440893 1505374) (.leaf 2714909 2754919 119002 130440 1391730 1455522)))) (.prune 2753996 2830974 100715 121627 1283208 1407352 (.splitU 61440 (.splitW4 533161 (.leaf 2754917 2793732 108687 119236 1332174 1393859) (.leaf 2793064 2830974 100778 110802 1284029 1345048)) (.splitW4 533161 (.leaf 2753996 2793066 110586 121464 1343000 1406100) (.leaf 2792131 2830299 102570 112908 1294678 1357097)))))))) (.splitW4 482644 (.prune 2497839 2674830 138843 198100 1496174 1778135 (.splitU 122880 (.splitW4 448966 (.leaf 2501192 2591498 159369 189221 1601044 1739760) (.leaf 2589019 2674830 139258 166409 1500344 1636161)) (.splitW4 448966 (.leaf 2497839 2589021 164832 196760 1624969 1770714) (.leaf 2585548 2672274 144245 173320 1523987 1666763)))) (.prune 2668689 2829353 104023 152889 1300593 1570918 (.splitU 122880 (.splitW4 516322 (.prune 2672272 2753998 120957 145600 1401439 1534396 (.splitU 102400 (.leaf 2673678 2753998 120995 142683 1402389 1519495) (.leaf 2672272 2752814 123202 145530 1413994 1533382))) (.prune 2751365 2829353 104323 126628 1304167 1434290 (.splitU 102400 (.leaf 2752812 2829353 104359 123999 1305073 1419781) (.splitW4 533161 (.leaf 2751365 2790932 114730 126345 1365930 1432120) (.leaf 2789463 2828137 106482 117524 1317245 1382719))))) (.splitW4 516322 (.prune 2668689 2751367 125467 151885 1424623 1564450 (.splitU 143360 (.leaf 2670609 2751367 125535 148555 1426023 1547842) (.leaf 2668689 2749655 128002 151771 1438495 1562911))) (.prune 2747676 2826650 108362 132295 1326736 1463611 (.splitU 143360 (.splitW4 533161 (.leaf 2749653 2789464 116987 129016 1378062 1445942) (.leaf 2787727 2826650 108615 120053 1329199 1396349)) (.splitW4 533161 (.leaf 2747676 2787729 119378 131855 1390664 1460345) (.leaf 2785723 2824891 110875 122741 1341620 1410551))))))))))))

def tree_bulk1a : BulkTree :=
  (.prune 2822858 3209554 32330 117503 731396 1384250 (.splitW4 648532 (.prune 2822858 3032852 59578 116018 989614 1375726 (.splitU 81920 (.prune 2829352 3032852 59578 105343 991890 1312622 (.splitW4 599266 (.splitU 40960 (.leaf 2830972 2935565 77072 101002 1126413 1285975) (.prune 2829352 2935005 79711 104988 1144512 1310216 (.splitW4 574633 (.leaf 2829352 2883879 89864 104837 1213718 1309298) (.leaf 2882226 2935005 79765 93598 1144892 1238826)))) (.splitU 40960 (.prune 2935003 3032852 59578 79968 992458 1147199 (.splitW4 623899 (.leaf 2935003 2985012 67977 79919 1059033 1146853) (.leaf 2984440 3032852 59578 70542 992458 1078702))) (.prune 2933322 3032274 61714 83263 1009254 1169902 (.splitW4 623899 (.leaf 2933322 2984442 70407 83150 1076861 1169125) (.leaf 2982732 3032274 61754 73455 1009577 1100150)))))) (.splitW4 599266 (.prune 2822858 2933324 82607 114862 1162035 1368004 (.splitU 122880 (.prune 2826648 2933324 82670 109517 1164029 1336670 (.splitW4 574633 (.leaf 2826648 2882228 93194 109255 1234319 1335114) (.leaf 2879472 2933324 82793 97637 1164876 1263925))) (.splitW4 574633 (.leaf 2822858 2879474 96932 114266 1256569 1363247) (.prune 2875612 2930521 86195 102223 1186484 1291309 (.splitU 143360 (.leaf 2877680 2930521 86250 99783 1187708 1276185) (.leaf 2875612 2928698 88121 102131 1199386 1289939)))))) (.prune 2926591 3030537 64061 91467 1025616 1224259 (.splitU 122880 (.prune 2930519 3030537 64115 87017 1027418 1194754 (.splitW4 623899 (.leaf 2930519 2982733 73141 86820 1096158 1193430) (.splitU 102400 (.leaf 2981449 3030537 64231 75021 1028874 1110967) (.leaf 2979881 3029234 65579 76719 1038897 1122754)))) (.splitW4 623899 (.prune 2926591 2979883 76216 90993 1117046 1219986 (.splitU 143360 (.leaf 2928696 2979883 76267 88771 1118215 1205324) (.leaf 2926591 2978029 77961 90907 1129521 1218663))) (.prune 2975886 3027641 66965 80540 1048235 1149236 (.splitU 143360 (.leaf 2978027 3027641 67012 78530 1049352 1135082) (.leaf 2975886 3025758 68533 80461 1060235 1147968))))))))) (.splitU 81920 (.prune 3030535 3209554 32330 64772 733078 1034366 (.splitW4 697798 (.splitU 40960 (.splitW4 673165 (.leaf 3032272 3079162 51842 61872 926650 1011302) (.leaf 3078572 3124008 44740 53877 861580 944615)) (.splitW4 673165 (.leaf 3030535 3078574 53775 64480 943009 1031872) (.prune 3076810 3123412 46441 56194 877123 964259 (.splitU 61440 (.leaf 3077838 3123412 46449 54983 877491 953951) (.prune 3076810 3122667 47386 56172 885901 963842 (.splitW4 685481 (.leaf 3076810 3100431 51061 56135 919205 963530) (.leaf 3099393 3122667 47408 52246 886104 929991))))))) (.splitU 40960 (.splitW4 722431 (.leaf 3123410 3167453 38244 46530 797203 878628) (.leaf 3166848 3209554 32330 39802 733498 813286)) (.splitW4 722431 (.prune 3121621 3166849 39726 48568 811891 897272 (.splitU 61440 (.splitW4 710114 (.leaf 3122665 3145301 43028 47481 844907 887289) (.leaf 3144549 3166849 39745 43979 812356 854303)) (.prune 3121621 3166094 40550 48548 820186 896876 (.splitW4 710114 (.leaf 3121621 3144551 43912 48518 853167 896602) (.leaf 3143498 3166094 40569 44949 820378 863367))))) (.prune 3165034 3208942 33606 41578 747288 830896 (.splitU 61440 (.splitW4 734747 (.leaf 3166092 3188059 36611 40631 779963 821473) (.leaf 3187297 3208942 33622 37434 747714 788796)) (.leaf 3165034 3208177 34316 41560 755076 830519))))))) (.prune 3023581 3207105 34879 71644 759447 1086119 (.splitW4 697798 (.prune 3023581 3121623 48253 71204 891824 1082837 (.splitU 122880 (.splitW4 673165 (.prune 3027640 3076811 55954 67450 960753 1054386 (.splitU 102400 (.leaf 3029233 3076811 55977 65883 961453 1042264) (.leaf 3027640 3075489 57178 67405 971061 1053588))) (.prune 3073869 3121623 48361 58834 894008 985770 (.splitU 102400 (.leaf 3075487 3121623 48382 57440 894670 974186) (.leaf 3073869 3120281 49441 58793 903817 985008)))) (.splitW4 673165 (.prune 3023581 3073871 58411 70835 980014 1079043 (.splitU 143360 (.leaf 3025756 3073871 58453 69028 981065 1065425) (.leaf 3023581 3071959 59809 70762 991503 1077826))) (.prune 3069748 3118640 50528 61847 912356 1009364 (.splitU 143360 (.leaf 3071957 3118640 50566 60238 913350 996341) (.leaf 3069748 3116700 51764 61781 923309 1008204)))))) (.splitU 122880 (.prune 3118638 3207105 35005 50999 761829 918657 (.splitW4 722431 (.prune 3118638 3165036 41400 50894 827863 917722 (.splitU 102400 (.leaf 3120279 3165036 41419 49665 828485 906708) (.leaf 3118638 3163675 42343 50858 837144 917008))) (.prune 3162010 3207105 35049 43607 762303 850233 (.splitU 102400 (.splitW4 734747 (.leaf 3163674 3186234 38191 42500 795858 839484) (.splitU 92160 (.leaf 3185585 3207105 35095 38705 763373 801494) (.leaf 3184862 3206454 35493 39159 767478 805972))) (.leaf 3162010 3205726 35862 43574 771018 849550))))) (.prune 3114457 3204040 36604 53715 777841 941593 (.splitW4 722431 (.prune 3114457 3162012 43292 53553 845240 940189 (.splitU 143360 (.leaf 3116698 3162012 43326 52131 846177 927783) (.leaf 3114457 3160044 44372 53493 855608 939086))) (.prune 3157771 3204040 36681 45927 778650 871480 (.splitU 143360 (.leaf 3160042 3204040 36711 44685 779526 859743) (.prune 3157771 3202047 37614 45874 788402 870441 (.splitW4 734747 (.leaf 3157771 3181208 40968 45805 822471 869794) (.leaf 3178920 3202047 37662 42246 788902 835676)))))))))))))

def tree_bulk1bpl : BulkTree :=
  (.splitU 81920 (.prune 3207103 3365505 14068 35351 484633 766875 (.splitW4 796330 (.splitU 40960 (.prune 3208940 3289930 22159 33688 607994 748768 (.splitW4 771697 (.splitU 20480 (.leaf 3209400 3250364 26975 32975 670530 740867) (.prune 3208940 3250209 27503 33664 676919 748470 (.splitW4 759380 (.leaf 3208940 3229963 30162 33655 708662 748369) (.splitU 30720 (.leaf 3229769 3250209 27508 30484 677038 712512) (.leaf 3229499 3250016 27787 30804 680382 716174))))) (.splitU 20480 (.prune 3250208 3289930 22159 27523 608081 677297 (.splitW4 784013 (.leaf 3250208 3270299 24501 27520 639230 677260) (.leaf 3270141 3289930 22159 25000 608081 645702))) (.prune 3249743 3289773 22600 28107 613981 684365 (.splitW4 784013 (.splitU 30720 (.leaf 3250014 3270143 24989 27803 645488 680678) (.leaf 3249743 3269948 25245 28097 648713 684205)) (.splitU 30720 (.leaf 3269946 3289773 22604 25259 614087 648989) (.leaf 3269673 3289577 22837 25529 617176 652388))))))) (.prune 3207103 3289303 23052 35241 619705 765544 (.splitW4 771697 (.prune 3207103 3249744 28059 35200 683291 765103 (.splitU 61440 (.splitW4 759380 (.leaf 3208175 3229501 30777 34384 715625 756256) (.leaf 3228729 3249744 28072 31481 683677 723879)) (.leaf 3207103 3248969 28663 35184 690556 764748))) (.splitU 61440 (.prune 3248967 3289303 23070 28731 620151 691768 (.splitW4 784013 (.leaf 3248967 3269675 25506 28720 651881 691638) (.leaf 3268893 3289303 23076 26099 620233 659531))) (.prune 3247882 3288518 23570 29398 626590 699530 (.splitW4 784013 (.leaf 3247882 3268895 26059 29381 658646 699329) (.splitU 71680 (.leaf 3268386 3288518 23584 26392 626886 663040) (.leaf 3267801 3288008 23849 26699 630265 666760)))))))) (.splitU 40960 (.prune 3289301 3365505 14068 23121 484911 621105 (.splitW4 820963 (.splitU 20480 (.splitW4 808646 (.leaf 3289771 3309260 19947 22614 577086 614295) (.leaf 3309100 3328297 17863 20360 546244 583033)) (.prune 3289301 3328138 18224 23105 551635 620860 (.splitW4 808646 (.splitU 30720 (.leaf 3289575 3309102 20351 22851 582840 617460) (.leaf 3289301 3308905 20563 23096 585802 620705)) (.splitU 30720 (.leaf 3308903 3328138 18227 20575 551726 586062) (.leaf 3308627 3327940 18418 20798 554550 589178))))) (.splitU 20480 (.splitW4 833279 (.splitU 10240 (.leaf 3328255 3347042 15904 18046 515560 549056) (.leaf 3328136 3347002 16064 18234 518118 551888)) (.splitU 10240 (.leaf 3347001 3365505 14068 16068 484997 518213) (.prune 3346881 3365464 14211 16237 487430 520916 (.splitW4 839437 (.leaf 3346881 3356268 15123 16236 502771 520900) (.splitU 15360 (.leaf 3356216 3365464 14212 15204 487457 504136) (.leaf 3356146 3365414 14285 15284 488693 505449)))))) (.splitW4 833279 (.prune 3327660 3346883 16230 18632 520704 557831 (.splitU 30720 (.leaf 3327938 3346883 16231 18429 520764 554802) (.leaf 3327660 3346683 16402 18630 523447 557772))) (.prune 3346402 3365344 14358 16594 489866 526571 (.splitU 30720 (.leaf 3346681 3365344 14359 16412 489923 523688) (.leaf 3346402 3365144 14512 16592 492477 526508))))))) (.prune 3287417 3364863 14654 24222 494589 635516 (.splitW4 820963 (.prune 3287417 3327662 18605 24195 557024 635163 (.splitU 61440 (.leaf 3288516 3327662 18609 23626 557271 627692) (.splitW4 808646 (.splitU 71680 (.leaf 3288006 3307839 21240 23883 595084 630929) (.leaf 3287417 3307326 21481 24164 598326 634510)) (.splitU 71680 (.leaf 3307325 3326868 19030 21512 563424 598962) (.leaf 3306732 3326352 19248 21766 566526 602377))))) (.prune 3325755 3364863 14661 19530 494708 570976 (.splitU 61440 (.leaf 3326866 3364863 14665 19064 494937 564154) (.splitW4 833279 (.splitU 71680 (.leaf 3326350 3345606 16951 19275 531888 567116) (.leaf 3325755 3345087 17147 19505 534848 570388)) (.splitU 71680 (.leaf 3345085 3364060 15002 17171 500496 535405) (.leaf 3344486 3363538 15176 17378 503289 538524)))))))))) (.prune 3199743 3362936 15264 39375 503581 808335 (.splitW4 796330 (.splitU 122880 (.prune 3204038 3287419 24062 37020 632451 784013 (.splitW4 771697 (.prune 3204038 3247884 29285 36948 697290 783257 (.splitU 102400 (.splitW4 759380 (.leaf 3205724 3227652 32130 35994 730509 773167) (.leaf 3226263 3247884 29317 32968 698035 740223)) (.leaf 3204038 3246487 29978 36919 705431 782616))) (.prune 3244778 3287419 24090 30898 632818 716786 (.splitU 102400 (.splitW4 784013 (.leaf 3246486 3267803 26647 30088 665701 707396) (.leaf 3266396 3287419 24117 27353 633505 674702)) (.leaf 3244778 3286006 24670 30873 640346 716191))))) (.prune 3199743 3284278 25203 39063 646319 804387 (.splitW4 771697 (.prune 3199743 3244780 30674 38950 712558 803235 (.splitU 143360 (.leaf 3202045 3244780 30700 37878 713372 792205) (.prune 3199743 3242761 31469 38903 721664 802254 (.splitW4 759380 (.prune 3199743 3222561 34509 38846 755443 801671 (.splitU 153600 (.leaf 3200932 3222561 34527 38309 755920 796163) (.leaf 3199743 3221442 34972 38823 760451 801158))) (.prune 3220243 3242761 31508 35604 722109 767791 (.splitU 153600 (.leaf 3221440 3242761 31524 35107 722559 762458) (.splitW4 765538 (.leaf 3220243 3231576 33457 35556 743933 767011) (.leaf 3230373 3241635 31956 33994 727186 750112)))))))) (.splitU 143360 (.prune 3242759 3284278 25275 31688 647700 725129 (.splitW4 784013 (.leaf 3242759 3264680 27943 31651 680811 724708) (.prune 3262647 3284278 25299 28786 648005 691368 (.splitU 133120 (.leaf 3263702 3284278 25310 28396 648357 686703) (.splitW4 790171 (.leaf 3262647 3273537 26966 28754 668881 690780) (.leaf 3272477 3283295 25646 27379 652407 674174)))))) (.prune 3240428 3282234 25920 32561 655391 734514 (.splitW4 784013 (.prune 3240428 3262649 28656 32515 688886 733999 (.splitU 153600 (.prune 3241633 3262649 28671 32057 689323 728851 (.splitW4 777855 (.leaf 3241633 3252744 30098 32036 706149 728617) (.leaf 3251612 3262649 28688 30569 689526 711862))) (.leaf 3240428 3261515 29047 32494 693539 733511))) (.splitU 153600 (.prune 3261514 3282234 25965 29159 656201 695370 (.splitW4 790171 (.splitU 148480 (.leaf 3262090 3272479 27323 28937 673152 692736) (.leaf 3261514 3271920 27503 29131 675229 694919)) (.leaf 3271340 3282234 25980 27747 656388 678439))) (.leaf 3260301 3281094 26308 29560 660245 699857)))))))) (.splitU 122880 (.splitW4 820963 (.prune 3284276 3325757 19446 25438 568876 650803 (.splitU 102400 (.prune 3286004 3325757 19456 24779 569322 642370 (.splitW4 808646 (.leaf 3286004 3306734 21724 24761 601424 642139) (.leaf 3305311 3325757 19467 22309 569480 609695))) (.prune 3284276 3324327 19922 25416 575763 650244 (.splitW4 808646 (.leaf 3284276 3305313 22244 25393 608224 649954) (.leaf 3303573 3324327 19937 22883 575977 617179))))) (.prune 3322577 3362936 15335 20550 505424 585289 (.splitU 102400 (.leaf 3324325 3362936 15343 20009 505822 577571) (.splitW4 833279 (.prune 3322577 3343050 17765 20513 543843 584512 (.splitU 112640 (.leaf 3323491 3343050 17772 20242 544096 580658) (.splitW4 827121 (.leaf 3322577 3332887 19084 20495 563579 584111) (.leaf 3331969 3342211 18002 19364 547439 567842)))) (.prune 3341290 3361490 15728 18283 511839 551975 (.splitU 112640 (.leaf 3342209 3361490 15734 18039 512073 548294) (.prune 3341290 3360647 15932 18275 515132 551716 (.splitW4 839437 (.splitU 117760 (.leaf 3341760 3351464 16957 18144 531454 549745) (.leaf 3341290 3351013 17065 18263 533064 551459)) (.leaf 3350540 3360647 15939 17204 515245 535373))))))))) (.splitW4 820963 (.prune 3279873 3322578 20400 26864 581816 668043 (.splitU 143360 (.splitW4 808646 (.prune 3282232 3303574 22799 26069 615341 658146 (.splitU 133120 (.leaf 3283294 3303574 22809 25713 615672 653666) (.prune 3282232 3302586 23101 26055 619382 657774 (.splitW4 802488 (.splitU 138240 (.leaf 3282773 3292978 24368 25861 636146 655338) (.leaf 3282232 3292456 24526 26033 638089 657394)) (.splitU 138240 (.leaf 3292454 3302586 23119 24567 619723 638830) (.leaf 3291912 3302062 23270 24730 621628 640831)))))) (.prune 3301517 3322578 20438 23497 582772 625031 (.splitU 133120 (.prune 3302584 3322578 20447 23173 583090 620730 (.splitW4 814804 (.leaf 3302584 3313112 21621 23161 599512 620571) (.splitU 128000 (.leaf 3312625 3322578 20461 21797 583376 602117) (.leaf 3312119 3322092 20593 21940 585156 603990)))) (.prune 3301517 3321585 20711 23484 586632 624673 (.splitW4 814804 (.leaf 3301517 3312121 21900 23471 603151 624499) (.leaf 3311049 3321585 20722 22240 586788 607993)))))) (.splitW4 808646 (.prune 3279873 3301519 23390 26793 622773 666751 (.splitU 153600 (.leaf 3281092 3301519 23403 26409 623176 661985) (.splitW4 802488 (.prune 3279873 3290770 25010 26756 643854 666063 (.splitU 158720 (.leaf 3280492 3290770 25017 26564 644065 663684) (.leaf 3279873 3290169 25187 26747 646116 665828))) (.leaf 3289546 3300372 23731 25360 627269 648561)))) (.prune 3299144 3320511 20973 23912 589889 630102 (.splitU 153600 (.splitW4 814804 (.prune 3300370 3311051 22189 23791 606886 628516 (.splitU 148480 (.leaf 3300954 3311051 22195 23623 607076 626304) (.leaf 3300370 3310485 22344 23784 608989 628316))) (.prune 3309899 3320511 20996 22519 590429 611576 (.splitU 148480 (.leaf 3310484 3320511 21002 22385 590619 609765) (.leaf 3309899 3319944 21143 22519 592482 611472)))) (.leaf 3299144 3319358 21267 23912 610875 629883)))))) (.prune 3318122 3359722 16100 21178 517136 593552 (.splitU 143360 (.splitW4 833279 (.splitU 133120 (.leaf 3321583 3341292 18224 20776 550628 587920) (.prune 3320509 3340292 18461 21057 553999 591686 (.splitW4 827121 (.prune 3320509 3330974 19579 21045 570453 591517 (.splitU 138240 (.leaf 3321056 3330974 19584 20898 570620 589458) (.leaf 3320509 3330446 19713 21039 572394 591338))) (.splitU 138240 (.leaf 3330444 3340292 18475 19746 554301 573061) (.leaf 3329896 3339763 18598 19880 556045 574902))))) (.prune 3339211 3359722 16130 18653 517988 557215 (.splitU 133120 (.splitW4 839437 (.prune 3340291 3350542 17171 18510 534548 555084 (.splitU 128000 (.leaf 3340800 3350542 17175 18383 534692 553183) (.leaf 3340291 3350051 17287 18505 536347 554927))) (.splitU 128000 (.leaf 3350049 3359722 16148 17314 518525 536929) (.leaf 3349538 3359230 16254 17429 520139 538623))) (.leaf 3339211 3358718 16349 18653 530160 557048)))) (.leaf 3318122 3357632 16540 21178 570346 593183))))))))

def tree_bulk1bprlrp : BulkTree :=
  (.splitU 40960 (.prune 3435938 3503474 3591 8282 245294 372393 (.splitW4 919495 (.splitU 20480 (.splitW4 907178 (.prune 3436430 3453699 6669 8091 334208 368083 (.splitU 10240 (.splitW4 901020 (.splitU 5120 (.leaf 3436583 3445180 7279 7960 349150 365096) (.prune 3436553 3445169 7317 8003 350053 366077 (.splitW4 897941 (.leaf 3436553 3440886 7635 8002 357569 366054) (.leaf 3440853 3445169 7317 7677 350053 358558)))) (.splitU 5120 (.leaf 3445168 3453699 6669 7319 334224 350113) (.prune 3445137 3453689 6704 7358 335098 351046 (.splitW4 904099 (.leaf 3445137 3449438 7007 7358 342575 351046) (.leaf 3449405 3453689 6704 7046 335098 343534))))) (.prune 3436430 3453658 6740 8090 335979 368056 (.splitW4 901020 (.leaf 3436430 3445139 7356 8090 350973 368056) (.leaf 3445014 3453658 6740 7438 335979 352943))))) (.prune 3453533 3470545 5533 6816 304455 337889 (.splitU 10240 (.splitW4 913336 (.splitU 5120 (.leaf 3453687 3462154 6087 6706 319328 335160) (.prune 3453656 3462144 6119 6742 320165 336054 (.splitW4 910257 (.leaf 3453656 3457925 6408 6741 327623 336029) (.leaf 3457892 3462144 6119 6444 320165 328556)))) (.splitU 5120 (.leaf 3462142 3470545 5533 6121 304469 320229) (.prune 3462111 3470535 5562 6154 305263 321086 (.splitW4 916415 (.leaf 3462111 3466347 5837 6153 312709 321060) (.leaf 3466314 3470535 5562 5870 305263 313605))))) (.prune 3453533 3470504 5592 6816 306076 337886 (.splitW4 913336 (.leaf 3453533 3462113 6152 6815 321010 337862) (.leaf 3461987 3470504 5592 6221 306076 322829)))))) (.prune 3435938 3470380 5652 8277 307665 372264 (.splitW4 907178 (.leaf 3435938 3453535 6812 8275 337718 372219) (.prune 3453039 3470380 5652 6972 307665 341713 (.splitU 30720 (.leaf 3453327 3470380 5653 6892 307718 339749) (.splitW4 913336 (.splitU 35840 (.leaf 3453193 3461783 6288 6931 324506 340691) (.leaf 3453039 3461649 6324 6970 325414 341630)) (.splitU 35840 (.leaf 3461647 3470173 5716 6327 309412 325528) (.leaf 3461492 3470039 5749 6363 310290 326441)))))))) (.splitU 20480 (.splitW4 931811 (.prune 3470378 3487135 4507 5656 274815 307842 (.splitU 10240 (.splitW4 925653 (.splitU 5120 (.leaf 3470533 3478872 5006 5564 289629 305331) (.prune 3470502 3478862 5033 5594 290401 306154 (.splitW4 922574 (.leaf 3470502 3474706 5294 5593 297829 306127) (.leaf 3474674 3478862 5033 5324 290401 298679)))) (.splitU 5120 (.leaf 3478860 3487135 4507 5034 274827 290441) (.prune 3478829 3487125 4531 5062 275556 291249 (.splitW4 928732 (.leaf 3478829 3483001 4779 5062 282991 291249) (.leaf 3482968 3487125 4532 4806 275587 283794))))) (.leaf 3470378 3487094 4556 5656 276307 307838))) (.prune 3486967 3503474 3591 4609 245328 277925 (.splitU 10240 (.splitW4 937969 (.splitU 5120 (.splitW4 934890 (.splitU 2560 (.leaf 3487131 3491243 4268 4520 267448 275234) (.leaf 3487123 3491241 4280 4533 267824 275630)) (.splitU 2560 (.leaf 3491239 3495335 4036 4281 260085 267866) (.prune 3491231 3495333 4046 4292 260408 268210 (.splitW4 936429 (.leaf 3491231 3493288 4162 4292 264110 268210) (.leaf 3493279 3495333 4046 4174 260408 264502))))) (.prune 3487092 3495325 4057 4557 260760 276359 (.splitW4 934890 (.leaf 3487092 3491233 4291 4557 268166 276359) (.leaf 3491200 3495325 4057 4315 260760 268929)))) (.splitU 5120 (.splitW4 941048 (.splitU 2560 (.leaf 3495331 3499412 3810 4047 252708 260451) (.prune 3495323 3499410 3820 4058 253039 260805 (.splitW4 939508 (.leaf 3495323 3497373 3932 4058 256717 260805) (.leaf 3497363 3499410 3820 3944 253039 257120)))) (.splitU 2560 (.leaf 3499408 3503474 3591 3821 245339 253084) (.prune 3499400 3503472 3600 3831 245646 253415 (.splitW4 942588 (.leaf 3499400 3501443 3709 3831 249332 253415) (.leaf 3501433 3503472 3600 3720 245646 249714))))) (.prune 3495292 3503464 3610 4081 245986 261544 (.splitW4 941048 (.leaf 3495292 3499402 3830 4081 253369 261544) (.leaf 3499369 3503464 3610 3852 245986 254101))))) (.leaf 3486967 3503433 3630 4608 246658 277893)))) (.prune 3469882 3503307 3669 5788 247945 311398 (.splitW4 931811 (.prune 3469882 3486969 4605 5787 277741 311371 (.splitU 30720 (.leaf 3470171 3486969 4606 5720 277796 309560) (.splitW4 925653 (.splitU 35840 (.leaf 3470037 3478499 5173 5752 294369 310408) (.leaf 3469882 3478364 5202 5785 295182 311286)) (.splitU 35840 (.leaf 3478362 3486761 4658 5205 279351 295302) (.leaf 3478207 3486626 4684 5235 280117 296133))))) (.prune 3486469 3503307 3669 4716 247945 281116 (.splitU 30720 (.splitW4 937969 (.leaf 3486759 3495169 4124 4660 262872 279447) (.splitU 25600 (.leaf 3495073 3503307 3670 4149 248008 263696) (.leaf 3494959 3503213 3691 4173 248709 264452))) (.splitW4 937969 (.splitU 35840 (.leaf 3486624 3494960 4171 4687 264358 280240) (.leaf 3486469 3494825 4195 4714 265107 281028)) (.splitU 35840 (.leaf 3494823 3503099 3712 4197 249398 265203) (.leaf 3494667 3502963 3733 4221 250093 265951)))))))))) (.splitW4 919495 (.splitU 61440 (.prune 3435118 3469884 5779 8475 311026 376628 (.splitW4 907178 (.prune 3435118 3453040 6965 8472 341402 376561 (.splitU 51200 (.splitW4 901020 (.leaf 3435569 3444523 7603 8369 356715 374272) (.leaf 3444151 3453040 6966 7696 341471 358936)) (.leaf 3435118 3452670 7046 8470 343379 376476))) (.prune 3452215 3469884 5780 7140 311053 345750 (.splitU 51200 (.splitW4 913336 (.leaf 3452668 3461494 6359 7052 326280 343616) (.leaf 3461120 3469884 5781 6438 311120 328341)) (.leaf 3452215 3469511 5848 7138 312873 345665))))) (.prune 3433970 3469056 5914 8687 314524 381211 (.splitW4 907178 (.splitU 71680 (.leaf 3434585 3452217 7129 8573 345338 378702) (.prune 3433970 3451681 7215 8680 347351 380999 (.splitW4 901020 (.leaf 3433970 3443167 7874 8678 362837 380955) (.prune 3442548 3451681 7217 7981 347400 365366 (.splitU 76800 (.leaf 3442867 3451681 7217 7930 347431 364201) (.prune 3442548 3451383 7262 7980 348477 365312 (.splitW4 904099 (.leaf 3442548 3447134 7590 7979 356250 365289) (.leaf 3446813 3451383 7263 7642 348500 357506)))))))) (.splitU 71680 (.prune 3451679 3469056 5917 7226 314661 347740 (.splitW4 913336 (.leaf 3451679 3460668 6510 7224 330029 347692) (.splitU 66560 (.leaf 3460408 3469056 5919 6555 314739 331231) (.leaf 3460129 3468797 5955 6595 315671 332209)))) (.splitW4 913336 (.prune 3451062 3460131 6589 7315 331963 349813 (.splitU 76800 (.leaf 3451381 3460131 6589 7268 331994 348692) (.prune 3451062 3459832 6630 7314 332996 349759 (.splitW4 910257 (.leaf 3451062 3455615 6943 7313 340753 349735) (.splitU 79360 (.leaf 3455456 3459832 6631 6969 333037 341426) (.leaf 3455294 3459674 6652 6990 333542 341926)))))) (.prune 3459510 3468518 5990 6678 316535 334264 (.splitU 76800 (.prune 3459830 3468518 5991 6636 316591 333216 (.splitW4 916415 (.leaf 3459830 3464332 6287 6635 324310 333191) (.splitU 74240 (.leaf 3464182 3468518 5992 6310 316632 324941) (.leaf 3464030 3468370 6011 6330 317121 325436)))) (.splitW4 916415 (.prune 3459510 3464032 6326 6677 325279 334209 (.splitU 79360 (.leaf 3459672 3464032 6327 6655 325321 333658) (.splitW4 914875 (.leaf 3459510 3461776 6498 6676 329665 334170) (.leaf 3461611 3463875 6347 6522 325820 330299)))) (.splitU 79360 (.leaf 3463872 3468218 6029 6350 317582 325935) (.leaf 3463710 3468060 6048 6367 318066 326358)))))))))) (.splitU 61440 (.splitW4 931811 (.prune 3469054 3486470 4710 5926 280820 315033 (.splitU 51200 (.prune 3469509 3486470 4711 5854 280887 313119 (.splitW4 925653 (.leaf 3469509 3478209 5232 5853 295994 313092) (.leaf 3477833 3486470 4711 5298 280887 297898))) (.splitW4 925653 (.leaf 3469054 3477835 5293 5924 297677 314947) (.prune 3477377 3486096 4766 5362 282486 299655 (.splitU 56320 (.leaf 3477616 3486096 4767 5329 282536 298731) (.splitW4 928732 (.leaf 3477377 3481755 5057 5361 290971 299609) (.leaf 3481515 3485878 4796 5090 283376 291950))))))) (.prune 3485637 3502806 3753 4830 250702 284450 (.splitU 51200 (.leaf 3486094 3502806 3754 4771 250769 282712) (.splitW4 937969 (.prune 3485637 3494294 4268 4828 267334 284361 (.splitU 56320 (.leaf 3485876 3494294 4269 4799 267383 283512) (.splitW4 934890 (.leaf 3485637 3489984 4542 4827 275775 284313) (.leaf 3489743 3494075 4295 4572 268180 276716)))) (.splitU 56320 (.prune 3494073 3502430 3799 4297 252253 268288 (.splitW4 941048 (.leaf 3494073 3498369 4031 4297 259831 268288) (.leaf 3498149 3502430 3799 4057 252253 260697))) (.splitW4 941048 (.leaf 3493833 3498150 4055 4323 260587 269083) (.prune 3497909 3502211 3822 4082 252998 261482 (.splitU 58880 (.leaf 3498031 3502211 3822 4069 253006 261066) (.leaf 3497909 3502093 3834 4082 253387 261474))))))))) (.prune 3467895 3501970 3842 6052 253567 318288 (.splitW4 931811 (.splitU 71680 (.splitW4 925653 (.prune 3468516 3477379 5356 5997 299393 316835 (.splitU 66560 (.prune 3468795 3477379 5357 5959 299444 315836 (.splitW4 922574 (.leaf 3468795 3473225 5635 5959 307106 315836) (.leaf 3472964 3477379 5358 5672 299472 308146))) (.prune 3468516 3477119 5390 5996 300342 316786 (.splitW4 922574 (.leaf 3468516 3472966 5669 5996 308007 316786) (.leaf 3472685 3477119 5390 5707 300342 309067))))) (.prune 3476838 3485639 4824 5428 284150 301450 (.splitU 66560 (.prune 3477118 3485639 4824 5394 284174 300511 (.splitW4 928732 (.leaf 3477118 3481516 5087 5393 291813 300483) (.leaf 3481255 3485639 4825 5122 284203 292839))) (.splitW4 928732 (.prune 3476838 3481257 5118 5427 292677 301399 (.splitU 69120 (.leaf 3476980 3481257 5119 5410 292718 300933) (.leaf 3476838 3481119 5134 5426 293128 301359))) (.prune 3480975 3485379 4854 5153 285034 293705 (.splitU 69120 (.leaf 3481117 3485379 4854 5137 285045 293247) (.splitW4 930271 (.leaf 3480975 3483182 5001 5153 289315 293692) (.splitU 70400 (.leaf 3483109 3485241 4870 5011 285510 289628) (.leaf 3483037 3485170 4877 5019 285708 289845))))))))) (.splitW4 925653 (.prune 3467895 3476839 5422 6052 301172 318239 (.splitU 76800 (.splitW4 922574 (.prune 3468216 3472686 5704 6033 308924 317738 (.splitU 74240 (.leaf 3468368 3472686 5704 6014 308937 317236) (.leaf 3468216 3472539 5722 6032 309412 317698))) (.splitU 74240 (.leaf 3472537 3476839 5423 5725 301242 309530) (.splitW4 924113 (.prune 3472384 3474617 5580 5742 305557 309977 (.splitU 75520 (.leaf 3472461 3474617 5581 5733 305591 309733) (.leaf 3472384 3474541 5589 5742 305804 309970))) (.leaf 3474462 3476692 5441 5598 301729 306072)))) (.prune 3467895 3476539 5456 6052 306752 318211 (.splitW4 922574 (.splitU 79360 (.leaf 3468058 3472386 5739 6051 309857 318185) (.leaf 3467895 3472228 5757 6052 316959 318196)) (.leaf 3472063 3476539 5457 5747 306752 310097))))) (.prune 3476215 3485098 4883 5451 286332 302042 (.splitU 76800 (.splitW4 928732 (.splitU 74240 (.splitW4 927192 (.leaf 3476689 3478910 5286 5443 297422 301820) (.prune 3478759 3480977 5150 5305 293572 297977 (.splitU 72960 (.leaf 3478834 3480977 5151 5296 293607 297726) (.leaf 3478759 3480903 5159 5305 293829 297972)))) (.leaf 3476537 3480829 5166 5451 296562 302028)) (.leaf 3480674 3485098 4884 5164 286357 293994)) (.empty 3476215 3484796 0 0 0 0))))) (.splitU 71680 (.splitW4 937969 (.prune 3485096 3493835 4320 4885 268918 285997 (.splitU 66560 (.splitW4 934890 (.prune 3485377 3489745 4569 4857 276574 285177 (.splitU 64000 (.leaf 3485509 3489745 4569 4842 276584 284735) (.leaf 3485377 3489617 4583 4857 276991 285166))) (.prune 3489483 3493835 4321 4600 268971 277535 (.splitU 64000 (.leaf 3489615 3493835 4321 4585 268980 277083) (.leaf 3489483 3493708 4334 4600 269376 277525)))) (.splitW4 934890 (.splitU 69120 (.prune 3485239 3489485 4597 4872 277403 285596 (.splitW4 933350 (.leaf 3485239 3487433 4725 4871 281234 285566) (.splitU 67840 (.leaf 3487363 3489485 4597 4734 277409 281524) (.leaf 3487293 3489416 4605 4741 277645 281727)))) (.prune 3485096 3489347 4611 4885 277813 285966 (.splitW4 933350 (.splitU 70400 (.leaf 3485168 3487295 4740 4879 281676 285790) (.leaf 3485096 3487225 4747 4885 281879 285961)) (.leaf 3487151 3489347 4611 4749 277813 281960)))) (.prune 3489202 3493575 4347 4615 269749 277967 (.splitU 69120 (.splitW4 936429 (.splitU 67840 (.leaf 3489414 3491531 4472 4606 273615 277695) (.leaf 3489345 3491463 4479 4613 273823 277901)) (.leaf 3491391 3493575 4347 4484 269761 273997)) (.leaf 3489202 3493436 4361 4615 276157 277956)))))) (.prune 3493291 3501970 3845 4354 253712 270020 (.splitU 66560 (.splitW4 941048 (.splitU 64000 (.leaf 3493705 3497910 4080 4336 261380 269468) (.prune 3493573 3497783 4092 4350 261755 269886 (.splitW4 939508 (.splitU 65280 (.leaf 3493639 3495746 4212 4343 265565 269676) (.leaf 3493573 3495681 4219 4349 265782 269849)) (.splitU 65280 (.leaf 3495678 3497783 4092 4221 261759 265866) (.leaf 3495612 3497717 4099 4227 261971 266042))))) (.splitU 64000 (.prune 3497780 3501970 3845 4094 253741 261848 (.splitW4 942588 (.splitU 62720 (.leaf 3497845 3499942 3962 4088 257582 261656) (.leaf 3497780 3499879 3968 4094 257763 261844)) (.splitU 62720 (.leaf 3499877 3501970 3846 3970 253780 257849) (.leaf 3499812 3501907 3852 3976 253972 258040)))) (.leaf 3497648 3501843 3857 4101 255739 262054))) (.leaf 3493291 3501709 3868 4354 265942 269999)))) (.empty 3484472 3501427 3891 4885 0 0)))))))

def tree_bulk1bprlr : BulkTree :=
  (.prune 3433970 3503474 3591 8710 245153 381874 tree_bulk1bprlrp)

def tree_bulk1bprl : BulkTree :=
  (.splitW4 894862 (.prune 3362934 3436595 7917 15434 363828 507925 (.splitU 40960 (.prune 3364861 3436595 7917 14697 364035 495697 (.splitW4 870229 (.splitU 20480 (.splitW4 857912 (.splitU 10240 (.leaf 3365463 3383686 12353 14214 454567 487511) (.prune 3365342 3383645 12480 14365 456875 490079 (.splitW4 851754 (.splitU 15360 (.leaf 3365413 3374590 13331 14288 472156 488768) (.leaf 3365342 3374539 13400 14364 473361 490055)) (.leaf 3374467 3383645 12480 13475 456875 474703)))) (.splitU 10240 (.leaf 3383644 3401592 10758 12483 424285 456957) (.prune 3383523 3401552 10869 12616 426450 459374 (.splitW4 864070 (.leaf 3383523 3392632 11660 12615 441653 459356) (.leaf 3392509 3401552 10869 11787 426450 444067))))) (.splitW4 857912 (.prune 3364861 3383524 12610 14683 459175 495437 (.splitU 30720 (.leaf 3365142 3383524 12611 14521 459231 492703) (.leaf 3364861 3383323 12746 14682 461638 495390))) (.leaf 3383039 3401430 10983 12898 428610 464446))) (.splitU 20480 (.splitW4 882545 (.splitU 10240 (.leaf 3401550 3419227 9280 10872 394132 426536) (.prune 3401428 3419186 9377 10989 396171 428811 (.splitW4 876387 (.leaf 3401428 3410403 10108 10988 411286 428791) (.leaf 3410279 3419186 9377 10219 396171 413556)))) (.splitU 10240 (.splitW4 888703 (.leaf 3419184 3427943 8584 9379 379095 396240) (.splitU 5120 (.leaf 3427931 3436595 7917 8630 364105 380118) (.prune 3427901 3436585 7959 8676 365061 381132 (.splitW4 891782 (.leaf 3427901 3432267 8290 8676 372561 381132) (.leaf 3432234 3436585 7959 8336 365061 373602))))) (.prune 3419062 3436554 8001 9481 366006 398379 (.splitW4 888703 (.leaf 3419062 3427902 8674 9480 381062 398358) (.leaf 3427778 3436554 8001 8770 366006 383180))))) (.prune 3400942 3436431 8085 11238 367868 433615 (.splitW4 882545 (.leaf 3400942 3419064 9476 11236 398195 433576) (.leaf 3418573 3436431 8086 9695 367891 402824)))))) (.prune 3362934 3435940 8258 15418 371561 507569 (.splitW4 870229 (.prune 3362934 3400943 11219 15402 432930 507304 (.splitU 61440 (.splitW4 857912 (.prune 3364058 3383040 12885 15023 464027 501046 (.splitU 51200 (.leaf 3364500 3383040 12886 14848 464107 498130) (.leaf 3364058 3382677 13031 15020 466644 500943))) (.prune 3382232 3400943 11224 13198 433172 469730 (.splitU 51200 (.leaf 3382675 3400943 11225 13044 433248 466991) (.leaf 3382232 3400578 11352 13196 435632 469644)))) (.prune 3362934 3400132 11476 15394 437850 507055 (.splitW4 857912 (.splitU 71680 (.leaf 3363536 3382233 13180 15198 469222 503826) (.leaf 3362934 3381709 13334 15382 471861 506778)) (.splitU 71680 (.leaf 3381707 3400132 11483 13353 438062 472359) (.leaf 3381102 3399605 11618 13516 440544 475151)))))) (.splitU 61440 (.prune 3400130 3435940 8264 11504 371820 438638 (.splitW4 882545 (.splitU 51200 (.splitW4 876387 (.leaf 3400577 3409793 10442 11362 417907 435930) (.leaf 3409425 3418574 9687 10568 402549 420464)) (.leaf 3400130 3418207 9797 11497 404770 438458)) (.splitU 51200 (.splitW4 888703 (.leaf 3418206 3427289 8963 9805 387248 405040) (.leaf 3426920 3435940 8268 9072 371960 389639)) (.splitW4 888703 (.leaf 3417757 3426922 9066 9921 389409 407380) (.leaf 3426470 3435571 8363 9180 374040 391904))))) (.prune 3398994 3435120 8455 11788 375960 443901 (.splitW4 882545 (.prune 3398994 3417759 9908 11781 406916 443768 (.splitU 71680 (.leaf 3399603 3417759 9910 11635 407030 441017) (.leaf 3398994 3417229 10028 11778 409368 443643))) (.prune 3416615 3435120 8458 10170 376025 412393 (.splitU 71680 (.leaf 3417227 3435120 8460 10043 376138 409814) (.splitW4 888703 (.leaf 3416615 3425940 9281 10164 393856 412207) (.leaf 3425325 3434587 8563 9406 378352 396574))))))))))) tree_bulk1bprlr)

def tree_bulk1bpr : BulkTree :=
  (.splitU 81920 tree_bulk1bprl (.prune 3355216 3500800 3917 16327 326421 521958 (.splitW4 894862 (.splitU 122880 (.splitW4 870229 (.prune 3359721 3398996 11742 16219 442458 520239 (.splitU 102400 (.splitW4 857912 (.prune 3361488 3381103 13489 15774 474383 513078 (.splitU 92160 (.leaf 3362252 3381103 13493 15572 474561 509794) (.leaf 3361488 3380417 13658 15769 477337 512892))) (.prune 3379648 3398996 11755 13863 442936 481105 (.splitU 92160 (.leaf 3380415 3398996 11758 13684 443093 478001) (.prune 3379648 3398306 11903 13858 445705 480921 (.splitW4 864070 (.leaf 3379648 3389395 12768 13854 461570 480851) (.splitU 97280 (.leaf 3389019 3398306 11908 12864 445851 463410) (.leaf 3388624 3397931 11983 12946 447200 464829))))))) (.splitW4 857912 (.splitU 112640 (.prune 3360645 3379650 13828 15972 480166 516054 (.splitW4 851754 (.splitU 107520 (.leaf 3361077 3370605 14772 15860 496292 514250) (.leaf 3360645 3370192 14866 15962 497803 515832)) (.splitU 107520 (.leaf 3370190 3379650 13835 14884 480350 498232) (.leaf 3369757 3379236 13923 14980 481810 499768)))) (.prune 3359721 3378802 14003 16182 483051 519293 (.splitW4 851754 (.prune 3359721 3369759 14957 16175 499179 519181 (.splitU 117760 (.leaf 3360193 3369759 14960 16066 499299 517434) (.leaf 3359721 3369305 15057 16171 500838 519046))) (.splitU 117760 (.leaf 3369304 3378802 14012 15077 483274 501316) (.prune 3368830 3378347 14103 15176 484769 502886 (.splitW4 854833 (.leaf 3368830 3373835 14579 15173 492854 502836) (.leaf 3373359 3378347 14106 14688 484821 494763))))))) (.splitU 112640 (.prune 3378800 3397535 12052 14039 448368 483934 (.splitW4 864070 (.prune 3378800 3388626 12928 14033 464328 483830 (.splitU 107520 (.leaf 3379234 3388626 12931 13940 464441 482227) (.leaf 3378800 3388211 13013 14030 465847 483719))) (.prune 3387773 3397535 12056 13116 448443 467804 (.splitU 107520 (.leaf 3388209 3397535 12059 13029 448556 466258) (.prune 3387773 3397119 12136 13114 449923 467711 (.splitW4 867149 (.leaf 3387773 3392673 12573 13111 457929 467661) (.leaf 3392235 3397119 12138 12665 449960 459662))))))) (.prune 3377871 3396682 12206 14189 451089 486378 (.splitW4 864070 (.splitU 117760 (.prune 3378345 3387775 13097 14122 467281 485233 (.splitW4 860991 (.leaf 3378345 3383297 13553 14119 475319 485181) (.leaf 3382840 3387775 13099 13654 467317 477154))) (.leaf 3377871 3387320 13182 14189 469486 486312)) (.leaf 3386842 3396682 12211 13188 451182 468968))))))) (.splitU 102400 (.splitW4 882545 (.prune 3397533 3416617 10147 12083 411603 449253 (.splitU 92160 (.prune 3398304 3416617 10150 11926 411758 446335 (.splitW4 876387 (.leaf 3398304 3407840 10941 11922 427460 446260) (.leaf 3407147 3416617 10152 11092 411799 430487))) (.splitW4 876387 (.prune 3397533 3407149 11077 12075 430004 449013 (.splitU 97280 (.leaf 3397929 3407149 11078 11996 430073 447547) (.leaf 3397533 3406772 11148 12072 431378 448912))) (.prune 3406373 3415923 10278 11234 414248 433139 (.splitU 97280 (.leaf 3406770 3415923 10280 11160 414336 431717) (.leaf 3406373 3415546 10345 11232 415590 433053)))))) (.prune 3415146 3433972 8663 10432 380385 417519 (.splitU 92160 (.splitW4 888703 (.prune 3415922 3425327 9395 10292 396183 414712 (.splitU 87040 (.leaf 3416279 3425327 9396 10226 396245 413386) (.splitW4 885624 (.leaf 3415922 3420643 9833 10289 405291 414616) (.leaf 3420284 3424990 9455 9901 397443 406739)))) (.prune 3424630 3433972 8667 9525 380558 398998 (.splitU 87040 (.leaf 3424988 3433972 8669 9463 380642 397700) (.leaf 3424630 3433634 8723 9523 381784 398918)))) (.splitW4 888703 (.prune 3415146 3424632 9512 10425 398546 417294 (.splitU 97280 (.leaf 3415544 3424632 9513 10356 398614 415912) (.splitW4 885624 (.prune 3415146 3419908 9957 10421 407743 417168 (.splitU 99840 (.leaf 3415348 3419908 9958 10387 407787 416490) (.leaf 3415146 3419711 9989 10420 408393 417124))) (.prune 3419508 3424253 9575 10027 399862 409227 (.splitU 99840 (.leaf 3419709 3424253 9576 9996 399907 408592) (.leaf 3419508 3424057 9606 10027 400505 409204)))))) (.prune 3423853 3433275 8776 9617 382851 400833 (.splitU 97280 (.splitW4 891782 (.prune 3424252 3428961 9143 9582 390804 400107 (.splitU 94720 (.leaf 3424443 3428961 9144 9551 390848 399463) (.leaf 3424252 3428774 9172 9582 391419 400085))) (.prune 3428580 3433275 8779 9208 382962 392241 (.splitU 94720 (.leaf 3428772 3433275 8779 9178 382984 391600) (.leaf 3428580 3433088 8807 9207 383573 392198)))) (.leaf 3423853 3432896 8833 9617 388235 400789))))))) (.prune 3395746 3432496 8875 12232 408405 451814 (.splitW4 882545 (.splitU 112640 (.splitW4 876387 (.prune 3396681 3406375 11217 12232 432602 451814 (.splitU 107520 (.leaf 3397117 3406375 11219 12150 432691 450302) (.prune 3396681 3405958 11291 12230 434021 451723 (.splitW4 873308 (.splitU 110080 (.leaf 3396901 3401547 11712 12186 442046 450911) (.leaf 3396681 3401331 11750 12226 442731 451619)) (.leaf 3401108 3405958 11293 11770 434060 443168))))) (.prune 3405519 3415148 10409 11318 416766 434652 (.splitU 107520 (.splitW4 879466 (.splitU 104960 (.leaf 3406167 3410770 10814 11265 424858 433635) (.leaf 3405956 3410564 10848 11301 425496 434303)) (.leaf 3410350 3415148 10412 10877 416881 426126)) (.leaf 3405519 3414730 10478 11318 428893 434599)))) (.leaf 3395746 3414291 10539 12232 449134 451702)) (.leaf 3413350 3432496 8882 10447 408405 417636))))) (.prune 3355216 3430691 9082 16327 489174 521460 (.splitW4 870229 (.splitU 143360 (.splitW4 857912 (.splitU 133120 (.splitW4 851754 (.prune 3358716 3368832 15151 16327 502246 521460 (.splitU 128000 (.leaf 3359228 3368832 15155 16279 502385 520698) (.leaf 3358716 3368338 15254 16327 510013 521383))) (.leaf 3367822 3377872 14191 15235 489684 503787)) (.empty 3357630 3376862 0 0 0 0)) (.empty 3375769 3395748 0 0 0 0)) (.empty 3355216 3393635 0 0 0 0)) (.empty 3391194 3430691 0 0 0 0)))) (.prune 3426090 3500800 3925 8827 326421 384132 (.splitU 122880 (.splitW4 919495 (.splitU 102400 (.splitW4 907178 (.splitU 92160 (.prune 3433273 3451063 7304 8791 349413 383351 (.splitW4 901020 (.splitU 87040 (.leaf 3433632 3442550 7972 8731 365049 382044) (.splitW4 897941 (.prune 3433273 3437931 8370 8785 373995 383183 (.splitU 89600 (.leaf 3433455 3437931 8370 8757 374016 382571) (.leaf 3433273 3437754 8397 8785 374595 383163))) (.prune 3437570 3442211 8023 8429 366174 375356 (.splitU 89600 (.leaf 3437752 3442211 8024 8401 366217 374730) (.leaf 3437570 3442034 8049 8428 366767 375314))))) (.splitU 87040 (.splitW4 904099 (.leaf 3442209 3446815 7637 8029 357311 366394) (.prune 3446474 3451063 7308 7690 349545 358589 (.splitU 84480 (.leaf 3446646 3451063 7308 7665 349563 358005) (.leaf 3446474 3450896 7331 7689 350091 358548)))) (.splitW4 904099 (.prune 3441850 3446476 7685 8076 358391 367424 (.splitU 89600 (.leaf 3442032 3446476 7685 8054 358410 366928) (.leaf 3441850 3446298 7709 8076 358952 367405))) (.leaf 3446114 3450723 7353 7715 350580 359137))))) (.prune 3432494 3450363 7395 8827 367841 384054 (.splitW4 901020 (.splitU 97280 (.prune 3432894 3441852 8073 8827 367884 384054 (.splitW4 897941 (.splitU 94720 (.leaf 3433086 3437572 8423 8812 375154 383727) (.leaf 3432894 3437385 8450 8827 378079 384033)) (.leaf 3437190 3441852 8074 8446 367884 375690))) (.empty 3432494 3441471 0 0 0 0)) (.empty 3441069 3450363 7398 8076 0 0)))) (.splitU 92160 (.prune 3450361 3467897 6063 7364 327106 350922 (.splitW4 913336 (.splitU 87040 (.splitW4 910257 (.prune 3450721 3455296 6986 7359 341769 350802 (.splitU 84480 (.leaf 3450894 3455296 6987 7335 341810 350229) (.leaf 3450721 3455128 7008 7358 342308 350762))) (.prune 3454954 3459512 6672 7022 334012 342686 (.splitU 84480 (.leaf 3455126 3459512 6673 7012 334054 342449) (.leaf 3454954 3459344 6693 7022 337342 342669)))) (.leaf 3450361 3459171 6713 7364 347522 350888)) (.leaf 3458808 3467897 6065 6690 327106 334504))) (.empty 3449578 3467193 0 0 0 0))) (.empty 3430689 3466406 0 0 0 0)) (.empty 3464581 3500800 0 0 0 0)) (.empty 3426090 3497455 0 0 0 0))))))

def tree_bulk1bp : BulkTree :=
  (.splitW4 845596 tree_bulk1bpl tree_bulk1bpr)

def tree_bulk1b : BulkTree :=
  (.prune 3199743 3503474 3591 39969 244590 814973 tree_bulk1bp)

def tree_bulk2 : BulkTree :=
  (.splitW4 415288 (.prune 2068076 2497841 189380 400108 1718739 2456684 (.splitU 251920 (.prune 2080627 2497841 189923 353865 1731530 2324395 (.splitW4 347932 (.splitU 207880 (.prune 2085481 2306607 245036 330286 1957757 2252503 (.splitW4 314254 (.leaf 2085481 2201709 276962 327229 2072962 2201709) (.prune 2197580 2306607 246729 292643 1964087 2130564 (.splitU 185860 (.splitW4 331093 (.leaf 2199766 2255018 262533 285522 2023968 2106402) (.leaf 2253028 2306607 247696 269669 1969649 2051238)) (.splitW4 331093 (.leaf 2197580 2253031 267205 291090 2038655 2123453) (.leaf 2250789 2304575 252238 275082 1984508 2068469)))))) (.prune 2080627 2302284 253217 344921 1983480 2293197 (.splitW4 314254 (.leaf 2080627 2197582 286311 340671 2100242 2197582) (.prune 2192465 2302284 255633 305409 1992310 2168903 (.splitU 229900 (.splitW4 331093 (.leaf 2195146 2250791 272130 296988 2053789 2141107) (.leaf 2248296 2302284 257032 280820 1999842 2086325)) (.splitW4 331093 (.leaf 2192465 2248299 277323 303235 2069389 2159380) (.leaf 2245550 2299734 262091 286903 2015664 2104826))))))) (.prune 2296923 2497841 192467 276942 1742534 2076788 (.splitU 207880 (.prune 2302281 2497841 192742 263355 1747787 2028712 (.splitW4 381610 (.prune 2302281 2405064 219151 261137 1857523 2020720 (.splitU 185860 (.splitW4 364771 (.leaf 2304572 2356589 233526 254533 1915910 1996680) (.leaf 2354510 2405064 219987 240072 1862718 1942686)) (.leaf 2302281 2402945 223415 260915 1874501 2018139))) (.prune 2400554 2497841 193945 232341 1752968 1913018 (.splitU 185860 (.leaf 2402943 2497841 194082 227049 1755303 1892368) (.splitW4 398449 (.leaf 2400554 2449961 211167 231162 1825203 1906760) (.leaf 2447523 2495640 198642 217765 1773027 1853808)))))) (.prune 2296923 2493160 200061 276280 1774892 2070591 (.splitW4 381610 (.prune 2296923 2400556 227549 273171 1886378 2059725 (.splitU 229900 (.prune 2299732 2400556 227764 266696 1889525 2036847 (.splitW4 364771 (.leaf 2299732 2352172 242589 265357 1946402 2032073) (.leaf 2349565 2400556 228765 250557 1893434 1978308))) (.prune 2296923 2397898 232353 272843 1905032 2056294 (.splitW4 364771 (.leaf 2296923 2349568 247506 271269 1962405 2050766) (.leaf 2346695 2397898 233534 256291 1909582 1997147))))) (.prune 2394967 2493160 201792 243602 1782168 1952377 (.splitU 229900 (.prune 2397896 2493160 202001 237527 1785224 1929360 (.splitW4 398449 (.leaf 2397896 2447525 215528 236384 1840903 1924991) (.leaf 2444813 2493160 202850 222806 1788782 1872090))) (.prune 2394967 2490399 206302 243281 1800955 1949009 (.splitW4 398449 (.leaf 2394967 2444815 220143 241935 1857157 1943941) (.leaf 2441826 2490399 207306 228169 1805105 1891111))))))))))) (.splitW4 347932 (.prune 2068076 2296925 261580 381827 2001680 2296925 (.splitU 295960 (.prune 2074828 2296925 262196 361539 2010421 2296925 (.splitW4 314254 (.leaf 2074828 2192467 296620 355793 2128947 2192467) (.prune 2186354 2296925 265491 319824 2022166 2210224 (.splitU 273940 (.splitW4 331093 (.leaf 2189534 2245552 282796 309854 2085458 2178298) (.leaf 2242548 2296925 267428 293355 2031981 2124007)) (.prune 2186354 2293855 271183 319349 2042248 2205765 (.splitW4 331093 (.leaf 2186354 2242551 288566 316868 2102014 2197884) (.leaf 2239291 2293855 273060 300198 2048813 2143882))))))) (.prune 2068076 2290523 272039 380449 2038590 2290523 (.splitW4 314254 (.leaf 2068076 2186356 307978 372827 2159112 2186356) (.prune 2179239 2290523 276398 336130 2053716 2254791 (.splitU 317980 (.splitW4 331093 (.leaf 2182923 2239293 294646 324302 2119058 2218157) (.leaf 2235777 2290523 279001 307459 2066164 2164483)) (.splitW4 331093 (.leaf 2179239 2235779 301055 332185 2136608 2235779) (.leaf 2232004 2286928 285270 315167 2084052 2185837)))))))) (.prune 2283067 2487356 207568 309358 1795291 2176693 (.splitU 295960 (.prune 2290521 2487356 208161 291051 1803589 2116274 (.splitW4 381610 (.prune 2290521 2394969 236882 286810 1917051 2101940 (.splitU 273940 (.splitW4 364771 (.leaf 2293853 2346697 252699 277544 1978932 2070157) (.leaf 2343558 2394969 238574 262384 1926272 2016717)) (.splitW4 364771 (.leaf 2290521 2343561 258183 284208 1995995 2090282) (.leaf 2340154 2391768 243903 268859 1943527 2037042)))) (.prune 2388291 2487356 210545 256412 1813344 1995148 (.splitU 273940 (.prune 2391765 2487356 210848 249412 1817219 1969474 (.splitW4 398449 (.leaf 2391765 2441829 225025 247839 1873975 1963645) (.leaf 2438563 2487356 212024 233878 1822011 1910908))) (.prune 2388291 2484032 215652 255949 1834028 1990798 (.splitW4 398449 (.leaf 2388291 2438565 230191 254119 1891378 1984130) (.leaf 2435020 2484032 217021 239957 1839524 1931512))))))) (.prune 2283067 2480424 217119 307986 1833930 2166189 (.splitW4 381610 (.prune 2283067 2388294 247249 302302 1949618 2147677 (.splitU 317980 (.prune 2286926 2388294 247686 293748 1954530 2119398 (.splitW4 364771 (.leaf 2286926 2340157 263975 291286 2013609 2111164) (.leaf 2336482 2388294 249536 275745 1961356 2058159))) (.prune 2283067 2384545 253368 301640 1972066 2142139 (.splitW4 364771 (.leaf 2283067 2336484 270093 298808 2031789 2132835) (.leaf 2332539 2384545 255493 283070 1979785 2080097))))) (.prune 2380520 2480424 220304 271019 1846592 2041675 (.splitU 317980 (.prune 2384543 2480424 220731 262923 1851405 2013023 (.splitW4 398449 (.leaf 2384543 2435023 235658 260803 1909385 2005431) (.leaf 2431199 2480424 222314 246433 1857662 1952958))) (.prune 2380520 2476531 226100 270367 1869361 2036187 (.splitW4 398449 (.leaf 2380520 2431201 241445 267923 1928015 2027594) (.leaf 2427097 2476531 227923 253338 1876450 1975292)))))))))))) (.prune 2472350 2822860 110392 258904 1325112 2012633 (.splitU 251920 (.prune 2487354 2822860 110825 223781 1335694 1879473 (.splitW4 482644 (.prune 2487354 2668691 148682 219326 1539909 1861715 (.splitU 207880 (.prune 2493157 2668691 148932 207574 1544751 1813827 (.splitW4 448966 (.prune 2493157 2585550 170883 205965 1650185 1807147 (.splitU 185860 (.leaf 2495638 2585550 171015 201054 1652437 1786571) (.splitW4 432127 (.leaf 2493157 2540055 186654 204937 1721270 1801276) (.leaf 2537528 2583272 175178 192652 1669902 1749139)))) (.prune 2580702 2668691 149782 181780 1548990 1702875 (.splitU 185860 (.leaf 2583270 2668691 149906 177257 1551150 1682504) (.leaf 2580702 2666340 153175 181579 1565780 1700476))))) (.splitW4 448966 (.prune 2487354 2580704 178151 216426 1679472 1846573 (.splitU 229900 (.prune 2490396 2580704 178351 210767 1682427 1823568 (.splitW4 432127 (.leaf 2490396 2537530 190705 209794 1737043 1819576) (.leaf 2534718 2580704 179070 197321 1685664 1767417))) (.prune 2487354 2577846 182345 216114 1698238 1843271 (.splitW4 432127 (.leaf 2487354 2534721 194998 214965 1753399 1838629) (.leaf 2531622 2577846 183196 202298 1702015 1786473))))) (.prune 2574695 2663689 156450 191422 1578107 1742082 (.splitU 229900 (.leaf 2577844 2663689 156640 186193 1580959 1719245) (.splitW4 465805 (.leaf 2574695 2619835 171882 190144 1650945 1734611) (.leaf 2616632 2660740 161035 178485 1600156 1683034))))))) (.prune 2657487 2822860 112058 170630 1342902 1652114 (.splitU 207880 (.prune 2663687 2822860 112275 160754 1347302 1605557 (.splitW4 516322 (.leaf 2663687 2747678 130486 159598 1449221 1600002) (.prune 2742526 2822860 112866 139267 1350746 1498382 (.splitU 185860 (.prune 2745255 2822860 112974 135526 1352719 1478802 (.splitW4 533161 (.leaf 2745255 2785725 121903 135118 1403621 1476648) (.leaf 2783268 2822860 113263 125833 1354399 1426638))) (.prune 2742526 2820373 115645 139089 1366807 1496137 (.splitW4 533161 (.leaf 2742526 2783270 124793 138595 1418247 1493569) (.leaf 2780501 2820373 115998 129131 1368832 1443354))))))) (.prune 2657487 2817569 117455 170059 1373951 1646372 (.splitW4 516322 (.prune 2657487 2742528 136546 168414 1477936 1638725 (.splitU 229900 (.leaf 2660737 2742528 136725 163622 1480682 1616205) (.leaf 2657487 2739491 140074 168130 1496258 1635587))) (.prune 2736142 2817569 118319 147258 1378850 1536366 (.splitU 229900 (.prune 2739489 2817569 118485 142904 1381475 1514297 (.splitW4 533161 (.leaf 2739489 2780504 127868 142313 1433482 1511273) (.leaf 2777422 2817569 118910 132659 1383879 1460849))) (.prune 2736142 2814449 121505 146991 1396744 1533323 (.splitW4 533161 (.leaf 2736142 2777425 131141 146291 1449354 1529801) (.leaf 2774029 2814449 122012 136436 1399568 1479171))))))))))) (.prune 2472350 2811011 120322 256139 1381745 1994155 (.splitW4 482644 (.prune 2472350 2657489 161678 247583 1593548 1962694 (.splitU 295960 (.prune 2480421 2657489 162223 231494 1601334 1901716 (.splitW4 448966 (.prune 2480421 2574697 186283 228365 1710854 1889565 (.splitU 273940 (.prune 2484030 2574697 186574 221821 1714617 1863830 (.splitW4 432127 (.leaf 2484030 2531624 199547 220474 1770355 1858478) (.leaf 2528238 2574697 187574 207604 1718992 1806337))) (.splitW4 432127 (.leaf 2480421 2528240 204370 226346 1787939 1879157) (.leaf 2524566 2571256 192219 213264 1736611 1827049)))) (.prune 2567519 2657489 163935 202465 1609421 1784988 (.splitU 273940 (.prune 2571254 2657489 164213 196393 1613072 1759356 (.splitW4 465805 (.leaf 2571254 2616634 176084 195244 1667897 1754453) (.leaf 2613135 2657489 165060 183376 1617057 1702817))) (.prune 2567519 2653937 168348 202032 1630045 1780792 (.splitW4 465805 (.leaf 2567519 2613137 180547 200690 1685512 1775167) (.leaf 2609339 2653937 169338 188603 1634631 1723482))))))) (.splitW4 448966 (.prune 2472350 2567521 195384 242035 1744462 1936530 (.splitU 317980 (.prune 2476529 2567521 195796 234430 1749161 1907696 (.splitW4 432127 (.leaf 2476529 2524568 209485 232608 1806175 1900706) (.leaf 2520604 2567521 197148 219307 1754894 1848658))) (.prune 2472350 2563492 200820 241399 1767361 1931105 (.splitW4 432127 (.leaf 2472350 2520606 214908 239292 1825075 1923170) (.leaf 2516350 2563492 202381 225763 1773870 1871206))))) (.prune 2559164 2650082 172342 215156 1643086 1832035 (.splitU 317980 (.prune 2563489 2650082 172735 208070 1647658 1803217 (.splitW4 465805 (.leaf 2563489 2609342 185287 206508 1703808 1796788) (.leaf 2605244 2650082 173886 194194 1652902 1745082))) (.splitW4 465805 (.prune 2559164 2605246 190325 212731 1722819 1819376 (.splitU 328990 (.leaf 2561364 2605246 190567 209290 1725343 1805381) (.leaf 2559164 2603086 193224 212429 1735262 1816646))) (.prune 2600848 2645923 178724 200180 1671904 1767669 (.splitU 328990 (.leaf 2603084 2645923 178960 196864 1674395 1753694) (.splitW4 474224 (.leaf 2600848 2623537 188059 199048 1713017 1761452) (.leaf 2621282 2643729 182230 192983 1687486 1735724)))))))))) (.prune 2641457 2811011 122788 194558 1395409 1751519 (.splitU 295960 (.prune 2650080 2811011 123267 180827 1402611 1691477 (.splitW4 516322 (.prune 2650080 2736145 143370 178544 1508926 1681243 (.splitU 273940 (.leaf 2653935 2736145 143631 172958 1512446 1655885) (.leaf 2650080 2732487 147411 178132 1529280 1677143))) (.prune 2728516 2811011 124476 156470 1409263 1578207 (.splitU 273940 (.leaf 2732485 2811011 124719 151376 1412647 1553283) (.leaf 2728516 2807254 128139 156082 1429205 1574217))))) (.prune 2641457 2803176 129790 193349 1433410 1741464 (.splitW4 516322 (.prune 2641457 2728519 151058 190230 1542349 1728034 (.splitU 317980 (.prune 2645921 2728519 151430 183683 1546786 1699426 (.splitW4 499483 (.leaf 2645921 2689793 162930 182349 1602161 1693526) (.leaf 2685569 2728519 152405 170957 1551570 1642098))) (.prune 2641457 2724236 155704 189644 1564988 1722790 (.splitW4 499483 (.leaf 2641457 2685572 167565 188093 1621116 1716062) (.prune 2681038 2724236 156834 176457 1570437 1664547 (.splitU 328990 (.leaf 2683343 2724236 157058 173401 1572865 1650698) (.leaf 2681038 2721977 159401 176176 1582734 1661899))))))) (.prune 2719637 2803176 131435 167135 1442174 1624409 (.splitU 317980 (.prune 2724234 2803176 131782 161139 1446456 1596193 (.splitW4 533161 (.leaf 2724234 2766300 142300 160005 1501123 1590790) (.prune 2761956 2803176 132603 149482 1450808 1539594 (.splitU 306970 (.leaf 2764167 2803176 132778 146907 1452895 1526762) (.leaf 2761956 2801017 134768 149260 1462212 1537307))))) (.prune 2719637 2798777 135663 166580 1464424 1619277 (.splitW4 533161 (.prune 2719637 2761958 146522 165259 1519867 1613108 (.splitU 328990 (.leaf 2721975 2761958 146738 162335 1522254 1599354) (.leaf 2719637 2759668 148973 164986 1532063 1610493))) (.prune 2757296 2798777 136617 154489 1469391 1561742 (.splitU 328990 (.leaf 2759666 2798777 136826 151697 1471740 1548101) (.leaf 2757296 2796456 138953 154224 1481473 1559159))))))))))))))))

def tree_bulk3a : BulkTree :=
  (.splitW4 415288 (.prune 2055360 2472352 217963 441725 1825998 2472352 (.splitW4 347932 (.prune 2055360 2283070 282142 417601 2060675 2283070 (.splitU 375000 (.prune 2062025 2283070 283044 396987 2070420 2283070 (.splitW4 314254 (.empty 2062025 2179242 320728 387565 0 0) (.prune 2172863 2283070 288708 350279 2089519 2283070 (.splitU 357500 (.prune 2176131 2283070 289187 342283 2094269 2266122 (.splitW4 331093 (.leaf 2176131 2232007 307937 338638 2155901 2232007) (.leaf 2228821 2283070 292013 321482 2103715 2202107))) (.prune 2172863 2279814 294418 349591 2108537 2279814 (.splitW4 331093 (.leaf 2172863 2228823 313581 345542 2170723 2228823) (.leaf 2225473 2279814 297547 328245 2118862 2220035))))))) (.prune 2055360 2276389 292378 415717 2094977 2276389 (.splitW4 314254 (.empty 2055360 2172865 331612 404099 0 0) (.prune 2165840 2276389 299259 366230 2117615 2276389 (.splitU 392500 (.prune 2169432 2276389 299866 357271 2123112 2276389 (.splitW4 331093 (.leaf 2169432 2225476 319467 352781 2185882 2225476) (.leaf 2221960 2276389 303325 335344 2134375 2238484))) (.leaf 2165840 2272795 305542 365346 2138003 2272795))))))) (.prune 2269030 2472352 226358 341766 1858866 2264562 (.splitU 375000 (.prune 2276387 2472352 227244 322868 1868331 2206454 (.splitW4 381610 (.prune 2276387 2380522 259011 315783 1986648 2184106 (.splitU 357500 (.prune 2279811 2380522 259485 308125 1991335 2159590 (.splitW4 364771 (.leaf 2279811 2332542 276684 304972 2051772 2149383) (.leaf 2329213 2380522 261920 289076 2000038 2096890))) (.prune 2276387 2377127 264500 315096 2006187 2178810 (.splitW4 364771 (.leaf 2276387 2329215 282097 311585 2067203 2167618) (.leaf 2325714 2377127 267202 295528 2015715 2115388))))) (.prune 2373554 2472352 231431 283767 1884468 2078957 (.splitU 357500 (.prune 2377125 2472352 231897 276490 1889092 2054035 (.splitW4 398449 (.leaf 2377125 2427099 247697 273763 1948490 2044592) (.leaf 2423635 2472352 233991 259005 1897100 1992459))) (.splitW4 398449 (.leaf 2373554 2423638 252839 280045 1964373 2063313) (.prune 2419995 2468826 238986 265110 1913154 2011367 (.splitU 366250 (.leaf 2421838 2468826 239257 261711 1915631 1999296) (.splitW4 406868 (.leaf 2419995 2444577 250042 263373 1954171 2003723) (.leaf 2442714 2466995 243092 256157 1928517 1977896))))))))) (.prune 2269030 2465118 235904 339873 1895373 2252227 (.splitW4 381610 (.prune 2269030 2373556 269130 331053 2015941 2225353 (.splitU 392500 (.prune 2272793 2373556 269734 322435 2021394 2198644 (.splitW4 364771 (.leaf 2272793 2325716 287753 318533 2083022 2186402) (.leaf 2322043 2373556 272727 302314 2031802 2134463))) (.prune 2269030 2369809 275198 330168 2036964 2219122 (.splitW4 364771 (.leaf 2269030 2322045 293665 325834 2099235 2205745) (.prune 2318198 2369809 278507 309452 2048309 2154127 (.splitU 401250 (.leaf 2320142 2369809 278859 305436 2051230 2141210) (.splitW4 373190 (.leaf 2318198 2344185 291232 307020 2091174 2144561) (.leaf 2342218 2367869 283621 299107 2065679 2118897)))))))) (.prune 2365883 2465118 241039 298275 1914647 2121256 (.splitU 392500 (.prune 2369807 2465118 241634 290049 1920044 2094008 (.splitW4 398449 (.prune 2369807 2419997 258223 286658 1980689 2082635 (.splitU 383750 (.leaf 2371703 2419997 258532 282957 1983382 2070127) (.splitW4 390029 (.leaf 2369807 2395075 270090 284599 2022635 2074070) (.leaf 2393158 2418110 262810 277036 1997040 2048305)))) (.prune 2416175 2465118 244221 271542 1929664 2030898 (.splitU 383750 (.prune 2418107 2465118 244527 267935 1932342 2018292 (.splitW4 406868 (.leaf 2418107 2442717 252816 266448 1962758 2013065) (.leaf 2440809 2465118 245826 259187 1937150 1987281))) (.prune 2416175 2463195 247257 271170 1940875 2028020 (.splitW4 406868 (.leaf 2416175 2440811 255657 269601 1971467 2022549) (.leaf 2438858 2463195 248626 262296 1945902 1996815))))))) (.splitW4 398449 (.prune 2365883 2416177 263861 293623 1997448 2102581 (.splitU 401250 (.prune 2367867 2416177 264211 289696 2000360 2089525 (.splitW4 390029 (.leaf 2367867 2393161 273079 287920 2031357 2083584) (.leaf 2391199 2416177 265760 280315 2005820 2057882))) (.splitW4 390029 (.leaf 2365883 2391202 276139 291327 2040199 2093246) (.leaf 2389196 2414199 268782 283678 2014726 2067606)))) (.prune 2412174 2461226 249708 278323 1946636 2051079 (.splitU 401250 (.prune 2414197 2461226 250054 274492 1949532 2037910 (.splitW4 406868 (.splitU 396875 (.leaf 2415191 2438860 258744 271020 1981748 2025877) (.leaf 2414197 2437868 260232 272642 1986245 2030683)) (.splitU 396875 (.leaf 2437865 2461226 251672 263693 1956234 2000170) (.leaf 2436862 2460225 253139 265292 1960754 2005001)))) (.splitW4 406868 (.prune 2412174 2436864 261549 276156 1989264 2041971 (.splitU 405625 (.splitW4 402658 (.leaf 2413191 2425570 266143 273438 2006331 2032602) (.leaf 2424558 2436864 262527 269752 1993572 2019804)) (.splitW4 402658 (.leaf 2412174 2424560 267699 275080 2010941 2037420) (.leaf 2423536 2435849 264072 271382 1998193 2024633)))) (.prune 2434820 2459211 254437 268760 1963804 2016342 (.splitU 405625 (.leaf 2435846 2459211 254624 266913 1965308 2009874) (.leaf 2434820 2458187 256127 268554 1969892 2014782))))))))))))))) (.prune 2457148 2794055 132178 290081 1437221 2100261 (.splitW4 482644 (.prune 2457148 2641459 178119 276192 1658934 2053006 (.splitU 375000 (.prune 2465115 2641459 178947 259318 1668005 1993583 (.splitW4 448966 (.prune 2465115 2559166 205809 253997 1782829 1974357 (.splitU 357500 (.prune 2468824 2559166 206261 247135 1787370 1949199 (.splitW4 432127 (.prune 2468824 2516353 220785 244780 1845859 1940469 (.splitU 348750 (.leaf 2470610 2516353 221020 241669 1848122 1928857) (.leaf 2468824 2514582 223426 244496 1856249 1938047))) (.leaf 2512762 2559166 208059 231066 1794738 1888597))) (.prune 2465115 2555517 210734 253334 1802921 1969131 (.splitW4 432127 (.prune 2465115 2512764 225625 250700 1862043 1959523 (.splitU 366250 (.prune 2466993 2512764 225892 247398 1864500 1947390 (.splitW4 423707 (.leaf 2466993 2490946 233639 246157 1894351 1942805) (.leaf 2489096 2512764 226975 239238 1868709 1916984))) (.splitW4 423707 (.leaf 2465115 2489099 236267 249066 1902893 1952082) (.leaf 2487203 2510900 229561 242101 1877283 1926293)))) (.leaf 2508987 2555517 212739 236795 1811021 1907760))))) (.prune 2551676 2641459 182016 226293 1681604 1870115 (.splitU 357500 (.prune 2555514 2641459 182449 219874 1686045 1844892 (.splitW4 465805 (.splitU 348750 (.leaf 2557363 2600851 196024 214934 1745947 1825182) (.splitW4 457385 (.leaf 2555514 2578329 205301 216560 1783420 1830409) (.leaf 2576463 2599020 199149 210170 1757849 1804649))) (.splitU 348750 (.splitW4 474224 (.leaf 2599017 2621284 190862 201409 1723917 1769823) (.leaf 2619437 2641459 184978 195297 1698383 1744095)) (.splitW4 474224 (.splitU 353125 (.leaf 2598084 2619439 193231 202515 1733447 1773180) (.leaf 2597139 2618499 194381 203762 1737715 1777715)) (.leaf 2617544 2639599 187182 197736 1706768 1753182))))) (.prune 2551676 2637692 186613 225651 1701731 1864948 (.splitW4 465805 (.prune 2551676 2597141 200312 223377 1760071 1856059 (.splitU 366250 (.splitW4 457385 (.leaf 2553619 2576465 207696 219211 1791923 1839634) (.leaf 2574552 2597141 201500 212773 1766364 1813885)) (.splitW4 457385 (.leaf 2551676 2574554 210152 221933 1800561 1849014) (.leaf 2572593 2595215 203912 215447 1775016 1823281)))) (.prune 2593238 2637692 188331 210431 1709181 1804406 (.splitU 366250 (.splitW4 474224 (.leaf 2595213 2617546 195417 206450 1740822 1788148) (.leaf 2615602 2637692 189444 200242 1715291 1762429)) (.splitW4 474224 (.splitU 370625 (.leaf 2594231 2615604 197921 207607 1750728 1791563) (.leaf 2593238 2614615 199132 208923 1755138 1796256)) (.leaf 2613612 2635735 191765 202817 1723953 1771837)))))))))) (.prune 2457148 2633730 186629 274360 1696302 2040676 (.splitW4 448966 (.prune 2457148 2551678 214843 267675 1813593 2017379 (.splitU 392500 (.prune 2461224 2551678 215422 259885 1818916 1989778 (.splitW4 432127 (.prune 2461224 2508990 230702 256943 1878701 1979223 (.splitU 383750 (.prune 2463193 2508990 231005 253435 1881366 1966541 (.splitW4 423707 (.leaf 2463193 2487205 238959 252051 1911560 1961509) (.leaf 2485262 2508990 232211 245040 1885984 1935755))) (.prune 2461224 2507033 233655 256575 1889982 1976354 (.splitW4 423707 (.leaf 2461224 2485265 241718 255114 1920358 1971085) (.leaf 2483276 2507033 234928 248057 1894819 1945373))))) (.prune 2505027 2551678 217652 242842 1827794 1927589 (.splitU 383750 (.leaf 2507030 2551678 217949 239437 1830434 1914852) (.splitW4 440546 (.leaf 2505027 2528503 228256 241120 1869291 1919663) (.prune 2526480 2549688 221699 234303 1843769 1893963 (.splitU 388125 (.leaf 2527496 2549688 221859 232661 1845139 1887706) (.leaf 2526480 2548675 223205 234125 1849670 1892533)))))))) (.splitW4 432127 (.prune 2457148 2505029 236029 263531 1895846 1999596 (.splitU 401250 (.splitW4 423707 (.leaf 2459209 2483278 244546 258259 1929287 1980822) (.prune 2481243 2505029 237713 251155 1903787 1955150 (.splitU 396875 (.leaf 2482265 2505029 237887 249410 1905227 1948777) (.leaf 2481243 2504009 239311 250963 1909790 1953655)))) (.splitW4 423707 (.prune 2457148 2481245 247445 261487 1938351 1990714 (.splitU 405625 (.leaf 2458185 2481245 247631 259663 1939851 1984218) (.leaf 2457148 2480212 249113 261281 1944462 1989152))) (.prune 2479164 2502978 240569 254335 1912894 1965085 (.splitU 405625 (.leaf 2480210 2502978 240753 252537 1914388 1958573) (.leaf 2479164 2501936 242214 254131 1919024 1963530)))))) (.prune 2500879 2547650 222812 249229 1845072 1948115 (.splitU 401250 (.prune 2502976 2547650 223149 245605 1847937 1934787 (.splitW4 440546 (.splitU 396875 (.leaf 2504007 2526482 231170 242450 1879730 1923088) (.leaf 2502976 2525454 232572 243979 1884311 1927984)) (.leaf 2524412 2547650 224396 237304 1852803 1903808))) (.leaf 2500879 2545564 225847 248817 1856886 1945012)))))) (.prune 2543429 2633730 190426 239085 1712658 1913529 (.splitU 392500 (.prune 2547647 2633730 190983 231767 1717887 1885759 (.splitW4 465805 (.splitU 383750 (.prune 2549685 2593240 205347 225925 1779542 1863213 (.splitW4 457385 (.leaf 2549685 2572595 212672 224729 1809339 1858555) (.leaf 2570586 2593240 206386 218194 1783806 1832839))) (.prune 2547647 2591217 207828 228865 1788272 1873140 (.splitW4 457385 (.leaf 2547647 2570588 215256 227601 1818253 1868258) (.leaf 2568532 2591217 208925 221017 1792739 1842564)))) (.prune 2589144 2633730 192899 216068 1726069 1824376 (.splitU 383750 (.leaf 2591215 2633730 193185 212882 1728668 1811600) (.leaf 2589144 2631676 195577 215718 1737428 1821556))))) (.prune 2543429 2629572 195573 238248 1734534 1907363 (.splitW4 465805 (.prune 2543429 2589146 210041 235402 1794292 1896618 (.splitU 401250 (.leaf 2545562 2589146 210372 231888 1797137 1883244) (.leaf 2543429 2587027 212982 234996 1806144 1893529))) (.leaf 2584857 2629572 197706 222034 1743502 1845086))))))))) (.prune 2625215 2794055 136568 219089 1460103 1841777 (.splitU 375000 (.prune 2633727 2794055 137308 204463 1468666 1782508 (.splitW4 516322 (.prune 2633727 2719640 159946 200512 1580691 1766076 (.splitU 357500 (.prune 2637689 2719640 160357 194559 1585020 1740958 (.splitW4 499483 (.splitU 348750 (.leaf 2639597 2681040 172829 190117 1644147 1721924) (.leaf 2637689 2679153 174902 192556 1652358 1731187)) (.prune 2677214 2719640 161666 180984 1591218 1681971 (.splitU 348750 (.leaf 2679151 2719640 161875 178391 1593357 1670417) (.leaf 2677214 2717725 163860 180728 1601543 1679651))))) (.prune 2633727 2715761 164193 199897 1600696 1760986 (.splitW4 499483 (.splitU 366250 (.leaf 2635733 2677217 177029 195063 1660702 1740616) (.leaf 2633727 2675231 179211 197642 1669180 1750221)) (.leaf 2673193 2715761 165659 185899 1607534 1701183))))) (.prune 2711679 2794055 139515 176543 1480020 1662125 (.splitU 357500 (.prune 2715759 2794055 139899 171071 1484214 1637277 (.splitW4 533161 (.leaf 2715759 2757298 151133 169586 1540517 1630456) (.leaf 2753364 2794055 141006 158613 1489872 1578974))) (.leaf 2711679 2790070 143397 175960 1499751 1657132))))) (.splitW4 516322 (.prune 2625215 2711682 167698 212376 1611762 1809560 (.splitU 392500 (.prune 2629570 2711682 168228 205559 1616877 1781804 (.splitW4 499483 (.leaf 2629570 2673195 181173 203366 1675233 1772762) (.leaf 2668973 2711682 169865 191106 1624394 1721133))) (.leaf 2625215 2707401 172471 211571 1633568 1803459))) (.prune 2702916 2785879 146583 187447 1510825 1705356 (.splitU 392500 (.leaf 2707399 2785879 147081 181155 1515807 1677806) (.leaf 2702916 2781481 150963 186681 1532401 1699343)))))))))

def tree_bulk3b1rp : BulkTree :=
  (.splitU 445000 (.prune 2260563 2456392 245536 359106 1924482 2301828 (.splitW4 381394 (.prune 2260563 2365282 280343 348178 2047287 2269762 (.splitU 427500 (.prune 2264669 2365282 281107 338445 2053597 2240642 (.splitW4 364591 (.prune 2264669 2317682 300019 333646 2116420 2226083 (.splitU 418750 (.leaf 2266657 2317682 300417 329304 2119574 2212794) (.splitW4 356189 (.leaf 2264669 2291365 313635 330787 2160127 2215444) (.prune 2289353 2315694 305707 322541 2134827 2189989 (.splitU 423125 (.leaf 2290364 2315694 305921 320447 2136458 2183459) (.leaf 2289353 2314684 307616 322304 2140957 2188297)))))) (.prune 2313661 2365282 284756 317130 2065919 2174924 (.splitU 418750 (.prune 2315692 2365282 285152 312871 2069065 2161456 (.splitW4 372992 (.leaf 2315692 2341659 294625 310762 2100603 2154744) (.splitU 414375 (.leaf 2340658 2365282 287192 300829 2076807 2122738) (.leaf 2339649 2364274 288813 302601 2081330 2127588)))) (.prune 2313661 2363254 288307 316648 2077816 2171541 (.splitW4 372992 (.splitU 423125 (.leaf 2314682 2339651 298124 312354 2111170 2157961) (.prune 2313661 2338631 299802 314191 2115713 2162842 (.splitW4 368791 (.leaf 2313661 2326701 304742 313087 2131720 2159346) (.leaf 2325673 2338631 300833 309101 2119068 2146657)))) (.splitU 423125 (.leaf 2338628 2363254 290454 304396 2085885 2132477) (.splitW4 377193 (.leaf 2337597 2350471 296955 305146 2106413 2133965) (.leaf 2349432 2362223 293109 301223 2093761 2121273))))))))) (.prune 2260563 2361181 287064 347042 2069903 2262461 (.splitW4 364591 (.prune 2260563 2313663 306482 341722 2133444 2246604 (.splitU 436250 (.prune 2262637 2313663 306929 337119 2136835 2232754 (.splitW4 356189 (.splitU 431875 (.leaf 2263658 2289356 317292 332449 2170691 2218577) (.leaf 2262637 2288334 319043 334370 2175198 2223433)) (.prune 2287300 2313663 309104 326338 2143793 2199831 (.splitU 431875 (.splitW4 360390 (.leaf 2288332 2301556 314407 323012 2161603 2189532) (.leaf 2300527 2313663 310424 318949 2148971 2176860)) (.splitW4 360390 (.leaf 2287300 2300529 316178 324885 2166211 2194361) (.splitU 434062 (.leaf 2300010 2312631 312305 319755 2154464 2178410) (.leaf 2299489 2312111 313195 320689 2156797 2180835))))))) (.splitW4 356189 (.prune 2260563 2287302 320573 338550 2177979 2235066 (.splitU 440625 (.prune 2261605 2287302 320814 336315 2179735 2228323 (.splitW4 351988 (.leaf 2261605 2275018 326067 335042 2196017 2224468) (.leaf 2273978 2287302 322002 330895 2183433 2211845))) (.prune 2260563 2286259 322607 338283 2184305 2233243 (.splitW4 351988 (.leaf 2260563 2273980 327897 336978 2200636 2229309) (.leaf 2272930 2286259 323823 332823 2188074 2216715))))) (.prune 2285203 2311588 312580 330230 2152874 2209813 (.splitU 440625 (.splitW4 360390 (.leaf 2286257 2299492 317970 326781 2170848 2199223) (.prune 2298441 2311588 313970 322700 2158263 2186600 (.splitU 438437 (.leaf 2298967 2311588 314092 321627 2159143 2183264) (.leaf 2298441 2311063 314993 322572 2161491 2185705)))) (.splitW4 360390 (.leaf 2285203 2298443 319783 328700 2175516 2204118) (.prune 2297381 2310534 315774 324610 2162955 2191520 (.splitU 442812 (.leaf 2297913 2310534 315900 323522 2163851 2188153) (.leaf 2297381 2310003 316812 324478 2166216 2190609))))))))) (.prune 2309467 2361181 291089 325044 2083290 2195832 (.splitU 436250 (.prune 2311586 2361181 291535 320523 2086679 2181782 (.splitW4 372992 (.splitU 431875 (.prune 2312629 2337599 301500 316051 2120287 2167758 (.splitW4 368791 (.leaf 2312629 2325675 306475 314919 2136343 2164188) (.splitU 429687 (.leaf 2325155 2337599 302671 309890 2124557 2148229) (.leaf 2324635 2337079 303542 310802 2126897 2150657)))) (.splitW4 368791 (.prune 2311586 2324637 308229 316774 2140998 2169065 (.splitU 434062 (.leaf 2312109 2324637 308347 315720 2141859 2165748) (.splitW4 366691 (.leaf 2311586 2318124 311774 316070 2152292 2166363) (.leaf 2317597 2324115 309792 314068 2145987 2160049)))) (.prune 2323587 2336556 304301 312768 2128387 2156419 (.splitU 434062 (.leaf 2324113 2336556 304419 311720 2129249 2153095) (.leaf 2323587 2336031 305301 312644 2131607 2155541))))) (.splitU 431875 (.splitW4 377193 (.prune 2336554 2349434 298670 306958 2111080 2138849 (.splitU 429687 (.leaf 2337077 2349434 298785 305930 2111928 2135547) (.leaf 2336554 2348912 299651 306838 2114278 2137988))) (.leaf 2348384 2361181 294815 303026 2098449 2126181)) (.splitW4 377193 (.prune 2335500 2348386 300405 308794 2115777 2143773 (.splitU 434062 (.leaf 2336028 2348386 300523 307751 2116639 2140436) (.leaf 2335500 2347858 301400 308670 2119007 2142894))) (.leaf 2347325 2360128 296541 304851 2103168 2131123))))) (.prune 2309467 2359063 294837 324499 2095652 2192177 (.splitW4 372992 (.splitU 440625 (.prune 2310532 2335502 304956 319842 2129526 2177699 (.splitW4 368791 (.splitU 438437 (.splitW4 366691 (.leaf 2311060 2317600 312675 316997 2154660 2168788) (.leaf 2317071 2323589 310691 314993 2148362 2162480)) (.splitW4 366691 (.leaf 2310532 2317073 313581 317930 2157034 2171222) (.leaf 2316541 2323061 311595 315923 2150743 2164919))) (.splitU 438437 (.leaf 2323059 2335502 306188 313573 2133972 2157996) (.leaf 2322527 2334972 307080 314509 2136345 2160462)))) (.prune 2309467 2334437 306715 321774 2134190 2182725 (.splitW4 368791 (.splitU 442812 (.leaf 2310001 2322530 311924 319469 2151292 2175541) (.leaf 2309467 2321996 312832 320420 2153671 2178009)) (.leaf 2321457 2334437 307853 316528 2137833 2166326)))) (.splitU 440625 (.prune 2334435 2359063 297213 311804 2104408 2152390 (.splitW4 377193 (.leaf 2334435 2347327 302161 310652 2120506 2148729) (.leaf 2346254 2359063 298287 306699 2107916 2136101))) (.leaf 2333359 2357988 298954 313715 2109118 2157460)))))))))) (.prune 2356899 2456392 251783 314683 1947268 2167201 (.splitU 427500 (.prune 2361179 2456392 252537 305347 1953537 2137377 (.splitW4 398197 (.prune 2361179 2411493 269992 301154 2015445 2123795 (.splitU 418750 (.splitW4 389795 (.prune 2363252 2388555 279485 295015 2049886 2103694 (.splitU 414375 (.leaf 2364271 2388555 279686 293042 2051455 2097178) (.leaf 2363252 2387536 281288 294793 2056014 2102065))) (.prune 2386504 2411493 272100 287337 2024529 2078182 (.splitU 414375 (.leaf 2387534 2411493 272301 285385 2026099 2071628) (.leaf 2386504 2410464 273884 287115 2030693 2076551)))) (.splitW4 389795 (.prune 2361179 2386506 282696 298599 2058975 2113647 (.splitU 423125 (.leaf 2362221 2386506 282909 296567 2060604 2106992) (.splitW4 385594 (.leaf 2361179 2373886 289296 297332 2081113 2108581) (.leaf 2372836 2385465 285512 293474 2068460 2095892)))) (.prune 2384411 2409425 275273 290878 2033690 2088207 (.splitU 423125 (.leaf 2385463 2409425 275486 288868 2035319 2081515) (.leaf 2384411 2408374 277107 290643 2039975 2086516)))))) (.prune 2407309 2456392 255708 285695 1964972 2072670 (.splitU 418750 (.splitW4 406598 (.prune 2409422 2434100 264840 279783 1999186 2052663 (.splitU 414375 (.splitW4 402397 (.leaf 2410462 2422835 269502 276963 2016378 2043029) (.leaf 2421800 2434100 265870 273261 2003671 2030287)) (.splitW4 402397 (.leaf 2409422 2421802 271097 278648 2021053 2047919) (.leaf 2420755 2433062 267455 274935 2008362 2035193)))) (.prune 2432010 2456392 257697 272354 1973833 2027149 (.splitU 414375 (.leaf 2433060 2456392 257896 270449 1975397 2020538) (.leaf 2432010 2455345 259438 272135 1980052 2025527)))) (.splitW4 406598 (.prune 2407309 2432013 267972 283280 2008407 2062758 (.splitU 423125 (.prune 2408371 2432013 268184 281293 2010034 2056033 (.splitW4 402397 (.leaf 2408371 2420758 272711 280354 2025760 2052845) (.leaf 2419699 2432013 269059 276630 2013086 2040135))) (.leaf 2407309 2430952 269785 283045 2014724 2061065))) (.prune 2429877 2454286 260788 275806 1983115 2037308 (.splitU 423125 (.leaf 2430950 2454286 260999 273842 1984739 2030551) (.leaf 2429877 2453215 262580 275572 1989463 2035617)))))))) (.splitW4 398197 (.prune 2356899 2407311 276182 308892 2033117 2145042 (.splitU 436250 (.prune 2359061 2407311 276626 304461 2036501 2130816 (.splitW4 389795 (.splitU 431875 (.prune 2360126 2384413 286211 300183 2069881 2116956 (.splitW4 385594 (.leaf 2360126 2372839 290992 299125 2085821 2113509) (.leaf 2371778 2384413 287198 295256 2073185 2100839))) (.splitW4 385594 (.leaf 2359061 2371780 292708 300940 2090559 2118472) (.leaf 2370708 2383349 288904 297061 2077943 2105823))) (.splitU 431875 (.leaf 2383347 2407311 278749 292440 2044670 2091551) (.leaf 2382272 2406238 280411 294262 2049396 2096631)))) (.prune 2356899 2405152 279858 308349 2045642 2141384 (.splitW4 389795 (.splitU 440625 (.leaf 2357985 2382274 289594 303892 2079290 2127070) (.leaf 2356899 2381188 291317 305783 2084045 2132187)) (.leaf 2380088 2405152 281853 298241 2052397 2108730))))) (.prune 2402945 2452133 261745 293245 1982907 2094213 (.splitU 436250 (.prune 2405150 2452133 262185 288911 1986283 2079833 (.splitW4 406598 (.prune 2405150 2429880 271182 286869 2017764 2073012 (.splitU 431875 (.leaf 2406235 2429880 271407 284821 2019453 2066141) (.leaf 2405150 2428796 273049 286620 2024216 2071254))) (.leaf 2427698 2452133 263956 279349 1992531 2047628))) (.prune 2402945 2449934 265341 292705 1995568 2090551 (.splitW4 406598 (.leaf 2402945 2427700 274472 290553 2027255 2083426) (.leaf 2425472 2449934 267204 282988 2002087 2058116)))))))))) (.splitW4 381394 (.prune 2251834 2356901 292326 367154 2079321 2316797 (.splitU 462500 (.prune 2256285 2356901 293285 356116 2086589 2284993 (.splitW4 364591 (.prune 2256285 2309469 313240 350222 2150884 2267744 (.splitU 453750 (.splitW4 356189 (.prune 2258446 2285206 324164 342577 2187078 2245085 (.splitU 449375 (.prune 2259510 2285206 324420 340276 2188901 2238202 (.splitW4 351988 (.leaf 2259510 2272932 329748 338939 2205282 2234188) (.leaf 2271871 2285206 325667 334775 2192750 2221620))) (.prune 2258446 2284141 326254 342294 2193525 2243195 (.splitW4 351988 (.leaf 2258446 2271873 331621 340922 2209959 2239094) (.leaf 2270801 2284141 327531 336750 2197451 2226555))))) (.prune 2283063 2309469 316138 334221 2162072 2219940 (.splitU 449375 (.splitW4 360390 (.leaf 2284139 2297384 321618 330644 2180216 2209052) (.prune 2296311 2309469 317601 326544 2167681 2196477 (.splitU 447187 (.leaf 2296848 2309469 317730 325440 2168592 2193074) (.leaf 2296311 2308933 318652 326408 2170970 2195548)))) (.splitW4 360390 (.leaf 2283063 2296314 323474 332610 2184944 2214014) (.leaf 2295229 2308393 319448 328502 2172434 2201469))))) (.splitW4 356189 (.prune 2256285 2283065 327838 346704 2196290 2255243 (.splitU 458125 (.leaf 2257371 2283065 328109 344336 2198178 2248220) (.leaf 2256285 2281979 329986 346404 2202861 2253283))) (.prune 2280879 2307306 319780 338312 2171390 2230211 (.splitU 458125 (.prune 2281976 2307306 320052 335962 2173283 2223129 (.splitW4 360390 (.leaf 2281976 2295232 325352 334601 2189703 2219012) (.leaf 2294137 2307306 321318 330484 2177220 2206495))) (.leaf 2280879 2306208 321913 338012 2178020 2228247)))))) (.prune 2305097 2356901 297718 333382 2101105 2217393 (.splitU 453750 (.splitW4 372992 (.prune 2307304 2333361 308239 325993 2137064 2194779 (.splitU 449375 (.splitW4 368791 (.leaf 2308391 2321459 313616 322477 2155146 2183904) (.leaf 2320375 2333361 309662 318443 2142608 2171331)) (.leaf 2307304 2332274 310296 325709 2143615 2192882))) (.prune 2331173 2356901 300461 317894 2112039 2169612 (.splitU 449375 (.leaf 2332272 2356901 300717 315651 2113864 2162570) (.leaf 2331173 2355803 302500 317611 2118638 2167715)))) (.splitW4 372992 (.prune 2305097 2331176 311847 330047 2146481 2205160 (.splitU 458125 (.leaf 2306206 2331176 312119 327715 2148375 2198018) (.leaf 2305097 2330067 313963 329746 2153164 2203190))) (.leaf 2328943 2354693 304034 321909 2121553 2180096)))))) (.splitW4 364591 (.prune 2251834 2305099 320306 359172 2168740 2289522 (.splitU 471250 (.splitW4 356189 (.prune 2254081 2280881 331598 350936 2205618 2265549 (.splitU 466875 (.leaf 2255189 2280881 331885 348498 2207575 2258381) (.leaf 2254081 2279772 333806 350617 2212317 2263512))) (.prune 2278651 2305099 323509 342508 2180830 2240631 (.splitU 466875 (.leaf 2279770 2305099 323796 340087 2182789 2233400) (.leaf 2278651 2303978 325701 342189 2187587 2238592)))) (.splitW4 356189 (.leaf 2251834 2278653 335446 355274 2215062 2275996) (.prune 2276379 2302847 327325 346811 2190386 2251202 (.splitU 475625 (.leaf 2277520 2302847 327629 344317 2192416 2243819) (.leaf 2276379 2301705 329581 346472 2197281 2249084)))))) (.prune 2300549 2352441 304658 342173 2119369 2239633 (.splitU 471250 (.splitW4 372992 (.leaf 2302845 2328946 315543 334204 2156028 2215687) (.leaf 2326668 2352441 307693 326027 2131193 2190731)) (.prune 2300549 2350143 308845 341479 2132734 2235377 (.splitW4 372992 (.prune 2300549 2326671 319326 338470 2165694 2226375 (.splitU 475625 (.leaf 2301702 2326671 319630 335995 2167726 2218932) (.leaf 2300549 2325516 321565 338131 2172645 2224253))) (.prune 2324348 2350143 311442 330253 2140967 2201526 (.splitU 475625 (.splitW4 377193 (.leaf 2325514 2338451 317004 326389 2159534 2189703) (.leaf 2337288 2350143 313055 322357 2147133 2177270)) (.splitW4 377193 (.leaf 2324348 2337291 318963 328470 2164564 2194992) (.leaf 2336117 2348977 315005 324429 2152190 2182588))))))))))) (.prune 2347797 2447688 263255 332876 1980559 2215854 (.splitU 462500 (.prune 2352438 2447688 264207 322232 1987819 2183143 (.splitW4 398197 (.prune 2352438 2402947 282670 317055 2051266 2166981 (.splitU 453750 (.prune 2354691 2402947 283168 312341 2054907 2152119 (.splitW4 389795 (.leaf 2354691 2380091 292805 309919 2087005 2144427) (.leaf 2377859 2402947 285265 302069 2061949 2119233))) (.prune 2352438 2400697 286558 316441 2064298 2163025 (.splitW4 389795 (.leaf 2352438 2377861 296340 313892 2096607 2155005) (.leaf 2375584 2400697 288762 305998 2071637 2129897))))) (.prune 2398398 2447688 268079 301220 2001345 2116483 (.splitU 453750 (.prune 2400694 2447688 268574 296603 2004983 2101446 (.splitW4 406598 (.leaf 2400694 2425475 277843 294337 2036879 2094011) (.leaf 2423201 2447688 270534 286724 2011783 2068769))) (.prune 2398398 2445395 271887 300608 2014531 2112518 (.splitW4 406598 (.leaf 2398398 2423203 281300 298221 2046648 2104759) (.leaf 2420883 2445395 273948 290562 2021622 2079596))))))) (.prune 2347797 2443056 270452 331420 2005611 2207236 (.splitW4 398197 (.prune 2347797 2398400 289469 325672 2069892 2189639 (.splitU 471250 (.prune 2350140 2398400 290029 320652 2073812 2174106 (.splitW4 389795 (.splitU 466875 (.leaf 2351295 2375587 300250 315607 2108310 2158339) (.splitW4 385594 (.leaf 2350140 2362906 307220 316320 2129685 2159527) (.leaf 2361743 2374432 303339 312359 2117246 2147059))) (.splitU 466875 (.splitW4 393996 (.leaf 2374430 2387035 297613 306437 2099741 2129265) (.leaf 2385872 2398400 293799 302544 2087264 2116756)) (.splitW4 393996 (.leaf 2373264 2385875 299486 308425 2104798 2134576) (.leaf 2384701 2397234 295662 304521 2092343 2122089))))) (.prune 2347797 2396057 293585 324977 2083457 2185360 (.splitW4 389795 (.splitU 475625 (.splitW4 385594 (.leaf 2348974 2361746 309137 318355 2134732 2164831) (.leaf 2360572 2373266 305246 314383 2122317 2152386)) (.splitW4 385594 (.splitU 477812 (.leaf 2348387 2360574 311236 319217 2140853 2166443) (.leaf 2347797 2359984 312217 320249 2143415 2169111)) (.leaf 2359389 2372088 307176 316434 2127421 2157753))) (.splitU 475625 (.leaf 2372086 2396057 296322 311761 2093461 2144115) (.leaf 2370897 2394868 298202 313836 2098533 2149596)))))) (.prune 2393666 2443056 274724 309647 2020289 2139505 (.splitU 471250 (.prune 2396055 2443056 275282 304725 2024213 2123777 (.splitW4 406598 (.prune 2396055 2420885 284842 302210 2056549 2115678 (.splitU 466875 (.leaf 2397232 2420885 285128 299894 2058517 2108182) (.leaf 2396055 2419708 286942 301892 2063561 2113623))) (.leaf 2418518 2443056 277449 294505 2031603 2090600))) (.prune 2393666 2440669 278761 308955 2034030 2135215 (.splitW4 406598 (.leaf 2393666 2418520 288475 306308 2066598 2126773) (.leaf 2416106 2440669 281040 298556 2041733 2101780)))))))))))

def tree_bulk3b1r : BulkTree :=
  (.prune 2251834 2456392 244131 383906 1911899 2372277 tree_bulk3b1rp)

def tree_bulk3b1 : BulkTree :=
  (.splitW4 347788 (.prune 2040168 2268604 301155 463096 2108098 2268604 (.splitU 445000 (.prune 2048077 2268604 302562 436559 2120825 2268604 (.splitW4 314182 (.empty 2048077 2165614 343446 422319 0 0) (.prune 2157938 2268604 310843 383964 2147363 2268604 (.splitU 427500 (.splitW4 330985 (.empty 2161857 2217952 332127 368403 0 0) (.prune 2214104 2268604 315802 350726 2166971 2268604 (.splitU 418750 (.leaf 2216047 2268604 316199 346310 2170124 2264214) (.leaf 2214104 2266659 319477 350244 2178510 2266659)))) (.splitW4 330985 (.empty 2157938 2214106 338809 376763 0 0) (.splitU 436250 (.splitW4 339386 (.leaf 2212118 2239591 333382 351605 2219425 2239591) (.leaf 2237580 2264671 325155 343044 2194204 2250559)) (.splitW4 339386 (.leaf 2210090 2237582 336950 355602 2228195 2237582) (.leaf 2235528 2262640 328695 347008 2203084 2260330)))))))) (.prune 2040168 2260565 313312 459954 2146867 2260565 (.splitW4 314182 (.empty 2040168 2157940 356112 442496 0 0) (.prune 2149605 2260565 323231 403606 2177797 2260565 (.splitU 462500 (.splitW4 330985 (.empty 2153854 2210092 345780 385539 0 0) (.prune 2205908 2260565 329253 367598 2200622 2260565 (.splitU 453750 (.splitW4 339386 (.empty 2208020 2235531 340600 359695 0 0) (.leaf 2233435 2260565 332316 351069 2212075 2260565)) (.splitW4 339386 (.empty 2205908 2233437 344332 363889 0 0) (.leaf 2231298 2258448 336020 355230 2221175 2258448))))) (.splitW4 330985 (.empty 2149605 2205910 353053 394760 0 0) (.prune 2201555 2256288 336432 376692 2218032 2256288 (.splitU 471250 (.leaf 2203753 2256288 336991 371438 2221928 2256288) (.leaf 2201555 2254084 340731 376003 2230914 2254084)))))))))) tree_bulk3b1r)

def tree_bulk3b2 : BulkTree :=
  (.splitW4 482500 (.prune 2438233 2624876 193760 314325 1714103 2166067 (.splitU 445000 (.prune 2447685 2624876 195094 291720 1726373 2092796 (.splitW4 448750 (.prune 2447685 2542893 224901 283310 1846647 2064630 (.splitU 427500 (.prune 2452131 2542893 225638 274420 1852858 2034288 (.splitW4 431875 (.prune 2452131 2500235 241818 270747 1914225 2021573 (.splitU 418750 (.prune 2454283 2500235 242204 266775 1917340 2007706 (.splitW4 423437 (.splitU 414375 (.leaf 2455342 2478465 250834 263172 1949910 1995016) (.leaf 2454283 2477408 252355 264834 1954592 2000030)) (.leaf 2476337 2500235 243699 257834 1922886 1976020))) (.prune 2452131 2498091 245128 270274 1926474 2018196 (.splitW4 423437 (.leaf 2452131 2476340 253685 268458 1957687 2011870) (.leaf 2474165 2498091 246703 261191 1932269 1986289))))) (.prune 2495898 2542893 228396 256202 1863498 1970165 (.splitU 418750 (.leaf 2498089 2542893 228777 252338 1866600 1956211) (.leaf 2495898 2540712 231615 255734 1875823 1966793))))) (.prune 2447685 2538483 231038 282194 1870225 2057280 (.splitW4 431875 (.prune 2447685 2495900 247690 278102 1932378 2043378 (.splitU 436250 (.leaf 2449931 2495900 248126 273870 1935746 2028866) (.leaf 2447685 2493662 251198 277566 1945149 2039717))) (.prune 2491373 2538483 234095 263347 1881832 1992175 (.splitU 436250 (.leaf 2493659 2538483 234525 259226 1885185 1977561) (.leaf 2491373 2536207 237509 262817 1894686 1988519))))))) (.prune 2533879 2624876 199774 253705 1745935 1961162 (.splitU 427500 (.prune 2538481 2624876 200486 245316 1752063 1930517 (.splitW4 465625 (.leaf 2538481 2584422 215415 242124 1812728 1918691) (.leaf 2579939 2624876 202866 228501 1761906 1867143))) (.prune 2533879 2620325 205551 252618 1769718 1953832 (.splitW4 465625 (.leaf 2533879 2579941 220933 249051 1831198 1940867) (.leaf 2575262 2620325 208195 235202 1780472 1889439))))))) (.splitW4 448750 (.prune 2438233 2533882 235767 300625 1880849 2114554 (.splitU 462500 (.prune 2443054 2533882 236701 290437 1888075 2081132 (.splitW4 431875 (.prune 2443054 2491376 253856 285878 1951055 2065938 (.splitU 453750 (.leaf 2445393 2491376 254347 281365 1954689 2050750) (.leaf 2443054 2489042 257576 285270 1964371 2061967))) (.leaf 2486659 2533882 240086 270911 1900713 2014978))) (.prune 2438233 2529087 242641 299183 1906414 2105874 (.splitW4 431875 (.prune 2438233 2486661 260334 294106 1970272 2089290 (.splitU 471250 (.leaf 2440667 2486661 260887 289287 1974193 2073382) (.splitW4 423437 (.leaf 2438233 2462601 273673 290925 2016690 2076777) (.leaf 2460143 2484232 266423 283362 1991638 2051590)))) (.leaf 2481753 2529087 246386 278924 1920160 2038607))))) (.prune 2524094 2615575 209968 270041 1780736 2011964 (.splitU 462500 (.leaf 2529084 2615575 210873 260376 1787895 1978062) (.prune 2524094 2610625 216469 268628 1806618 2003255 (.splitW4 465625 (.leaf 2524094 2570391 232852 264179 1869874 1987723) (.leaf 2565317 2610625 219725 249861 1819410 1936625)))))))) (.prune 2605472 2776875 149777 239631 1565653 1909390 (.splitU 445000 (.prune 2615573 2776875 150984 232296 1571723 1881683 (.splitW4 516250 (.prune 2615573 2702756 176297 225933 1644952 1857223 (.splitU 427500 (.leaf 2620323 2702756 176977 218084 1650976 1826480) (.leaf 2615573 2698070 181678 224883 1668749 1849933))) (.leaf 2693176 2776875 154407 195064 1571723 1732388))) (.prune 2605472 2767035 158869 239631 1693287 1902624 (.splitW4 516250 (.prune 2605472 2693178 185760 239631 1693287 1902624 (.splitU 462500 (.leaf 2610623 2693178 186629 232123 1696635 1874357) (.leaf 2605472 2688082 191844 239631 1756545 1899024))) (.leaf 2682776 2767035 163096 195064 1693287 1726249))))))

def tree_bulk4a1r : BulkTree :=
  (.splitU 524000 (.prune 2239867 2438236 266121 413187 1980007 2433488 (.splitW4 381394 (.prune 2239867 2347799 304745 395292 2108384 2347799 (.splitU 502000 (.prune 2245990 2347799 306255 378963 2118967 2341051 (.splitW4 364591 (.prune 2245990 2300551 327374 371521 2184852 2300551 (.splitU 491000 (.splitW4 356189 (.leaf 2248946 2276381 339219 361070 2223541 2276381) (.prune 2273460 2300551 331067 352564 2198982 2265837 (.splitU 485500 (.prune 2274928 2300551 331472 349311 2201632 2256315 (.splitW4 360390 (.leaf 2274928 2288512 337021 347721 2218389 2251639) (.leaf 2287051 2300551 332937 343549 2206074 2239304))) (.prune 2273460 2299085 333985 352106 2207817 2263057 (.splitW4 360390 (.leaf 2273460 2287054 339589 350467 2224647 2258265) (.leaf 2285576 2299085 335495 346284 2212370 2245969)))))) (.prune 2245990 2297601 333019 370511 2201999 2297601 (.splitW4 356189 (.leaf 2245990 2273462 344289 366875 2235679 2273462) (.prune 2270471 2297601 336099 358326 2211276 2279637 (.splitU 496500 (.leaf 2271974 2297601 336535 354947 2214049 2269863) (.leaf 2270471 2296100 339123 357833 2220331 2276726))))))) (.prune 2294578 2347799 311601 354328 2135911 2270977 (.splitU 491000 (.prune 2297599 2347799 312393 347388 2141221 2250658 (.splitW4 372992 (.prune 2297599 2324351 323034 344177 2174398 2241167 (.splitU 485500 (.splitW4 368791 (.leaf 2299083 2312495 328884 339407 2193755 2226961) (.leaf 2311018 2324351 324858 335296 2181422 2214613)) (.splitW4 368791 (.leaf 2297599 2311021 331431 342131 2200087 2233664) (.prune 2309527 2322870 327394 338009 2187789 2221356 (.splitU 488250 (.leaf 2310275 2322870 327607 336424 2189149 2216597) (.leaf 2309527 2322122 328894 337782 2192370 2219960)))))) (.prune 2321368 2347799 315115 335912 2149775 2216469 (.splitU 485500 (.prune 2322867 2347799 315522 332705 2152439 2206780 (.splitW4 377193 (.leaf 2322867 2336119 320862 331213 2169082 2202251) (.splitU 482750 (.leaf 2335374 2347799 317101 325617 2158069 2185149) (.leaf 2334628 2347054 318356 326941 2161294 2188517)))) (.prune 2321368 2346303 317992 335453 2158766 2213675 (.splitW4 377193 (.leaf 2321368 2334630 323387 333914 2175486 2209031) (.leaf 2333121 2346303 319409 329848 2163175 2196696))))))) (.prune 2294578 2344789 317172 353314 2153374 2265117 (.splitW4 372992 (.splitU 496500 (.leaf 2296097 2321371 328462 346537 2189620 2245266) (.leaf 2294578 2319853 331031 349400 2195982 2252210)) (.prune 2318316 2344789 320064 341580 2162362 2230585 (.splitU 496500 (.prune 2319851 2344789 320500 338247 2165145 2220636 (.splitW4 377193 (.leaf 2319851 2333124 325952 336659 2181946 2215873) (.leaf 2331596 2344789 321961 332581 2169665 2203575))) (.leaf 2318316 2343257 323047 341086 2171579 2227657))))))))) (.prune 2239867 2341706 315164 392803 2141250 2341706 (.splitW4 364591 (.prune 2239867 2294581 337102 384346 2208249 2294581 (.splitU 513000 (.prune 2242963 2294581 338013 376737 2214027 2294581 (.splitW4 356189 (.leaf 2242963 2270473 349509 372868 2248003 2270473) (.leaf 2267412 2294581 341283 364278 2223766 2293689))) (.prune 2239867 2291489 343153 383173 2226232 2291489 (.splitW4 356189 (.leaf 2239867 2267414 354885 379056 2260518 2267414) (.leaf 2264282 2291489 346623 370426 2236452 2291489))))) (.prune 2288323 2341706 321178 366965 2159907 2301326 (.splitU 513000 (.prune 2291487 2341706 322092 359443 2165712 2279854 (.splitW4 372992 (.prune 2291487 2318319 333170 355801 2199488 2269352 (.splitU 507500 (.leaf 2293041 2318319 333639 352311 2202395 2259221) (.leaf 2291487 2316766 336286 355269 2208857 2266292))) (.prune 2315193 2341706 325165 347441 2175155 2244972 (.splitU 507500 (.leaf 2316763 2341706 325634 343973 2178068 2234747) (.leaf 2315193 2340138 328261 346908 2184611 2241903))))) (.prune 2288323 2338551 327161 365785 2178248 2294880 (.splitW4 372992 (.prune 2288323 2315195 338471 361907 2212336 2283838 (.splitU 518500 (.leaf 2289914 2315195 338975 358277 2215376 2273432) (.leaf 2288323 2313606 341704 361334 2221945 2280634))) (.prune 2311997 2338551 330424 353500 2188159 2259630 (.splitU 518500 (.leaf 2313604 2338551 330929 349892 2191210 2249125) (.leaf 2311997 2336946 333639 352926 2197863 2256415))))))))))) (.prune 2335321 2438236 275177 360054 2011092 2287545 (.splitU 502000 (.prune 2341704 2438236 276682 344191 2021708 2241208 (.splitW4 398197 (.prune 2341704 2393668 296273 337610 2086822 2221575 (.splitU 491000 (.prune 2344787 2393668 297065 330777 2092148 2200926 (.splitW4 389795 (.prune 2344787 2370900 307311 327762 2125122 2191727 (.splitU 485500 (.leaf 2346301 2370900 307717 324580 2127788 2181959) (.leaf 2344787 2369389 310165 327303 2134184 2188926))) (.prune 2367857 2393668 299617 319728 2100427 2166946 (.splitU 485500 (.leaf 2369386 2393668 300022 316574 2103094 2157109) (.leaf 2367857 2392143 302446 319269 2109553 2164139))))) (.prune 2341704 2390599 301757 336594 2104565 2215677 (.splitW4 389795 (.prune 2341704 2367860 312214 333380 2137843 2205992 (.splitU 496500 (.leaf 2343254 2367860 312650 330071 2140631 2195958) (.leaf 2341704 2366312 315175 332885 2147137 2203055))) (.prune 2364744 2390599 304471 325293 2113271 2181353 (.splitU 496500 (.leaf 2366310 2390599 304907 322010 2116065 2171238) (.leaf 2364744 2389037 307409 324798 2122640 2178407))))))) (.prune 2387454 2438236 281377 321349 2037567 2171978 (.splitU 491000 (.prune 2390597 2438236 282166 314636 2042902 2151034 (.splitW4 406598 (.leaf 2390597 2416109 292034 311805 2075694 2142116) (.leaf 2413008 2438236 284557 303995 2050912 2117245))) (.prune 2387454 2435110 286763 320335 2055560 2166052 (.splitW4 406598 (.prune 2387454 2413011 296838 317314 2088660 2156654 (.splitU 496500 (.splitW4 402397 (.leaf 2389034 2401843 302427 312614 2108113 2141919) (.leaf 2400271 2413011 298602 308704 2095769 2129554)) (.splitW4 402397 (.leaf 2387454 2400274 304959 315326 2114831 2149033) (.leaf 2398683 2411434 301120 311403 2102515 2136703)))) (.splitU 496500 (.prune 2411431 2435110 289743 306221 2066792 2121650 (.splitW4 410799 (.leaf 2411431 2424099 294802 304820 2083406 2117173) (.leaf 2422512 2435110 291029 300963 2071032 2104778))) (.prune 2409836 2433518 292193 308952 2073488 2128949 (.splitW4 410799 (.leaf 2409836 2422514 297307 307505 2090183 2124354) (.leaf 2420909 2433518 293521 303633 2077840 2111987)))))))))) (.prune 2335321 2431908 285291 357547 2045073 2274395 (.splitW4 398197 (.prune 2335321 2387456 305679 350036 2111360 2252581 (.splitU 513000 (.prune 2338549 2387456 306593 342617 2117187 2230731 (.splitW4 389795 (.prune 2338549 2364747 317270 339189 2150777 2220531 (.splitU 507500 (.leaf 2340135 2364747 317740 335747 2153700 2210222) (.leaf 2338549 2363163 320344 338657 2160315 2217455))) (.prune 2361558 2387456 309480 331049 2126342 2196039 (.splitU 507500 (.splitW4 393996 (.leaf 2363160 2376143 315314 326043 2146133 2180783) (.leaf 2374549 2387456 311409 322051 2133875 2168510)) (.splitW4 393996 (.leaf 2361558 2374551 317953 328875 2152902 2187966) (.leaf 2372939 2385857 314036 324870 2140680 2175728)))))) (.prune 2335321 2384239 311579 348854 2130020 2246089 (.splitW4 389795 (.prune 2335321 2361560 322485 345199 2163932 2235354 (.splitU 518500 (.leaf 2336944 2361560 322990 341615 2166990 2224755) (.leaf 2335321 2359940 325677 344625 2173719 2232128))) (.prune 2358298 2384239 314648 337008 2139639 2211023 (.splitU 518500 (.prune 2359937 2384239 315153 333449 2142704 2200331 (.splitW4 393996 (.leaf 2359937 2372941 320636 331755 2159735 2195217) (.leaf 2371310 2384239 316706 327736 2147546 2183014))) (.leaf 2358298 2382603 317817 336432 2149507 2207781))))))) (.prune 2380946 2431908 290592 333543 2062586 2203584 (.splitU 513000 (.prune 2384237 2431908 291504 326240 2068433 2181387 (.splitW4 406598 (.prune 2384237 2409838 301796 323016 2101854 2171486 (.splitU 507500 (.splitW4 402397 (.leaf 2385855 2398686 307532 318085 2121609 2156220) (.leaf 2397077 2409838 303679 314148 2109322 2143921)) (.splitW4 402397 (.leaf 2384237 2397079 310146 320890 2128446 2163472) (.leaf 2395451 2408224 306280 316939 2116192 2151208)))) (.prune 2406589 2431908 294214 315089 2077305 2146870 (.splitU 507500 (.splitW4 410799 (.leaf 2408222 2420912 299853 310235 2097022 2131602) (.splitU 504750 (.leaf 2420101 2431908 296289 304737 2086177 2114124) (.leaf 2419288 2431096 297576 306096 2089655 2117755))) (.splitW4 410799 (.leaf 2406589 2419290 302441 313013 2103925 2138925) (.leaf 2417647 2430279 298627 309113 2091642 2126626)))))) (.splitW4 406598 (.prune 2380946 2406591 306914 328919 2115284 2186616 (.splitU 518500 (.leaf 2382601 2406591 307419 325388 2118357 2175841) (.prune 2380946 2404940 310059 328343 2125234 2183364 (.splitW4 402397 (.leaf 2380946 2393810 315504 326646 2142310 2178193) (.leaf 2392145 2404940 311612 322668 2130124 2166001))))) (.prune 2403267 2428631 299280 320935 2090861 2162144 (.splitU 518500 (.leaf 2404938 2428631 299784 317433 2093940 2151287) (.leaf 2403267 2426965 302398 320360 2100883 2158884)))))))))))) (.splitW4 381394 (.prune 2226779 2335323 322583 427114 2151587 2335323 (.splitU 546000 (.prune 2233465 2335323 324569 407686 2164125 2335323 (.splitW4 364591 (.leaf 2233465 2288326 347396 398072 2232320 2288326) (.prune 2281782 2335323 331328 380515 2184632 2332899 (.splitU 535000 (.prune 2285089 2335323 332381 372349 2190972 2310200 (.splitW4 372992 (.prune 2285089 2311999 343935 368217 2225391 2298588 (.splitU 529500 (.leaf 2286715 2311999 344476 364442 2228569 2287902) (.leaf 2285089 2310374 347291 367601 2235247 2295235))) (.splitU 529500 (.leaf 2310372 2335323 336390 356011 2204569 2263771) (.leaf 2308729 2333682 339184 359148 2211330 2271197)))) (.prune 2281782 2332022 337760 379143 2203898 2325816 (.splitW4 372992 (.leaf 2281782 2308731 349567 374743 2238652 2308731) (.leaf 2305388 2332022 341440 366248 2214814 2289782))))))) (.prune 2226779 2328648 334497 423715 2187586 2328648 (.splitW4 364591 (.leaf 2226779 2281785 358289 412780 2257060 2281785) (.prune 2274952 2328648 342088 395061 2210093 2328648 (.splitU 557000 (.leaf 2278404 2328648 343301 386179 2217017 2328648) (.leaf 2274952 2325200 349009 393466 2230331 2325200))))))) (.prune 2321675 2425279 292414 390986 2056472 2361531 (.splitU 546000 (.prune 2328646 2425279 294408 371959 2069138 2309108 (.splitW4 398197 (.prune 2328646 2380948 315663 363384 2136681 2284895 (.splitU 535000 (.prune 2332020 2380948 316718 355313 2143059 2261757 (.splitW4 389795 (.prune 2332020 2358301 327865 351417 2177309 2250464 (.splitU 529500 (.leaf 2333680 2358301 328408 347685 2180509 2239569) (.leaf 2332020 2356643 331181 350798 2187354 2247081))) (.prune 2354965 2380948 319981 343175 2153163 2226299 (.splitU 529500 (.leaf 2356641 2380948 320524 339467 2156372 2215305) (.leaf 2354965 2379275 323275 342555 2163297 2222904))))) (.prune 2328646 2377583 322018 362006 2156314 2277744 (.splitW4 389795 (.leaf 2328646 2354967 333415 357853 2190909 2265868) (.splitU 540500 (.leaf 2353270 2377583 326070 345695 2170282 2230571) (.leaf 2351557 2375872 328909 348891 2177323 2238316)))))) (.prune 2374140 2425279 300389 346665 2088446 2236577 (.splitU 535000 (.splitW4 406598 (.prune 2377580 2403269 312198 335032 2128951 2202052 (.splitU 529500 (.leaf 2379272 2403269 312741 331351 2132170 2190966) (.leaf 2377580 2401580 315468 334411 2139170 2198641))) (.prune 2399870 2425279 304513 326991 2104665 2177732 (.splitU 529500 (.prune 2401578 2425279 305055 323339 2107890 2166559 (.splitW4 410799 (.leaf 2401578 2414313 310465 321638 2125019 2161327) (.leaf 2412614 2425279 306610 317695 2112833 2149131))) (.leaf 2399870 2423575 307756 326371 2114960 2174311)))) (.prune 2374140 2421851 306652 345283 2108408 2229360 (.splitW4 406598 (.prune 2374140 2399872 317654 341364 2142859 2217800 (.splitU 540500 (.leaf 2375870 2399872 318239 337525 2146231 2206393) (.splitW4 402397 (.leaf 2374140 2387047 326758 338765 2170796 2208496) (.leaf 2385307 2398146 322815 334733 2158758 2196462)))) (.splitU 540500 (.leaf 2398143 2421851 310502 329457 2122096 2182142) (.prune 2396397 2420108 313293 332598 2129295 2190051 (.splitW4 410799 (.splitU 543250 (.leaf 2397273 2409165 319205 328853 2148439 2178742) (.leaf 2396397 2408291 320657 330394 2152130 2182613)) (.splitU 543250 (.leaf 2408289 2420108 315310 324875 2136364 2166638) (.leaf 2407409 2419230 316755 326409 2140073 2170529))))))))))) (.prune 2321675 2418346 304064 387536 2093905 2345432 (.splitW4 398197 (.prune 2321675 2374142 326264 377741 2162799 2318578 (.splitU 557000 (.leaf 2325197 2374142 327482 368942 2169778 2294055) (.leaf 2321675 2370627 333117 376134 2183459 2310702))) (.prune 2367033 2418346 310808 360805 2115162 2271028 (.splitU 557000 (.prune 2370625 2418346 312028 352108 2122191 2246034 (.splitW4 406598 (.leaf 2370625 2396400 323289 347925 2157011 2233868) (.splitU 551500 (.leaf 2394633 2418346 316130 335795 2136558 2198039) (.leaf 2392849 2416565 319015 339050 2143889 2206109)))) (.leaf 2367033 2414766 317576 359191 2136203 2263064)))))))))

def tree_bulk4a1 : BulkTree :=
  (.splitW4 347788 (.prune 2017469 2251836 321591 541785 2148552 2251836 (.splitU 524000 (.prune 2029326 2251836 324282 494662 2169449 2251836 (.splitW4 314182 (.empty 2029326 2149607 369164 471975 0 0) (.prune 2138182 2251836 336034 432518 2205054 2251836 (.splitU 502000 (.prune 2144026 2251836 337530 415836 2215568 2251836 (.splitW4 330985 (.empty 2144026 2201558 360321 407426 0 0) (.prune 2195842 2251836 343608 389212 2233665 2251836 (.splitU 491000 (.leaf 2198733 2251836 344395 382098 2238936 2251836) (.empty 2195842 2248949 349313 388208 0 0))))) (.prune 2138182 2245992 346654 430071 2236542 2245992 (.splitW4 330985 (.empty 2138182 2195845 370283 420551 0 0) (.empty 2189856 2245992 353464 402200 0 0))))))) (.prune 2017469 2239870 339751 534290 2203198 2239870 (.splitW4 314182 (.empty 2017469 2138184 387652 504906 0 0) (.empty 2125688 2239870 354297 465009 0 0))))) tree_bulk4a1r)

def tree_bulk4a2 : BulkTree :=
  (.splitW4 482500 (.splitU 524000 (.prune 2425277 2605475 213691 340855 1809746 2231287 (.splitW4 448750 (.prune 2425277 2524097 247088 326687 1912504 2188434 (.splitU 502000 (.prune 2431906 2524097 248571 311391 1923117 2140807 (.splitW4 431875 (.prune 2431906 2481755 266820 305555 1987848 2122245 (.splitU 491000 (.prune 2435107 2481755 267603 298971 1993185 2101032 (.splitW4 423437 (.leaf 2435107 2460145 277147 296303 2025949 2092352) (.leaf 2456989 2481755 269851 288677 2000965 2067271))) (.prune 2431906 2478573 272095 304544 2006053 2116289 (.splitW4 423437 (.prune 2431906 2456991 281842 301694 2039128 2107135 (.splitU 496500 (.leaf 2433516 2456991 282276 298501 2041936 2096814) (.leaf 2431906 2455385 284698 301202 2048686 2104173))) (.leaf 2453758 2478573 274490 294005 2014247 2082164))))) (.prune 2475312 2524097 252696 290097 1937994 2071972 (.splitU 491000 (.leaf 2478571 2524097 253472 283656 1943332 2050530) (.leaf 2475312 2520860 257851 289092 1956381 2065993))))) (.prune 2425277 2517546 256798 324186 1947321 2175086 (.splitW4 431875 (.prune 2425277 2475314 275823 317499 2013286 2154396 (.splitU 513000 (.prune 2428629 2475314 276731 310323 2019150 2131880 (.splitW4 423437 (.prune 2428629 2453761 286692 307279 2052555 2122229 (.splitU 507500 (.splitW4 419218 (.leaf 2430277 2442871 292257 302495 2072308 2106939) (.leaf 2441232 2453761 288492 298645 2059910 2094524)) (.splitW4 419218 (.leaf 2428629 2441235 294817 305244 2079271 2114327) (.leaf 2439577 2452117 291038 301379 2066903 2101942)))) (.leaf 2450452 2475314 279283 299526 2027778 2097374))) (.prune 2425277 2471979 281518 316317 2032486 2147811 (.splitW4 423437 (.prune 2425277 2450455 291703 313065 2066231 2137638 (.splitU 518500 (.leaf 2426962 2450455 292206 309594 2069316 2126705) (.splitW4 419218 (.leaf 2425277 2437905 300067 310887 2093396 2129324) (.leaf 2436210 2448773 296258 306993 2081085 2117008)))) (.leaf 2447070 2471979 284236 305250 2041564 2112912))))) (.prune 2468565 2517546 261473 301767 1963801 2104600 (.splitU 513000 (.leaf 2471977 2517546 262374 294734 1969674 2081809) (.leaf 2468565 2514154 267048 300590 1983219 2097978))))))) (.prune 2510681 2605475 220614 294813 1813196 2087483 (.splitU 502000 (.prune 2517544 2605475 222058 280194 1823761 2038880 (.splitW4 465625 (.leaf 2517544 2565319 238977 275059 1887930 2021436) (.leaf 2558659 2605475 225654 260432 1837637 1970621))) (.prune 2510681 2598713 229844 292344 1887779 2073986 (.splitW4 465625 (.leaf 2510681 2558662 247513 286436 1914046 2054476) (.leaf 2551685 2598713 233934 265727 1887779 1984051))))))) (.prune 2411105 2591629 227377 364708 1953659 2288657 (.splitW4 448750 (.splitU 546000 (.prune 2418344 2510684 265538 338043 1972330 2211062 (.splitW4 431875 (.prune 2418344 2468567 285409 330375 2039619 2188013 (.splitU 535000 (.splitW4 423437 (.prune 2421848 2447072 296880 319063 2080158 2153373 (.splitU 529500 (.prune 2423572 2447072 297422 315440 2083393 2142114 (.splitW4 419218 (.leaf 2423572 2436212 302758 313783 2100558 2136936) (.leaf 2434498 2447072 298936 309874 2088283 2124653))) (.prune 2421848 2445352 300095 318442 2090528 2149937 (.splitW4 419218 (.leaf 2421848 2434500 305495 316731 2107790 2144627) (.leaf 2432766 2445352 301658 312806 2095544 2132376))))) (.prune 2443611 2468567 289356 311185 2055610 2128783 (.splitU 529500 (.splitW4 427656 (.leaf 2445350 2457856 295138 305987 2075985 2112341) (.leaf 2456127 2468567 291365 302126 2063672 2100014)) (.splitW4 427656 (.leaf 2443611 2456129 297846 308904 2083281 2120098) (.leaf 2454380 2466832 294057 305028 2070994 2107807))))) (.splitW4 423437 (.prune 2418344 2443613 302230 325281 2094341 2169439 (.splitU 540500 (.leaf 2420106 2443613 302814 321499 2097733 2157844) (.prune 2418344 2441855 305578 324612 2105003 2165835 (.splitW4 419218 (.splitU 543250 (.leaf 2419227 2431018 311415 320927 2124193 2154532) (.leaf 2418344 2430136 312854 322455 2127923 2158445)) (.splitU 543250 (.leaf 2430133 2441855 307550 316981 2112020 2142335) (.leaf 2429246 2440969 308982 318500 2115768 2146263)))))) (.prune 2440075 2465078 294650 317341 2069924 2144995 (.splitU 540500 (.prune 2441853 2465078 295233 313591 2073325 2133315 (.splitW4 427656 (.leaf 2441853 2454382 300600 311874 2090645 2127938) (.leaf 2452614 2465078 296797 307982 2078393 2115678))) (.prune 2440075 2463304 297969 316672 2080663 2141376 (.splitW4 427656 (.splitU 543250 (.leaf 2440966 2452616 303709 313057 2099827 2130111) (.leaf 2440075 2451726 305134 314569 2103594 2134058)) (.splitU 543250 (.leaf 2451723 2463304 299891 309157 2087610 2117864) (.leaf 2450828 2462410 301308 310661 2091392 2121828))))))))) (.prune 2461508 2510684 270834 314370 1990558 2138772 (.splitU 535000 (.prune 2465075 2510684 271878 306673 1997015 2114521 (.splitW4 440312 (.prune 2465075 2489767 281930 303403 2030990 2104102 (.splitU 529500 (.leaf 2466830 2489767 282469 299846 2034237 2092688) (.leaf 2465075 2488017 285085 302785 2041499 2100648))) (.leaf 2486245 2510684 274597 295719 2006280 2079337))) (.splitW4 440312 (.prune 2461508 2486247 287164 309494 2045420 2120452 (.splitU 540500 (.prune 2463302 2486247 287746 305777 2048831 2108688 (.splitW4 436093 (.leaf 2463302 2475697 293019 304112 2066123 2103390) (.leaf 2473913 2486247 289262 300268 2053822 2091086))) (.prune 2461508 2484458 290452 308826 2056231 2116820 (.splitW4 436093 (.leaf 2461508 2473916 295790 307105 2073621 2111381) (.leaf 2472112 2484458 292019 303245 2061357 2099112))))) (.prune 2482647 2507135 279770 301743 2020825 2095819 (.splitU 540500 (.leaf 2484456 2507135 280350 298062 2024242 2083981) (.prune 2482647 2505331 283025 301076 2031701 2092174 (.splitW4 444531 (.leaf 2482647 2494930 288270 299406 2049066 2086811) (.leaf 2493111 2505331 284545 295591 2036754 2074489)))))))))) (.prune 2411105 2503507 274826 353077 2029863 2248838 (.splitW4 431875 (.prune 2411105 2461511 295621 344276 2066868 2223176 (.splitU 557000 (.prune 2414763 2461511 296839 335697 2073940 2197747 (.splitW4 423437 (.prune 2414763 2440077 307760 331729 2108785 2185842 (.splitU 551500 (.leaf 2416563 2440077 308388 327779 2112339 2173900) (.leaf 2414763 2438280 311247 331007 2119747 2182058))) (.prune 2436462 2461511 300124 323728 2084505 2161557 (.splitU 551500 (.splitW4 427656 (.leaf 2438278 2450831 306252 317977 2105589 2143861) (.leaf 2449023 2461511 302419 314053 2093402 2131670)) (.leaf 2436462 2459698 303582 323006 2095548 2157756))))) (.prune 2411105 2457866 302286 342659 2088251 2215130 (.splitW4 423437 (.leaf 2411105 2436464 313476 338420 2123492 2202597) (.leaf 2432771 2457866 305784 330358 2099354 2178477))))) (.prune 2454140 2503507 280822 327674 2029863 2173581 (.splitU 557000 (.prune 2457864 2503507 282033 319559 2032943 2148749 (.splitW4 440312 (.splitU 551500 (.prune 2459696 2482650 293206 311932 2063706 2125040 (.splitW4 436093 (.leaf 2459696 2472115 298611 310152 2081198 2119454) (.leaf 2470292 2482650 294824 306276 2068964 2107219))) (.leaf 2457864 2480821 296008 315095 2071256 2133344)) (.splitU 551500 (.leaf 2480819 2503507 285749 304147 2039241 2100457) (.leaf 2478971 2501663 288520 307277 2051910 2108834)))) (.prune 2454140 2499800 287370 326386 2067691 2166454 (.splitW4 440312 (.splitU 562500 (.leaf 2456012 2478973 298858 318318 2078874 2141740) (.leaf 2454140 2477106 301757 321602 2086565 2150226)) (.splitU 562500 (.leaf 2477104 2499800 291339 310467 2069268 2117304) (.leaf 2475216 2497917 294209 310801 2086536 2116755))))))))) (.prune 2496011 2591629 236204 294901 1953659 2076677 (.splitU 546000 (.prune 2503505 2591629 238142 294901 1959525 2076677 (.splitW4 465625 (.splitU 535000 (.leaf 2507133 2551687 257665 291203 1962364 2064594) (.splitW4 457187 (.prune 2503505 2527742 272469 294082 1997831 2071078 (.splitU 540500 (.leaf 2505329 2527742 273046 290438 1999562 2059167) (.leaf 2503505 2525923 275690 293417 2016916 2067422))) (.leaf 2524082 2548080 265258 279900 1997831 2024192))) (.leaf 2544391 2591629 242792 265727 1959525 1978643))) (.prune 2496011 2584221 246989 294901 2029863 2070741 (.splitW4 465625 (.splitU 557000 (.leaf 2499798 2544393 267577 294901 2032943 2070741) (.empty 2496011 2540626 272793 294901 0 0)) (.empty 2536775 2584221 0 0 0 0)))))))) (.prune 2576483 2756350 164626 239631 1799171 1895277 (.splitU 524000 (.leaf 2591627 2756350 167053 239631 1809746 1895277) (.empty 2576483 2741703 0 0 0 0))))

def tree_bulk4b : BulkTree :=
  (.splitW4 415288 (.splitW4 347932 (.empty 1990840 2227201 351993 650792 0 0) (.splitU 611680 (.splitW4 381610 (.prune 2213074 2322269 342177 463880 2196336 2322269 (.splitU 589840 (.leaf 2220279 2322269 344760 440736 2211045 2322269) (.leaf 2213074 2315053 355737 459263 2235487 2315053))) (.prune 2307539 2411852 311413 426941 2103629 2411852 (.splitU 589840 (.prune 2315051 2411852 314024 404065 2118593 2382569 (.splitW4 398449 (.leaf 2315051 2367706 337290 392860 2189081 2352771) (.prune 2360347 2411852 321634 375688 2142006 2305968 (.splitU 578920 (.leaf 2364063 2411852 323032 366244 2149648 2279614) (.leaf 2360347 2408143 328899 373818 2164030 2297247))))) (.prune 2307539 2404358 324776 422215 2165669 2404358 (.splitW4 398449 (.leaf 2307539 2360349 349162 409396 2216628 2360349) (.leaf 2352688 2404358 333343 392042 2170284 2343271)))))) (.prune 2197802 2396556 314983 549221 2223121 2396556 (.splitW4 381610 (.leaf 2197802 2307542 363949 507381 2243136 2307542) (.prune 2291615 2396556 332731 454127 2223121 2396556 (.splitU 633520 (.leaf 2299728 2396556 336161 441932 2230992 2396556) (.leaf 2291615 2388444 348215 454127 2294703 2388444))))))) (.prune 2380016 2725682 173330 364036 2077545 2273387 (.splitW4 482644 (.splitU 611680 (.prune 2396554 2576821 242581 364036 2091981 2273387 (.splitW4 448966 (.prune 2396554 2496542 281954 364036 2091981 2273387 (.splitU 589840 (.prune 2404355 2496542 284562 364036 2098791 2273387 (.splitW4 432127 (.prune 2404355 2454776 306315 358861 2098791 2258695 (.splitU 578920 (.leaf 2408141 2454776 307714 349526 2102208 2231835) (.leaf 2404355 2451001 313487 356984 2135851 2249866))) (.leaf 2447146 2496542 291329 327155 2098791 2165503))) (.leaf 2396554 2488784 294985 364036 2165669 2266323))) (.empty 2480707 2576821 253776 294506 0 0))) (.leaf 2380016 2560479 259402 364036 2223121 2258969)) (.empty 2542807 2725682 0 0 0 0))))

def tree_bulk5lpl : BulkTree :=
  (.splitU 286720 (.prune 2804924 3199745 37461 142823 781813 1516725 (.splitW4 648532 (.prune 2804924 3023582 69048 138437 1057385 1494064 (.splitU 225280 (.prune 2815128 3023582 69273 125324 1062930 1423839 (.splitW4 599266 (.prune 2815128 2926592 89607 123964 1205926 1416328 (.splitU 194560 (.prune 2819301 2926592 89739 118931 1208582 1388136 (.splitW4 574633 (.leaf 2819301 2875613 101173 118397 1281483 1385108) (.prune 2871988 2926592 90061 106008 1210701 1312627 (.splitU 179200 (.leaf 2873878 2926592 90127 103964 1211933 1300237) (.leaf 2871988 2924828 91698 105913 1221413 1311264))))) (.prune 2815128 2922904 92828 123691 1226928 1413033 (.splitW4 574633 (.prune 2815128 2871990 104669 122998 1300949 1409189 (.splitU 209920 (.leaf 2817292 2871990 104765 120524 1302531 1395368) (.leaf 2815128 2869943 106646 122862 1312861 1407430))) (.leaf 2867737 2922904 93252 110231 1229661 1336141))))) (.splitU 194560 (.prune 2922903 3023582 69874 94845 1069034 1243288 (.splitW4 623899 (.leaf 2922903 2975888 79718 94440 1140496 1240692) (.prune 2972136 3023582 70112 83659 1070824 1169264 (.splitU 179200 (.leaf 2974092 3023582 70168 81970 1071949 1157639) (.leaf 2972136 3021760 71450 83577 1080818 1167998))))) (.prune 2918576 3019772 72401 98819 1086250 1266854 (.splitW4 623899 (.leaf 2918576 2972138 82611 98292 1158879 1263553) (.prune 2967737 3019772 72716 87149 1088570 1191393 (.splitU 209920 (.leaf 2970018 3019772 72792 85265 1089965 1178715) (.leaf 2967737 3017620 74198 87039 1099409 1189810)))))))) (.splitW4 599266 (.prune 2804924 2918578 95958 135260 1242444 1473353 (.splitU 256000 (.prune 2810337 2918578 96194 128955 1246336 1439719 (.splitW4 574633 (.leaf 2810337 2867739 108485 128071 1321582 1434933) (.leaf 2862856 2918578 96741 114893 1249791 1361306))) (.prune 2804924 2913611 99866 134789 1266887 1468367 (.splitW4 574633 (.leaf 2804924 2862858 112655 133674 1343461 1462483) (.prune 2857343 2913611 100557 120049 1271156 1388269 (.splitU 271360 (.leaf 2860179 2913611 100712 117213 1273373 1372251) (.splitW4 586949 (.leaf 2857343 2885747 109237 119339 1323479 1382983) (.splitU 279040 (.leaf 2884334 2910886 103250 111542 1288289 1338320) (.leaf 2882884 2909463 104346 112779 1294284 1344860))))))))) (.prune 2907998 3015303 74962 108537 1100948 1324146 (.splitU 256000 (.prune 2913609 3015303 75163 103225 1104523 1292176 (.splitW4 623899 (.prune 2913609 2967739 85778 102550 1178420 1288050 (.splitU 240640 (.leaf 2916173 2967739 85888 100230 1180197 1273758) (.leaf 2913609 2965295 87599 102392 1190599 1286022))) (.prune 2962686 3015303 75569 91013 1107446 1215145 (.splitU 240640 (.prune 2965293 3015303 75671 88904 1109156 1201293 (.splitW4 636215 (.leaf 2965293 2991714 80904 88643 1146137 1199566) (.leaf 2989249 3015303 75872 83291 1110602 1163546))) (.splitW4 636215 (.prune 2962686 2989251 82559 90572 1156550 1211264 (.splitU 248320 (.leaf 2964010 2989251 82620 89528 1157486 1204417) (.leaf 2962686 2987958 83481 90500 1162860 1210270))) (.leaf 2986621 3012820 77442 85125 1120832 1175056)))))) (.splitW4 623899 (.prune 2907998 2962688 89247 107267 1199191 1314340 (.splitU 271360 (.splitW4 611582 (.prune 2910884 2938353 95275 104286 1239348 1296421 (.splitU 263680 (.leaf 2912267 2938353 95350 103071 1240412 1289038) (.leaf 2910884 2936999 96348 104196 1246144 1295279))) (.prune 2935603 2962688 89689 98345 1203286 1259866 (.splitU 263680 (.leaf 2936997 2962688 89761 97185 1204330 1252591) (.leaf 2935603 2961323 90712 98258 1209978 1258742)))) (.leaf 2907998 2959917 91270 107062 1212407 1311888))) (.prune 2956980 3010171 78700 95299 1127551 1240663 (.splitU 271360 (.leaf 2959915 3010171 78832 92933 1129598 1225518) (.prune 2956980 3007355 80529 95109 1140325 1238296 (.splitW4 636215 (.leaf 2956980 2983829 86116 94737 1178417 1235927) (.leaf 2980869 3007355 80817 89084 1142322 1199312))))))))))) (.prune 3004372 3199745 37975 84527 787109 1175190 (.splitU 225280 (.splitW4 697798 (.prune 3015301 3114459 52744 77371 929345 1125324 (.splitU 194560 (.prune 3019770 3114459 52836 73937 931524 1100525 (.splitW4 673165 (.leaf 3019770 3069750 61217 73636 1001673 1098322) (.prune 3065880 3114459 53007 64343 933011 1027838 (.splitU 179200 (.leaf 3067898 3114459 53053 62988 934024 1017126) (.leaf 3065880 3112582 54064 64274 942147 1026677))))) (.splitW4 673165 (.prune 3015301 3065882 63541 76775 1018711 1119648 (.splitU 209920 (.leaf 3017618 3065882 63610 75078 1020040 1107434) (.prune 3015301 3063697 64866 76673 1029113 1118121 (.splitW4 660848 (.leaf 3015301 3040844 69607 76476 1065446 1116711) (.leaf 3038507 3063697 65017 71588 1030291 1081075))))) (.prune 3061342 3110534 55062 67144 949282 1048293 (.splitU 209920 (.prune 3063695 3110534 55124 65627 950540 1036574 (.splitW4 685481 (.leaf 3063695 3088386 59404 65479 986240 1035424) (.leaf 3086183 3110534 55237 61034 951500 1000200))) (.prune 3061342 3108318 56236 67051 959214 1046833 (.splitW4 685481 (.splitU 217600 (.leaf 3062539 3086184 60643 66128 995947 1039718) (.leaf 3061342 3085021 61268 66836 1000601 1044785)) (.leaf 3083813 3108318 56364 62356 960289 1010091)))))))) (.prune 3105929 3199745 38362 58684 793951 982271 (.splitU 194560 (.splitW4 722431 (.prune 3110533 3157772 45459 55756 864820 957793 (.splitU 179200 (.leaf 3112580 3157772 45500 54558 865774 947584) (.prune 3110533 3155869 46385 55694 873487 956688 (.splitW4 710114 (.leaf 3110533 3134395 50232 55584 908565 955757) (.splitU 186880 (.leaf 3133384 3155869 46490 51002 874756 916024) (.leaf 3132332 3154852 46957 51532 878795 920415)))))) (.prune 3153791 3199745 38553 47853 797087 888167 (.splitU 179200 (.prune 3155867 3199745 38589 46804 797979 878488 (.splitW4 734747 (.leaf 3155867 3178922 42030 46724 832455 877747) (.splitU 171520 (.leaf 3177983 3199745 38665 42642 799005 838940) (.leaf 3177003 3198802 39049 43080 802677 842947)))) (.prune 3153791 3197816 39354 47797 805248 887118 (.splitW4 734747 (.splitU 186880 (.leaf 3154850 3177005 42887 47183 840539 881465) (.leaf 3153791 3175982 43321 47678 844456 885741)) (.leaf 3174914 3197816 39422 44015 805935 851685)))))) (.splitW4 722431 (.prune 3105929 3153793 47258 58232 880271 977303 (.splitU 209920 (.prune 3108316 3153793 47313 56889 881454 966123 (.splitW4 710114 (.splitU 202240 (.leaf 3109445 3132334 51268 56133 917451 959771) (.leaf 3108316 3131239 51792 56728 921733 964438)) (.leaf 3130100 3153793 47407 52666 882317 930047))) (.prune 3105929 3151545 48287 58148 889692 975911 (.splitW4 710114 (.leaf 3105929 3130101 52295 58005 925431 974727) (.prune 3127696 3151545 48395 53829 890674 939458 (.splitU 217600 (.leaf 3128919 3151545 48427 53203 891314 934050) (.leaf 3127696 3150357 48941 53790 895625 938768))))))) (.prune 3149123 3195712 40108 49871 811647 905338 (.splitU 209920 (.splitW4 734747 (.leaf 3151544 3174916 43740 48738 847882 895116) (.prune 3172651 3195712 40235 44977 813545 860276 (.splitU 202240 (.leaf 3173804 3195712 40259 44462 814080 855390) (.leaf 3172651 3194595 40683 44946 818017 859683)))) (.splitW4 734747 (.prune 3149123 3172653 44660 49824 855999 904271 (.splitU 217600 (.leaf 3150355 3172653 44690 49239 856619 899010) (.leaf 3149123 3171456 45170 49787 860821 903599))) (.leaf 3170215 3193435 41089 45335 830626 863039)))))))) (.prune 3004372 3190982 41069 84527 887490 1171972 (.splitW4 697798 (.splitU 256000 (.splitW4 673165 (.prune 3010169 3061344 66091 80255 1036863 1142565 (.splitU 240640 (.prune 3012818 3061344 66183 78353 1038485 1129206 (.splitW4 660848 (.splitU 232960 (.leaf 3014080 3038508 71072 77237 1075972 1121287) (.leaf 3012818 3037278 71809 78070 1080988 1126748)) (.leaf 3036005 3061344 66355 73152 1039812 1091774))) (.leaf 3010169 3058823 67564 80121 1048167 1140691))) (.prune 3056132 3105931 57319 70253 966629 1070299 (.splitU 240640 (.prune 3058821 3105931 57403 68550 968179 1057464 (.splitW4 685481 (.leaf 3058821 3083814 61864 68359 1004555 1056015) (.leaf 3081273 3105931 57548 63746 969384 1020331))) (.prune 3056132 3103373 58626 70130 977435 1068496 (.splitW4 685481 (.leaf 3056132 3081275 63187 69913 1014185 1066870) (.leaf 3078564 3103373 58791 65211 978789 1030956)))))) (.prune 3004372 3100645 59428 84527 1006796 1169978 (.splitW4 673165 (.splitU 271360 (.prune 3007354 3056134 69012 81983 1058162 1152593 (.splitW4 660848 (.leaf 3007354 3033337 74069 81697 1095574 1150620) (.leaf 3030498 3056134 69232 76531 1059819 1114347))) (.leaf 3004372 3053276 70533 83946 1068502 1164941)) (.leaf 3050246 3100645 59802 71408 1006796 1077074)))) (.prune 3094671 3190982 41485 59920 887490 989695 (.splitU 256000 (.splitW4 722431 (.splitU 240640 (.prune 3103371 3149125 49310 59475 898216 986067 (.splitW4 710114 (.prune 3103371 3127698 53405 59312 934307 984735 (.splitU 232960 (.leaf 3104671 3127698 53445 58605 935042 978931) (.leaf 3103371 3126431 54023 59264 939626 983943))) (.leaf 3125120 3149125 49432 54726 899312 946422))) (.leaf 3100643 3146532 50383 59920 949049 988880)) (.leaf 3143764 3190982 41820 49871 889202 903998)) (.empty 3094671 3185552 0 0 0 0))))))))) (.prune 2776981 3179416 42814 158656 1114229 1585324 (.splitW4 648532 (.splitU 348160 (.prune 2792220 3004373 79854 152785 1130484 1556847 (.splitW4 599266 (.prune 2792220 2908000 103481 149275 1283205 1539528 (.splitU 317440 (.prune 2798887 2908000 103874 141270 1288648 1499161 (.splitW4 574633 (.prune 2798887 2857345 117215 139874 1366669 1491992 (.splitU 302080 (.splitW4 562316 (.leaf 2801984 2831361 124506 135805 1408829 1470868) (.prune 2828391 2857345 117921 128814 1372175 1433742 (.splitU 294400 (.leaf 2829894 2857345 118029 127272 1373516 1425406) (.leaf 2828391 2855867 119283 128687 1379847 1432316)))) (.splitW4 562316 (.prune 2798887 2828392 127134 138878 1421587 1485294 (.splitU 309760 (.leaf 2800455 2828392 127260 137183 1423067 1476511) (.leaf 2798887 2826849 128629 138729 1429659 1483714))) (.leaf 2825264 2854349 120445 131768 1384822 1448042)))) (.prune 2851192 2908000 104738 125767 1293860 1417215 (.splitU 302080 (.leaf 2854347 2908000 104937 122584 1296490 1399713) (.leaf 2851192 2904951 107202 125484 1308597 1414185))))) (.prune 2792220 2901740 108253 148490 1311694 1532318 (.splitW4 574633 (.prune 2792220 2851194 122207 146754 1391291 1523660 (.splitU 332800 (.leaf 2795632 2851194 122479 142885 1394493 1504160) (.leaf 2792220 2847879 125186 146370 1407631 1519969))) (.splitU 332800 (.leaf 2847877 2901740 109577 128539 1321090 1429177) (.leaf 2844401 2898366 112066 131759 1333973 1444711)))))) (.prune 2894826 3004373 81154 116616 1139470 1366215 (.splitU 317440 (.splitW4 623899 (.prune 2901738 2956982 93053 112506 1221293 1342600 (.splitU 302080 (.leaf 2904949 2956982 93239 109584 1223838 1325524) (.leaf 2901738 2953882 95304 112241 1235636 1339656))) (.prune 2950615 3004373 82138 99505 1148956 1264655 (.splitU 302080 (.leaf 2953880 3004373 82310 97402 1151407 1251541) (.leaf 2950615 3001224 84178 99505 1181940 1263329)))) (.prune 2894826 2997906 85117 116616 1237710 1363275 (.splitW4 623899 (.leaf 2894826 2950617 97233 116616 1244813 1363275) (.leaf 2943587 2997906 85921 99505 1237710 1261932))))))) (.prune 2776981 2990766 86589 158656 1346864 1578143 (.splitW4 599266 (.splitU 378880 (.prune 2784920 2894828 113042 156559 1350715 1568086 (.splitW4 574633 (.prune 2784920 2844403 127679 154407 1417427 1557686 (.splitU 363520 (.leaf 2788649 2844403 128023 150044 1421175 1536350) (.leaf 2784920 2840765 130998 153919 1435145 1553329))) (.leaf 2836964 2894828 114355 136196 1350715 1466241))) (.leaf 2776981 2887260 118285 158656 1461873 1574017)) (.leaf 2879027 2990766 88553 116616 1346864 1360027)))) (.prune 2974441 3179416 44148 84527 1114229 1167724 (.splitU 348160 (.prune 2990764 3179416 44577 84527 1120344 1167724 (.splitW4 697798 (.prune 2990764 3094673 61786 84527 1120344 1167724 (.splitU 317440 (.leaf 2997905 3094673 62066 84527 1123019 1167724) (.empty 2990764 3088012 0 0 0 0))) (.empty 3080654 3179416 0 0 0 0))) (.empty 2974441 3165016 0 0 0 0))))))

def tree_bulk5lp : BulkTree :=
  (.splitW4 747064 tree_bulk5lpl (.prune 3147740 3492766 4227 41100 640773 823787 (.splitU 286720 (.splitW4 845596 (.splitU 225280 (.prune 3190981 3355218 16800 41100 649576 823787 (.splitW4 796330 (.splitU 194560 (.splitW4 771697 (.prune 3195711 3240430 32269 40613 729788 818937 (.splitU 179200 (.splitW4 759380 (.prune 3197814 3220245 35421 39640 764814 809164 (.splitU 171520 (.leaf 3198800 3220245 35437 39213 765222 804835) (.leaf 3197814 3219296 35792 39619 768776 808714))) (.prune 3218302 3240430 32348 36337 731157 775026 (.splitU 171520 (.leaf 3219294 3240430 32363 35942 731550 770841) (.leaf 3218302 3239475 32690 36318 734979 774599)))) (.splitW4 759380 (.prune 3195711 3218303 36137 40488 771931 817196 (.splitU 186880 (.leaf 3196784 3218303 36157 40036 772403 812667) (.leaf 3195711 3217267 36530 40463 776081 816683))) (.prune 3216185 3238476 33008 37121 738031 782796 (.splitU 186880 (.leaf 3217265 3238476 33026 36703 738479 778417) (.leaf 3216185 3237433 33370 37099 742038 782316)))))) (.prune 3236344 3279875 26589 33471 662904 744091 (.splitU 179200 (.splitW4 784013 (.prune 3238474 3260303 29426 33191 697597 740998 (.splitU 171520 (.leaf 3239473 3260303 29441 32827 697988 736956) (.leaf 3238474 3259343 29741 33173 701294 740580))) (.prune 3258336 3279875 26654 30046 664146 705285 (.splitU 171520 (.leaf 3259341 3279875 26668 29864 664523 703161) (.leaf 3258336 3278908 26942 30046 681276 705078)))) (.leaf 3236344 3277897 27163 33471 711096 743642)))) (.prune 3190981 3275741 27598 41100 770399 822749 (.splitW4 771697 (.splitU 209920 (.leaf 3193433 3236346 33637 41100 770991 822749) (.empty 3190981 3234040 0 0 0 0)) (.empty 3231554 3275741 0 0 0 0)))) (.prune 3270891 3355218 16897 26864 649576 667147 (.splitU 194560 (.prune 3275740 3355218 16934 26864 650539 667147 (.splitW4 820963 (.leaf 3275740 3318124 21499 26864 650539 667147) (.empty 3313941 3355218 0 0 0 0))) (.empty 3270891 3350990 0 0 0 0))))) (.empty 3179415 3346030 0 0 0 0)) (.empty 3333900 3492766 0 0 0 0)) (.empty 3147740 3470576 0 0 0 0))))

def tree_bulk5l : BulkTree :=
  (.prune 2776981 3492766 4122 158656 640773 1595460 tree_bulk5lp)

def tree_bulk5 : BulkTree :=
  (.splitU 409600 tree_bulk5l (.empty 2689704 3436001 5198 158656 0 0))

def tree_cornerB : BTree :=
  (.prune 3501082 3632374 2419140 2597930 (.splitT 340787 (.prune 3502471 3632374 2420153 2536979 (.splitV 52429 (.splitT 170393 (.leaf 3569751 3632374 2421300 2459747) (.prune 3569662 3632374 2421237 2471735 (.splitV 26214 (.splitT 255590 (.leaf 3601578 3632374 2421505 2441907) (.leaf 3601565 3632374 2421496 2444832)) (.splitT 255590 (.leaf 3569714 3601589 2435654 2462500) (.leaf 3569662 3601580 2438422 2468430))))) (.splitT 170393 (.leaf 3502818 3569782 2435495 2499039) (.prune 3502471 3569753 2446095 2523523 (.splitV 78643 (.splitT 255590 (.leaf 3536756 3569753 2449895 2483304) (.leaf 3536641 3569716 2455437 2492292)) (.splitT 255590 (.leaf 3502673 3536840 2464215 2504314) (.leaf 3502471 3536758 2472535 2516415))))))) (.prune 3501082 3632374 2419161 2574365 (.splitV 52429 (.splitT 511181 (.prune 3569515 3632374 2421135 2484095 (.splitV 26214 (.splitT 425984 (.leaf 3601548 3632374 2421484 2447785) (.leaf 3601528 3632374 2421471 2450757)) (.splitT 425984 (.leaf 3569596 3601567 2441188 2474435) (.leaf 3569515 3601550 2443953 2480518)))) (.splitV 26214 (.prune 3601476 3632374 2421435 2454229 (.splitT 596378 (.leaf 3601503 3632374 2421454 2453754) (.leaf 3601476 3632374 2421435 2452807))) (.splitT 596378 (.leaf 3569419 3601530 2446721 2486684) (.leaf 3569309 3601506 2450632 2485581)))) (.splitT 511181 (.prune 3501892 3569665 2456692 2549344 (.splitV 78643 (.splitT 425984 (.leaf 3536493 3569665 2461011 2501444) (.leaf 3536313 3569598 2466616 2510766)) (.splitT 425984 (.leaf 3502210 3536643 2480939 2528808) (.leaf 3501892 3536495 2489432 2541491)))) (.splitV 78643 (.prune 3535853 3569517 2471193 2524225 (.splitT 596378 (.leaf 3536099 3569517 2472253 2520262) (.leaf 3535853 3569422 2479942 2519880))) (.prune 3501082 3536315 2495932 2561701 (.splitT 596378 (.prune 3501516 3536315 2498015 2554479 (.splitV 91750 (.leaf 3518968 3536315 2499106 2536213) (.leaf 3501516 3519259 2512256 2553205))) (.leaf 3501082 3536101 2509315 2555818)))))))))


set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma ok_all :
    allWords = allWordsL ∧
    checkCornerABox 2095547 2178791 257707 286895 2014189 2117562 = true ∧
    checkPart ⟨163840, 655360⟩ ⟨550000, 944128⟩ allWordsL tree_bulk5 [true] = true ∧
    checkPart ⟨0, 163840⟩ ⟨747064, 944128⟩ allWordsL tree_bulk1b [true, false, false] = true ∧
    checkPart ⟨163840, 655360⟩ ⟨550000, 944128⟩ allWordsL tree_bulk5 [false, true] = true ∧
    checkPart ⟨480000, 568000⟩ ⟨280576, 415000⟩ allWordsL tree_bulk4a1 [false] = true ∧
    checkBulkTree ⟨0, 163840⟩ ⟨550000, 747064⟩ allWordsL tree_bulk1a = true ∧
    checkPart ⟨410000, 480000⟩ ⟨280576, 415000⟩ allWordsL tree_bulk3b1 [false] = true ∧
    checkBulkTree ⟨568000, 655360⟩ ⟨280576, 550000⟩ allWordsL tree_bulk4b = true ∧
    checkBulkTree ⟨410000, 480000⟩ ⟨415000, 550000⟩ allWordsL tree_bulk3b2 = true ∧
    checkBulkTree ⟨0, 163840⟩ ⟨280576, 550000⟩ allWordsL tree_bulk0 = true ∧
    checkPart ⟨163840, 340000⟩ ⟨280576, 550000⟩ allWordsL tree_bulk2 [true] = true ∧
    checkPart ⟨480000, 568000⟩ ⟨280576, 415000⟩ allWordsL tree_bulk4a1 [true, false] = true ∧
    checkPart ⟨480000, 568000⟩ ⟨280576, 415000⟩ allWordsL tree_bulk4a1 [true, true] = true ∧
    checkPart ⟨340000, 410000⟩ ⟨280576, 550000⟩ allWordsL tree_bulk3a [false] = true ∧
    checkPart ⟨340000, 410000⟩ ⟨280576, 550000⟩ allWordsL tree_bulk3a [true] = true ∧
    checkPart ⟨410000, 480000⟩ ⟨280576, 415000⟩ allWordsL tree_bulk3b1 [true, false] = true ∧
    checkPart ⟨163840, 340000⟩ ⟨280576, 550000⟩ allWordsL tree_bulk2 [false] = true ∧
    checkPart ⟨0, 163840⟩ ⟨747064, 944128⟩ allWordsL tree_bulk1b [true, true] = true ∧
    checkPart ⟨410000, 480000⟩ ⟨280576, 415000⟩ allWordsL tree_bulk3b1 [true, true] = true ∧
    checkPart ⟨0, 163840⟩ ⟨747064, 944128⟩ allWordsL tree_bulk1b [false] = true ∧
    checkBulkTree ⟨480000, 568000⟩ ⟨415000, 550000⟩ allWordsL tree_bulk4a2 = true ∧
    checkPart ⟨163840, 655360⟩ ⟨550000, 944128⟩ allWordsL tree_bulk5 [false, false] = true ∧
    checkPart ⟨0, 163840⟩ ⟨747064, 944128⟩ allWordsL tree_bulk1b [true, false, true] = true ∧
    checkBTree ⟨0, 104858⟩ ⟨0, 681575⟩ allWordsL tree_cornerB = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/- ### Part 1: Planar geometry, D5 normalization, and exact algebraic identities -/

private lemma dsq_eq (p q : ℝ²) : dsq p q = dist p q ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [dsq, Real.dist_eq]

private lemma dsq_comm (p q : ℝ²) : dsq p q = dsq q p := by
  unfold dsq; ring

private lemma dsq_self (p : ℝ²) : dsq p p = 0 := by
  unfold dsq; ring

private lemma collinear_of_cross_zero (o e f : ℝ²) (hoe : o ≠ e) (he : cross o e f = 0) :
    Collinear ℝ ({o, e, f} : Set ℝ²) := by
  apply (collinear_iff_of_mem (k := ℝ) (Set.mem_insert o ({e, f} : Set ℝ²))).mpr
  refine ⟨e - o, ?_⟩
  intro x hx
  rcases hx with h | h | h
  · exact ⟨0, by simp [h]⟩
  · exact ⟨1, by simp [h]⟩
  · have hx' : x = f := h
    subst x
    dsimp [cross] at he
    have hev (i : Fin 2) (k : ℝ) : (k • (e - o) +ᵥ o) i = k * (e i - o i) + o i := rfl
    have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by intro i; fin_cases i <;> simp
    by_cases h0 : e 0 - o 0 = 0
    · have h1 : e 1 - o 1 ≠ 0 := by
        intro h1; apply hoe; ext i; rcases hfin2 i with rfl | rfl <;> linarith
      refine ⟨(f 1 - o 1) / (e 1 - o 1), ?_⟩
      ext i; rw [hev]; rcases hfin2 i with rfl | rfl
      · change f 0 = (f 1 - o 1) / (e 1 - o 1) * (e 0 - o 0) + o 0
        rw [h0, mul_zero, zero_add]
        have hh : f 0 - o 0 = 0 :=
          (mul_eq_zero.mp (by linear_combination -he + (f 1 - o 1) * h0 :
            (e 1 - o 1) * (f 0 - o 0) = 0)).resolve_left h1
        linarith
      · change f 1 = (f 1 - o 1) / (e 1 - o 1) * (e 1 - o 1) + o 1
        field_simp [h1]; ring
    · refine ⟨(f 0 - o 0) / (e 0 - o 0), ?_⟩
      ext i; rw [hev]; rcases hfin2 i with rfl | rfl
      · change f 0 = (f 0 - o 0) / (e 0 - o 0) * (e 0 - o 0) + o 0
        field_simp [h0]; ring
      · change f 1 = (f 0 - o 0) / (e 0 - o 0) * (e 1 - o 1) + o 1
        field_simp [h0]; linear_combination he

private lemma collinear_of_bisector (q1 q2 u v w : ℝ²) (hq : q1 ≠ q2) (huv : u ≠ v)
    (hu : dsq q1 u = dsq q2 u) (hv : dsq q1 v = dsq q2 v) (hw : dsq q1 w = dsq q2 w) :
    Collinear ℝ ({u, v, w} : Set ℝ²) := by
  apply collinear_of_cross_zero u v w huv
  unfold dsq at hu hv hw
  have h1 : 2 * (q2 0 - q1 0) * (v 0 - u 0) + 2 * (q2 1 - q1 1) * (v 1 - u 1) = 0 := by
    linear_combination hv - hu
  have h2 : 2 * (q2 0 - q1 0) * (w 0 - u 0) + 2 * (q2 1 - q1 1) * (w 1 - u 1) = 0 := by
    linear_combination hw - hu
  have hc0 : (q2 0 - q1 0) * cross u v w = 0 := by
    unfold cross; linear_combination (w 1 - u 1) / 2 * h1 - (v 1 - u 1) / 2 * h2
  have hc1 : (q2 1 - q1 1) * cross u v w = 0 := by
    unfold cross; linear_combination -(w 0 - u 0) / 2 * h1 + (v 0 - u 0) / 2 * h2
  by_cases h0 : q2 0 - q1 0 = 0
  · have hq1 : q2 1 - q1 1 ≠ 0 := by
      intro h1'; apply hq; ext i; fin_cases i <;> simp <;> linarith
    exact (mul_eq_zero.mp hc1).resolve_left hq1
  · exact (mul_eq_zero.mp hc0).resolve_left h0

private lemma nonTrilinear_triple {A : Finset ℝ²} (hNT : NonTrilinear (A : Set ℝ²))
    {u v w : ℝ²} (hu : u ∈ A) (hv : v ∈ A) (hw : w ∈ A)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ¬ Collinear ℝ ({u, v, w} : Set ℝ²) := by
  exact hNT (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) (Finset.mem_coe.mpr hw) huv hvw huw

private lemma hamming_le_two {A : Finset ℝ²} (hNT : NonTrilinear (A : Set ℝ²))
    {p : Fin 5 → ℝ²} (hpA : ∀ i, p i ∈ A) (hp : Function.Injective p)
    {s : ℝ} (hs : 0 < s) {x y : ℝ²} (hxy : x ≠ y) :
    (Finset.univ.filter (fun k : Fin 5 => s * dsq (p k) x = s * dsq (p k) y)).card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hgt
  rw [Finset.card_eq_three] at ht_card
  obtain ⟨k1, k2, k3, h12, h13, h23, rfl⟩ := ht_card
  have hmem : ∀ k ∈ ({k1, k2, k3} : Finset (Fin 5)), dsq x (p k) = dsq y (p k) := by
    intro k hk
    have hf := (Finset.mem_filter.mp (ht_sub hk)).2
    have h1 := mul_left_cancel₀ (ne_of_gt hs) hf
    rw [dsq_comm x (p k), dsq_comm y (p k)]; exact h1
  have hcol := collinear_of_bisector x y (p k1) (p k2) (p k3) hxy
    (fun h => h12 (hp h))
    (hmem k1 (by simp)) (hmem k2 (by simp)) (hmem k3 (by simp))
  exact nonTrilinear_triple hNT (hpA k1) (hpA k2) (hpA k3)
    (fun h => h12 (hp h)) (fun h => h13 (hp h)) (fun h => h23 (hp h)) hcol

private lemma gram_identity (o e f x y : ℝ²) (s : ℝ) :
    gram (s * dsq o e) (s * dsq o f) (s * dsq e f)
      (s * dsq o x) (s * dsq e x) (s * dsq f x)
      (s * dsq o y) (s * dsq e y) (s * dsq f y) (s * dsq x y) = 0 := by
  unfold gram area dsq; ring

private lemma PentData.hedge_rev {p : Fin 5 → ℝ²} {s : ℝ} {w : Fin 5 → ℝ}
    (h : PentData p s w) (i : Fin 5) : s * dsq (p (i + 1)) (p i) = 1 := by
  rw [dsq_comm]; exact h.hedge i

private lemma PentData.hchord_rev {p : Fin 5 → ℝ²} {s : ℝ} {w : Fin 5 → ℝ}
    (h : PentData p s w) (i : Fin 5) : s * dsq (p (i + 2)) (p i) = w i := by
  rw [dsq_comm]; exact h.hchord i

private lemma gram_identity_eq {o e f x y : ℝ²} {s a b c d0 d1 d2 e0 e1 e2 h : ℝ}
    (ha : s * dsq o e = a) (hb : s * dsq o f = b) (hc : s * dsq e f = c)
    (hd0 : s * dsq o x = d0) (hd1 : s * dsq e x = d1) (hd2 : s * dsq f x = d2)
    (he0 : s * dsq o y = e0) (he1 : s * dsq e y = e1) (he2 : s * dsq f y = e2)
    (hh : s * dsq x y = h) :
    gram a b c d0 d1 d2 e0 e1 e2 h = 0 := by
  subst ha hb hc hd0 hd1 hd2 he0 he1 he2 hh
  exact gram_identity o e f x y s

private lemma gram_to_Q (wi wi1 wi3 : ℝ)
    (hg : gram 1 1 wi wi1 wi3 1 wi1 wi3 1 0 = 0) :
    wi * wi1 * (wi + wi1 - 3 - wi3) + (1 - wi3) ^ 2 = 0 := by
  unfold gram area at hg; linear_combination hg / 2

private lemma gram_to_E_tri (wi d0 d1 d2 : ℝ)
    (hg : gram 1 1 wi d1 d0 d2 d1 d0 d2 0 = 0) :
    wi * (4 - wi) * d1 - (d0 - d2) ^ 2 - wi * (1 + d1 - d0) * (1 + d1 - d2) = 0 := by
  unfold gram area at hg; linear_combination -hg / 2

private lemma gram_to_L (wi wi1 wi3 d0 d1 d2 d3 : ℝ)
    (hg : gram 1 1 wi wi1 wi3 1 d1 d0 d2 d3 = 0) :
    (2 - 2 * wi3 + wi * wi1) * d0
      + wi * (3 - wi - 2 * wi1 + wi3) * d1
      + (wi * wi1 - (2 - wi) * (1 - wi3)) * d2
      - wi * (4 - wi) * d3
      - wi * (1 - wi3 - 2 * wi1 + wi * wi1) = 0 := by
  unfold gram area at hg; linear_combination -hg

private lemma pent_Q {p : Fin 5 → ℝ²} {s : ℝ} {w : Fin 5 → ℝ}
    (h : PentData p s w) (i : Fin 5) :
    w i * w (i + 1) * (w i + w (i + 1) - 3 - w (i + 3)) + (1 - w (i + 3)) ^ 2 = 0 := by
  have h1 : s * dsq (p (i + 1)) (p i) = 1 := h.hedge_rev i
  have h2 : s * dsq (p (i + 1)) (p (i + 2)) = 1 := by
    have := h.hedge (i + 1); rwa [show (i + 1) + 1 = i + 2 by fin_cases i <;> decide] at this
  have h3 : s * dsq (p i) (p (i + 2)) = w i := h.hchord i
  have h4 : s * dsq (p (i + 1)) (p (i + 3)) = w (i + 1) := by
    have := h.hchord (i + 1); rwa [show (i + 1) + 2 = i + 3 by fin_cases i <;> decide] at this
  have h5 : s * dsq (p i) (p (i + 3)) = w (i + 3) := by
    rw [dsq_comm]
    have := h.hchord (i + 3); rwa [show (i + 3) + 2 = i by fin_cases i <;> decide] at this
  have h6 : s * dsq (p (i + 2)) (p (i + 3)) = 1 := by
    have := h.hedge (i + 2); rwa [show (i + 2) + 1 = i + 3 by fin_cases i <;> decide] at this
  have h7 : s * dsq (p (i + 3)) (p (i + 3)) = 0 := by rw [dsq_self, mul_zero]
  exact gram_to_Q (w i) (w (i + 1)) (w (i + 3)) (gram_identity_eq h1 h2 h3 h4 h5 h6 h4 h5 h6 h7)

private lemma pent_E_tri {p : Fin 5 → ℝ²} {s : ℝ} {w : Fin 5 → ℝ}
    (h : PentData p s w) (x : ℝ²) (i : Fin 5) :
    let d := fun k : Fin 5 => s * dsq (p k) x
    w i * (4 - w i) * d (i + 1) - (d i - d (i + 2)) ^ 2
      - w i * (1 + d (i + 1) - d i) * (1 + d (i + 1) - d (i + 2)) = 0 := by
  intro d
  have h1 : s * dsq (p (i + 1)) (p i) = 1 := h.hedge_rev i
  have h2 : s * dsq (p (i + 1)) (p (i + 2)) = 1 := by
    have := h.hedge (i + 1); rwa [show (i + 1) + 1 = i + 2 by fin_cases i <;> decide] at this
  have h3 : s * dsq (p i) (p (i + 2)) = w i := h.hchord i
  have h4 : s * dsq x x = 0 := by rw [dsq_self, mul_zero]
  exact gram_to_E_tri (w i) (d i) (d (i + 1)) (d (i + 2))
    (gram_identity_eq h1 h2 h3 rfl rfl rfl rfl rfl rfl h4)

private lemma pent_E_sym {p : Fin 5 → ℝ²} {s : ℝ} {w : Fin 5 → ℝ}
    (h : PentData p s w) (x : ℝ²) (i : Fin 5)
    (heq : s * dsq (p i) x = s * dsq (p (i + 2)) x) :
    (4 - w i) * (s * dsq (p (i + 1)) x) - (1 + s * dsq (p (i + 1)) x - s * dsq (p i) x) ^ 2 = 0 := by
  have he := pent_E_tri h x i
  dsimp only at he
  rw [← heq] at he
  have hw := ne_of_gt (h.hw0 i)
  apply mul_left_cancel₀ hw
  linear_combination he

private lemma pent_L {p : Fin 5 → ℝ²} {s : ℝ} {w : Fin 5 → ℝ}
    (h : PentData p s w) (x : ℝ²) (i : Fin 5) :
    let d := fun k : Fin 5 => s * dsq (p k) x
    (2 - 2 * w (i + 3) + w i * w (i + 1)) * d i
      + w i * (3 - w i - 2 * w (i + 1) + w (i + 3)) * d (i + 1)
      + (w i * w (i + 1) - (2 - w i) * (1 - w (i + 3))) * d (i + 2)
      - w i * (4 - w i) * d (i + 3)
      - w i * (1 - w (i + 3) - 2 * w (i + 1) + w i * w (i + 1)) = 0 := by
  intro d
  have h1 : s * dsq (p (i + 1)) (p i) = 1 := h.hedge_rev i
  have h2 : s * dsq (p (i + 1)) (p (i + 2)) = 1 := by
    have := h.hedge (i + 1); rwa [show (i + 1) + 1 = i + 2 by fin_cases i <;> decide] at this
  have h3 : s * dsq (p i) (p (i + 2)) = w i := h.hchord i
  have h4 : s * dsq (p (i + 1)) (p (i + 3)) = w (i + 1) := by
    have := h.hchord (i + 1); rwa [show (i + 1) + 2 = i + 3 by fin_cases i <;> decide] at this
  have h5 : s * dsq (p i) (p (i + 3)) = w (i + 3) := by
    rw [dsq_comm]
    have := h.hchord (i + 3); rwa [show (i + 3) + 2 = i by fin_cases i <;> decide] at this
  have h6 : s * dsq (p (i + 2)) (p (i + 3)) = 1 := by
    have := h.hedge (i + 2); rwa [show (i + 2) + 1 = i + 3 by fin_cases i <;> decide] at this
  exact gram_to_L (w i) (w (i + 1)) (w (i + 3)) (d i) (d (i + 1)) (d (i + 2)) (d (i + 3))
    (gram_identity_eq h1 h2 h3 h4 h5 h6 rfl rfl rfl rfl)

private lemma strict_order_from_Q {p : Fin 5 → ℝ²} {s : ℝ} {w : Fin 5 → ℝ}
    (h : PentData p s w) (h01 : w 1 < w 0) (h14 : w 4 < w 1) :
    w 3 < w 2 ∧ w 2 < w 4 := by
  have hQ0 := pent_Q h 0
  have hQ2 := pent_Q h 2
  have hQ3 := pent_Q h 3
  have hQ4 := pent_Q h 4
  simp only [show (0 : Fin 5) + 1 = 1 by decide, show (0 : Fin 5) + 3 = 3 by decide,
    show (2 : Fin 5) + 1 = 3 by decide, show (2 : Fin 5) + 3 = 0 by decide,
    show (3 : Fin 5) + 1 = 4 by decide, show (3 : Fin 5) + 3 = 1 by decide,
    show (4 : Fin 5) + 1 = 0 by decide, show (4 : Fin 5) + 3 = 2 by decide] at hQ0 hQ2 hQ3 hQ4
  have hw00 := h.hw0 0; have hw01 := h.hw1 0
  have hw10 := h.hw0 1; have hw11 := h.hw1 1
  have hw20 := h.hw0 2; have hw21 := h.hw1 2
  have hw30 := h.hw0 3; have hw31 := h.hw1 3
  have hw40 := h.hw0 4; have hw41 := h.hw1 4
  have h24 : w 2 < w 4 := by
    by_contra hge
    push Not at hge
    have hdiff1 : (1 - w 0) ^ 2 < (1 - w 1) ^ 2 := by nlinarith only [h01, hw01, hw11]
    have hdiff2 : w 3 * w 4 * (3 + w 1 - w 3 - w 4) < w 3 * w 2 * (3 + w 0 - w 3 - w 2) := by
      have hsub : w 2 * (3 + w 0 - w 3 - w 2) - w 4 * (3 + w 1 - w 3 - w 4) =
          (w 2 - w 4) * (3 + w 0 - w 3 - w 2 - w 4) + w 4 * (w 0 - w 1) := by ring
      have hpos1 : 0 < 3 + w 0 - w 3 - w 2 - w 4 := by linarith
      have hpos2 : 0 < w 2 * (3 + w 0 - w 3 - w 2) - w 4 * (3 + w 1 - w 3 - w 4) := by
        nlinarith only [hsub, hge, hpos1, hw40, h01]
      nlinarith only [hpos2, hw30]
    nlinarith only [hQ2, hQ3, hdiff1, hdiff2]
  have h32 : w 3 < w 2 := by
    by_contra hge
    push Not at hge
    have hdiff1 : (1 - w 3) ^ 2 ≤ (1 - w 2) ^ 2 := by nlinarith only [hge, hw21, hw31]
    have hdiff2 : w 0 * w 4 * (3 + w 2 - w 0 - w 4) < w 0 * w 1 * (3 + w 3 - w 0 - w 1) := by
      have hsub : w 1 * (3 + w 3 - w 0 - w 1) - w 4 * (3 + w 2 - w 0 - w 4) =
          (w 1 - w 4) * (3 + w 3 - w 0 - w 1 - w 4) + w 4 * (w 3 - w 2) := by ring
      have hpos1 : 0 < 3 + w 3 - w 0 - w 1 - w 4 := by linarith
      have hpos2 : 0 < w 1 * (3 + w 3 - w 0 - w 1) - w 4 * (3 + w 2 - w 0 - w 4) := by
        nlinarith only [hsub, h14, hpos1, hw40, hge]
      nlinarith only [hpos2, hw00]
    nlinarith only [hQ0, hQ4, hdiff1, hdiff2]
  exact ⟨h32, h24⟩

private lemma pent_u_w4_bounds {p : Fin 5 → ℝ²} {s : ℝ} {w : Fin 5 → ℝ}
    (h : NormPent p s w) :
    0 < Real.sqrt (w 3) ∧ Real.sqrt (w 3) ≤ 655360 / 1048576 ∧
    280576 / 1048576 ≤ w 4 ∧ w 4 < 1 ∧
    (943718 / 1048576 ≤ w 4 → Real.sqrt (w 3) / (1 - w 4) ≤ 681575 / 1048576) := by
  have hw00 := h.hw0 0; have hw01 := h.hw1 0
  have hw10 := h.hw0 1; have hw11 := h.hw1 1
  have hw20 := h.hw0 2; have hw21 := h.hw1 2
  have hw30 := h.hw0 3; have hw31 := h.hw1 3
  have hw40 := h.hw0 4; have hw41 := h.hw1 4
  have hQ0 := pent_Q h.toPentData 0
  have hQ1 := pent_Q h.toPentData 1
  simp only [show (0 : Fin 5) + 1 = 1 by decide, show (0 : Fin 5) + 3 = 3 by decide,
    show (1 : Fin 5) + 1 = 2 by decide, show (1 : Fin 5) + 3 = 4 by decide] at hQ0 hQ1
  have hu_pos : 0 < Real.sqrt (w 3) := Real.sqrt_pos.mpr hw30
  have hw3_lt : w 3 ^ 2 - 3 * w 3 + 1 > 0 := by
    by_contra hle
    push Not at hle
    have h1 : w 3 < w 0 := by linarith [h.h01, h.h14, h.h42, h.h23]
    have h2 : w 3 < w 1 := by linarith [h.h14, h.h42, h.h23]
    have hmono : w 3 * w 3 * (3 - w 3) < w 0 * w 1 * (3 + w 3 - w 0 - w 1) := by
      have hid : w 0 * w 1 * (3 + w 3 - w 0 - w 1) - w 3 * w 3 * (3 - w 3) =
          (w 0 - w 3) * w 1 * (3 + w 3 - w 0 - w 1 - w 3)
          + w 3 * (w 1 - w 3) * (3 - w 3 - w 1) := by ring
      have ha : 0 < 3 + w 3 - w 0 - w 1 - w 3 := by linarith
      have hb : 0 < 3 - w 3 - w 1 := by linarith
      have hp1 : 0 < (w 0 - w 3) * w 1 * (3 + w 3 - w 0 - w 1 - w 3) :=
        mul_pos (mul_pos (by linarith) hw10) ha
      have hp2 : 0 < w 3 * (w 1 - w 3) * (3 - w 3 - w 1) :=
        mul_pos (mul_pos hw30 (by linarith)) hb
      linarith
    have hfac : w 3 * w 3 * (3 - w 3) - (1 - w 3) ^ 2 = -(w 3 + 1) * (w 3 ^ 2 - 3 * w 3 + 1) := by ring
    nlinarith only [hQ0, hmono, hfac, hle, hw30]
  have hu_hi : Real.sqrt (w 3) ≤ 655360 / 1048576 := by
    rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    · have : w 3 < (655360 / 1048576 : ℝ) ^ 2 := by nlinarith only [hw3_lt, hw31]
      linarith
  have hw4_lo : (280576 / 1048576 : ℝ) ≤ w 4 := by
    have hmono : w 1 * w 2 * (3 + w 4 - w 1 - w 2) < 1 * w 4 * (3 + w 4 - 1 - w 4) := by
      have hid : 1 * w 4 * (3 + w 4 - 1 - w 4) - w 1 * w 2 * (3 + w 4 - w 1 - w 2) =
          (1 - w 1) * w 4 * (2 - w 1)
          + w 1 * (w 4 - w 2) * (3 + w 4 - w 1 - w 4 - w 2) := by ring
      have ha : 0 < 2 - w 1 := by linarith
      have hb : 0 < 3 + w 4 - w 1 - w 4 - w 2 := by linarith [h.h42]
      have hp1 : 0 < (1 - w 1) * w 4 * (2 - w 1) := mul_pos (mul_pos (by linarith) hw40) ha
      have hp2 : 0 < w 1 * (w 4 - w 2) * (3 + w 4 - w 1 - w 4 - w 2) :=
        mul_pos (mul_pos hw10 (by linarith [h.h42])) hb
      linarith
    have hq : w 4 ^ 2 - 4 * w 4 + 1 < 0 := by nlinarith only [hQ1, hmono]
    nlinarith only [hq, hw41]
  refine ⟨hu_pos, hu_hi, hw4_lo, hw41, ?_⟩
  intro h90
  have hv_pos : 0 < 1 - w 4 := by linarith
  have hw2_small : w 2 ≤ 1 / 100 := by
    have hprod : (1 - w 4) ^ 2 ≤ (104858 / 1048576 : ℝ) ^ 2 := by nlinarith only [h90, hw41]
    have hlb : (943718 / 1048576 : ℝ) * (3 + 943718 / 1048576 - 1 - 1) * w 2
        ≤ w 1 * w 2 * (3 + w 4 - w 1 - w 2) := by
      have hc : (3 + 943718 / 1048576 - 1 - 1 : ℝ) ≤ 3 + w 4 - w 1 - w 2 := by linarith [h90, hw11, hw21]
      have h12 : (943718 / 1048576 : ℝ) * w 2 ≤ w 1 * w 2 := by nlinarith only [h90, h.h14, hw20]
      have h12' : (943718 / 1048576 : ℝ) * w 2 * (3 + 943718 / 1048576 - 1 - 1)
          ≤ w 1 * w 2 * (3 + w 4 - w 1 - w 2) :=
        mul_le_mul h12 hc (by norm_num) (mul_nonneg (le_of_lt hw10) (le_of_lt hw20))
      linarith
    nlinarith only [hQ1, hprod, hlb]
  have hw3_bound : w 3 ≤ (681575 / 1048576 : ℝ) ^ 2 * (1 - w 4) ^ 2 := by
    have hc : (3 + 943718 / 1048576 - 1 - 1 / 100 : ℝ) ≤ 3 + w 4 - w 1 - w 2 := by
      linarith [h90, hw11, hw2_small]
    have hlb : (943718 / 1048576 : ℝ) * (3 + 943718 / 1048576 - 1 - 1 / 100) * w 3
        ≤ w 1 * w 2 * (3 + w 4 - w 1 - w 2) := by
      have h12 : (943718 / 1048576 : ℝ) * w 3 ≤ w 1 * w 2 := by nlinarith only [h90, h.h14, h.h23, hw30]
      have h12' : (943718 / 1048576 : ℝ) * w 3 * (3 + 943718 / 1048576 - 1 - 1 / 100)
          ≤ w 1 * w 2 * (3 + w 4 - w 1 - w 2) :=
        mul_le_mul h12 hc (by norm_num) (mul_nonneg (le_of_lt hw10) (le_of_lt hw20))
      linarith
    nlinarith only [hQ1, hlb]
  rw [div_le_iff₀ hv_pos, Real.sqrt_le_iff]
  constructor
  · positivity
  · nlinarith only [hw3_bound]

private lemma onaxis_unique {p : Fin 5 → ℝ²} {s : ℝ} {w : Fin 5 → ℝ}
    (h : PentData p s w) {x y : ℝ²}
    (hx0 : s * dsq (p 0) x = w 3) (hx3 : s * dsq (p 3) x = w 3) (hx4 : s * dsq (p 4) x < 1)
    (hy0 : s * dsq (p 0) y = w 3) (hy3 : s * dsq (p 3) y = w 3) (hy4 : s * dsq (p 4) y < 1) :
    x = y := by
  set m0 := (p 0 0 + p 3 0) / 2
  set m1 := (p 0 1 + p 3 1) / 2
  set a0 := p 0 0 - p 3 0
  set a1 := p 0 1 - p 3 1
  set b0 := p 4 0 - m0
  set b1 := p 4 1 - m1
  have h30 : s * dsq (p 3) (p 0) = w 3 := by
    have := h.hchord 3; rwa [show (3 : Fin 5) + 2 = 0 by decide] at this
  have ha_sq : s * (a0 ^ 2 + a1 ^ 2) = w 3 := by
    dsimp [a0, a1]; rw [← h30]; unfold dsq; ring
  have h40 : s * dsq (p 4) (p 0) = 1 := h.hedge 4
  have h43 : s * dsq (p 4) (p 3) = 1 := h.hedge_rev 3
  have hb_orth : a0 * b0 + a1 * b1 = 0 := by
    have hsub : s * (dsq (p 4) (p 0) - dsq (p 4) (p 3)) = 0 := by
      rw [mul_sub, h40, h43, sub_self]
    have hlin : dsq (p 4) (p 0) - dsq (p 4) (p 3) = -2 * (a0 * b0 + a1 * b1) := by
      dsimp [dsq, a0, a1, b0, b1, m0, m1]; ring
    rw [hlin] at hsub
    nlinarith only [h.hs, hsub]
  have hb_sq : s * (b0 ^ 2 + b1 ^ 2) = 1 - w 3 / 4 := by
    have hsum : s * (dsq (p 4) (p 0) + dsq (p 4) (p 3)) = 2 := by
      rw [mul_add, h40, h43]; norm_num
    have hlin : dsq (p 4) (p 0) + dsq (p 4) (p 3) = 2 * (b0 ^ 2 + b1 ^ 2) + (a0 ^ 2 + a1 ^ 2) / 2 := by
      dsimp [dsq, a0, a1, b0, b1, m0, m1]; ring
    rw [hlin] at hsum
    nlinarith only [hsum, ha_sq]
  have h_pt : ∀ z : ℝ², s * dsq (p 0) z = w 3 → s * dsq (p 3) z = w 3 → s * dsq (p 4) z < 1 →
      ∃ t : ℝ, 0 < t ∧ t ^ 2 * (1 - w 3 / 4) = 3 * w 3 / 4 ∧
        z 0 - m0 = t * b0 ∧ z 1 - m1 = t * b1 := by
    intro z hz0 hz3 hz4
    set c0 := z 0 - m0
    set c1 := z 1 - m1
    have hc_orth : a0 * c0 + a1 * c1 = 0 := by
      have hsub : s * (dsq (p 0) z - dsq (p 3) z) = 0 := by rw [mul_sub, hz0, hz3, sub_self]
      have hlin : dsq (p 0) z - dsq (p 3) z = -2 * (a0 * c0 + a1 * c1) := by
        dsimp [dsq, a0, a1, c0, c1, m0, m1]; ring
      rw [hlin] at hsub; nlinarith only [h.hs, hsub]
    have hc_sq : s * (c0 ^ 2 + c1 ^ 2) = 3 * w 3 / 4 := by
      have hsum : s * (dsq (p 0) z + dsq (p 3) z) = 2 * w 3 := by rw [mul_add, hz0, hz3]; ring
      have hlin : dsq (p 0) z + dsq (p 3) z = 2 * (c0 ^ 2 + c1 ^ 2) + (a0 ^ 2 + a1 ^ 2) / 2 := by
        dsimp [dsq, a0, a1, c0, c1, m0, m1]; ring
      rw [hlin] at hsum; nlinarith only [hsum, ha_sq]
    have hdet : b0 * c1 - b1 * c0 = 0 := by
      have h1 : a0 * (b0 * c1 - b1 * c0) = 0 := by linear_combination c1 * hb_orth - b1 * hc_orth
      have h2 : a1 * (b0 * c1 - b1 * c0) = 0 := by linear_combination -c0 * hb_orth + b0 * hc_orth
      have hne : a0 ^ 2 + a1 ^ 2 ≠ 0 := by nlinarith only [ha_sq, h.hs, h.hw0 3]
      have h3 : (a0 ^ 2 + a1 ^ 2) * (b0 * c1 - b1 * c0) = 0 := by linear_combination a0 * h1 + a1 * h2
      exact (mul_eq_zero.mp h3).resolve_left hne
    have hb_ne : b0 ^ 2 + b1 ^ 2 ≠ 0 := by nlinarith only [hb_sq, h.hs, h.hw1 3]
    set t := (b0 * c0 + b1 * c1) / (b0 ^ 2 + b1 ^ 2)
    have htc0 : c0 = t * b0 := by
      dsimp [t]; field_simp [hb_ne]; linear_combination -b1 * hdet
    have htc1 : c1 = t * b1 := by
      dsimp [t]; field_simp [hb_ne]; linear_combination b0 * hdet
    have ht_sq : t ^ 2 * (1 - w 3 / 4) = 3 * w 3 / 4 := by
      have hcs : s * (c0 ^ 2 + c1 ^ 2) = t ^ 2 * (s * (b0 ^ 2 + b1 ^ 2)) := by
        rw [htc0, htc1]; ring
      rw [hc_sq, hb_sq] at hcs; exact hcs.symm
    have hd4 : s * dsq (p 4) z = (t - 1) ^ 2 * (1 - w 3 / 4) := by
      have hlin : dsq (p 4) z = (c0 - b0) ^ 2 + (c1 - b1) ^ 2 := by
        dsimp [dsq, b0, b1, c0, c1, m0, m1]; ring
      rw [hlin, htc0, htc1]
      have : s * ((t * b0 - b0) ^ 2 + (t * b1 - b1) ^ 2) = (t - 1) ^ 2 * (s * (b0 ^ 2 + b1 ^ 2)) := by ring
      rw [this, hb_sq]
    have ht_pos : 0 < t := by
      by_contra hle; push Not at hle
      have h1 : 1 - w 3 / 4 > 0 := by linarith [h.hw1 3]
      have h2 : t ^ 2 + 1 ≤ (t - 1) ^ 2 := by
        have : (t - 1) ^ 2 - (t ^ 2 + 1) = -2 * t := by ring
        linarith
      have h3 : (t ^ 2 + 1) * (1 - w 3 / 4) ≤ (t - 1) ^ 2 * (1 - w 3 / 4) :=
        mul_le_mul_of_nonneg_right h2 (le_of_lt h1)
      have h4' : (t ^ 2 + 1) * (1 - w 3 / 4) = 1 + w 3 / 2 := by linear_combination ht_sq
      linarith [hd4, hz4, h3, h4', h.hw0 3]
    exact ⟨t, ht_pos, ht_sq, htc0, htc1⟩
  obtain ⟨tx, htxp, htxs, htx0, htx1⟩ := h_pt x hx0 hx3 hx4
  obtain ⟨ty, htyp, htys, hty0, hty1⟩ := h_pt y hy0 hy3 hy4
  have h1w : 1 - w 3 / 4 > 0 := by linarith [h.hw1 3]
  have htsq : tx ^ 2 = ty ^ 2 := by nlinarith only [htxs, htys, h1w]
  have hteq : tx = ty := by nlinarith only [htsq, htxp, htyp]
  ext i; fin_cases i
  · change x 0 = y 0; rw [hteq] at htx0; linarith [htx0, hty0]
  · change x 1 = y 1; rw [hteq] at htx1; linarith [htx1, hty1]

private lemma killer1 {p : Fin 5 → ℝ²} {s : ℝ} {w : Fin 5 → ℝ}
    (h : PentData p s w) (x : ℝ²) (k : Fin 5)
    (hxk : 0 < s * dsq (p k) x)
    (h1 : s * dsq (p (k + 4)) x = s * dsq (p (k + 1)) x)
    (h2 : s * dsq (p (k + 2)) x = w k)
    (h3 : s * dsq (p (k + 3)) x = w (k + 3)) : False := by
  have hs0 : s ≠ 0 := ne_of_gt h.hs
  have hk_ne : p k ≠ x := by
    intro heq; rw [heq, dsq_self, mul_zero] at hxk; linarith
  set vx0 := p k 0 - x 0; set vx1 := p k 1 - x 1
  set u0 := p (k + 4) 0 - p (k + 1) 0; set u1 := p (k + 4) 1 - p (k + 1) 1
  set v0 := p (k + 2) 0 - p (k + 3) 0; set v1 := p (k + 2) 1 - p (k + 3) 1
  have horth1 : vx0 * u0 + vx1 * u1 = 0 := by
    have he1 : s * dsq (p (k + 4)) (p k) = 1 := by
      have := h.hedge (k + 4); rwa [show (k + 4) + 1 = k by fin_cases k <;> decide] at this
    have he2 : s * dsq (p (k + 1)) (p k) = 1 := h.hedge_rev k
    have hsub : s * ((dsq (p (k + 4)) x - dsq (p (k + 1)) x)
        - (dsq (p (k + 4)) (p k) - dsq (p (k + 1)) (p k))) = 0 := by
      rw [mul_sub, mul_sub, mul_sub, h1, he1, he2]; ring
    have hlin : (dsq (p (k + 4)) x - dsq (p (k + 1)) x)
        - (dsq (p (k + 4)) (p k) - dsq (p (k + 1)) (p k)) = 2 * (vx0 * u0 + vx1 * u1) := by
      dsimp [dsq, vx0, vx1, u0, u1]; ring
    rw [hlin] at hsub; nlinarith only [h.hs, hsub]
  have horth2 : vx0 * v0 + vx1 * v1 = 0 := by
    have hc1 : s * dsq (p (k + 2)) (p k) = w k := h.hchord_rev k
    have hc2 : s * dsq (p (k + 3)) (p k) = w (k + 3) := by
      have := h.hchord (k + 3); rwa [show (k + 3) + 2 = k by fin_cases k <;> decide] at this
    have hsub : s * ((dsq (p (k + 2)) x - dsq (p (k + 3)) x)
        - (dsq (p (k + 2)) (p k) - dsq (p (k + 3)) (p k))) = 0 := by
      rw [mul_sub, mul_sub, mul_sub, h2, h3, hc1, hc2]; ring
    have hlin : (dsq (p (k + 2)) x - dsq (p (k + 3)) x)
        - (dsq (p (k + 2)) (p k) - dsq (p (k + 3)) (p k)) = 2 * (vx0 * v0 + vx1 * v1) := by
      dsimp [dsq, vx0, vx1, v0, v1]; ring
    rw [hlin] at hsub; nlinarith only [h.hs, hsub]
  have hdet : u0 * v1 - u1 * v0 = 0 := by
    have hne : vx0 ^ 2 + vx1 ^ 2 ≠ 0 := by
      have : s * (vx0 ^ 2 + vx1 ^ 2) = s * dsq (p k) x := by dsimp [vx0, vx1, dsq]
      nlinarith only [this, hxk, h.hs]
    have ha : vx0 * (u0 * v1 - u1 * v0) = 0 := by linear_combination v1 * horth1 - u1 * horth2
    have hb : vx1 * (u0 * v1 - u1 * v0) = 0 := by linear_combination -v0 * horth1 + u0 * horth2
    have hc : (vx0 ^ 2 + vx1 ^ 2) * (u0 * v1 - u1 * v0) = 0 := by linear_combination vx0 * ha + vx1 * hb
    exact (mul_eq_zero.mp hc).resolve_left hne
  have hu_sq : s * (u0 ^ 2 + u1 ^ 2) = w (k + 4) := by
    have := h.hchord (k + 4); rwa [show (k + 4) + 2 = k + 1 by fin_cases k <;> decide] at this
  have hv_sq : s * (v0 ^ 2 + v1 ^ 2) = 1 := by
    have := h.hedge (k + 2); rwa [show (k + 2) + 1 = k + 3 by fin_cases k <;> decide] at this
  have huv_dot : 2 * s * (u0 * v0 + u1 * v1) = 2 - w (k + 1) - w (k + 2) := by
    have h42 : s * dsq (p (k + 4)) (p (k + 2)) = w (k + 2) := by
      rw [dsq_comm]
      have := h.hchord (k + 2); rwa [show (k + 2) + 2 = k + 4 by fin_cases k <;> decide] at this
    have h13 : s * dsq (p (k + 1)) (p (k + 3)) = w (k + 1) := by
      have := h.hchord (k + 1); rwa [show (k + 1) + 2 = k + 3 by fin_cases k <;> decide] at this
    have h43 : s * dsq (p (k + 4)) (p (k + 3)) = 1 := by
      rw [dsq_comm]
      have := h.hedge (k + 3); rwa [show (k + 3) + 1 = k + 4 by fin_cases k <;> decide] at this
    have h12 : s * dsq (p (k + 1)) (p (k + 2)) = 1 := by
      have := h.hedge (k + 1); rwa [show (k + 1) + 1 = k + 2 by fin_cases k <;> decide] at this
    have hlin : 2 * (u0 * v0 + u1 * v1) =
        dsq (p (k + 4)) (p (k + 3)) + dsq (p (k + 1)) (p (k + 2))
        - dsq (p (k + 4)) (p (k + 2)) - dsq (p (k + 1)) (p (k + 3)) := by
      dsimp [dsq, u0, u1, v0, v1]; ring
    have : 2 * s * (u0 * v0 + u1 * v1) =
        s * dsq (p (k + 4)) (p (k + 3)) + s * dsq (p (k + 1)) (p (k + 2))
        - s * dsq (p (k + 4)) (p (k + 2)) - s * dsq (p (k + 1)) (p (k + 3)) := by
      linear_combination s * hlin
    rw [h43, h12, h42, h13] at this
    linarith
  have hlag : 4 * w (k + 4) = (2 - w (k + 1) - w (k + 2)) ^ 2 := by
    have hid : 4 * (s * (u0 ^ 2 + u1 ^ 2)) * (s * (v0 ^ 2 + v1 ^ 2))
        - (2 * s * (u0 * v0 + u1 * v1)) ^ 2 = 4 * s ^ 2 * (u0 * v1 - u1 * v0) ^ 2 := by ring
    rw [hu_sq, hv_sq, huv_dot, hdet] at hid
    nlinarith only [hid]
  have hQ := pent_Q h (k + 1)
  have h12' : (k + 1) + 1 = k + 2 := by fin_cases k <;> decide
  have h14' : (k + 1) + 3 = k + 4 := by fin_cases k <;> decide
  rw [h12', h14'] at hQ
  have hfac : (w (k + 1) - w (k + 2)) ^ 2 * (4 - w (k + 1) - w (k + 2)) ^ 2 = 0 := by
    linear_combination 16 * hQ
      + (4 * w (k + 1) * w (k + 2) + 8 - 4 * w (k + 4) - (2 - w (k + 1) - w (k + 2)) ^ 2) * hlag
  have hpos : 0 < 4 - w (k + 1) - w (k + 2) := by linarith [h.hw1 (k + 1), h.hw1 (k + 2)]
  have hsq0 : (w (k + 1) - w (k + 2)) ^ 2 = 0 :=
    (mul_eq_zero.mp hfac).resolve_right (ne_of_gt (sq_pos_of_pos hpos))
  have hweq : w (k + 1) = w (k + 2) := by nlinarith only [hsq0]
  have hk12 : k + 1 = k + 2 := h.hinj hweq
  fin_cases k <;> simp at hk12

private lemma killer2_sym {p : Fin 5 → ℝ²} {s : ℝ} {w : Fin 5 → ℝ}
    (h : PentData p s w) (x : ℝ²) (i : Fin 5)
    (heq : s * dsq (p i) x = s * dsq (p (i + 2)) x)
    (hd_ge : w i ≤ s * dsq (p i) x) (hd_lt : s * dsq (p i) x < 1)
    (h1_lt : s * dsq (p (i + 1)) x < 1) :
    s * dsq (p (i + 1)) x < w (i + 3) ∧ s * dsq (p (i + 1)) x < w (i + 2) := by
  have he := pent_E_sym h x i heq
  set d := s * dsq (p i) x
  set y := s * dsq (p (i + 1)) x
  have hstep1 : w i * (2 + y - w i) - (1 - y) ^ 2 ≤ 0 := by
    have hdiff : (4 - w i) * y - (1 + y - d) ^ 2 - (w i * (2 + y - w i) - (1 - y) ^ 2) =
        (d - w i) * (2 + 2 * y - d - w i) := by ring
    have hy0 : 0 ≤ y := mul_nonneg (le_of_lt h.hs) (by unfold dsq; positivity)
    have hpos : 0 ≤ 2 + 2 * y - d - w i := by linarith [hd_lt, h.hw1 i]
    nlinarith only [he, hdiff, hd_ge, hpos]
  have hQ1 := pent_Q h i
  have hQ2 := pent_Q h (i + 4)
  have h40 : (i + 4) + 1 = i := by fin_cases i <;> decide
  have h42 : (i + 4) + 3 = i + 2 := by fin_cases i <;> decide
  rw [h40, h42] at hQ2
  constructor
  · by_contra hge; push Not at hge
    have hmono : w i * (2 + w (i + 3) - w i) - (1 - w (i + 3)) ^ 2 ≤ w i * (2 + y - w i) - (1 - y) ^ 2 := by
      have hid : (w i * (2 + y - w i) - (1 - y) ^ 2) - (w i * (2 + w (i + 3) - w i) - (1 - w (i + 3)) ^ 2) =
          (y - w (i + 3)) * (w i + 2 - y - w (i + 3)) := by ring
      have hp : 0 < w i + 2 - y - w (i + 3) := by linarith [h.hw0 i, h1_lt, h.hw1 (i + 3)]
      nlinarith only [hid, hge, hp]
    have hfac : w i * (2 + w (i + 3) - w i) - (1 - w (i + 3)) ^ 2
        = w i * (1 - w (i + 1)) * (2 + w (i + 3) - w i - w (i + 1)) := by
      linear_combination -hQ1
    have hpos : 0 < w i * (1 - w (i + 1)) * (2 + w (i + 3) - w i - w (i + 1)) := by
      have ha : 0 < 1 - w (i + 1) := by linarith [h.hw1 (i + 1)]
      have hb : 0 < 2 + w (i + 3) - w i - w (i + 1) := by linarith [h.hw0 (i + 3), h.hw1 i, h.hw1 (i + 1)]
      exact mul_pos (mul_pos (h.hw0 i) ha) hb
    linarith
  · by_contra hge; push Not at hge
    have hmono : w i * (2 + w (i + 2) - w i) - (1 - w (i + 2)) ^ 2 ≤ w i * (2 + y - w i) - (1 - y) ^ 2 := by
      have hid : (w i * (2 + y - w i) - (1 - y) ^ 2) - (w i * (2 + w (i + 2) - w i) - (1 - w (i + 2)) ^ 2) =
          (y - w (i + 2)) * (w i + 2 - y - w (i + 2)) := by ring
      have hp : 0 < w i + 2 - y - w (i + 2) := by linarith [h.hw0 i, h1_lt, h.hw1 (i + 2)]
      nlinarith only [hid, hge, hp]
    have hfac : w i * (2 + w (i + 2) - w i) - (1 - w (i + 2)) ^ 2
        = w i * (1 - w (i + 4)) * (2 + w (i + 2) - w i - w (i + 4)) := by
      linear_combination -hQ2
    have hpos : 0 < w i * (1 - w (i + 4)) * (2 + w (i + 2) - w i - w (i + 4)) := by
      have ha : 0 < 1 - w (i + 4) := by linarith [h.hw1 (i + 4)]
      have hb : 0 < 2 + w (i + 2) - w i - w (i + 4) := by linarith [h.hw0 (i + 2), h.hw1 i, h.hw1 (i + 4)]
      exact mul_pos (mul_pos (h.hw0 i) ha) hb
    linarith

private lemma killer4 {p : Fin 5 → ℝ²} {s : ℝ} {w : Fin 5 → ℝ}
    (h : NormPent p s w) (x : ℝ²)
    (h03 : (s * dsq (p 0) x = w 2 ∧ s * dsq (p 3) x = w 3) ∨
           (s * dsq (p 0) x = w 3 ∧ s * dsq (p 3) x = w 2))
    (h4_ge : w 1 ≤ s * dsq (p 4) x) (h4_lt : s * dsq (p 4) x < 1)
    (hw2_lt : w 2 < (2 + w 1 - w 3) * w 3) : False := by
  have he := pent_E_tri h.toPentData x 3
  simp only [show (3 : Fin 5) + 1 = 4 by decide, show (3 : Fin 5) + 2 = 0 by decide] at he
  set y := s * dsq (p 4) x
  have hE3 : w 3 * ((1 + y) * (w 2 + w 3) - w 3 * y - (1 - y) ^ 2 - w 2 * w 3)
      - (w 2 - w 3) ^ 2 = 0 := by
    rcases h03 with ⟨h0, h3⟩ | ⟨h0, h3⟩
    · rw [h0, h3] at he; linear_combination he
    · rw [h0, h3] at he; linear_combination he
  have hQ3 := pent_Q h.toPentData 3
  simp only [show (3 : Fin 5) + 1 = 4 by decide, show (3 : Fin 5) + 3 = 1 by decide] at hQ3
  have hmono : w 3 * ((1 + w 1) * (w 2 + w 3) - w 3 * w 1 - (1 - w 1) ^ 2 - w 2 * w 3)
      ≤ w 3 * ((1 + y) * (w 2 + w 3) - w 3 * y - (1 - y) ^ 2 - w 2 * w 3) := by
    have hid : ((1 + y) * (w 2 + w 3) - w 3 * y - (1 - y) ^ 2 - w 2 * w 3)
        - ((1 + w 1) * (w 2 + w 3) - w 3 * w 1 - (1 - w 1) ^ 2 - w 2 * w 3)
        = (y - w 1) * (w 2 + 2 - y - w 1) := by ring
    have hp : 0 < w 2 + 2 - y - w 1 := by linarith [h.hw0 2, h4_lt, h.hw1 1]
    have hdiff_nn : 0 ≤ ((1 + y) * (w 2 + w 3) - w 3 * y - (1 - y) ^ 2 - w 2 * w 3) - ((1 + w 1) * (w 2 + w 3) - w 3 * w 1 - (1 - w 1) ^ 2 - w 2 * w 3) := by nlinarith only [hid, h4_ge, hp]
    nlinarith only [hdiff_nn, h.hw0 3]
  have hfac : w 3 * ((1 + w 1) * (w 2 + w 3) - w 3 * w 1 - (1 - w 1) ^ 2 - w 2 * w 3) - (w 2 - w 3) ^ 2
      = w 3 ^ 2 * (1 - w 4) * (2 + w 1 - w 3 - w 4)
        + (w 2 - w 3) * (w 3 * (1 + w 1 - w 3) - (w 2 - w 3)) := by
    linear_combination -w 3 * hQ3
  have hp1 : 0 < w 3 ^ 2 * (1 - w 4) * (2 + w 1 - w 3 - w 4) := by
    have ha : 0 < 1 - w 4 := by linarith [h.hw1 4]
    have hb : 0 < 2 + w 1 - w 3 - w 4 := by linarith [h.hw0 1, h.hw1 3, h.hw1 4]
    exact mul_pos (mul_pos (sq_pos_of_pos (h.hw0 3)) ha) hb
  have hp2 : 0 < (w 2 - w 3) * (w 3 * (1 + w 1 - w 3) - (w 2 - w 3)) := by
    have ha : 0 < w 2 - w 3 := by linarith [h.h23]
    have hb : 0 < w 3 * (1 + w 1 - w 3) - (w 2 - w 3) := by nlinarith only [hw2_lt]
    exact mul_pos ha hb
  linarith

private lemma k_identities {p : Fin 5 → ℝ²} {s : ℝ} {w : Fin 5 → ℝ}
    (h : NormPent p s w) :
    let u := Real.sqrt (w 3)
    let k1 := (1 - w 1) / u
    let k0 := (1 - w 0) / u
    u ^ 2 = w 3 ∧ 0 < k1 ∧ 0 < k0 ∧
    (2 * k1 + u * w 4) ^ 2 = (4 - w 3) * w 4 * (4 - w 4) ∧
    (2 * k0 + u * w 2) ^ 2 = (4 - w 3) * w 2 * (4 - w 2) ∧
    1 - w 1 = u * k1 ∧ 1 - w 0 = u * k0 := by
  intro u k1 k0
  have hw30 := h.hw0 3
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hw30
  have hu_ne : u ≠ 0 := ne_of_gt hu_pos
  have hu2 : u ^ 2 = w 3 := Real.sq_sqrt (le_of_lt hw30)
  have hk1_pos : 0 < k1 := div_pos (by linarith [h.hw1 1]) hu_pos
  have hk0_pos : 0 < k0 := div_pos (by linarith [h.hw1 0]) hu_pos
  have h1w1 : 1 - w 1 = u * k1 := by dsimp [k1]; field_simp [hu_ne]
  have h1w0 : 1 - w 0 = u * k0 := by dsimp [k0]; field_simp [hu_ne]
  have hQ2 := pent_Q h.toPentData 2
  have hQ3 := pent_Q h.toPentData 3
  simp only [show (2 : Fin 5) + 1 = 3 by decide, show (2 : Fin 5) + 3 = 0 by decide,
    show (3 : Fin 5) + 1 = 4 by decide, show (3 : Fin 5) + 3 = 1 by decide] at hQ2 hQ3
  have hsq1 : (2 * k1 + u * w 4) ^ 2 = (4 - w 3) * w 4 * (4 - w 4) := by
    apply mul_left_cancel₀ (ne_of_gt hw30)
    have hsub : w 3 * ((2 * k1 + u * w 4) ^ 2 - (4 - w 3) * w 4 * (4 - w 4)) =
        4 * (w 3 * w 4 * (w 3 + w 4 - 3 - w 1) + (1 - w 1) ^ 2) := by
      have : w 3 * k1 ^ 2 = (1 - w 1) ^ 2 := by rw [← hu2, h1w1]; ring
      have : w 3 * (u * k1) = w 3 * (1 - w 1) := by rw [h1w1]
      linear_combination 4 * (by rw [← hu2, h1w1]; ring : w 3 * k1 ^ 2 - (1 - w 1) ^ 2 = 0)
        + 4 * w 4 * (by rw [← hu2, h1w1]; ring : w 3 * (u * k1) - w 3 * (1 - w 1) = 0)
        + w 4 ^ 2 * (by rw [hu2]; ring : w 3 * u ^ 2 - w 3 ^ 2 = 0)
    linarith [hsub, hQ3]
  have hsq0 : (2 * k0 + u * w 2) ^ 2 = (4 - w 3) * w 2 * (4 - w 2) := by
    apply mul_left_cancel₀ (ne_of_gt hw30)
    have hsub : w 3 * ((2 * k0 + u * w 2) ^ 2 - (4 - w 3) * w 2 * (4 - w 2)) =
        4 * (w 2 * w 3 * (w 2 + w 3 - 3 - w 0) + (1 - w 0) ^ 2) := by
      linear_combination 4 * (by rw [← hu2, h1w0]; ring : w 3 * k0 ^ 2 - (1 - w 0) ^ 2 = 0)
        + 4 * w 2 * (by rw [← hu2, h1w0]; ring : w 3 * (u * k0) - w 3 * (1 - w 0) = 0)
        + w 2 ^ 2 * (by rw [hu2]; ring : w 3 * u ^ 2 - w 3 ^ 2 = 0)
    linarith [hsub, hQ2]
  exact ⟨hu2, hk1_pos, hk0_pos, hsq1, hsq0, h1w1, h1w0⟩

private lemma E3_01_eq {p : Fin 5 → ℝ²} {s : ℝ} {w : Fin 5 → ℝ}
    (h : NormPent p s w) (x : ℝ²)
    (h03 : (s * dsq (p 0) x = w 0 ∧ s * dsq (p 3) x = w 1) ∨
           (s * dsq (p 0) x = w 1 ∧ s * dsq (p 3) x = w 0)) :
    let u := Real.sqrt (w 3)
    let k1 := (1 - w 1) / u
    let k0 := (1 - w 0) / u
    let d4 := s * dsq (p 4) x
    (4 - w 3) * d4 - (k1 - k0) ^ 2 - (d4 + u * k0) * (d4 + u * k1) = 0 := by
  intro u k1 k0 d4
  obtain ⟨hu2, _, _, _, _, h1w1, h1w0⟩ := k_identities h
  have he := pent_E_tri h.toPentData x 3
  simp only [show (3 : Fin 5) + 1 = 4 by decide, show (3 : Fin 5) + 2 = 0 by decide] at he
  apply mul_left_cancel₀ (ne_of_gt (h.hw0 3))
  rw [mul_zero]
  have hw0_eq : w 0 = 1 - u * k0 := by linarith
  have hw1_eq : w 1 = 1 - u * k1 := by linarith
  have hw3_eq : w 3 = u ^ 2 := hu2.symm
  rcases h03 with ⟨h0, h3⟩ | ⟨h0, h3⟩
  · rw [h0, h3, hw0_eq, hw1_eq, hw3_eq] at he
    rw [hw3_eq]
    linear_combination he
  · rw [h0, h3, hw0_eq, hw1_eq, hw3_eq] at he
    rw [hw3_eq]
    linear_combination he

private lemma L0_div_u_eq {p : Fin 5 → ℝ²} {s : ℝ} {w : Fin 5 → ℝ}
    (h : NormPent p s w) (x : ℝ²) (kd0 kd3 : ℝ)
    (hd0 : 1 - s * dsq (p 0) x = Real.sqrt (w 3) * kd0)
    (hd3 : 1 - s * dsq (p 3) x = Real.sqrt (w 3) * kd3) :
    let u := Real.sqrt (w 3)
    let k1 := (1 - w 1) / u
    let k0 := (1 - w 0) / u
    let d1 := s * dsq (p 1) x
    let d2 := s * dsq (p 2) x
    (3 * (kd3 - kd0) + (k0 - k1)
      + u * (k0 * k1 - 2 + k0 ^ 2 + (k0 + k1) * kd0 - 2 * k0 * kd3
        + u * (-(kd0 * (k0 * k1 - 2) + kd3 * k0 ^ 2))))
    + (w 0 * (k0 + 2 * k1 + u)) * d1
    + (u * (1 + k0 * k1 + u * k0) - (2 * k0 + k1)) * d2
    - w 0 * (k1 - k0 + u * (k0 * k1 - 1)) = 0 := by
  intro u k1 k0 d1 d2
  obtain ⟨hu2, _, _, _, _, h1w1, h1w0⟩ := k_identities h
  have hL := pent_L h.toPentData x 0
  simp only [show (0 : Fin 5) + 1 = 1 by decide, show (0 : Fin 5) + 2 = 2 by decide,
    show (0 : Fin 5) + 3 = 3 by decide] at hL
  have hu_ne : u ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (h.hw0 3))
  apply mul_left_cancel₀ hu_ne
  rw [mul_zero]
  have hw0_eq : w 0 = 1 - u * k0 := by linarith
  have hw1_eq : w 1 = 1 - u * k1 := by linarith
  have hw3_eq : w 3 = u ^ 2 := hu2.symm
  have hd0_eq : s * dsq (p 0) x = 1 - u * kd0 := by linarith
  have hd3_eq : s * dsq (p 3) x = 1 - u * kd3 := by linarith
  rw [hd0_eq, hd3_eq, hw1_eq, hw3_eq] at hL
  rw [hw0_eq] at hL ⊢
  linear_combination hL

set_option maxHeartbeats 800000 in
private lemma cornerA_kill {p : Fin 5 → ℝ²} {s : ℝ} {w : Fin 5 → ℝ}
    (h : NormPent p s w) (x : ℝ²)
    (hu_hi : Real.sqrt (w 3) ≤ 32768 / 1048576)
    (hw4_lo : 280576 / 1048576 ≤ w 4) (hw4_hi : w 4 ≤ 305152 / 1048576)
    (h0 : s * dsq (p 0) x = w 0 ∨ s * dsq (p 0) x = w 1)
    (h3 : s * dsq (p 3) x = w 0 ∨ s * dsq (p 3) x = w 1)
    (h1 : s * dsq (p 1) x = w 2 ∨ s * dsq (p 1) x = w 4)
    (h2 : s * dsq (p 2) x = w 2 ∨ s * dsq (p 2) x = w 4)
    (h4 : s * dsq (p 4) x = w 3) : False := by
  obtain ⟨hu2, hk1_pos, hk0_pos, hsq1, hsq0, h1w1, h1w0⟩ := k_identities h
  set u := Real.sqrt (w 3)
  set k1 := (1 - w 1) / u
  set k0 := (1 - w 0) / u
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (h.hw0 3)
  have hw3_hi : w 3 ≤ (32768 / 1048576 : ℝ) ^ 2 := by nlinarith only [hu2, hu_pos, hu_hi]
  have hw3_pos := h.hw0 3
  -- Tight bounds on k1, w1, w2, k0 on Corner A
  have hk1_lo : 0.99 ≤ k1 := by
    have h1 : (2 * 0.99 + (32768 / 1048576 : ℝ) * (305152 / 1048576)) ^ 2
        < (4 - (32768 / 1048576 : ℝ) ^ 2) * ((280576 / 1048576) * (4 - 280576 / 1048576)) := by norm_num
    have hf : (280576 / 1048576 : ℝ) * (4 - 280576 / 1048576) ≤ w 4 * (4 - w 4) := by
      nlinarith only [hw4_lo, hw4_hi]
    have h2 : (4 - (32768 / 1048576 : ℝ) ^ 2) * ((280576 / 1048576) * (4 - 280576 / 1048576))
        ≤ (4 - w 3) * (w 4 * (4 - w 4)) := by nlinarith only [hf, hw3_hi, hw4_lo, hw4_hi]
    have h3 : (2 * 0.99 + (32768 / 1048576 : ℝ) * (305152 / 1048576)) ^ 2 < (2 * k1 + u * w 4) ^ 2 := by
      linarith [hsq1, h1, h2]
    have hnn : 0 ≤ 2 * k1 + u * w 4 := by nlinarith only [hk1_pos, hu_pos, hw4_lo]
    have h4 : 2 * 0.99 + (32768 / 1048576 : ℝ) * (305152 / 1048576) < 2 * k1 + u * w 4 := by
      nlinarith only [h3, hnn]
    have huw4 : u * w 4 ≤ (32768 / 1048576 : ℝ) * (305152 / 1048576) := by
      nlinarith only [hu_pos, hu_hi, hw4_lo, hw4_hi]
    linarith
  have hk1_hi : k1 ≤ 1.04 := by
    have hf : w 4 * (4 - w 4) ≤ (305152 / 1048576 : ℝ) * (4 - 305152 / 1048576) := by
      nlinarith only [hw4_lo, hw4_hi]
    have hfp : 0 ≤ w 4 * (4 - w 4) := by nlinarith only [hw4_lo, hw4_hi]
    have h1 : (4 - w 3) * (w 4 * (4 - w 4)) < (2 * 1.04 : ℝ) ^ 2 := by
      have ha : (4 - w 3) * (w 4 * (4 - w 4)) ≤ 4 * ((305152 / 1048576 : ℝ) * (4 - 305152 / 1048576)) := by
        nlinarith only [hf, hfp, hw3_pos]
      linarith [ha, show 4 * ((305152 / 1048576 : ℝ) * (4 - 305152 / 1048576)) < (2 * 1.04 : ℝ) ^ 2 by norm_num]
    have h2 : (2 * k1 + u * w 4) ^ 2 < (2 * 1.04 : ℝ) ^ 2 := by linarith [hsq1, h1]
    have hnn : 0 ≤ 2 * k1 + u * w 4 := by nlinarith only [hk1_pos, hu_pos, hw4_lo]
    have h3 : 2 * k1 + u * w 4 < 2 * 1.04 := by nlinarith only [h2, hnn]
    nlinarith only [h3, hu_pos, hw4_lo]
  have hw1_lo : 0.967 ≤ w 1 := by nlinarith only [h1w1, hu_pos, hu_hi, hk1_pos, hk1_hi]
  have hw1_hi : w 1 < 1 := h.hw1 1
  have hQ1 := pent_Q h.toPentData 1
  simp only [show (1 : Fin 5) + 1 = 2 by decide, show (1 : Fin 5) + 3 = 4 by decide] at hQ1
  have hw2_lo : 0.245 ≤ w 2 := by
    by_contra hlt; push Not at hlt
    have hmono : w 1 * w 2 * (3 + w 4 - w 1 - w 2) < 1 * 0.245 * (3 + (305152 / 1048576 : ℝ) - 1 - 0.245) := by
      have h1' : w 2 * (3 + w 4 - w 1 - w 2) < 0.245 * (3 + w 4 - w 1 - 0.245) := by
        have hid : 0.245 * (3 + w 4 - w 1 - 0.245) - w 2 * (3 + w 4 - w 1 - w 2)
            = (0.245 - w 2) * (3 + w 4 - w 1 - 0.245 - w 2) := by ring
        nlinarith only [hid, hlt, hw4_lo, hw1_hi]
      have h2' : w 1 * (0.245 * (3 + w 4 - w 1 - 0.245)) ≤ 1 * (0.245 * (3 + w 4 - 1 - 0.245)) := by
        have hid : 1 * (0.245 * (3 + w 4 - 1 - 0.245)) - w 1 * (0.245 * (3 + w 4 - w 1 - 0.245))
            = 0.245 * (1 - w 1) * (2 + w 4 - 0.245 - w 1) := by ring
        nlinarith only [hid, hw1_hi, hw4_lo]
      nlinarith only [h1', h2', hw1_lo, hw4_hi]
    have h3 : (1 - (305152 / 1048576 : ℝ)) ^ 2 ≤ (1 - w 4) ^ 2 := by nlinarith only [hw4_hi]
    nlinarith only [hQ1, hmono, h3]
  have hw2_hi : w 2 ≤ 0.275 := by
    by_contra hgt; push Not at hgt
    have hmono : 0.967 * 0.275 * (3 + (280576 / 1048576 : ℝ) - 0.967 - 0.275) < w 1 * w 2 * (3 + w 4 - w 1 - w 2) := by
      have h1' : 0.275 * (3 + w 4 - w 1 - 0.275) < w 2 * (3 + w 4 - w 1 - w 2) := by
        have hid : w 2 * (3 + w 4 - w 1 - w 2) - 0.275 * (3 + w 4 - w 1 - 0.275)
            = (w 2 - 0.275) * (3 + w 4 - w 1 - w 2 - 0.275) := by ring
        nlinarith only [hid, hgt, hw4_lo, hw1_hi, h.hw1 2]
      have h2' : 0.967 * (0.275 * (3 + w 4 - 0.967 - 0.275)) ≤ w 1 * (0.275 * (3 + w 4 - w 1 - 0.275)) := by
        have hid : w 1 * (0.275 * (3 + w 4 - w 1 - 0.275)) - 0.967 * (0.275 * (3 + w 4 - 0.967 - 0.275))
            = 0.275 * (w 1 - 0.967) * (3 + w 4 - 0.275 - w 1 - 0.967) := by ring
        nlinarith only [hid, hw1_lo, hw1_hi, hw4_lo]
      nlinarith only [h1', h2', hw1_lo, hw4_lo]
    have h3 : (1 - w 4) ^ 2 ≤ (1 - (280576 / 1048576 : ℝ)) ^ 2 := by nlinarith only [hw4_lo, hw4_hi]
    nlinarith only [hQ1, hmono, h3]
  have hk0_lo : 0.95 ≤ k0 := by
    have h1 : (2 * 0.95 + (32768 / 1048576 : ℝ) * 0.275) ^ 2
        < (4 - (32768 / 1048576 : ℝ) ^ 2) * (0.245 * (4 - 0.245)) := by norm_num
    have hf : (0.245 : ℝ) * (4 - 0.245) ≤ w 2 * (4 - w 2) := by nlinarith only [hw2_lo, hw2_hi]
    have h2 : (4 - (32768 / 1048576 : ℝ) ^ 2) * (0.245 * (4 - 0.245)) ≤ (4 - w 3) * (w 2 * (4 - w 2)) := by
      nlinarith only [hf, hw3_hi, hw2_lo, hw2_hi]
    have h3 : (2 * 0.95 + (32768 / 1048576 : ℝ) * 0.275) ^ 2 < (2 * k0 + u * w 2) ^ 2 := by
      linarith [hsq0, h1, h2]
    have hnn : 0 ≤ 2 * k0 + u * w 2 := by nlinarith only [hk0_pos, hu_pos, hw2_lo]
    have h4 : 2 * 0.95 + (32768 / 1048576 : ℝ) * 0.275 < 2 * k0 + u * w 2 := by
      nlinarith only [h3, hnn]
    have huw2 : u * w 2 ≤ (32768 / 1048576 : ℝ) * 0.275 := by nlinarith only [hu_pos, hu_hi, hw2_lo, hw2_hi]
    linarith
  have hk0_hi : k0 ≤ 1.02 := by
    have hf : w 2 * (4 - w 2) ≤ (0.275 : ℝ) * (4 - 0.275) := by nlinarith only [hw2_lo, hw2_hi]
    have hfp : 0 ≤ w 2 * (4 - w 2) := by nlinarith only [hw2_lo, hw2_hi]
    have h1 : (4 - w 3) * (w 2 * (4 - w 2)) < (2 * 1.02 : ℝ) ^ 2 := by
      have ha : (4 - w 3) * (w 2 * (4 - w 2)) ≤ 4 * ((0.275 : ℝ) * (4 - 0.275)) := by
        nlinarith only [hf, hfp, hw3_pos]
      linarith [ha, show 4 * ((0.275 : ℝ) * (4 - 0.275)) < (2 * 1.02 : ℝ) ^ 2 by norm_num]
    have h2 : (2 * k0 + u * w 2) ^ 2 < (2 * 1.02 : ℝ) ^ 2 := by linarith [hsq0, h1]
    have hnn : 0 ≤ 2 * k0 + u * w 2 := by nlinarith only [hk0_pos, hu_pos, hw2_lo]
    have h3 : 2 * k0 + u * w 2 < 2 * 1.02 := by nlinarith only [h2, hnn]
    nlinarith only [h3, hu_pos, hw2_lo]
  -- Split into d0 = d3 (6 words -> E_sym / w3 > 0) vs {d0, d3} = {w0, w1} (8 words -> (L1 + 2*Q)/u != 0)
  by_cases h03_eq : s * dsq (p 0) x = s * dsq (p 3) x
  · have hes := pent_E_sym h.toPentData x 3 h03_eq.symm
    simp only [show (3 : Fin 5) + 1 = 4 by decide] at hes
    rw [h4] at hes
    rcases h3 with h30 | h31
    · rw [h30] at hes
      have : (4 - w 3) * w 3 - (1 + w 3 - w 0) ^ 2 = w 3 * ((4 - w 3) - (k0 + u) ^ 2) := by
        rw [show 1 + w 3 - w 0 = u * (u + k0) by linear_combination h1w0 - hu2]
        linear_combination -(k0 + u) ^ 2 * hu2
      have hpos : 0 < (4 - w 3) - (k0 + u) ^ 2 := by nlinarith only [hw3_hi, hk0_hi, hk0_pos, hu_hi, hu_pos]
      nlinarith only [hes, this, hpos, hw3_pos]
    · rw [h31] at hes
      have : (4 - w 3) * w 3 - (1 + w 3 - w 1) ^ 2 = w 3 * ((4 - w 3) - (k1 + u) ^ 2) := by
        rw [show 1 + w 3 - w 1 = u * (u + k1) by linear_combination h1w1 - hu2]
        linear_combination -(k1 + u) ^ 2 * hu2
      have hpos : 0 < (4 - w 3) - (k1 + u) ^ 2 := by nlinarith only [hw3_hi, hk1_hi, hk1_pos, hu_hi, hu_pos]
      nlinarith only [hes, this, hpos, hw3_pos]
  · -- {d0, d3} = {w0, w1}
    have h03 : (s * dsq (p 0) x = w 0 ∧ s * dsq (p 3) x = w 1) ∨
               (s * dsq (p 0) x = w 1 ∧ s * dsq (p 3) x = w 0) := by
      rcases h0 with h0 | h0 <;> rcases h3 with h3 | h3
      · exact False.elim (h03_eq (by rw [h0, h3]))
      · exact Or.inl ⟨h0, h3⟩
      · exact Or.inr ⟨h0, h3⟩
      · exact False.elim (h03_eq (by rw [h0, h3]))
    have hE3 := E3_01_eq h x h03
    dsimp only at hE3
    rw [h4] at hE3
    have hdk_sq : ((k1 - k0) / u) ^ 2 = 4 - w 3 - (k0 + u) * (k1 + u) := by
      have hu_ne : u ≠ 0 := ne_of_gt hu_pos
      apply mul_left_cancel₀ (ne_of_gt hw3_pos)
      have h1' : w 3 * ((k1 - k0) / u) ^ 2 = (k1 - k0) ^ 2 := by
        rw [← hu2]; field_simp [hu_ne]
      have hE3' : (4 - w 3) * w 3 - (k1 - k0) ^ 2 - (w 3 + u * k0) * (w 3 + u * k1) = 0 := hE3
      rw [h1']
      linear_combination -hE3' + (w 3 - k0 * k1) * hu2
    set dk := (k1 - k0) / u
    have hdk_pos : 0 < dk := div_pos (by nlinarith only [h.h01, h1w0, h1w1, hu_pos]) hu_pos
    have hdk_lo : 1.65 ≤ dk := by
      have : (1.65 : ℝ) ^ 2 < 4 - w 3 - (k0 + u) * (k1 + u) := by
        nlinarith only [hw3_hi, hk0_hi, hk1_hi, hk0_pos, hk1_pos, hu_hi, hu_pos]
      nlinarith only [hdk_sq, this, hdk_pos]
    have hdk_hi : dk ≤ 1.78 := by
      have : 4 - w 3 - (k0 + u) * (k1 + u) < (1.78 : ℝ) ^ 2 := by
        nlinarith only [hw3_pos, hk0_lo, hk1_lo, hu_pos]
      nlinarith only [hdk_sq, this, hdk_pos]
    set dl := (w 4 - w 2) / u
    have hdl_pos : 0 < dl := div_pos (by linarith [h.h42]) hu_pos
    have hdl_rel : ((2 * k1 + u * w 4) + (2 * k0 + u * w 2)) * (2 * dk + u * dl)
        = ((4 - w 3) * (4 - w 4 - w 2)) * dl := by
      have hu_ne : u ≠ 0 := ne_of_gt hu_pos
      apply mul_left_cancel₀ hu_ne
      have hdiff : (2 * k1 + u * w 4) ^ 2 - (2 * k0 + u * w 2) ^ 2
          = (4 - w 3) * (w 4 - w 2) * (4 - w 4 - w 2) := by
        linear_combination hsq1 - hsq0
      have heq1 : u * (2 * dk + u * dl) = (2 * k1 + u * w 4) - (2 * k0 + u * w 2) := by
        dsimp [dk, dl]; field_simp [hu_ne]; ring
      have heq2 : u * dl = w 4 - w 2 := by dsimp [dl]; field_simp [hu_ne]
      linear_combination hdiff + ((2 * k1 + u * w 4) + (2 * k0 + u * w 2)) * heq1
        - (4 - w 3) * (4 - w 4 - w 2) * heq2
    have hdl_lo : 0.90 ≤ dl := by
      have hsum_lo : 3.88 ≤ (2 * k1 + u * w 4) + (2 * k0 + u * w 2) := by
        nlinarith only [hk1_lo, hk0_lo, hu_pos, hw4_lo, hw2_lo]
      have hden_hi : (4 - w 3) * (4 - w 4 - w 2) ≤ 14.0 := by
        nlinarith only [hw3_pos, hw3_hi, hw4_lo, hw2_lo]
      have hlhs : 3.88 * (2 * 1.65) ≤ ((2 * k1 + u * w 4) + (2 * k0 + u * w 2)) * (2 * dk + u * dl) := by
        have : 2 * 1.65 ≤ 2 * dk + u * dl := by nlinarith only [hdk_lo, hu_pos, hdl_pos]
        nlinarith only [hsum_lo, this]
      nlinarith only [hdl_rel, hlhs, hden_hi, hdl_pos]
    have hdl_hi : dl ≤ 1.12 := by
      have hsum_hi : (2 * k1 + u * w 4) + (2 * k0 + u * w 2) ≤ 4.16 := by
        nlinarith only [hk1_hi, hk0_hi, hu_pos, hu_hi, hw4_lo, hw4_hi, hw2_lo, hw2_hi]
      have hden_lo : 13.6 ≤ (4 - w 3) * (4 - w 4 - w 2) := by
        nlinarith only [hw3_hi, hw4_hi, hw2_hi]
      have hlhs : ((2 * k1 + u * w 4) + (2 * k0 + u * w 2)) * (2 * dk + u * dl)
          ≤ 4.16 * (2 * 1.78 + (32768 / 1048576 : ℝ) * dl) := by
        have h1' : 2 * dk + u * dl ≤ 2 * 1.78 + (32768 / 1048576 : ℝ) * dl := by
          nlinarith only [hdk_hi, hu_hi, hdl_pos]
        have h2' : 0 ≤ 2 * dk + u * dl := by nlinarith only [hdk_pos, hu_pos, hdl_pos]
        nlinarith only [hsum_hi, h1', h2']
      nlinarith only [hdl_rel, hlhs, hden_lo, hdl_pos]
    -- Now use (L1 + 2 * Q1) / u = 0!
    have hL1 := pent_L h.toPentData x 1
    simp only [show (1 : Fin 5) + 1 = 2 by decide, show (1 : Fin 5) + 2 = 3 by decide,
      show (1 : Fin 5) + 3 = 4 by decide] at hL1
    have h_comb : ∀ (s1 s2 m : ℝ),
        s * dsq (p 1) x = w 2 + s1 * (u * dl) →
        s * dsq (p 2) x = w 2 + s2 * (u * dl) →
        s * dsq (p 3) x = 1 - u * m →
        0.95 ≤ m → m ≤ 1.04 →
        (s1 = 0 ∨ s1 = 1) → (s2 = 0 ∨ s2 = 1) → False := by
      intro s1 s2 m hd1 hd2 hd3 hm_lo hm_hi hs1 hs2
      have hw4_eq : w 4 = w 2 + u * dl := by dsimp [dl]; field_simp [ne_of_gt hu_pos]; ring
      have hw1_eq : w 1 = 1 - u * k1 := by linarith
      have hd4_eq : s * dsq (p 4) x = u ^ 2 := by rw [h4, hu2]
      -- Compute exact (L1 + 2 * Q1) / u = 0
      set c2 : ℝ := -3 + k1 * m - dl * m + dl ^ 2 * (2 + s2 - 2 * s1)
          + dl * k1 * (w 2 * (1 + s2 - s1) - s2)
      set c3 : ℝ := k1 * (2 - dl * m - dl * k1 * s2 - dl ^ 2 * s2)
      set c4 : ℝ := k1 ^ 2
      set rem : ℝ := u * c2 + u ^ 2 * c3 + u ^ 3 * c4
      have hdiv : ((s1 + s2 - 1) * (2 - w 2) * dl + (1 - 2 * w 2) * m) + rem = 0 := by
        apply mul_left_cancel₀ (ne_of_gt hu_pos)
        rw [mul_zero]
        have hsum0 : (2 - 2 * w 4 + w 1 * w 2) * (s * dsq (p 1) x)
            + w 1 * (3 - w 1 - 2 * w 2 + w 4) * (s * dsq (p 2) x)
            + (w 1 * w 2 - (2 - w 1) * (1 - w 4)) * (s * dsq (p 3) x)
            - w 1 * (4 - w 1) * (s * dsq (p 4) x)
            - w 1 * (1 - w 4 - 2 * w 2 + w 1 * w 2)
            + 2 * (w 1 * w 2 * (w 1 + w 2 - 3 - w 4) + (1 - w 4) ^ 2) = 0 := by
          linear_combination hL1 + 2 * hQ1
        rw [hd1, hd2, hd3, hd4_eq, hw4_eq, hw1_eq] at hsum0
        dsimp [rem, c2, c3, c4]
        linear_combination hsum0
      have hc2_lo : -5 ≤ c2 := by
        dsimp [c2]
        have hdk1_lo : 0.8 ≤ dl * k1 := by nlinarith only [hdl_lo, hk1_lo]
        have hdk1_hi : dl * k1 ≤ 1.2 := by nlinarith only [hdl_lo, hdl_hi, hk1_lo, hk1_hi]
        rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;>
          nlinarith only [hdl_lo, hdl_hi, hk1_lo, hk1_hi, hw2_lo, hw2_hi, hm_lo, hm_hi, hdk1_lo, hdk1_hi]
      have hc2_hi : c2 ≤ 5 := by
        dsimp [c2]
        have hdk1_lo : 0.8 ≤ dl * k1 := by nlinarith only [hdl_lo, hk1_lo]
        have hdk1_hi : dl * k1 ≤ 1.2 := by nlinarith only [hdl_lo, hdl_hi, hk1_lo, hk1_hi]
        rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;>
          nlinarith only [hdl_lo, hdl_hi, hk1_lo, hk1_hi, hw2_lo, hw2_hi, hm_lo, hm_hi, hdk1_lo, hdk1_hi]
      have hc3_lo : -3 ≤ c3 := by
        dsimp [c3]
        have hinner : -2.5 ≤ 2 - dl * m - dl * k1 * s2 - dl ^ 2 * s2 := by
          rcases hs2 with rfl | rfl <;>
            nlinarith only [hdl_lo, hdl_hi, hk1_lo, hk1_hi, hm_lo, hm_hi]
        nlinarith only [hinner, hk1_lo, hk1_hi]
      have hc3_hi : c3 ≤ 3 := by
        dsimp [c3]
        have hinner : 2 - dl * m - dl * k1 * s2 - dl ^ 2 * s2 ≤ 2.5 := by
          rcases hs2 with rfl | rfl <;>
            nlinarith only [hdl_lo, hdl_hi, hk1_lo, hk1_hi, hm_lo, hm_hi]
        nlinarith only [hinner, hk1_lo, hk1_hi]
      have hc4_lo : 0 ≤ c4 := sq_nonneg k1
      have hc4_hi : c4 ≤ 2 := by dsimp [c4]; nlinarith only [hk1_lo, hk1_hi]
      have hu2_hi : u ^ 2 ≤ (32768 / 1048576 : ℝ) ^ 2 := by nlinarith only [hu_pos, hu_hi]
      have hu3_lo : 0 ≤ u ^ 3 := by positivity
      have hu3_hi : u ^ 3 ≤ (32768 / 1048576 : ℝ) ^ 3 := by
        have : u ^ 3 = u * u ^ 2 := by ring
        rw [this]; nlinarith only [hu_pos, hu_hi, hu2_hi]
      have hrem_lo : -0.25 ≤ rem := by
        dsimp [rem]
        clear_value c2 c3 c4
        nlinarith only [hu_pos, hu_hi, hu2_hi, hu3_lo, hu3_hi, hc2_lo, hc3_lo, hc4_lo, sq_nonneg u]
      have hrem_hi : rem ≤ 0.25 := by
        dsimp [rem]
        clear_value c2 c3 c4
        nlinarith only [hu_pos, hu_hi, hu2_hi, hu3_lo, hu3_hi, hc2_hi, hc3_hi, hc4_hi, sq_nonneg u]
      clear_value rem c2 c3 c4
      rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
      · -- s1 = 0, s2 = 0: lead = -(2 - w2)*dl + (1 - 2*w2)*m <= -1.725*0.9 + 0.52*1.04 = -1.01 < -0.25
        nlinarith only [hdiv, hrem_lo, hrem_hi, hw2_lo, hw2_hi, hdl_lo, hm_hi]
      · -- s1 = 0, s2 = 1: lead = (1 - 2*w2)*m >= 0.45*0.95 = 0.4275 > 0.25
        nlinarith only [hdiv, hrem_lo, hrem_hi, hw2_lo, hw2_hi, hm_lo]
      · -- s1 = 1, s2 = 0: lead = (1 - 2*w2)*m >= 0.45*0.95 = 0.4275 > 0.25
        nlinarith only [hdiv, hrem_lo, hrem_hi, hw2_lo, hw2_hi, hm_lo]
      · -- s1 = 1, s2 = 1: lead = (2 - w2)*dl + (1 - 2*w2)*m >= 1.725*0.9 + 0.45*0.95 = 1.98 > 0.25
        nlinarith only [hdiv, hrem_lo, hrem_hi, hw2_lo, hw2_hi, hdl_lo, hm_lo]
    have hw4_eq : w 4 = w 2 + u * dl := by dsimp [dl]; field_simp [ne_of_gt hu_pos]; ring
    have hk0_hi' : k0 ≤ 1.04 := by linarith only [hk0_hi]
    have hk1_lo' : 0.95 ≤ k1 := by linarith only [hk1_lo]
    have hw0_eq : w 0 = 1 - u * k0 := by linarith only [h1w0]
    have hw1_eq' : w 1 = 1 - u * k1 := by linarith only [h1w1]
    rcases h1 with h1' | h1' <;> rcases h2 with h2' | h2' <;> rcases h3 with h3' | h3'
    · exact h_comb 0 0 k0 (by linarith only [h1']) (by linarith only [h2']) (by linarith only [h3', hw0_eq]) hk0_lo hk0_hi' (Or.inl rfl) (Or.inl rfl)
    · exact h_comb 0 0 k1 (by linarith only [h1']) (by linarith only [h2']) (by linarith only [h3', hw1_eq']) hk1_lo' hk1_hi (Or.inl rfl) (Or.inl rfl)
    · exact h_comb 0 1 k0 (by linarith only [h1']) (by linarith only [h2', hw4_eq]) (by linarith only [h3', hw0_eq]) hk0_lo hk0_hi' (Or.inl rfl) (Or.inr rfl)
    · exact h_comb 0 1 k1 (by linarith only [h1']) (by linarith only [h2', hw4_eq]) (by linarith only [h3', hw1_eq']) hk1_lo' hk1_hi (Or.inl rfl) (Or.inr rfl)
    · exact h_comb 1 0 k0 (by linarith only [h1', hw4_eq]) (by linarith only [h2']) (by linarith only [h3', hw0_eq]) hk0_lo hk0_hi' (Or.inr rfl) (Or.inl rfl)
    · exact h_comb 1 0 k1 (by linarith only [h1', hw4_eq]) (by linarith only [h2']) (by linarith only [h3', hw1_eq']) hk1_lo' hk1_hi (Or.inr rfl) (Or.inl rfl)
    · exact h_comb 1 1 k0 (by linarith only [h1', hw4_eq]) (by linarith only [h2', hw4_eq]) (by linarith only [h3', hw0_eq]) hk0_lo hk0_hi' (Or.inr rfl) (Or.inr rfl)
    · exact h_comb 1 1 k1 (by linarith only [h1', hw4_eq]) (by linarith only [h2', hw4_eq]) (by linarith only [h3', hw1_eq']) hk1_lo' hk1_hi (Or.inr rfl) (Or.inr rfl)


/- ### Part 2: Fixed-point interval engine (`S = 2^20`), Bulk & Corner B checkers, soundness -/

private lemma S_pos_R : (0 : ℝ) < (S : ℝ) := by norm_num [S]

@[simp] private lemma forceNat_eq {α : Type} (n : Nat) (k : Nat → α) : forceNat n k = k n := by
  cases n <;> rfl

@[simp] private lemma forceInt_eq {α : Type} (x : Int) (k : Int → α) : forceInt x k = k x := by
  cases x <;> simp [forceInt]

@[simp] private lemma forceIv_eq {α : Type} (x : Iv) (k : Iv → α) : forceIv x k = k x := by
  cases x; simp [forceIv]

@[simp] private lemma forceList_eq {α β : Type} (xs : List α) (k : List α → β) :
    forceList xs k = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons a t ih => simp [forceList, ih]

private lemma ile_iff (a b : Int) : ile a b = true ↔ a ≤ b := by
  cases a with
  | ofNat m => cases b with
    | ofNat n => simp [ile, Nat.ble_eq]
    | negSucc n => simp [ile]; omega
  | negSucc m => cases b with
    | ofNat n => simp [ile]; omega
    | negSucc n => simp [ile, Nat.ble_eq]; omega

private lemma ilt_iff (a b : Int) : ilt a b = true ↔ a < b := by
  cases a with
  | ofNat m => cases b with
    | ofNat n => simp [ilt, Nat.blt_eq]
    | negSucc n => simp [ilt]; omega
  | negSucc m => cases b with
    | ofNat n => simp [ilt]; omega
    | negSucc n => simp [ilt, Nat.blt_eq]; omega

private lemma ieq_iff (a b : Int) : ieq a b = true ↔ a = b := by
  cases a with
  | ofNat m => cases b with
    | ofNat n => simp [ieq]
    | negSucc n => simp [ieq]
  | negSucc m => cases b with
    | ofNat n => simp [ieq]
    | negSucc n => simp [ieq]

private lemma imin_eq (a b : Int) : imin a b = min a b := by
  unfold imin; split_ifs with h
  · rw [ile_iff] at h; exact (min_eq_left h).symm
  · have h' : b ≤ a := by
      have : ¬(a ≤ b) := fun hab => h ((ile_iff a b).mpr hab)
      omega
    exact (min_eq_right h').symm

private lemma imax_eq (a b : Int) : imax a b = max a b := by
  unfold imax; split_ifs with h
  · rw [ile_iff] at h; exact (max_eq_right h).symm
  · have h' : b ≤ a := by
      have : ¬(a ≤ b) := fun hab => h ((ile_iff a b).mpr hab)
      omega
    exact (max_eq_left h').symm

@[simp] private lemma int_add_eq (a b : Int) : Int.add a b = a + b := rfl
@[simp] private lemma int_sub_eq (a b : Int) : Int.sub a b = a - b := rfl
@[simp] private lemma int_mul_eq (a b : Int) : Int.mul a b = a * b := rfl
@[simp] private lemma int_neg_eq (a : Int) : Int.neg a = -a := rfl

private lemma fdiv_mul_le {a b : Int} (hb : 0 < b) : fdiv a b * b ≤ a := by
  unfold fdiv
  have h1 : b * Int.ediv a b + Int.emod a b = a := Int.mul_ediv_add_emod a b
  have h2 : 0 ≤ Int.emod a b := Int.emod_nonneg a (ne_of_gt hb)
  nlinarith

private lemma le_cdiv_mul {a b : Int} (hb : 0 < b) : a ≤ cdiv a b * b := by
  unfold cdiv
  have h1 := fdiv_mul_le (a := -a) hb
  unfold fdiv at h1
  change a ≤ -(Int.ediv (-a) b) * b
  nlinarith

private lemma fdiv_le_R {a b : Int} (hb : 0 < b) :
    ((fdiv a b : Int) : ℝ) * (b : ℝ) ≤ (a : ℝ) := by
  exact_mod_cast fdiv_mul_le hb

private lemma le_cdiv_R {a b : Int} (hb : 0 < b) :
    (a : ℝ) ≤ ((cdiv a b : Int) : ℝ) * (b : ℝ) := by
  exact_mod_cast le_cdiv_mul hb

private lemma memIv_iv0 : memIv 0 iv0 := by simp [memIv, iv0]
private lemma memIv_iv1 : memIv 1 iv1 := by simp [memIv, iv1]
private lemma memIv_iv2 : memIv 2 iv2 := by unfold memIv iv2 S2 S; norm_num
private lemma memIv_iv3 : memIv 3 iv3 := by unfold memIv iv3 S3 S; norm_num
private lemma memIv_iv4 : memIv 4 iv4 := by unfold memIv iv4 S4 S; norm_num
private lemma memIv_iv01 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : memIv x iv01 := by
  unfold memIv iv01; dsimp only; simp only [Int.cast_zero]; constructor <;> nlinarith [S_pos_R]

private lemma memIv_ic (k : Int) : memIv (k : ℝ) (ic k) := by
  unfold memIv ic; simp

private lemma memIv_iadd {x y : ℝ} {Ix Iy : Iv} (hx : memIv x Ix) (hy : memIv y Iy) :
    memIv (x + y) (iadd Ix Iy) := by
  unfold memIv iadd at *; simp only [int_add_eq, Int.cast_add]; constructor <;> linarith

private lemma memIv_isub {x y : ℝ} {Ix Iy : Iv} (hx : memIv x Ix) (hy : memIv y Iy) :
    memIv (x - y) (isub Ix Iy) := by
  unfold memIv isub at *; simp only [int_sub_eq, Int.cast_sub]; constructor <;> linarith

private lemma memIv_ineg {x : ℝ} {Ix : Iv} (hx : memIv x Ix) :
    memIv (-x) (ineg Ix) := by
  unfold memIv ineg at *; simp only [int_neg_eq, Int.cast_neg]; constructor <;> linarith

private lemma memIv_iscale (k : Int) {x : ℝ} {Ix : Iv} (hx : memIv x Ix) :
    memIv ((k : ℝ) * x) (iscale k Ix) := by
  unfold memIv at hx; unfold iscale
  split_ifs with hk
  · rw [ile_iff] at hk
    have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    unfold memIv; dsimp only; simp only [int_mul_eq, Int.cast_mul]
    constructor <;> nlinarith only [hx.1, hx.2, hkR]
  · have hk' : k ≤ 0 := by
      have : ¬(0 ≤ k) := fun h0 => hk ((ile_iff 0 k).mpr h0)
      omega
    have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast hk'
    unfold memIv; dsimp only; simp only [int_mul_eq, Int.cast_mul]
    constructor <;> nlinarith only [hx.1, hx.2, hkR]

private lemma prod_box_bounds {a b c d x y : ℝ}
    (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
    x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  constructor
  · by_cases hx : 0 ≤ x
    · by_cases hy : 0 ≤ c
      · exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (by nlinarith))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by nlinarith))
    · by_cases hy : 0 ≤ d
      · exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (by nlinarith))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by nlinarith))
  · by_cases hx : 0 ≤ x
    · by_cases hy : 0 ≤ d
      · exact le_trans (by nlinarith) (le_trans (le_max_right _ _) (le_max_right _ _))
      · exact le_trans (by nlinarith) (le_trans (le_max_right _ _) (le_max_left _ _))
    · by_cases hy : 0 ≤ c
      · exact le_trans (by nlinarith) (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact le_trans (by nlinarith) (le_trans (le_max_left _ _) (le_max_left _ _))

private lemma memIv_imul {x y : ℝ} {Ix Iy : Iv} (hx : memIv x Ix) (hy : memIv y Iy) :
    memIv (x * y) (imul Ix Iy) := by
  have hS : (0 : Int) < S := by decide
  have hSR : (0 : ℝ) < (S : ℝ) := S_pos_R
  unfold memIv at hx hy
  unfold imul
  split_ifs with hnn
  · rw [Bool.and_eq_true, ile_iff, ile_iff] at hnn
    have hxl : (0 : ℝ) ≤ (Ix.lo : ℝ) := by exact_mod_cast hnn.1
    have hyl : (0 : ℝ) ≤ (Iy.lo : ℝ) := by exact_mod_cast hnn.2
    unfold memIv; dsimp only; simp only [int_mul_eq]
    have hlo := fdiv_le_R (a := Ix.lo * Iy.lo) hS
    have hhi := le_cdiv_R (a := Ix.hi * Iy.hi) hS
    simp only [Int.cast_mul] at hlo hhi
    constructor <;> nlinarith
  · unfold memIv; dsimp only; simp only [int_mul_eq, imin_eq, imax_eq]
    have hbox := prod_box_bounds hx.1 hx.2 hy.1 hy.2
    have hlo := fdiv_le_R (a := min (min (Ix.lo * Iy.lo) (Ix.lo * Iy.hi))
      (min (Ix.hi * Iy.lo) (Ix.hi * Iy.hi))) hS
    have hhi := le_cdiv_R (a := max (max (Ix.lo * Iy.lo) (Ix.lo * Iy.hi))
      (max (Ix.hi * Iy.lo) (Ix.hi * Iy.hi))) hS
    simp only [Int.cast_min, Int.cast_max, Int.cast_mul] at hlo hhi
    constructor <;> nlinarith

private lemma memIv_isq {x : ℝ} {Ix : Iv} (hx : memIv x Ix) :
    memIv (x ^ 2) (isq Ix) := by
  have hS : (0 : Int) < S := by decide
  have hSR : (0 : ℝ) < (S : ℝ) := S_pos_R
  unfold memIv at hx
  unfold isq
  split_ifs with h1 h2
  · rw [ile_iff] at h1
    have hxl : (0 : ℝ) ≤ (Ix.lo : ℝ) := by exact_mod_cast h1
    unfold memIv; dsimp only; simp only [int_mul_eq]
    have hlo := fdiv_le_R (a := Ix.lo * Ix.lo) hS
    have hhi := le_cdiv_R (a := Ix.hi * Ix.hi) hS
    simp only [Int.cast_mul] at hlo hhi
    constructor <;> nlinarith
  · rw [ile_iff] at h2
    have hxh : (Ix.hi : ℝ) ≤ 0 := by exact_mod_cast h2
    unfold memIv; dsimp only; simp only [int_mul_eq]
    have hlo := fdiv_le_R (a := Ix.hi * Ix.hi) hS
    have hhi := le_cdiv_R (a := Ix.lo * Ix.lo) hS
    simp only [Int.cast_mul] at hlo hhi
    constructor <;> nlinarith
  · unfold memIv; dsimp only; simp only [int_mul_eq, imax_eq]
    have hhi := le_cdiv_R (a := max (Ix.lo * Ix.lo) (Ix.hi * Ix.hi)) hS
    simp only [Int.cast_max, Int.cast_mul] at hhi
    have hsq : (x * (S : ℝ)) ^ 2 ≤ max ((Ix.lo : ℝ) * (Ix.lo : ℝ)) ((Ix.hi : ℝ) * (Ix.hi : ℝ)) := by
      by_cases hx0 : 0 ≤ x * (S : ℝ)
      · exact le_trans (by nlinarith) (le_max_right _ _)
      · exact le_trans (by nlinarith) (le_max_left _ _)
    constructor
    · simp; nlinarith [sq_nonneg x]
    · nlinarith

private lemma memIv_has0 {Ix : Iv} (h : memIv 0 Ix) : has0 Ix = true := by
  unfold memIv at h; unfold has0
  rw [Bool.and_eq_true, ile_iff, ile_iff]
  constructor
  · exact_mod_cast (by linarith : (Ix.lo : ℝ) ≤ 0)
  · exact_mod_cast (by linarith : (0 : ℝ) ≤ (Ix.hi : ℝ))

private lemma memIv_idivPos {x y : ℝ} {Ix Iy : Iv}
    (hx : memIv x Ix) (hy : memIv y Iy) (hypos : 0 < Iy.lo) :
    memIv (x / y) (idivPos Ix Iy) := by
  have hSR : (0 : ℝ) < (S : ℝ) := S_pos_R
  unfold memIv at hx hy
  have hyl_R : (0 : ℝ) < (Iy.lo : ℝ) := by exact_mod_cast hypos
  have hyh_pos : 0 < Iy.hi := by
    have : (Iy.lo : ℝ) ≤ (Iy.hi : ℝ) := by linarith
    have : Iy.lo ≤ Iy.hi := by exact_mod_cast this
    omega
  have hyh_R : (0 : ℝ) < (Iy.hi : ℝ) := by exact_mod_cast hyh_pos
  have hy_pos : 0 < y := by nlinarith
  have hys_pos : 0 < y * (S : ℝ) := mul_pos hy_pos hSR
  have hq : (x / y) * (y * (S : ℝ)) = x * (S : ℝ) := by field_simp [ne_of_gt hy_pos]
  have hq2 : (x / y * (S : ℝ)) * (y * (S : ℝ)) = (x * (S : ℝ)) * (S : ℝ) := by
    linear_combination (S : ℝ) * hq
  unfold idivPos memIv; dsimp only; simp only [int_mul_eq]
  constructor
  · split_ifs with hxl
    · rw [ile_iff] at hxl
      have hfd := fdiv_le_R (a := Ix.lo * S) hyh_pos
      simp only [Int.cast_mul] at hfd
      have hnn : (0 : ℝ) ≤ ((fdiv (Ix.lo * S) Iy.hi : Int) : ℝ) := by
        have : (0 : Int) ≤ fdiv (Ix.lo * S) Iy.hi :=
          Int.ediv_nonneg (mul_nonneg hxl (by decide)) (le_of_lt hyh_pos)
        exact_mod_cast this
      have h1 : ((fdiv (Ix.lo * S) Iy.hi : Int) : ℝ) * (y * (S : ℝ)) ≤ ((fdiv (Ix.lo * S) Iy.hi : Int) : ℝ) * (Iy.hi : ℝ) :=
        mul_le_mul_of_nonneg_left hy.2 hnn
      have h2 : (Ix.lo : ℝ) * (S : ℝ) ≤ (x * (S : ℝ)) * (S : ℝ) :=
        mul_le_mul_of_nonneg_right hx.1 (le_of_lt hSR)
      exact le_of_mul_le_mul_right (hq2.symm ▸ le_trans (le_trans h1 hfd) h2) hys_pos
    · have hfd := fdiv_le_R (a := Ix.lo * S) hypos
      simp only [Int.cast_mul] at hfd
      have hxl' : Ix.lo < 0 := by
        have : ¬(0 ≤ Ix.lo) := fun h0 => hxl ((ile_iff 0 Ix.lo).mpr h0)
        omega
      have hneg : ((fdiv (Ix.lo * S) Iy.lo : Int) : ℝ) ≤ 0 := by
        have : fdiv (Ix.lo * S) Iy.lo ≤ 0 := by
          unfold fdiv
          have h1 : Iy.lo * Int.ediv (Ix.lo * S) Iy.lo + Int.emod (Ix.lo * S) Iy.lo = Ix.lo * S :=
            Int.mul_ediv_add_emod _ _
          have h2 : 0 ≤ Int.emod (Ix.lo * S) Iy.lo := Int.emod_nonneg _ (ne_of_gt hypos)
          have h3 : Ix.lo * S < 0 := by nlinarith [show (0 : Int) < S by decide]
          nlinarith
        exact_mod_cast this
      have h1 : ((fdiv (Ix.lo * S) Iy.lo : Int) : ℝ) * (y * (S : ℝ)) ≤ ((fdiv (Ix.lo * S) Iy.lo : Int) : ℝ) * (Iy.lo : ℝ) :=
        mul_le_mul_of_nonpos_left hy.1 hneg
      have h2 : (Ix.lo : ℝ) * (S : ℝ) ≤ (x * (S : ℝ)) * (S : ℝ) :=
        mul_le_mul_of_nonneg_right hx.1 (le_of_lt hSR)
      exact le_of_mul_le_mul_right (hq2.symm ▸ le_trans (le_trans h1 hfd) h2) hys_pos
  · split_ifs with hxh
    · rw [ile_iff] at hxh
      have hcd := le_cdiv_R (a := Ix.hi * S) hypos
      simp only [Int.cast_mul] at hcd
      have hnn : (0 : ℝ) ≤ ((cdiv (Ix.hi * S) Iy.lo : Int) : ℝ) := by
        have h1 := le_cdiv_mul (a := Ix.hi * S) hypos
        have h2 : (0 : Int) ≤ Ix.hi * S := mul_nonneg hxh (by decide)
        have : (0 : Int) ≤ cdiv (Ix.hi * S) Iy.lo := by nlinarith
        exact_mod_cast this
      have h1 : ((cdiv (Ix.hi * S) Iy.lo : Int) : ℝ) * (Iy.lo : ℝ) ≤ ((cdiv (Ix.hi * S) Iy.lo : Int) : ℝ) * (y * (S : ℝ)) :=
        mul_le_mul_of_nonneg_left hy.1 hnn
      have h2 : (x * (S : ℝ)) * (S : ℝ) ≤ (Ix.hi : ℝ) * (S : ℝ) :=
        mul_le_mul_of_nonneg_right hx.2 (le_of_lt hSR)
      exact le_of_mul_le_mul_right (hq2.symm ▸ le_trans (le_trans h2 hcd) h1) hys_pos
    · have hcd := le_cdiv_R (a := Ix.hi * S) hyh_pos
      simp only [Int.cast_mul] at hcd
      have hxh' : Ix.hi < 0 := by
        have : ¬(0 ≤ Ix.hi) := fun h0 => hxh ((ile_iff 0 Ix.hi).mpr h0)
        omega
      have hneg : ((cdiv (Ix.hi * S) Iy.hi : Int) : ℝ) ≤ 0 := by
        have h1 : (0 : Int) ≤ Int.ediv (-(Ix.hi * S)) Iy.hi :=
          Int.ediv_nonneg (by nlinarith [show (0 : Int) < S by decide]) (le_of_lt hyh_pos)
        have : cdiv (Ix.hi * S) Iy.hi ≤ 0 := by unfold cdiv; simp only [int_neg_eq]; omega
        exact_mod_cast this
      have h1 : ((cdiv (Ix.hi * S) Iy.hi : Int) : ℝ) * (Iy.hi : ℝ) ≤ ((cdiv (Ix.hi * S) Iy.hi : Int) : ℝ) * (y * (S : ℝ)) :=
        mul_le_mul_of_nonpos_left hy.2 hneg
      have h2 : (x * (S : ℝ)) * (S : ℝ) ≤ (Ix.hi : ℝ) * (S : ℝ) :=
        mul_le_mul_of_nonneg_right hx.2 (le_of_lt hSR)
      exact le_of_mul_le_mul_right (hq2.symm ▸ le_trans (le_trans h2 hcd) h1) hys_pos

private lemma memIv_inter {x : ℝ} {Ix Iy Iz : Iv}
    (hx : memIv x Ix) (hy : memIv x Iy) (h : inter Ix Iy = some Iz) : memIv x Iz := by
  unfold inter at h; dsimp only at h
  split_ifs at h with hlt
  injection h with hz
  rw [← hz]; unfold memIv at hx hy ⊢; dsimp only; rw [imax_eq, imin_eq]
  simp only [Int.cast_max, Int.cast_min]
  exact ⟨max_le hx.1 hy.1, le_min hx.2 hy.2⟩

private lemma inter_none_absurd {x : ℝ} {Ix Iy : Iv}
    (hx : memIv x Ix) (hy : memIv x Iy) (h : inter Ix Iy = none) : False := by
  unfold inter at h; dsimp only at h
  split_ifs at h with hlt
  rw [ilt_iff, imin_eq, imax_eq] at hlt
  have hR : min (Ix.hi : ℝ) (Iy.hi : ℝ) < max (Ix.lo : ℝ) (Iy.lo : ℝ) := by exact_mod_cast hlt
  unfold memIv at hx hy
  have h1 : max (Ix.lo : ℝ) (Iy.lo : ℝ) ≤ x * (S : ℝ) := max_le hx.1 hy.1
  have h2 : x * (S : ℝ) ≤ min (Ix.hi : ℝ) (Iy.hi : ℝ) := le_min hx.2 hy.2
  linarith

private lemma memIv_f4Iv {x : ℝ} {Ix : Iv} (hx : memIv x Ix)
    (hlo : 0 ≤ Ix.lo) (hhi : Ix.hi ≤ S) : memIv (x * (4 - x)) (f4Iv Ix) := by
  have hS : (0 : Int) < S := by decide
  have hSR : (0 : ℝ) < (S : ℝ) := S_pos_R
  have hloR : (0 : ℝ) ≤ (Ix.lo : ℝ) := by exact_mod_cast hlo
  have hhiR : (Ix.hi : ℝ) ≤ (S : ℝ) := by exact_mod_cast hhi
  unfold memIv at hx; unfold f4Iv memIv; dsimp only; simp only [int_mul_eq, int_sub_eq]
  have hS4 : (S4 : ℝ) = 4 * (S : ℝ) := by unfold S4 S; norm_num
  have h1 := fdiv_le_R (a := Ix.lo * (S4 - Ix.lo)) hS
  have h2 := le_cdiv_R (a := Ix.hi * (S4 - Ix.hi)) hS
  simp only [Int.cast_mul, Int.cast_sub, hS4] at h1 h2
  have hmon1 : (Ix.lo : ℝ) * (4 * (S : ℝ) - (Ix.lo : ℝ)) ≤ (x * (S : ℝ)) * (4 * (S : ℝ) - x * (S : ℝ)) := by
    have hid : (x * (S : ℝ)) * (4 * (S : ℝ) - x * (S : ℝ)) - (Ix.lo : ℝ) * (4 * (S : ℝ) - (Ix.lo : ℝ))
        = (x * (S : ℝ) - (Ix.lo : ℝ)) * (4 * (S : ℝ) - x * (S : ℝ) - (Ix.lo : ℝ)) := by ring
    nlinarith only [hid, hx.1, hx.2, hhiR, hSR]
  have hmon2 : (x * (S : ℝ)) * (4 * (S : ℝ) - x * (S : ℝ)) ≤ (Ix.hi : ℝ) * (4 * (S : ℝ) - (Ix.hi : ℝ)) := by
    have hid : (Ix.hi : ℝ) * (4 * (S : ℝ) - (Ix.hi : ℝ)) - (x * (S : ℝ)) * (4 * (S : ℝ) - x * (S : ℝ))
        = ((Ix.hi : ℝ) - x * (S : ℝ)) * (4 * (S : ℝ) - (Ix.hi : ℝ) - x * (S : ℝ)) := by ring
    nlinarith only [hid, hx.1, hx.2, hhiR, hSR]
  have hsq : x * (4 - x) * (S : ℝ) * (S : ℝ) = (x * (S : ℝ)) * (4 * (S : ℝ) - x * (S : ℝ)) := by ring
  constructor <;> nlinarith only [h1, h2, hmon1, hmon2, hsq, hSR]

private lemma checkSqrt_sound {x : ℝ} {r : Iv} {slo shi : Int}
    (hx0 : 0 ≤ x) (hx : memIv x r) (hc : checkSqrt r slo shi = true) :
    memIv (Real.sqrt x) ⟨slo, shi⟩ := by
  unfold checkSqrt at hc
  simp only [Bool.and_eq_true, ile_iff, int_mul_eq, imax_eq] at hc
  rcases hc with ⟨⟨⟨hslo0, hshi0⟩, hlo⟩, hhi⟩
  have hSR : (0 : ℝ) < (S : ℝ) := S_pos_R
  have hsloR : (0 : ℝ) ≤ (slo : ℝ) := by exact_mod_cast hslo0
  have hshiR : (0 : ℝ) ≤ (shi : ℝ) := by exact_mod_cast hshi0
  have hloR : (slo : ℝ) * (slo : ℝ) ≤ (max (0 : Int) r.lo : ℝ) * (S : ℝ) := by exact_mod_cast hlo
  have hhiR : (max (0 : Int) r.hi : ℝ) * (S : ℝ) ≤ (shi : ℝ) * (shi : ℝ) := by exact_mod_cast hhi
  simp only [Int.cast_zero] at hloR hhiR
  unfold memIv at hx ⊢; dsimp only
  have hsq : (Real.sqrt x * (S : ℝ)) ^ 2 = x * (S : ℝ) * (S : ℝ) := by
    rw [mul_pow, Real.sq_sqrt hx0]; ring
  have hnn : 0 ≤ Real.sqrt x * (S : ℝ) := mul_nonneg (Real.sqrt_nonneg x) (le_of_lt hSR)
  have hmax1 : max (0 : ℝ) (r.lo : ℝ) ≤ x * (S : ℝ) := max_le (mul_nonneg hx0 (le_of_lt hSR)) hx.1
  have hmax2 : x * (S : ℝ) ≤ max (0 : ℝ) (r.hi : ℝ) := le_trans hx.2 (le_max_right _ _)
  constructor <;> nlinarith only [hloR, hhiR, hsq, hnn, hsloR, hshiR, hmax1, hmax2, hSR]

private lemma checkW2_sound {w1 w2 w4 : ℝ} {W1 W4 : Iv} {w2l w2h : Int}
    (hw1 : memIv w1 W1) (hw4 : memIv w4 W4)
    (h1lo : 0 ≤ W1.lo) (h1hi : W1.hi ≤ S) (h4lo : 0 ≤ W4.lo) (h4hi : W4.hi ≤ S)
    (hw10 : 0 < w1) (hw20 : 0 < w2) (hw21 : w2 < 1)
    (hQ : w1 * w2 * (w1 + w2 - 3 - w4) + (1 - w4) ^ 2 = 0)
    (hc : checkW2 W1 W4 w2l w2h = true) :
    memIv w2 ⟨w2l, w2h⟩ := by
  unfold checkW2 at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, ile_iff, ieq_iff] at hc
  rcases hc with ⟨⟨⟨⟨⟨hl0, hl1⟩, hh0⟩, hh1⟩, hlo⟩, hhi⟩
  have hSR : (0 : ℝ) < (S : ℝ) := S_pos_R
  have hS3 : (S3 : ℝ) = 3 * (S : ℝ) := by unfold S3 S; norm_num
  unfold memIv at hw1 hw4 ⊢; dsimp only
  have h1loR : (0 : ℝ) ≤ (W1.lo : ℝ) := by exact_mod_cast h1lo
  have h1hiR : (W1.hi : ℝ) ≤ (S : ℝ) := by exact_mod_cast h1hi
  have h4loR : (0 : ℝ) ≤ (W4.lo : ℝ) := by exact_mod_cast h4lo
  have h4hiR : (W4.hi : ℝ) ≤ (S : ℝ) := by exact_mod_cast h4hi
  have hl0R : (0 : ℝ) ≤ (w2l : ℝ) := by exact_mod_cast hl0
  have hl1R : (w2l : ℝ) ≤ (S : ℝ) := by exact_mod_cast hl1
  have hh0R : (0 : ℝ) ≤ (w2h : ℝ) := by exact_mod_cast hh0
  have hh1R : (w2h : ℝ) ≤ (S : ℝ) := by exact_mod_cast hh1
  have hw1p : 0 < w1 * (S : ℝ) := mul_pos hw10 hSR
  have h1hi_nn : (0 : ℝ) ≤ (W1.hi : ℝ) := by linarith [hw1.1, hw1.2]
  have hQ_S : (w1 * S) * (w2 * S) * (3 * S + w4 * S - w1 * S - w2 * S) = (S - w4 * S) ^ 2 * S := by
    have : (w1 * S) * (w2 * S) * (3 * S + w4 * S - w1 * S - w2 * S) - (S - w4 * S) ^ 2 * S
        = -(S : ℝ) ^ 3 * (w1 * w2 * (w1 + w2 - 3 - w4) + (1 - w4) ^ 2) := by ring
    rw [hQ, mul_zero] at this; linarith
  constructor
  · rcases hlo with rfl | hP
    · simp only [Int.cast_zero]; nlinarith only [hw20, hSR]
    · by_contra hlt; push Not at hlt
      have hPR : ((W1.hi : ℝ) * (w2l : ℝ)) * (3 * (S : ℝ) + (W4.hi : ℝ) - (W1.hi : ℝ) - (w2l : ℝ))
          - ((S : ℝ) - (W4.hi : ℝ)) * ((S : ℝ) - (W4.hi : ℝ)) * (S : ℝ) ≤ 0 := by
        unfold P_int at hP; simp only [int_sub_eq, int_mul_eq, int_add_eq] at hP
        have hPR' : ((W1.hi : ℝ) * (w2l : ℝ)) * ((S3 : ℝ) + (W4.hi : ℝ) - (W1.hi : ℝ) - (w2l : ℝ))
            - ((S : ℝ) - (W4.hi : ℝ)) * ((S : ℝ) - (W4.hi : ℝ)) * (S : ℝ) ≤ 0 := by exact_mod_cast hP
        rwa [hS3] at hPR'
      have hm1 : (w1 * S) * (w2 * S) * (3 * S + w4 * S - w1 * S - w2 * S)
          < (w1 * S) * (w2l : ℝ) * (3 * S + w4 * S - w1 * S - (w2l : ℝ)) := by
        have hid : (w2l : ℝ) * (3 * S + w4 * S - w1 * S - (w2l : ℝ))
            - (w2 * S) * (3 * S + w4 * S - w1 * S - w2 * S)
            = ((w2l : ℝ) - w2 * S) * (3 * S + w4 * S - w1 * S - (w2l : ℝ) - w2 * S) := by ring
        have hp : 0 < 3 * S + w4 * S - w1 * S - (w2l : ℝ) - w2 * S := by
          nlinarith only [hw1.2, h1hiR, hw4.1, h4loR, hl1R, hw21, hSR]
        have hpos2 : 0 < (w2l : ℝ) * (3 * S + w4 * S - w1 * S - (w2l : ℝ))
            - (w2 * S) * (3 * S + w4 * S - w1 * S - w2 * S) := by nlinarith only [hid, hlt, hp]
        have hprod := mul_pos hw1p hpos2
        linarith
      have hm2 : (w1 * S) * (w2l : ℝ) * (3 * S + w4 * S - w1 * S - (w2l : ℝ))
          ≤ (W1.hi : ℝ) * (w2l : ℝ) * (3 * S + w4 * S - (W1.hi : ℝ) - (w2l : ℝ)) := by
        have hid : (W1.hi : ℝ) * (3 * S + w4 * S - (W1.hi : ℝ) - (w2l : ℝ))
            - (w1 * S) * (3 * S + w4 * S - w1 * S - (w2l : ℝ))
            = ((W1.hi : ℝ) - w1 * S) * (3 * S + w4 * S - (w2l : ℝ) - (W1.hi : ℝ) - w1 * S) := by ring
        have hp : 0 ≤ 3 * S + w4 * S - (w2l : ℝ) - (W1.hi : ℝ) - w1 * S := by
          nlinarith only [hw1.2, h1hiR, hw4.1, h4loR, hl1R, hSR]
        have hnn : 0 ≤ (W1.hi : ℝ) * (3 * S + w4 * S - (W1.hi : ℝ) - (w2l : ℝ))
            - (w1 * S) * (3 * S + w4 * S - w1 * S - (w2l : ℝ)) := by nlinarith only [hid, hw1.2, hp]
        have hprod := mul_nonneg hl0R hnn
        linarith
      have hm3 : (W1.hi : ℝ) * (w2l : ℝ) * (3 * S + w4 * S - (W1.hi : ℝ) - (w2l : ℝ))
          ≤ (W1.hi : ℝ) * (w2l : ℝ) * (3 * S + (W4.hi : ℝ) - (W1.hi : ℝ) - (w2l : ℝ)) := by
        have hprod := mul_nonneg (mul_nonneg h1hi_nn hl0R) (by linarith [hw4.2] : 0 ≤ (W4.hi : ℝ) - w4 * S)
        linarith
      have hm4 : (S - (W4.hi : ℝ)) ^ 2 * S ≤ (S - w4 * S) ^ 2 * S := by
        have hsq : (S - (W4.hi : ℝ)) ^ 2 ≤ (S - w4 * S) ^ 2 := by nlinarith only [hw4.2, h4hiR]
        nlinarith only [hsq, hSR]
      nlinarith only [hQ_S, hPR, hm1, hm2, hm3, hm4]
  · rcases hhi with rfl | hP
    · nlinarith only [hw21, hSR]
    · by_contra hgt; push Not at hgt
      have hPR : 0 ≤ ((W1.lo : ℝ) * (w2h : ℝ)) * (3 * (S : ℝ) + (W4.lo : ℝ) - (W1.lo : ℝ) - (w2h : ℝ))
          - ((S : ℝ) - (W4.lo : ℝ)) * ((S : ℝ) - (W4.lo : ℝ)) * (S : ℝ) := by
        unfold P_int at hP; simp only [int_sub_eq, int_mul_eq, int_add_eq] at hP
        have hPR' : 0 ≤ ((W1.lo : ℝ) * (w2h : ℝ)) * ((S3 : ℝ) + (W4.lo : ℝ) - (W1.lo : ℝ) - (w2h : ℝ))
            - ((S : ℝ) - (W4.lo : ℝ)) * ((S : ℝ) - (W4.lo : ℝ)) * (S : ℝ) := by exact_mod_cast hP
        rwa [hS3] at hPR'
      have hm1 : (W1.lo : ℝ) * (w2h : ℝ) * (3 * S + (W4.lo : ℝ) - (W1.lo : ℝ) - (w2h : ℝ))
          ≤ (W1.lo : ℝ) * (w2h : ℝ) * (3 * S + w4 * S - (W1.lo : ℝ) - (w2h : ℝ)) := by
        have hprod := mul_nonneg (mul_nonneg h1loR hh0R) (by linarith [hw4.1] : 0 ≤ w4 * S - (W4.lo : ℝ))
        linarith
      have hm2 : (W1.lo : ℝ) * (w2h : ℝ) * (3 * S + w4 * S - (W1.lo : ℝ) - (w2h : ℝ))
          ≤ (w1 * S) * (w2h : ℝ) * (3 * S + w4 * S - w1 * S - (w2h : ℝ)) := by
        have hid : (w1 * S) * (3 * S + w4 * S - w1 * S - (w2h : ℝ))
            - (W1.lo : ℝ) * (3 * S + w4 * S - (W1.lo : ℝ) - (w2h : ℝ))
            = (w1 * S - (W1.lo : ℝ)) * (3 * S + w4 * S - (w2h : ℝ) - w1 * S - (W1.lo : ℝ)) := by ring
        have hp : 0 ≤ 3 * S + w4 * S - (w2h : ℝ) - w1 * S - (W1.lo : ℝ) := by
          nlinarith only [hw1.1, hw1.2, h1hiR, hw4.1, h4loR, hh1R, hSR]
        have hnn : 0 ≤ (w1 * S) * (3 * S + w4 * S - w1 * S - (w2h : ℝ))
            - (W1.lo : ℝ) * (3 * S + w4 * S - (W1.lo : ℝ) - (w2h : ℝ)) := by nlinarith only [hid, hw1.1, hp]
        have hprod := mul_nonneg hh0R hnn
        linarith
      have hm3 : (w1 * S) * (w2h : ℝ) * (3 * S + w4 * S - w1 * S - (w2h : ℝ))
          < (w1 * S) * (w2 * S) * (3 * S + w4 * S - w1 * S - w2 * S) := by
        have hid : (w2 * S) * (3 * S + w4 * S - w1 * S - w2 * S)
            - (w2h : ℝ) * (3 * S + w4 * S - w1 * S - (w2h : ℝ))
            = (w2 * S - (w2h : ℝ)) * (3 * S + w4 * S - w1 * S - w2 * S - (w2h : ℝ)) := by ring
        have hp : 0 < 3 * S + w4 * S - w1 * S - w2 * S - (w2h : ℝ) := by
          nlinarith only [hw1.2, h1hiR, hw4.1, h4loR, hh1R, hw21, hSR]
        have hpos2 : 0 < (w2 * S) * (3 * S + w4 * S - w1 * S - w2 * S)
            - (w2h : ℝ) * (3 * S + w4 * S - w1 * S - (w2h : ℝ)) := by nlinarith only [hid, hgt, hp]
        have hprod := mul_pos hw1p hpos2
        linarith
      have hm4 : (S - w4 * S) ^ 2 * S ≤ (S - (W4.lo : ℝ)) ^ 2 * S := by
        have hsq : (S - w4 * S) ^ 2 ≤ (S - (W4.lo : ℝ)) ^ 2 := by nlinarith only [hw4.1, hw4.2, h4hiR]
        nlinarith only [hsq, hSR]
      nlinarith only [hQ_S, hPR, hm1, hm2, hm3, hm4]

/- ### Part 3: Words, BulkTree, VSplit2 / BTree, Soundness, and D5 Gluing -/

private lemma wAt_le_iff_chordOrder {p : Fin 5 → ℝ²} {s : ℝ} {w : Fin 5 → ℝ}
    (h : NormPent p s w) {a b : Nat} (ha : a < 5) (hb : b < 5)
    (hle : chordOrder a ≤ chordOrder b) : wAt w a ≤ wAt w b := by
  have h01 := h.h01; have h14 := h.h14; have h42 := h.h42; have h23 := h.h23
  interval_cases a <;> interval_cases b <;> simp [chordOrder, wAt] at hle ⊢ <;> linarith

private lemma mem_allWords_of_valid (wd : W5)
    (h0 : wd.r0 < 5) (h1 : wd.r1 < 5) (h2 : wd.r2 < 5) (h3 : wd.r3 < 5) (h4 : wd.r4 < 5)
    (hk : univKilled wd = false) : wd ∈ allWords := by
  have hmem : ∀ (r0 r1 r2 r3 r4 : Nat), r0 < 5 → r1 < 5 → r2 < 5 → r3 < 5 → r4 < 5 →
      univKilled ⟨r0, r1, r2, r3, r4⟩ = false → ⟨r0, r1, r2, r3, r4⟩ ∈ allWords := by
    intro r0 r1 r2 r3 r4 hr0 hr1 hr2 hr3 hr4 huk
    have hfold : ∀ {α : Type} (l : List Nat) (f : Nat → List α → List α) (x : α) (acc : List α),
        (∀ n acc', x ∈ acc' → x ∈ f n acc') →
        (∃ n ∈ l, ∀ acc', x ∈ f n acc') → x ∈ l.foldr f acc := by
      intro α l f x acc hpres ⟨n, hn, hhit⟩
      induction l with
      | nil => simp at hn
      | cons a t ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hn with rfl | ht
        · exact hhit _
        · exact hpres a _ (ih ht)
    have haux_pres : ∀ a b c d e acc', ⟨r0, r1, r2, r3, r4⟩ ∈ acc' →
        ⟨r0, r1, r2, r3, r4⟩ ∈ allWordsAux a b c d e acc' := by
      intro a b c d e acc' hm; unfold allWordsAux; dsimp only; split_ifs <;> simp [hm]
    have hmem5 : ∀ n, n < 5 → n ∈ ([0, 1, 2, 3, 4] : List Nat) := by
      intro n hn; interval_cases n <;> simp
    unfold allWords
    refine hfold _ _ _ _ (fun a acc' hm => ?_) ⟨r0, hmem5 r0 hr0, fun acc' => ?_⟩
    · clear hr0 hr1 hr2 hr3 hr4 huk
      have hpres_fold : ∀ {β : Type} (l : List β) (g : β → List W5 → List W5) (base : List W5),
          (∀ b base', ⟨r0, r1, r2, r3, r4⟩ ∈ base' → ⟨r0, r1, r2, r3, r4⟩ ∈ g b base') →
          ⟨r0, r1, r2, r3, r4⟩ ∈ base → ⟨r0, r1, r2, r3, r4⟩ ∈ l.foldr g base := by
        intro β l g base hg hb; induction l with
        | nil => exact hb
        | cons x t ih => exact hg x _ ih
      exact hpres_fold _ _ _ (fun b _ hb => hpres_fold _ _ _ (fun c _ hc =>
        hpres_fold _ _ _ (fun d _ hd => hpres_fold _ _ _ (fun e _ he =>
          haux_pres a b c d e _ he) hd) hc) hb) hm
    · have hpres_fold : ∀ {β : Type} (l : List β) (g : β → List W5 → List W5) (base : List W5),
          (∀ b base', ⟨r0, r1, r2, r3, r4⟩ ∈ base' → ⟨r0, r1, r2, r3, r4⟩ ∈ g b base') →
          ⟨r0, r1, r2, r3, r4⟩ ∈ base → ⟨r0, r1, r2, r3, r4⟩ ∈ l.foldr g base := by
        intro β l g base hg hb; induction l with
        | nil => exact hb
        | cons x t ih => exact hg x _ ih
      refine hfold _ _ _ _ (fun b _ hb => hpres_fold _ _ _ (fun c _ hc =>
        hpres_fold _ _ _ (fun d _ hd => hpres_fold _ _ _ (fun e _ he =>
          haux_pres r0 b c d e _ he) hd) hc) hb) ⟨r1, hmem5 r1 hr1, fun _ => ?_⟩
      refine hfold _ _ _ _ (fun c _ hc => hpres_fold _ _ _ (fun d _ hd =>
        hpres_fold _ _ _ (fun e _ he => haux_pres r0 r1 c d e _ he) hd) hc)
        ⟨r2, hmem5 r2 hr2, fun _ => ?_⟩
      refine hfold _ _ _ _ (fun d _ hd => hpres_fold _ _ _ (fun e _ he =>
        haux_pres r0 r1 r2 d e _ he) hd) ⟨r3, hmem5 r3 hr3, fun _ => ?_⟩
      refine hfold _ _ _ _ (fun e _ he => haux_pres r0 r1 r2 r3 e _ he)
        ⟨r4, hmem5 r4 hr4, fun _ => ?_⟩
      simp [allWordsAux, huk]
  cases wd; exact hmem _ _ _ _ _ h0 h1 h2 h3 h4 hk

private lemma nat_beq_iff (a b : Nat) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

private lemma nat_beq_false_iff (a b : Nat) : Nat.beq a b = false ↔ a ≠ b := by
  cases h : Nat.beq a b
  · simp only [true_iff]; intro he; rw [he, Nat.beq_refl] at h; cases h
  · simp only [Bool.true_eq_false, false_iff, not_not]; exact Nat.eq_of_beq_eq_true h

private lemma realizes_not_univKilled {p : Fin 5 → ℝ²} {s : ℝ} {w : Fin 5 → ℝ}
    (h : NormPent p s w) {x : ℝ²} {wd : W5} (hr : realizes p s w x wd) :
    univKilled wd = false := by
  rcases wd with ⟨r0, r1, r2, r3, r4⟩
  rcases hr with ⟨hr0, hr1, hr2, hr3, hr4, hd0, hd1, hd2, hd3, hd4⟩
  dsimp only at hr0 hr1 hr2 hr3 hr4 hd0 hd1 hd2 hd3 hd4
  have hwAt0 : ∀ n, 0 < wAt w n := by intro n; match n with | 0 => exact h.hw0 0 | 1 => exact h.hw0 1 | 2 => exact h.hw0 2 | 3 => exact h.hw0 3 | n+4 => exact h.hw0 4
  have hwAt1 : ∀ n, wAt w n < 1 := by intro n; match n with | 0 => exact h.hw1 0 | 1 => exact h.hw1 1 | 2 => exact h.hw1 2 | 3 => exact h.hw1 3 | n+4 => exact h.hw1 4
  by_contra htrue
  have hkt : univKilled ⟨r0, r1, r2, r3, r4⟩ = true := by cases hu : univKilled ⟨r0, r1, r2, r3, r4⟩ <;> simp_all
  unfold univKilled at hkt; dsimp only at hkt
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    nat_beq_iff, Nat.ble_eq] at hkt
  -- Each disjunct is killed by killer1 or killer2_sym!
  rcases hkt with (((((((((((hk10 | hk11) | hk12) | hk13) | hk14) | hk20) | hk21) | hk22) | hk23) | hk24) | hk3a) | hk3b)
  · exact killer1 h.toPentData x 0 (by rw [hd0]; exact hwAt0 _)
      (by simp only [show (0:Fin 5)+4=4 by decide, show (0:Fin 5)+1=1 by decide]; rw [hd4, hd1, hk10.1.1])
      (by simp only [show (0:Fin 5)+2=2 by decide]; rw [hd2, hk10.1.2]; rfl)
      (by simp only [show (0:Fin 5)+3=3 by decide]; rw [hd3, hk10.2]; rfl)
  · exact killer1 h.toPentData x 1 (by rw [hd1]; exact hwAt0 _)
      (by simp only [show (1:Fin 5)+4=0 by decide, show (1:Fin 5)+1=2 by decide]; rw [hd0, hd2, hk11.1.1])
      (by simp only [show (1:Fin 5)+2=3 by decide]; rw [hd3, hk11.1.2]; rfl)
      (by simp only [show (1:Fin 5)+3=4 by decide]; rw [hd4, hk11.2]; rfl)
  · exact killer1 h.toPentData x 2 (by rw [hd2]; exact hwAt0 _)
      (by simp only [show (2:Fin 5)+4=1 by decide, show (2:Fin 5)+1=3 by decide]; rw [hd1, hd3, hk12.1.1])
      (by simp only [show (2:Fin 5)+2=4 by decide]; rw [hd4, hk12.1.2]; rfl)
      (by simp only [show (2:Fin 5)+3=0 by decide]; rw [hd0, hk12.2]; rfl)
  · exact killer1 h.toPentData x 3 (by rw [hd3]; exact hwAt0 _)
      (by simp only [show (3:Fin 5)+4=2 by decide, show (3:Fin 5)+1=4 by decide]; rw [hd2, hd4, hk13.1.1])
      (by simp only [show (3:Fin 5)+2=0 by decide]; rw [hd0, hk13.1.2]; rfl)
      (by simp only [show (3:Fin 5)+3=1 by decide]; rw [hd1, hk13.2]; rfl)
  · exact killer1 h.toPentData x 4 (by rw [hd4]; exact hwAt0 _)
      (by simp only [show (4:Fin 5)+4=3 by decide, show (4:Fin 5)+1=0 by decide]; rw [hd3, hd0, hk14.1.1])
      (by simp only [show (4:Fin 5)+2=1 by decide]; rw [hd1, hk14.1.2]; rfl)
      (by simp only [show (4:Fin 5)+3=2 by decide]; rw [hd2, hk14.2]; rfl)
  · have hlt := killer2_sym h.toPentData x 0
      (by simp only [show (0:Fin 5)+2=2 by decide]; rw [hd0, hd2, hk20.1.1, hk20.1.2])
      (by rw [hd0, hk20.1.1]; rfl) (by rw [hd0]; exact hwAt1 _)
      (by simp only [show (0:Fin 5)+1=1 by decide]; rw [hd1]; exact hwAt1 _)
    simp only [show (0:Fin 5)+1=1 by decide, show (0:Fin 5)+2=2 by decide, show (0:Fin 5)+3=3 by decide] at hlt
    rw [hd1] at hlt
    rcases hk20.2 with hle | hle
    · have := wAt_le_iff_chordOrder h (by decide) hr1 hle; exact not_lt_of_ge this hlt.2
    · have := wAt_le_iff_chordOrder h (by decide) hr1 hle; exact not_lt_of_ge this hlt.1
  · have hlt := killer2_sym h.toPentData x 1
      (by simp only [show (1:Fin 5)+2=3 by decide]; rw [hd1, hd3, hk21.1.1, hk21.1.2])
      (by rw [hd1, hk21.1.1]; rfl) (by rw [hd1]; exact hwAt1 _)
      (by simp only [show (1:Fin 5)+1=2 by decide]; rw [hd2]; exact hwAt1 _)
    simp only [show (1:Fin 5)+1=2 by decide, show (1:Fin 5)+2=3 by decide, show (1:Fin 5)+3=4 by decide] at hlt
    rw [hd2] at hlt
    rcases hk21.2 with hle | hle
    · have := wAt_le_iff_chordOrder h (by decide) hr2 hle; exact not_lt_of_ge this hlt.2
    · have := wAt_le_iff_chordOrder h (by decide) hr2 hle; exact not_lt_of_ge this hlt.1
  · have hlt := killer2_sym h.toPentData x 2
      (by simp only [show (2:Fin 5)+2=4 by decide]; rw [hd2, hd4, hk22.1.1, hk22.1.2])
      (by rw [hd2, hk22.1.1]; rfl) (by rw [hd2]; exact hwAt1 _)
      (by simp only [show (2:Fin 5)+1=3 by decide]; rw [hd3]; exact hwAt1 _)
    simp only [show (2:Fin 5)+1=3 by decide, show (2:Fin 5)+2=4 by decide, show (2:Fin 5)+3=0 by decide] at hlt
    rw [hd3] at hlt
    rcases hk22.2 with hle | hle
    · have := wAt_le_iff_chordOrder h (by decide) hr3 hle; exact not_lt_of_ge this hlt.2
    · have := wAt_le_iff_chordOrder h (by decide) hr3 hle; exact not_lt_of_ge this hlt.1
  · have hlt := killer2_sym h.toPentData x 3
      (by simp only [show (3:Fin 5)+2=0 by decide]; rw [hd3, hd0, hk23.1.1, hk23.1.2])
      (by rw [hd3, hk23.1.1]; rfl) (by rw [hd3]; exact hwAt1 _)
      (by simp only [show (3:Fin 5)+1=4 by decide]; rw [hd4]; exact hwAt1 _)
    simp only [show (3:Fin 5)+1=4 by decide, show (3:Fin 5)+2=0 by decide, show (3:Fin 5)+3=1 by decide] at hlt
    rw [hd4] at hlt
    rcases hk23.2 with hle | hle
    · have := wAt_le_iff_chordOrder h (by decide) hr4 hle; exact not_lt_of_ge this hlt.2
    · have := wAt_le_iff_chordOrder h (by decide) hr4 hle; exact not_lt_of_ge this hlt.1
  · have hlt := killer2_sym h.toPentData x 4
      (by simp only [show (4:Fin 5)+2=1 by decide]; rw [hd4, hd1, hk24.1.1, hk24.1.2])
      (by rw [hd4, hk24.1.1]; rfl) (by rw [hd4]; exact hwAt1 _)
      (by simp only [show (4:Fin 5)+1=0 by decide]; rw [hd0]; exact hwAt1 _)
    simp only [show (4:Fin 5)+1=0 by decide, show (4:Fin 5)+2=1 by decide, show (4:Fin 5)+3=2 by decide] at hlt
    rw [hd0] at hlt
    rcases hk24.2 with hle | hle
    · have := wAt_le_iff_chordOrder h (by decide) hr0 hle; exact not_lt_of_ge this hlt.2
    · have := wAt_le_iff_chordOrder h (by decide) hr0 hle; exact not_lt_of_ge this hlt.1
  · -- Killer 3a: r0 == r3 && (r4 == 0 || r4 == 1)
    have hlt := killer2_sym h.toPentData x 3
      (by simp only [show (3:Fin 5)+2=0 by decide]; rw [hd3, hd0, hk3a.1])
      (by rw [hd3]; exact wAt_le_iff_chordOrder h (a := 3) (by decide) hr3 (by simp [chordOrder]))
      (by rw [hd3]; exact hwAt1 _)
      (by simp only [show (3:Fin 5)+1=4 by decide]; rw [hd4]; exact hwAt1 _)
    simp only [show (3:Fin 5)+1=4 by decide, show (3:Fin 5)+3=1 by decide] at hlt
    rw [hd4] at hlt
    rcases hk3a.2 with h40 | h41
    · rw [h40] at hlt; change w 0 < w 1 ∧ w 0 < w 0 at hlt; linarith [hlt.2]
    · rw [h41] at hlt; change w 1 < w 1 ∧ w 1 < w 0 at hlt; linarith [hlt.1]
  · -- Killer 3b: r2 == r4 && r2 != 3 && r3 == 0
    have hge : w 2 ≤ wAt w r2 := by
      have hne3 : r2 ≠ 3 := by intro he; rw [he] at hk3b; simp at hk3b
      have hord : chordOrder 2 ≤ chordOrder r2 := by
        have hlt5 : r2 < 5 := hr2
        clear hd0 hd1 hd2 hd3 hd4 htrue hk3b
        interval_cases r2 <;> simp_all [chordOrder]
      exact wAt_le_iff_chordOrder h (a := 2) (by decide) hr2 hord
    have hlt := killer2_sym h.toPentData x 2
      (by simp only [show (2:Fin 5)+2=4 by decide]; rw [hd2, hd4, hk3b.1.1])
      (by rw [hd2]; exact hge) (by rw [hd2]; exact hwAt1 _)
      (by simp only [show (2:Fin 5)+1=3 by decide]; rw [hd3]; exact hwAt1 _)
    simp only [show (2:Fin 5)+1=3 by decide, show (2:Fin 5)+3=0 by decide] at hlt
    rw [hd3, hk3b.2] at hlt; change w 0 < w 0 ∧ w 0 < w 4 at hlt; linarith [hlt.1]

/- #### Bulk Context & BulkTree -/

@[simp] private lemma forceLCoeff_eq {α : Type} (L : LCoeff) (k : LCoeff → α) :
    forceLCoeff L k = k L := by
  cases L; simp [forceLCoeff]

/- Cache-friendly form of `evalBulkWord`: the word is destructured once, so every check is a
closed term in the literal indices and the kernel shares repeated checks within one context. -/

private lemma evalBulkWordF_eq (ctx : BulkCtx) (wd : W5) : evalBulkWordF ctx wd = evalBulkWord ctx wd := by
  cases wd; rfl

private lemma mem_myFilter {α : Type} {p : α → Bool} {a : α} {xs : List α}
    (ha : a ∈ xs) (hp : p a = true) : a ∈ myFilter p xs := by
  induction xs with
  | nil => simp at ha
  | cons b t ih =>
    unfold myFilter
    rcases List.mem_cons.mp ha with rfl | ht
    · rw [hp]; simp
    · split_ifs <;> simp [ih ht]

/- A pruned node, with the continuation abstracted: lets one tree be checked in pieces. -/

private lemma checkBulkTree_prune (U W4 : Iv) (ws : List W5) (s1l s1h w2l w2h s0l s0h : Int)
    (child : BulkTree) :
    checkBulkTree U W4 ws (.prune s1l s1h w2l w2h s0l s0h child) =
      pruneThen U W4 ws s1l s1h w2l w2h s0l s0h (fun ws' => checkBulkTree U W4 ws' child) := rfl

private lemma pruneThen_and {U W4 : Iv} {ws : List W5} {s1l s1h w2l w2h s0l s0h : Int}
    {k1 k2 : List W5 → Bool}
    (h1 : pruneThen U W4 ws s1l s1h w2l w2h s0l s0h k1 = true)
    (h2 : pruneThen U W4 ws s1l s1h w2l w2h s0l s0h k2 = true) :
    pruneThen U W4 ws s1l s1h w2l w2h s0l s0h (fun ws' => k1 ws' && k2 ws') = true := by
  unfold pruneThen at *
  cases hb : buildBulkCtx U W4 s1l s1h w2l w2h s0l s0h <;> simp_all [forceList_eq]

/- The part of a bulk tree selected by a path of split choices; the prunes met on the way are
recomputed. Checking all parts of a partition is the same as checking the whole tree, but each
part is a separate kernel computation with its own (smaller) cache. -/

private lemma checkPart_nil (U W4 : Iv) (ws : List W5) (t : BulkTree) :
    checkPart U W4 ws t [] = checkBulkTree U W4 ws t := by
  cases t <;> rfl

private lemma pruneThen_mono {U W4 : Iv} {ws : List W5} {s1l s1h w2l w2h s0l s0h : Int}
    {k1 k2 k : List W5 → Bool}
    (h1 : pruneThen U W4 ws s1l s1h w2l w2h s0l s0h k1 = true)
    (h2 : pruneThen U W4 ws s1l s1h w2l w2h s0l s0h k2 = true)
    (H : ∀ ws', k1 ws' = true → k2 ws' = true → k ws' = true) :
    pruneThen U W4 ws s1l s1h w2l w2h s0l s0h k = true := by
  unfold pruneThen at h1 h2 ⊢
  cases hb : buildBulkCtx U W4 s1l s1h w2l w2h s0l s0h with
  | empty => rfl
  | bad => rw [hb] at h1; exact h1
  | ok ctx =>
    rw [hb] at h1 h2
    simp only [forceList_eq] at h1 h2 ⊢
    exact H _ h1 h2

private lemma checkPart_split_aux (t : BulkTree) : ∀ (U W4 : Iv) (ws : List W5) (p : List Bool),
    checkPart U W4 ws t (p ++ [false]) = true → checkPart U W4 ws t (p ++ [true]) = true →
    checkPart U W4 ws t p = true := by
  induction t with
  | cornerA => intro U W4 ws p h1 _; cases p <;> exact h1
  | empty => intro U W4 ws p h1 _; cases p <;> exact h1
  | leaf => intro U W4 ws p h1 _; cases p <;> exact h1
  | prune s1l s1h w2l w2h s0l s0h child ih =>
    intro U W4 ws p h1 h2
    have key : ∀ (b : Bool) (q : List Bool),
        checkPart U W4 ws (.prune s1l s1h w2l w2h s0l s0h child) (b :: q) =
          pruneThen U W4 ws s1l s1h w2l w2h s0l s0h (fun ws' => checkPart U W4 ws' child (b :: q)) :=
      fun _ _ => rfl
    cases p with
    | nil =>
      rw [List.nil_append, key] at h1 h2
      rw [checkPart_nil, checkBulkTree_prune]
      exact pruneThen_mono h1 h2 fun ws' a b => by
        rw [← checkPart_nil]; exact ih U W4 ws' [] a b
    | cons b q =>
      rw [List.cons_append, key] at h1 h2
      rw [key]
      exact pruneThen_mono h1 h2 fun ws' a c => ih U W4 ws' (b :: q) a c
  | splitU m l r ihl ihr =>
    intro U W4 ws p h1 h2
    cases p with
    | nil =>
      change (ile U.lo m && ile m U.hi && checkPart ⟨U.lo, m⟩ W4 ws l []) = true at h1
      change checkPart ⟨m, U.hi⟩ W4 ws r [] = true at h2
      rw [checkPart_nil] at h1 h2
      change (ile U.lo m && ile m U.hi && checkBulkTree ⟨U.lo, m⟩ W4 ws l &&
        checkBulkTree ⟨m, U.hi⟩ W4 ws r) = true
      rw [h1, h2]; rfl
    | cons b q =>
      cases b
      · change (ile U.lo m && ile m U.hi && checkPart ⟨U.lo, m⟩ W4 ws l (q ++ [false])) = true at h1
        change (ile U.lo m && ile m U.hi && checkPart ⟨U.lo, m⟩ W4 ws l (q ++ [true])) = true at h2
        change (ile U.lo m && ile m U.hi && checkPart ⟨U.lo, m⟩ W4 ws l q) = true
        simp only [Bool.and_eq_true] at h1 h2 ⊢
        exact ⟨h1.1, ihl _ _ _ _ h1.2 h2.2⟩
      · exact ihr _ _ _ _ h1 h2
  | splitW4 m l r ihl ihr =>
    intro U W4 ws p h1 h2
    cases p with
    | nil =>
      change (ile W4.lo m && ile m W4.hi && checkPart U ⟨W4.lo, m⟩ ws l []) = true at h1
      change checkPart U ⟨m, W4.hi⟩ ws r [] = true at h2
      rw [checkPart_nil] at h1 h2
      change (ile W4.lo m && ile m W4.hi && checkBulkTree U ⟨W4.lo, m⟩ ws l &&
        checkBulkTree U ⟨m, W4.hi⟩ ws r) = true
      rw [h1, h2]; rfl
    | cons b q =>
      cases b
      · change (ile W4.lo m && ile m W4.hi && checkPart U ⟨W4.lo, m⟩ ws l (q ++ [false])) = true at h1
        change (ile W4.lo m && ile m W4.hi && checkPart U ⟨W4.lo, m⟩ ws l (q ++ [true])) = true at h2
        change (ile W4.lo m && ile m W4.hi && checkPart U ⟨W4.lo, m⟩ ws l q) = true
        simp only [Bool.and_eq_true] at h1 h2 ⊢
        exact ⟨h1.1, ihl _ _ _ _ h1.2 h2.2⟩
      · exact ihr _ _ _ _ h1 h2

private lemma checkPart_split {U W4 : Iv} {ws : List W5} {t : BulkTree} (p : List Bool)
    (h1 : checkPart U W4 ws t (p ++ [false]) = true) (h2 : checkPart U W4 ws t (p ++ [true]) = true) :
    checkPart U W4 ws t p = true :=
  checkPart_split_aux t U W4 ws p h1 h2

/- ### Part 4: Bulk soundness, Corner B (`VSplit2` / `BTree`) and soundness, D5 Gluing -/

private lemma memIv_ivAt {w : Fin 5 → ℝ} {W0 W1 W2 W3 W4 : Iv}
    (h0 : memIv (w 0) W0) (h1 : memIv (w 1) W1) (h2 : memIv (w 2) W2)
    (h3 : memIv (w 3) W3) (h4 : memIv (w 4) W4) (i : Nat) :
    memIv (wAt w i) (ivAt W0 W1 W2 W3 W4 i) := by
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | _ + 4 => exact h4

private lemma memIv_mkLCoeff {wi wi1 wi3 d0 d1 d2 d3 : ℝ} {Wi Wi1 Wi3 D0 D1 D2 D3 : Iv}
    (hi : memIv wi Wi) (hi1 : memIv wi1 Wi1) (hi3 : memIv wi3 Wi3)
    (hlo : 0 ≤ Wi.lo) (hhi : Wi.hi ≤ S)
    (hd0 : memIv d0 D0) (hd1 : memIv d1 D1) (hd2 : memIv d2 D2) (hd3 : memIv d3 D3) :
    memIv ((2 - 2 * wi3 + wi * wi1) * d0
        + wi * (3 - wi - 2 * wi1 + wi3) * d1
        + (wi * wi1 - (2 - wi) * (1 - wi3)) * d2
        - wi * (4 - wi) * d3
        - wi * (1 - wi3 - 2 * wi1 + wi * wi1))
      (evalLCoeff (mkLCoeff Wi Wi1 Wi3) D0 D1 D2 D3) := by
  unfold evalLCoeff mkLCoeff; simp only [forceIv_eq]
  have hww := memIv_imul hi hi1
  have hc0 : memIv (2 - 2 * wi3 + wi * wi1) (iadd (isub iv2 (iscale 2 Wi3)) (imul Wi Wi1)) := by
    have h2 : memIv (2 * wi3) (iscale 2 Wi3) := by simpa using memIv_iscale 2 hi3
    exact memIv_iadd (memIv_isub memIv_iv2 h2) hww
  have hc1 : memIv (wi * (3 - wi - 2 * wi1 + wi3))
      (imul Wi (iadd (isub (isub iv3 Wi) (iscale 2 Wi1)) Wi3)) := by
    have h2 : memIv (2 * wi1) (iscale 2 Wi1) := by simpa using memIv_iscale 2 hi1
    exact memIv_imul hi (memIv_iadd (memIv_isub (memIv_isub memIv_iv3 hi) h2) hi3)
  have hc2 : memIv (wi * wi1 - (2 - wi) * (1 - wi3))
      (isub (imul Wi Wi1) (imul (isub iv2 Wi) (isub iv1 Wi3))) :=
    memIv_isub hww (memIv_imul (memIv_isub memIv_iv2 hi) (memIv_isub memIv_iv1 hi3))
  have hc3 : memIv (-(wi * (4 - wi))) ⟨Int.neg (f4Iv Wi).hi, Int.neg (f4Iv Wi).lo⟩ :=
    memIv_ineg (memIv_f4Iv hi hlo hhi)
  have hcst : memIv (wi * (1 - wi3 - 2 * wi1 + wi * wi1))
      (imul Wi (iadd (isub (isub iv1 Wi3) (iscale 2 Wi1)) (imul Wi Wi1))) := by
    have h2 : memIv (2 * wi1) (iscale 2 Wi1) := by simpa using memIv_iscale 2 hi1
    exact memIv_imul hi (memIv_iadd (memIv_isub (memIv_isub memIv_iv1 hi3) h2) hww)
  have hterm : (2 - 2 * wi3 + wi * wi1) * d0
        + wi * (3 - wi - 2 * wi1 + wi3) * d1
        + (wi * wi1 - (2 - wi) * (1 - wi3)) * d2
        - wi * (4 - wi) * d3
        - wi * (1 - wi3 - 2 * wi1 + wi * wi1) =
      (((2 - 2 * wi3 + wi * wi1) * d0 + wi * (3 - wi - 2 * wi1 + wi3) * d1)
        + ((wi * wi1 - (2 - wi) * (1 - wi3)) * d2 + -(wi * (4 - wi)) * d3))
        - wi * (1 - wi3 - 2 * wi1 + wi * wi1) := by ring
  rw [hterm]
  exact memIv_isub (memIv_iadd (memIv_iadd (memIv_imul hc0 hd0) (memIv_imul hc1 hd1))
    (memIv_iadd (memIv_imul hc2 hd2) (memIv_imul hc3 hd3))) hcst

private lemma memIv_sub_iv4 {x : ℝ} {Ix : Iv} (hx : memIv x Ix) :
    memIv (4 - x) ⟨Int.sub S4 Ix.hi, Int.sub S4 Ix.lo⟩ := by
  have := memIv_isub memIv_iv4 hx; exact this

private lemma memIv_div2 {x y : ℝ} {a b : Int}
    (hx : (a : ℝ) ≤ x * (S : ℝ)) (hy : x * (S : ℝ) ≤ (b : ℝ)) (hxy : 2 * y = x) :
    memIv y ⟨fdiv a 2, cdiv b 2⟩ := by
  have h2 : (0 : Int) < 2 := by decide
  have h1 := fdiv_le_R (a := a) h2
  have h2' := le_cdiv_R (a := b) h2
  simp only [Int.cast_ofNat] at h1 h2'
  unfold memIv; dsimp only
  have : 2 * (y * (S : ℝ)) = x * (S : ℝ) := by linear_combination (S : ℝ) * hxy
  constructor <;> linarith

private lemma buildBulkCtx_sound {p : Fin 5 → ℝ²} {s : ℝ} {w : Fin 5 → ℝ}
    (h : NormPent p s w) {U W4 : Iv}
    (hU : memIv (Real.sqrt (w 3)) U) (hW4 : memIv (w 4) W4)
    {s1l s1h w2l w2h s0l s0h : Int} :
    match buildBulkCtx U W4 s1l s1h w2l w2h s0l s0h with
    | .bad => True
    | .empty => False
    | .ok ctx => BulkCtxValid ctx p s w := by
  obtain ⟨hu2, hk1p, hk0p, hsq1, hsq0, h1w1, h1w0⟩ := k_identities h
  set u := Real.sqrt (w 3)
  set k1 := (1 - w 1) / u
  set k0 := (1 - w 0) / u
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (h.hw0 3)
  have hSR : (0 : ℝ) < (S : ℝ) := S_pos_R
  have hS : (0 : Int) < S := by decide
  unfold buildBulkCtx
  simp only [forceIv_eq, forceLCoeff_eq, forceInt_eq]
  by_cases hdom : (!(ile 0 U.lo && ile U.hi S && ile 0 W4.lo && ile W4.hi S)) = true
  · rw [if_pos hdom]; trivial
  · rw [if_neg hdom]
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or] at hdom
    have hU0 : 0 ≤ U.lo := by
      have : ile 0 U.lo = true := by cases h' : ile 0 U.lo <;> simp_all
      exact (ile_iff _ _).mp this
    have hU1 : U.hi ≤ S := by
      have : ile U.hi S = true := by cases h' : ile U.hi S <;> simp_all
      exact (ile_iff _ _).mp this
    have h40 : 0 ≤ W4.lo := by
      have : ile 0 W4.lo = true := by cases h' : ile 0 W4.lo <;> simp_all
      exact (ile_iff _ _).mp this
    have h41 : W4.hi ≤ S := by
      have : ile W4.hi S = true := by cases h' : ile W4.hi S <;> simp_all
      exact (ile_iff _ _).mp this
    set W3 : Iv := ⟨fdiv (Int.mul U.lo U.lo) S, cdiv (Int.mul U.hi U.hi) S⟩
    have hW3 : memIv (w 3) W3 := by
      rw [← hu2]
      have hsq := memIv_isq hU
      unfold isq at hsq; rw [if_pos ((ile_iff _ _).mpr hU0)] at hsq; exact hsq
    have h30 : 0 ≤ W3.lo := Int.ediv_nonneg (mul_nonneg hU0 hU0) (by decide)
    have h31 : W3.hi ≤ S := by
      have h1 : U.hi * U.hi ≤ S * S := by
        have hUh0 : 0 ≤ U.hi := le_trans hU0 (by
          have : (U.lo : ℝ) ≤ (U.hi : ℝ) := by unfold memIv at hU; linarith
          exact_mod_cast this)
        nlinarith only [hUh0, hU1]
      unfold W3 cdiv; dsimp only; simp only [int_mul_eq, int_neg_eq]
      have : -(S * S) ≤ -(U.hi * U.hi) := by omega
      have hdiv : -S ≤ Int.ediv (-(U.hi * U.hi)) S := by
        have : Int.ediv (-(S * S)) S ≤ Int.ediv (-(U.hi * U.hi)) S := Int.ediv_le_ediv (by decide) this
        have hss : Int.ediv (-(S * S)) S = -S := by decide
        omega
      omega
    set r1 : Iv := imul ⟨Int.sub S4 W3.hi, Int.sub S4 W3.lo⟩ (f4Iv W4)
    have hr1 : memIv ((4 - w 3) * (w 4 * (4 - w 4))) r1 :=
      memIv_imul (memIv_sub_iv4 hW3) (memIv_f4Iv hW4 h40 h41)
    by_cases hsq1c : (!checkSqrt r1 s1l s1h) = true
    · rw [if_pos hsq1c]; trivial
    · rw [if_neg hsq1c]
      have hsq1t : checkSqrt r1 s1l s1h = true := by cases h' : checkSqrt r1 s1l s1h <;> simp_all
      have h2k1_eq : Real.sqrt ((4 - w 3) * (w 4 * (4 - w 4))) = 2 * k1 + u * w 4 := by
        rw [show (4 - w 3) * (w 4 * (4 - w 4)) = (2 * k1 + u * w 4) ^ 2 by linarith [hsq1]]
        exact Real.sqrt_sq (by nlinarith only [hk1p, hu_pos, h.hw0 4])
      have hs1_mem : memIv (2 * k1 + u * w 4) ⟨s1l, s1h⟩ := by
        rw [← h2k1_eq]
        exact checkSqrt_sound (mul_nonneg (by linarith [h.hw1 3]) (mul_nonneg (le_of_lt (h.hw0 4)) (by linarith [h.hw1 4]))) hr1 hsq1t
      have huw4 : memIv (u * w 4) (imul U W4) := memIv_imul hU hW4
      have hK1 : memIv k1 ⟨fdiv (Int.sub s1l (imul U W4).hi) 2, cdiv (Int.sub s1h (imul U W4).lo) 2⟩ := by
        have hsub := memIv_isub hs1_mem huw4
        exact memIv_div2 hsub.1 hsub.2 (by ring)
      set K1 : Iv := ⟨fdiv (Int.sub s1l (imul U W4).hi) 2, cdiv (Int.sub s1h (imul U W4).lo) 2⟩
      have h1w1_mem : memIv (w 1) ⟨Int.sub S (imul U K1).hi, Int.sub S (imul U K1).lo⟩ := by
        have := memIv_isub memIv_iv1 (memIv_imul hU hK1)
        rwa [show 1 - u * k1 = w 1 by linarith] at this
      have hw1_01 : memIv (w 1) iv01 := memIv_iv01 (le_of_lt (h.hw0 1)) (le_of_lt (h.hw1 1))
      cases hi1 : inter iv01 ⟨Int.sub S (imul U K1).hi, Int.sub S (imul U K1).lo⟩ with
      | none => exact inter_none_absurd hw1_01 h1w1_mem hi1
      | some W1raw =>
        have hW1raw : memIv (w 1) W1raw := memIv_inter hw1_01 h1w1_mem hi1
        have hW1raw_bounds : 0 ≤ W1raw.lo ∧ W1raw.hi ≤ S := by
          unfold inter at hi1; dsimp only at hi1; split_ifs at hi1
          injection hi1 with heq; rw [← heq]; dsimp only [iv01]; rw [imax_eq, imin_eq]
          exact ⟨le_max_left _ _, min_le_left _ _⟩
        dsimp only
        by_cases hlt14 : ilt W1raw.hi W4.lo = true
        · rw [if_pos hlt14]
          rw [ilt_iff] at hlt14
          have hR : (W1raw.hi : ℝ) < (W4.lo : ℝ) := by exact_mod_cast hlt14
          unfold memIv at hW1raw hW4
          nlinarith only [hR, hW1raw.2, hW4.1, h.h14, hSR]
        · rw [if_neg hlt14]
          set W1 : Iv := ⟨imax W1raw.lo W4.lo, W1raw.hi⟩
          have hW1 : memIv (w 1) W1 := by
            unfold memIv at hW1raw hW4 ⊢; dsimp only [W1]; rw [imax_eq, Int.cast_max]
            exact ⟨max_le hW1raw.1 (by nlinarith only [hW4.1, h.h14, hSR]), hW1raw.2⟩
          have h10 : 0 ≤ W1.lo := by dsimp [W1]; rw [imax_eq]; exact le_trans hW1raw_bounds.1 (le_max_left _ _)
          have h11 : W1.hi ≤ S := hW1raw_bounds.2
          by_cases hcw2 : (!checkW2 W1 W4 w2l w2h) = true
          · rw [if_pos hcw2]; trivial
          · rw [if_neg hcw2]
            have hcw2t : checkW2 W1 W4 w2l w2h = true := by cases h' : checkW2 W1 W4 w2l w2h <;> simp_all
            have hQ1 := pent_Q h.toPentData 1
            simp only [show (1 : Fin 5) + 1 = 2 by decide, show (1 : Fin 5) + 3 = 4 by decide] at hQ1
            have hW2raw : memIv (w 2) ⟨w2l, w2h⟩ :=
              checkW2_sound hW1 hW4 h10 h11 h40 h41 (h.hw0 1) (h.hw0 2) (h.hw1 2) hQ1 hcw2t
            have hW2_34 : memIv (w 2) ⟨W3.lo, W4.hi⟩ := by
              unfold memIv at hW3 hW4 ⊢; dsimp only
              exact ⟨by nlinarith only [hW3.1, h.h23, hSR], by nlinarith only [hW4.2, h.h42, hSR]⟩
            cases hi2 : inter ⟨w2l, w2h⟩ ⟨W3.lo, W4.hi⟩ with
            | none => exact inter_none_absurd hW2raw hW2_34 hi2
            | some W2 =>
              have hW2 : memIv (w 2) W2 := memIv_inter hW2raw hW2_34 hi2
              have h20 : 0 ≤ W2.lo := by
                unfold inter at hi2; dsimp only at hi2; split_ifs at hi2
                injection hi2 with heq; rw [← heq]; dsimp only; rw [imax_eq]
                exact le_trans h30 (le_max_right _ _)
              have h21 : W2.hi ≤ S := by
                unfold inter at hi2; dsimp only at hi2; split_ifs at hi2
                injection hi2 with heq; rw [← heq]; dsimp only; rw [imin_eq]
                exact le_trans (min_le_right _ _) h41
              set r0 : Iv := imul ⟨Int.sub S4 W3.hi, Int.sub S4 W3.lo⟩ (f4Iv W2)
              have hr0 : memIv ((4 - w 3) * (w 2 * (4 - w 2))) r0 :=
                memIv_imul (memIv_sub_iv4 hW3) (memIv_f4Iv hW2 h20 h21)
              dsimp only
              by_cases hsq0c : (!checkSqrt r0 s0l s0h) = true
              · rw [if_pos hsq0c]; trivial
              · rw [if_neg hsq0c]
                have hsq0t : checkSqrt r0 s0l s0h = true := by cases h' : checkSqrt r0 s0l s0h <;> simp_all
                have h2k0_eq : Real.sqrt ((4 - w 3) * (w 2 * (4 - w 2))) = 2 * k0 + u * w 2 := by
                  rw [show (4 - w 3) * (w 2 * (4 - w 2)) = (2 * k0 + u * w 2) ^ 2 by linarith [hsq0]]
                  exact Real.sqrt_sq (by nlinarith only [hk0p, hu_pos, h.hw0 2])
                have hs0_mem : memIv (2 * k0 + u * w 2) ⟨s0l, s0h⟩ := by
                  rw [← h2k0_eq]
                  exact checkSqrt_sound (mul_nonneg (by linarith [h.hw1 3]) (mul_nonneg (le_of_lt (h.hw0 2)) (by linarith [h.hw1 2]))) hr0 hsq0t
                have huw2 : memIv (u * w 2) (imul U W2) := memIv_imul hU hW2
                have hK0 : memIv k0 ⟨fdiv (Int.sub s0l (imul U W2).hi) 2, cdiv (Int.sub s0h (imul U W2).lo) 2⟩ := by
                  have hsub := memIv_isub hs0_mem huw2
                  exact memIv_div2 hsub.1 hsub.2 (by ring)
                set K0 : Iv := ⟨fdiv (Int.sub s0l (imul U W2).hi) 2, cdiv (Int.sub s0h (imul U W2).lo) 2⟩
                have h1w0_mem : memIv (w 0) ⟨Int.sub S (imul U K0).hi, Int.sub S (imul U K0).lo⟩ := by
                  have := memIv_isub memIv_iv1 (memIv_imul hU hK0)
                  rwa [show 1 - u * k0 = w 0 by linarith] at this
                have hw0_01 : memIv (w 0) iv01 := memIv_iv01 (le_of_lt (h.hw0 0)) (le_of_lt (h.hw1 0))
                cases hi0 : inter iv01 ⟨Int.sub S (imul U K0).hi, Int.sub S (imul U K0).lo⟩ with
                | none => exact inter_none_absurd hw0_01 h1w0_mem hi0
                | some W0raw =>
                  have hW0raw : memIv (w 0) W0raw := memIv_inter hw0_01 h1w0_mem hi0
                  have hW0raw_bounds : 0 ≤ W0raw.lo ∧ W0raw.hi ≤ S := by
                    unfold inter at hi0; dsimp only at hi0; split_ifs at hi0
                    injection hi0 with heq; rw [← heq]; dsimp only [iv01]; rw [imax_eq, imin_eq]
                    exact ⟨le_max_left _ _, min_le_left _ _⟩
                  dsimp only
                  by_cases hlt01 : ilt W0raw.hi W1.lo = true
                  · rw [if_pos hlt01]
                    rw [ilt_iff] at hlt01
                    have hR : (W0raw.hi : ℝ) < (W1.lo : ℝ) := by exact_mod_cast hlt01
                    unfold memIv at hW0raw hW1
                    nlinarith only [hR, hW0raw.2, hW1.1, h.h01, hSR]
                  · rw [if_neg hlt01]
                    set W0 : Iv := ⟨imax W0raw.lo W1.lo, W0raw.hi⟩
                    have hW0 : memIv (w 0) W0 := by
                      unfold memIv at hW0raw hW1 ⊢; dsimp only [W0]; rw [imax_eq, Int.cast_max]
                      exact ⟨max_le hW0raw.1 (by nlinarith only [hW1.1, h.h01, hSR]), hW0raw.2⟩
                    have h00 : 0 ≤ W0.lo := by dsimp [W0]; rw [imax_eq]; exact le_trans hW0raw_bounds.1 (le_max_left _ _)
                    have h01' : W0.hi ≤ S := hW0raw_bounds.2
                    exact ⟨hU, hW0, hW1, hW2, hW3, hW4, hK0, hK1,
                      h00, h01', h10, h11, h20, h21, h30, h31, h40, h41, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma memIv_eTriIv {a d0 d1 d2 : ℝ} {A D0 D1 D2 : Iv} {same02 same01 same12 : Bool}
    (ha : memIv a A) (hlo : 0 ≤ A.lo) (hhi : A.hi ≤ S)
    (h0 : memIv d0 D0) (h1 : memIv d1 D1) (h2 : memIv d2 D2)
    (hs01 : same01 = true → d0 = d1) (hs12 : same12 = true → d1 = d2)
    (heq : if same02 = true then (4 - a) * d1 - (1 + d1 - d0) ^ 2 = 0
           else a * (4 - a) * d1 - (d0 - d2) ^ 2 - a * (1 + d1 - d0) * (1 + d1 - d2) = 0) :
    has0 (eTriIv A D0 D1 D2 same02 same01 same12) = true := by
  have hp : memIv (1 + d1 - d0) (if same01 then iv1 else iadd iv1 (isub D1 D0)) := by
    cases same01
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have := memIv_iadd memIv_iv1 (memIv_isub h1 h0)
      rwa [show 1 + (d1 - d0) = 1 + d1 - d0 by ring] at this
    · simp only [↓reduceIte]; rw [hs01 rfl, add_sub_cancel_right]; exact memIv_iv1
  unfold eTriIv
  cases same02
  · simp only [Bool.false_eq_true, ↓reduceIte] at heq ⊢
    have hq : memIv (1 + d1 - d2) (if same12 then iv1 else iadd iv1 (isub D1 D2)) := by
      cases same12
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have := memIv_iadd memIv_iv1 (memIv_isub h1 h2)
        rwa [show 1 + (d1 - d2) = 1 + d1 - d2 by ring] at this
      · simp only [↓reduceIte]; rw [hs12 rfl, add_sub_cancel_right]; exact memIv_iv1
    have hm := memIv_isub (memIv_isub (memIv_imul (memIv_f4Iv ha hlo hhi) h1) (memIv_isq (memIv_isub h0 h2)))
      (memIv_imul ha (memIv_imul hp hq))
    rw [show a * (4 - a) * d1 - (d0 - d2) ^ 2 - a * ((1 + d1 - d0) * (1 + d1 - d2)) = 0 by linarith] at hm
    exact memIv_has0 hm
  · simp only [↓reduceIte] at heq ⊢
    have hm := memIv_isub (memIv_imul (memIv_sub_iv4 ha) h1) (memIv_isq hp)
    rw [heq] at hm; exact memIv_has0 hm

private lemma evalBulkWord_sound {p : Fin 5 → ℝ²} {s : ℝ} {w : Fin 5 → ℝ}
    (h : NormPent p s w) {ctx : BulkCtx} (hctx : BulkCtxValid ctx p s w)
    {x : ℝ²} {wd : W5} (hr : realizes p s w x wd) :
    evalBulkWord ctx wd = true := by
  rcases hr with ⟨hr0, hr1, hr2, hr3, hr4, hd0, hd1, hd2, hd3, hd4⟩
  have hm0 : memIv (wAt w wd.r0) (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r0) :=
    memIv_ivAt hctx.hW0 hctx.hW1 hctx.hW2 hctx.hW3 hctx.hW4 wd.r0
  have hm1 : memIv (wAt w wd.r1) (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r1) :=
    memIv_ivAt hctx.hW0 hctx.hW1 hctx.hW2 hctx.hW3 hctx.hW4 wd.r1
  have hm2 : memIv (wAt w wd.r2) (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r2) :=
    memIv_ivAt hctx.hW0 hctx.hW1 hctx.hW2 hctx.hW3 hctx.hW4 wd.r2
  have hm3 : memIv (wAt w wd.r3) (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r3) :=
    memIv_ivAt hctx.hW0 hctx.hW1 hctx.hW2 hctx.hW3 hctx.hW4 wd.r3
  have hm4 : memIv (wAt w wd.r4) (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r4) :=
    memIv_ivAt hctx.hW0 hctx.hW1 hctx.hW2 hctx.hW3 hctx.hW4 wd.r4
  unfold evalBulkWord; dsimp only
  -- 1. Killer 4 branch cannot fire
  have hk4_false : !(((Nat.beq wd.r0 2 && Nat.beq wd.r3 3) || (Nat.beq wd.r0 3 && Nat.beq wd.r3 2)) &&
      (Nat.beq wd.r4 0 || Nat.beq wd.r4 1) && ilt ctx.W2.hi ctx.k4Rhs) = true := by
    by_contra hne
    have ht : (((Nat.beq wd.r0 2 && Nat.beq wd.r3 3) || (Nat.beq wd.r0 3 && Nat.beq wd.r3 2)) &&
        (Nat.beq wd.r4 0 || Nat.beq wd.r4 1) && ilt ctx.W2.hi ctx.k4Rhs) = true := by
      cases hc : (((Nat.beq wd.r0 2 && Nat.beq wd.r3 3) || (Nat.beq wd.r0 3 && Nat.beq wd.r3 2)) &&
        (Nat.beq wd.r4 0 || Nat.beq wd.r4 1) && ilt ctx.W2.hi ctx.k4Rhs) <;> simp_all
    simp only [Bool.and_eq_true, Bool.or_eq_true, nat_beq_iff, ilt_iff] at ht
    rcases ht with ⟨⟨h03, h4c⟩, hlt⟩
    have h03' : (s * dsq (p 0) x = w 2 ∧ s * dsq (p 3) x = w 3) ∨
                (s * dsq (p 0) x = w 3 ∧ s * dsq (p 3) x = w 2) := by
      rcases h03 with ⟨a, b⟩ | ⟨a, b⟩
      · left; rw [hd0, hd3, a, b]; exact ⟨rfl, rfl⟩
      · right; rw [hd0, hd3, a, b]; exact ⟨rfl, rfl⟩
    have h4_ge : w 1 ≤ s * dsq (p 4) x := by
      rcases h4c with a | a
      · rw [hd4, a]; change w 1 ≤ w 0; linarith [h.h01]
      · rw [hd4, a]; change w 1 ≤ w 1; exact le_rfl
    have h4_lt : s * dsq (p 4) x < 1 := by
      rcases h4c with a | a
      · rw [hd4, a]; exact h.hw1 0
      · rw [hd4, a]; exact h.hw1 1
    have hw2_lt : w 2 < (2 + w 1 - w 3) * w 3 := by
      rw [hctx.hk4] at hlt
      have hS : (0 : Int) < S := by decide
      have hSR : (0 : ℝ) < (S : ℝ) := S_pos_R
      have hS2 : (S2 : ℝ) = 2 * (S : ℝ) := by unfold S2 S; norm_num
      have hfd := fdiv_le_R (a := (S2 + ctx.W1.lo - ctx.W3.hi) * ctx.W3.lo) hS
      have hltR : (ctx.W2.hi : ℝ) < ((fdiv (Int.mul (Int.sub (Int.add S2 ctx.W1.lo) ctx.W3.hi) ctx.W3.lo) S : Int) : ℝ) := by
        exact_mod_cast hlt
      simp only [int_mul_eq, int_sub_eq, int_add_eq] at hltR
      simp only [Int.cast_mul, Int.cast_sub, Int.cast_add, hS2] at hfd
      have hw1m := hctx.hW1; have hw2m := hctx.hW2; have hw3m := hctx.hW3
      unfold memIv at hw1m hw2m hw3m
      have h3loR : (0 : ℝ) ≤ (ctx.W3.lo : ℝ) := by exact_mod_cast hctx.h3lo
      have h1loR : (0 : ℝ) ≤ (ctx.W1.lo : ℝ) := by exact_mod_cast hctx.h1lo
      have h3hiR : (ctx.W3.hi : ℝ) ≤ (S : ℝ) := by exact_mod_cast hctx.h3hi
      have h2m3 : 0 ≤ 2 * (S : ℝ) + (ctx.W1.lo : ℝ) - (ctx.W3.hi : ℝ) := by linarith
      have hprod : (2 * (S : ℝ) + (ctx.W1.lo : ℝ) - (ctx.W3.hi : ℝ)) * (ctx.W3.lo : ℝ)
          ≤ (2 * (S : ℝ) + w 1 * (S : ℝ) - w 3 * (S : ℝ)) * (w 3 * (S : ℝ)) :=
        mul_le_mul (by linarith [hw1m.1, hw3m.2]) hw3m.1 h3loR (by linarith [hw1m.1, hw3m.2])
      have hid : (2 * (S : ℝ) + w 1 * (S : ℝ) - w 3 * (S : ℝ)) * (w 3 * (S : ℝ))
          = (2 + w 1 - w 3) * w 3 * (S : ℝ) * (S : ℝ) := by ring
      have hmul : w 2 * (S : ℝ) * (S : ℝ) < (2 + w 1 - w 3) * w 3 * (S : ℝ) * (S : ℝ) := by
        nlinarith only [hltR, hfd, hw2m.2, hprod, hid, hSR]
      exact lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_right hmul (le_of_lt hSR)) (le_of_lt hSR)
    exact killer4 h x h03' h4_ge h4_lt hw2_lt
  rw [if_neg (by intro hc; rw [hc] at hk4_false; cases hk4_false)]
  -- 2. All 5 E_tri checks pass!
  have he0 : has0 (eTriIv ctx.W0 (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r0)
      (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r1)
      (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r2)
      (Nat.beq wd.r0 wd.r2) (Nat.beq wd.r0 wd.r1) (Nat.beq wd.r1 wd.r2)) = true := by
    refine memIv_eTriIv hctx.hW0 hctx.h0lo hctx.h0hi hm0 hm1 hm2
      (fun he => by rw [Nat.eq_of_beq_eq_true he]) (fun he => by rw [Nat.eq_of_beq_eq_true he]) ?_
    split_ifs with hs02
    · have he := pent_E_sym h.toPentData x 0 (by simp only [show (0:Fin 5)+2=2 by decide]; rw [hd0, hd2, Nat.eq_of_beq_eq_true hs02])
      simp only [show (0:Fin 5)+1=1 by decide] at he; rw [hd0, hd1] at he; exact he
    · have he := pent_E_tri h.toPentData x 0
      dsimp only at he; simp only [show (0:Fin 5)+1=1 by decide, show (0:Fin 5)+2=2 by decide] at he
      rw [hd0, hd1, hd2] at he; exact he
  have he1 : has0 (eTriIv ctx.W1 (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r1)
      (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r2)
      (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r3)
      (Nat.beq wd.r1 wd.r3) (Nat.beq wd.r1 wd.r2) (Nat.beq wd.r2 wd.r3)) = true := by
    refine memIv_eTriIv hctx.hW1 hctx.h1lo hctx.h1hi hm1 hm2 hm3
      (fun he => by rw [Nat.eq_of_beq_eq_true he]) (fun he => by rw [Nat.eq_of_beq_eq_true he]) ?_
    split_ifs with hs
    · have he := pent_E_sym h.toPentData x 1 (by simp only [show (1:Fin 5)+2=3 by decide]; rw [hd1, hd3, Nat.eq_of_beq_eq_true hs])
      simp only [show (1:Fin 5)+1=2 by decide] at he; rw [hd1, hd2] at he; exact he
    · have he := pent_E_tri h.toPentData x 1
      dsimp only at he; simp only [show (1:Fin 5)+1=2 by decide, show (1:Fin 5)+2=3 by decide] at he
      rw [hd1, hd2, hd3] at he; exact he
  have he2 : has0 (eTriIv ctx.W2 (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r2)
      (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r3)
      (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r4)
      (Nat.beq wd.r2 wd.r4) (Nat.beq wd.r2 wd.r3) (Nat.beq wd.r3 wd.r4)) = true := by
    refine memIv_eTriIv hctx.hW2 hctx.h2lo hctx.h2hi hm2 hm3 hm4
      (fun he => by rw [Nat.eq_of_beq_eq_true he]) (fun he => by rw [Nat.eq_of_beq_eq_true he]) ?_
    split_ifs with hs
    · have he := pent_E_sym h.toPentData x 2 (by simp only [show (2:Fin 5)+2=4 by decide]; rw [hd2, hd4, Nat.eq_of_beq_eq_true hs])
      simp only [show (2:Fin 5)+1=3 by decide] at he; rw [hd2, hd3] at he; exact he
    · have he := pent_E_tri h.toPentData x 2
      dsimp only at he; simp only [show (2:Fin 5)+1=3 by decide, show (2:Fin 5)+2=4 by decide] at he
      rw [hd2, hd3, hd4] at he; exact he
  have he3 : (if (Nat.beq wd.r0 0 || Nat.beq wd.r0 1) && (Nat.beq wd.r3 0 || Nat.beq wd.r3 1) && !Nat.beq wd.r0 wd.r3 then
      has0 (e301Iv ctx.W3 ctx.U ctx.K0 ctx.K1 (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r4))
    else has0 (eTriIv ctx.W3 (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r3)
      (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r4)
      (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r0)
      (Nat.beq wd.r3 wd.r0) (Nat.beq wd.r3 wd.r4) (Nat.beq wd.r4 wd.r0))) = true := by
    split_ifs with h01
    · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', nat_beq_iff, nat_beq_false_iff] at h01
      have h03 : (s * dsq (p 0) x = w 0 ∧ s * dsq (p 3) x = w 1) ∨
                 (s * dsq (p 0) x = w 1 ∧ s * dsq (p 3) x = w 0) := by
        rcases h01.1.1 with a | a <;> rcases h01.1.2 with b | b
        · exact False.elim (h01.2 (by omega))
        · left; rw [hd0, hd3, a, b]; exact ⟨rfl, rfl⟩
        · right; rw [hd0, hd3, a, b]; exact ⟨rfl, rfl⟩
        · exact False.elim (h01.2 (by omega))
      have he := E3_01_eq h x h03
      dsimp only at he; rw [hd4] at he
      unfold e301Iv
      have hm := memIv_isub (memIv_isub (memIv_imul (memIv_sub_iv4 hctx.hW3) hm4)
        (memIv_isq (memIv_isub hctx.hK1 hctx.hK0)))
        (memIv_imul (memIv_iadd hm4 (memIv_imul hctx.hU hctx.hK0)) (memIv_iadd hm4 (memIv_imul hctx.hU hctx.hK1)))
      rw [he] at hm; exact memIv_has0 hm
    · refine memIv_eTriIv hctx.hW3 hctx.h3lo hctx.h3hi hm3 hm4 hm0
        (fun he => by rw [Nat.eq_of_beq_eq_true he]) (fun he => by rw [Nat.eq_of_beq_eq_true he]) ?_
      split_ifs with hs
      · have he := pent_E_sym h.toPentData x 3 (by simp only [show (3:Fin 5)+2=0 by decide]; rw [hd3, hd0, Nat.eq_of_beq_eq_true hs])
        simp only [show (3:Fin 5)+1=4 by decide] at he; rw [hd3, hd4] at he; exact he
      · have he := pent_E_tri h.toPentData x 3
        dsimp only at he; simp only [show (3:Fin 5)+1=4 by decide, show (3:Fin 5)+2=0 by decide] at he
        rw [hd3, hd4, hd0] at he; exact he
  have he4 : has0 (eTriIv ctx.W4 (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r4)
      (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r0)
      (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r1)
      (Nat.beq wd.r4 wd.r1) (Nat.beq wd.r4 wd.r0) (Nat.beq wd.r0 wd.r1)) = true := by
    refine memIv_eTriIv hctx.hW4 hctx.h4lo hctx.h4hi hm4 hm0 hm1
      (fun he => by rw [Nat.eq_of_beq_eq_true he]) (fun he => by rw [Nat.eq_of_beq_eq_true he]) ?_
    split_ifs with hs
    · have he := pent_E_sym h.toPentData x 4 (by simp only [show (4:Fin 5)+2=1 by decide]; rw [hd4, hd1, Nat.eq_of_beq_eq_true hs])
      simp only [show (4:Fin 5)+1=0 by decide] at he; rw [hd4, hd0] at he; exact he
    · have he := pent_E_tri h.toPentData x 4
      dsimp only at he; simp only [show (4:Fin 5)+1=0 by decide, show (4:Fin 5)+2=1 by decide] at he
      rw [hd4, hd0, hd1] at he; exact he
  -- 3. All 5 L_i checks pass!
  have hl0 : (if (Nat.beq wd.r0 0 || Nat.beq wd.r0 1) && (Nat.beq wd.r3 0 || Nat.beq wd.r3 1) then
      has0 (l0DivUIv ctx.W0 ctx.U ctx.K0 ctx.K1
        (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r1)
        (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r2) wd.r0 wd.r3)
    else has0 (evalLCoeff ctx.L0 (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r0)
      (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r1)
      (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r2)
      (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r3))) = true := by
    split_ifs with h01
    · simp only [Bool.and_eq_true, Bool.or_eq_true, nat_beq_iff] at h01
      obtain ⟨_, _, _, _, _, h1w1, h1w0⟩ := k_identities h
      set u := Real.sqrt (w 3); set k0 := (1 - w 0) / u; set k1 := (1 - w 1) / u
      set kd0 := if wd.r0 = 0 then k0 else k1
      set kd3 := if wd.r3 = 0 then k0 else k1
      have hkd0_eq : 1 - s * dsq (p 0) x = u * kd0 := by
        dsimp [kd0]; rcases h01.1 with a | a <;> rw [hd0, a]
        · change 1 - w 0 = u * (if (0 : Nat) = 0 then k0 else k1); simp [h1w0]
        · change 1 - w 1 = u * (if (1 : Nat) = 0 then k0 else k1); simp [h1w1]
      have hkd3_eq : 1 - s * dsq (p 3) x = u * kd3 := by
        dsimp [kd3]; rcases h01.2 with a | a <;> rw [hd3, a]
        · change 1 - w 0 = u * (if (0 : Nat) = 0 then k0 else k1); simp [h1w0]
        · change 1 - w 1 = u * (if (1 : Nat) = 0 then k0 else k1); simp [h1w1]
      have hkd0_mem : memIv kd0 (if Nat.beq wd.r0 0 then ctx.K0 else ctx.K1) := by
        dsimp [kd0]; rcases h01.1 with a | a <;> rw [a]
        · exact hctx.hK0
        · exact hctx.hK1
      have hkd3_mem : memIv kd3 (if Nat.beq wd.r3 0 then ctx.K0 else ctx.K1) := by
        dsimp [kd3]; rcases h01.2 with a | a <;> rw [a]
        · exact hctx.hK0
        · exact hctx.hK1
      have hdiff3_mem : memIv (3 * (kd3 - kd0))
          (if Nat.beq wd.r0 wd.r3 then iv0
           else if Nat.beq wd.r0 0 then iscale 3 (isub ctx.K1 ctx.K0)
           else iscale 3 (isub ctx.K0 ctx.K1)) := by
        dsimp [kd0, kd3]; rcases h01.1 with a | a <;> rcases h01.2 with b | b <;> rw [a, b]
        · simp [memIv_iv0]
        · simp only [ite_true, show (1 : Nat) ≠ 0 by decide, ite_false]
          change memIv (3 * (k1 - k0)) (iscale 3 (isub ctx.K1 ctx.K0))
          simpa using memIv_iscale 3 (memIv_isub hctx.hK1 hctx.hK0)
        · simp only [ite_true, show (1 : Nat) ≠ 0 by decide, ite_false]
          change memIv (3 * (k0 - k1)) (iscale 3 (isub ctx.K0 ctx.K1))
          simpa using memIv_iscale 3 (memIv_isub hctx.hK0 hctx.hK1)
        · simp [memIv_iv0]
      have hL0 := L0_div_u_eq h x kd0 kd3 hkd0_eq hkd3_eq
      dsimp only at hL0; rw [hd1, hd2] at hL0
      unfold l0DivUIv; simp only [forceIv_eq]
      have hk0k1 := memIv_imul hctx.hK0 hctx.hK1
      have hk0sq := memIv_isq hctx.hK0
      have hlin := memIv_iadd hdiff3_mem (memIv_isub hctx.hK0 hctx.hK1)
      have hu1 := memIv_isub (memIv_iadd (memIv_iadd (memIv_isub hk0k1 memIv_iv2) hk0sq)
        (memIv_imul (memIv_iadd hctx.hK0 hctx.hK1) hkd0_mem))
        (memIv_imul (by simpa using memIv_iscale 2 hctx.hK0) hkd3_mem)
      have hu2 := memIv_ineg (memIv_iadd (memIv_imul hkd0_mem (memIv_isub hk0k1 memIv_iv2))
        (memIv_imul hkd3_mem hk0sq))
      have ht03 := memIv_iadd hlin (memIv_imul hctx.hU (memIv_iadd hu1 (memIv_imul hctx.hU hu2)))
      have hc1u := memIv_imul hctx.hW0 (memIv_iadd (memIv_iadd hctx.hK0 (by simpa using memIv_iscale 2 hctx.hK1)) hctx.hU)
      have hc2u := memIv_isub (memIv_imul hctx.hU (memIv_iadd (memIv_iadd memIv_iv1 hk0k1) (memIv_imul hctx.hU hctx.hK0)))
        (memIv_iadd (by simpa using memIv_iscale 2 hctx.hK0) hctx.hK1)
      have hcstu := memIv_imul hctx.hW0 (memIv_iadd (memIv_isub hctx.hK1 hctx.hK0)
        (memIv_imul hctx.hU (memIv_isub hk0k1 memIv_iv1)))
      have htot := memIv_isub (memIv_iadd (memIv_iadd ht03 (memIv_imul hc1u hm1)) (memIv_imul hc2u hm2)) hcstu
      rw [hL0] at htot; exact memIv_has0 htot
    · rw [hctx.hL0]
      have hL := pent_L h.toPentData x 0
      dsimp only at hL
      simp only [show (0:Fin 5)+1=1 by decide, show (0:Fin 5)+2=2 by decide, show (0:Fin 5)+3=3 by decide] at hL
      rw [hd0, hd1, hd2, hd3] at hL
      have hm := memIv_mkLCoeff hctx.hW0 hctx.hW1 hctx.hW3 hctx.h0lo hctx.h0hi hm0 hm1 hm2 hm3
      rw [hL] at hm; exact memIv_has0 hm
  have hl1 : has0 (evalLCoeff ctx.L1 (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r1)
      (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r2)
      (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r3)
      (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r4)) = true := by
    rw [hctx.hL1]
    have hL := pent_L h.toPentData x 1; dsimp only at hL
    simp only [show (1:Fin 5)+1=2 by decide, show (1:Fin 5)+2=3 by decide, show (1:Fin 5)+3=4 by decide] at hL
    rw [hd1, hd2, hd3, hd4] at hL
    have hm := memIv_mkLCoeff hctx.hW1 hctx.hW2 hctx.hW4 hctx.h1lo hctx.h1hi hm1 hm2 hm3 hm4
    rw [hL] at hm; exact memIv_has0 hm
  have hl2 : has0 (evalLCoeff ctx.L2 (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r2)
      (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r3)
      (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r4)
      (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r0)) = true := by
    rw [hctx.hL2]
    have hL := pent_L h.toPentData x 2; dsimp only at hL
    simp only [show (2:Fin 5)+1=3 by decide, show (2:Fin 5)+2=4 by decide, show (2:Fin 5)+3=0 by decide] at hL
    rw [hd2, hd3, hd4, hd0] at hL
    have hm := memIv_mkLCoeff hctx.hW2 hctx.hW3 hctx.hW0 hctx.h2lo hctx.h2hi hm2 hm3 hm4 hm0
    rw [hL] at hm; exact memIv_has0 hm
  have hl3 : has0 (evalLCoeff ctx.L3 (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r3)
      (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r4)
      (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r0)
      (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r1)) = true := by
    rw [hctx.hL3]
    have hL := pent_L h.toPentData x 3; dsimp only at hL
    simp only [show (3:Fin 5)+1=4 by decide, show (3:Fin 5)+2=0 by decide, show (3:Fin 5)+3=1 by decide] at hL
    rw [hd3, hd4, hd0, hd1] at hL
    have hm := memIv_mkLCoeff hctx.hW3 hctx.hW4 hctx.hW1 hctx.h3lo hctx.h3hi hm3 hm4 hm0 hm1
    rw [hL] at hm; exact memIv_has0 hm
  have hl4 : has0 (evalLCoeff ctx.L4 (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r4)
      (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r0)
      (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r1)
      (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r2)) = true := by
    rw [hctx.hL4]
    have hL := pent_L h.toPentData x 4; dsimp only at hL
    simp only [show (4:Fin 5)+1=0 by decide, show (4:Fin 5)+2=1 by decide, show (4:Fin 5)+3=2 by decide] at hL
    rw [hd4, hd0, hd1, hd2] at hL
    have hm := memIv_mkLCoeff hctx.hW4 hctx.hW0 hctx.hW2 hctx.h4lo hctx.h4hi hm4 hm0 hm1 hm2
    rw [hL] at hm; exact memIv_has0 hm
  simp only [he0, he1, he2, he3, he4, hl0, hl1, hl2, hl3, hl4, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private lemma evalBulkWordF_sound {p : Fin 5 → ℝ²} {s : ℝ} {w : Fin 5 → ℝ}
    (h : NormPent p s w) {ctx : BulkCtx} (hctx : BulkCtxValid ctx p s w)
    {x : ℝ²} {wd : W5} (hr : realizes p s w x wd) :
    evalBulkWordF ctx wd = true := by
  rw [evalBulkWordF_eq]; exact evalBulkWord_sound h hctx hr

private lemma noCompatListAux_sound {ws : List W5} (hnc : noCompatListAux ws = true)
    {a b : W5} (ha : a ∈ ws) (hb : b ∈ ws) : 3 ≤ agreeCount a b := by
  induction ws with
  | nil => simp at ha
  | cons hd tl ih =>
    unfold noCompatListAux at hnc
    rw [Bool.and_eq_true] at hnc
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · unfold agreeCount; simp
    · have := (List.all_eq_true.mp hnc.1) b hb'; exact Nat.ble_eq.mp this
    · have := (List.all_eq_true.mp hnc.1) a ha'
      have h3 := Nat.ble_eq.mp this
      have hbeq_comm : ∀ x y : Nat, Nat.beq x y = Nat.beq y x := by
        intro x y; cases hx : Nat.beq x y <;> cases hy : Nat.beq y x <;> simp_all [nat_beq_false_iff]
      have hcomm : agreeCount a b = agreeCount b a := by
        unfold agreeCount; simp [hbeq_comm]
      omega
    · exact ih hnc.2 ha' hb'

private lemma noCompatBulk_contradict {A : Finset ℝ²} (hNT : NonTrilinear (A : Set ℝ²))
    {p : Fin 5 → ℝ²} (hpA : ∀ i, p i ∈ A) (hp : Function.Injective p)
    {s : ℝ} {w : Fin 5 → ℝ} (h : NormPent p s w)
    {x y : ℝ²} (hxy : x ≠ y) {wx wy : W5}
    (hrx : realizes p s w x wx) (hry : realizes p s w y wy)
    {ws : List W5} (hxw : wx ∈ ws) (hyw : wy ∈ ws) (hnc : noCompatBulk ws = true) : False := by
  unfold noCompatBulk at hnc
  rw [Bool.or_eq_true] at hnc
  rcases hnc with hon | hpair
  · have hxa := (List.all_eq_true.mp hon) wx hxw
    have hya := (List.all_eq_true.mp hon) wy hyw
    simp only [Bool.and_eq_true, nat_beq_iff] at hxa hya
    have hwAt1 : ∀ n, wAt w n < 1 := by
      intro n; match n with | 0 => exact h.hw1 0 | 1 => exact h.hw1 1 | 2 => exact h.hw1 2 | 3 => exact h.hw1 3 | _+4 => exact h.hw1 4
    have heq := onaxis_unique h.toPentData
      (by rw [hrx.2.2.2.2.2.1, hxa.1]; rfl) (by rw [hrx.2.2.2.2.2.2.2.2.1, hxa.2]; rfl) (by rw [hrx.2.2.2.2.2.2.2.2.2]; exact hwAt1 _)
      (by rw [hry.2.2.2.2.2.1, hya.1]; rfl) (by rw [hry.2.2.2.2.2.2.2.2.1, hya.2]; rfl) (by rw [hry.2.2.2.2.2.2.2.2.2]; exact hwAt1 _)
    exact hxy heq
  · have h3 := noCompatListAux_sound hpair hxw hyw
    have hle2 := hamming_le_two hNT hpA hp h.hs hxy
    have hcard : agreeCount wx wy ≤ (Finset.univ.filter (fun k : Fin 5 => s * dsq (p k) x = s * dsq (p k) y)).card := by
      have heq_f : ∀ (k : Fin 5) (a b : Nat),
          s * dsq (p k) x = wAt w a → s * dsq (p k) y = wAt w b →
          (if Nat.beq a b then 1 else 0) ≤ if s * dsq (p k) x = s * dsq (p k) y then 1 else 0 := by
        intro k a b ha hb
        split_ifs with h1 h2
        · exact le_rfl
        · exact False.elim (h2 (by rw [ha, hb, Nat.eq_of_beq_eq_true h1]))
        · exact Nat.zero_le _
        · exact le_rfl
      rw [Finset.card_filter, Fin.sum_univ_five]
      unfold agreeCount
      have h0 := heq_f 0 wx.r0 wy.r0 hrx.2.2.2.2.2.1 hry.2.2.2.2.2.1
      have h1 := heq_f 1 wx.r1 wy.r1 hrx.2.2.2.2.2.2.1 hry.2.2.2.2.2.2.1
      have h2 := heq_f 2 wx.r2 wy.r2 hrx.2.2.2.2.2.2.2.1 hry.2.2.2.2.2.2.2.1
      have h3' := heq_f 3 wx.r3 wy.r3 hrx.2.2.2.2.2.2.2.2.1 hry.2.2.2.2.2.2.2.2.1
      have h4 := heq_f 4 wx.r4 wy.r4 hrx.2.2.2.2.2.2.2.2.2 hry.2.2.2.2.2.2.2.2.2
      omega
    omega

private lemma checkBulkTree_sound {A : Finset ℝ²} (hNT : NonTrilinear (A : Set ℝ²))
    {p : Fin 5 → ℝ²} (hpA : ∀ i, p i ∈ A) (hp : Function.Injective p)
    {s : ℝ} {w : Fin 5 → ℝ} (h : NormPent p s w)
    {x y : ℝ²} (hxy : x ≠ y) {wx wy : W5}
    (hrx : realizes p s w x wx) (hry : realizes p s w y wy)
    (hCA : Real.sqrt (w 3) ≤ 32768 / 1048576 → w 4 ≤ 305152 / 1048576 → False)
    (tr : BulkTree) :
    ∀ {U W4 : Iv} {ws : List W5},
      memIv (Real.sqrt (w 3)) U → memIv (w 4) W4 →
      wx ∈ ws → wy ∈ ws → checkBulkTree U W4 ws tr = true → False := by
  induction tr with
  | cornerA =>
    intro U W4 ws hU hW4 _ _ hck
    unfold checkBulkTree at hck
    rw [Bool.and_eq_true, ile_iff, ile_iff] at hck
    have hSR : (0 : ℝ) < (S : ℝ) := S_pos_R
    have hu : Real.sqrt (w 3) ≤ 32768 / 1048576 := by
      have h1 : (U.hi : ℝ) ≤ 32768 := by exact_mod_cast hck.1
      unfold memIv at hU; unfold S at hU; norm_num at hU; linarith
    have hw4 : w 4 ≤ 305152 / 1048576 := by
      have h1 : (W4.hi : ℝ) ≤ 305152 := by exact_mod_cast hck.2
      unfold memIv at hW4; unfold S at hW4; norm_num at hW4; linarith
    exact hCA hu hw4
  | empty s1l s1h w2l w2h s0l s0h =>
    intro U W4 ws hU hW4 _ _ hck
    unfold checkBulkTree at hck
    have hb := buildBulkCtx_sound h hU hW4 (s1l := s1l) (s1h := s1h) (w2l := w2l) (w2h := w2h) (s0l := s0l) (s0h := s0h)
    cases hres : buildBulkCtx U W4 s1l s1h w2l w2h s0l s0h with
    | bad => rw [hres] at hck; cases hck
    | empty => rw [hres] at hb; exact hb
    | ok ctx => rw [hres] at hck; cases hck
  | leaf s1l s1h w2l w2h s0l s0h =>
    intro U W4 ws hU hW4 hxw hyw hck
    unfold checkBulkTree at hck
    have hb := buildBulkCtx_sound h hU hW4 (s1l := s1l) (s1h := s1h) (w2l := w2l) (w2h := w2h) (s0l := s0l) (s0h := s0h)
    cases hres : buildBulkCtx U W4 s1l s1h w2l w2h s0l s0h with
    | bad => rw [hres] at hck; cases hck
    | empty => rw [hres] at hb; exact hb
    | ok ctx =>
      rw [hres] at hck hb
      have hxf : wx ∈ filterBulk ctx ws := mem_myFilter hxw (evalBulkWordF_sound h hb hrx)
      have hyf : wy ∈ filterBulk ctx ws := mem_myFilter hyw (evalBulkWordF_sound h hb hry)
      exact noCompatBulk_contradict hNT hpA hp h hxy hrx hry hxf hyf hck
  | prune s1l s1h w2l w2h s0l s0h child ih =>
    intro U W4 ws hU hW4 hxw hyw hck
    unfold checkBulkTree at hck
    have hb := buildBulkCtx_sound h hU hW4 (s1l := s1l) (s1h := s1h) (w2l := w2l) (w2h := w2h) (s0l := s0l) (s0h := s0h)
    cases hres : buildBulkCtx U W4 s1l s1h w2l w2h s0l s0h with
    | bad => rw [hres] at hck; cases hck
    | empty => rw [hres] at hb; exact hb
    | ok ctx =>
      rw [hres] at hck hb; simp only [forceList_eq] at hck
      have hxf : wx ∈ filterBulk ctx ws := mem_myFilter hxw (evalBulkWordF_sound h hb hrx)
      have hyf : wy ∈ filterBulk ctx ws := mem_myFilter hyw (evalBulkWordF_sound h hb hry)
      exact ih hU hW4 hxf hyf hck
  | splitU m l r ihl ihr =>
    intro U W4 ws hU hW4 hxw hyw hck
    unfold checkBulkTree at hck
    simp only [Bool.and_eq_true, ile_iff] at hck
    by_cases hle : Real.sqrt (w 3) * (S : ℝ) ≤ (m : ℝ)
    · exact ihl (U := ⟨U.lo, m⟩) ⟨hU.1, hle⟩ hW4 hxw hyw hck.1.2
    · exact ihr (U := ⟨m, U.hi⟩) ⟨le_of_not_ge hle, hU.2⟩ hW4 hxw hyw hck.2
  | splitW4 m l r ihl ihr =>
    intro U W4 ws hU hW4 hxw hyw hck
    unfold checkBulkTree at hck
    simp only [Bool.and_eq_true, ile_iff] at hck
    by_cases hle : w 4 * (S : ℝ) ≤ (m : ℝ)
    · exact ihl (W4 := ⟨W4.lo, m⟩) hU ⟨hW4.1, hle⟩ hxw hyw hck.1.2
    · exact ihr (W4 := ⟨m, W4.hi⟩) hU ⟨le_of_not_ge hle, hW4.2⟩ hxw hyw hck.2

/- ### Part 5: Corner B (`V2` / `BTree`), Soundness, and D5 Gluing -/

@[simp] private lemma forceV2_eq {α : Type} (z : V2) (k : V2 → α) : forceV2 z k = k z := by
  cases z; simp [forceV2]

private lemma memV2_const (k : Int) (v a1 : ℝ) : memV2 (k : ℝ) v a1 ⟨k, 0, 0, iv0⟩ :=
  ⟨0, memIv_iv0, by simp⟩

private lemma memV2_add {x y v a1 : ℝ} {a b : V2} (hx : memV2 x v a1 a) (hy : memV2 y v a1 b) :
    memV2 (x + y) v a1 (v2Add a b) := by
  rcases hx with ⟨r1, hr1, rfl⟩; rcases hy with ⟨r2, hr2, rfl⟩
  refine ⟨r1 + r2, memIv_iadd hr1 hr2, ?_⟩
  unfold v2Add; dsimp only; simp only [int_add_eq, Int.cast_add]; ring

private lemma memV2_sub {x y v a1 : ℝ} {a b : V2} (hx : memV2 x v a1 a) (hy : memV2 y v a1 b) :
    memV2 (x - y) v a1 (v2Sub a b) := by
  rcases hx with ⟨r1, hr1, rfl⟩; rcases hy with ⟨r2, hr2, rfl⟩
  refine ⟨r1 - r2, memIv_isub hr1 hr2, ?_⟩
  unfold v2Sub; dsimp only; simp only [int_sub_eq, Int.cast_sub]; ring

private lemma memV2_scale (k : Int) {x v a1 : ℝ} {a : V2} (hx : memV2 x v a1 a) :
    memV2 ((k : ℝ) * x) v a1 (v2Scale k a) := by
  rcases hx with ⟨r1, hr1, rfl⟩
  refine ⟨(k : ℝ) * r1, memIv_iscale k hr1, ?_⟩
  unfold v2Scale; dsimp only; simp only [int_mul_eq, Int.cast_mul]; ring

private lemma memV2_mul {x y v a1 : ℝ} {V V2sq A1 : Iv} {a b : V2}
    (hV : memIv v V) (hV2 : memIv (v ^ 2) V2sq) (hA1 : memIv a1 A1)
    (hx : memV2 x v a1 a) (hy : memV2 y v a1 b) :
    memV2 (x * y) v a1 (v2Mul V V2sq A1 a b) := by
  rcases hx with ⟨r1, hr1, rfl⟩; rcases hy with ⟨r2, hr2, rfl⟩
  unfold v2Mul; simp only [forceV2_eq, forceIv_eq]
  set laR : ℝ := (a.c10 : ℝ) + (a.c1a : ℝ) * a1
  set lbR : ℝ := (b.c10 : ℝ) + (b.c1a : ℝ) * a1
  have hla : memIv laR (iadd (ic a.c10) (iscale a.c1a A1)) := memIv_iadd (memIv_ic a.c10) (memIv_iscale a.c1a hA1)
  have hlb : memIv lbR (iadd (ic b.c10) (iscale b.c1a A1)) := memIv_iadd (memIv_ic b.c10) (memIv_iscale b.c1a hA1)
  refine ⟨((a.c0 : ℝ) * r2 + (b.c0 : ℝ) * r1 + laR * lbR) + (v * (laR * r2 + lbR * r1) + v ^ 2 * (r1 * r2)),
    memIv_iadd (memIv_iadd (memIv_iadd (memIv_iscale a.c0 hr2) (memIv_iscale b.c0 hr1)) (memIv_imul hla hlb))
      (memIv_iadd (memIv_imul hV (memIv_iadd (memIv_imul hla hr2) (memIv_imul hlb hr1)))
        (memIv_imul hV2 (memIv_imul hr1 hr2))), ?_⟩
  dsimp only [laR, lbR]; simp only [int_add_eq, int_mul_eq, Int.cast_add, Int.cast_mul]; ring

private lemma memV2_has0 {v a1 : ℝ} {V D1 : Iv} {z : V2}
    (hv_pos : 0 < v) (hd1_pos : 0 < 1 - a1)
    (hV : memIv v V) (hD1 : memIv (1 - a1) D1) (hz : memV2 0 v a1 z) :
    v2Has0 V D1 z = true := by
  rcases hz with ⟨r2, hr2, heq⟩
  unfold v2Has0; simp only [forceV2_eq, forceIv_eq]
  set c1R : ℝ := (z.c10 : ℝ) + (z.c1a : ℝ) * a1
  have hc1_eq : c1R = ((z.c10 + z.c1a : Int) : ℝ) - (z.c1a : ℝ) * (1 - a1) := by
    dsimp [c1R]; simp only [Int.cast_add]; ring
  set c1_iv := isub (ic (Int.add z.c10 z.c1a)) (iscale z.c1a D1)
  have hc1_mem : memIv c1R c1_iv := by
    rw [hc1_eq]; exact memIv_isub (memIv_ic _) (memIv_iscale z.c1a hD1)
  have hSR : (0 : ℝ) < (S : ℝ) := S_pos_R
  have hv2_pos : 0 < v ^ 2 := sq_pos_of_pos hv_pos
  split_ifs with hc0 h101a hpos1 hneg1 hpos2 hneg2
  · rw [ieq_iff] at hc0; rw [Bool.and_eq_true, ieq_iff, ieq_iff] at h101a
    dsimp [c1R] at heq
    rw [hc0, h101a.1, h101a.2] at heq; simp only [Int.cast_zero, zero_mul, add_zero, zero_add, mul_zero] at heq
    have hr20 : r2 = 0 := by nlinarith only [heq, hv2_pos]
    rw [hr20] at hr2; exact memIv_has0 hr2
  · rw [ieq_iff] at hc0; rw [Bool.and_eq_true, ile_iff, ilt_iff] at hpos1
    have h1 : (0 : ℝ) ≤ c1R := by
      have : (0 : ℝ) ≤ (c1_iv.lo : ℝ) := by exact_mod_cast hpos1.1
      unfold memIv at hc1_mem; nlinarith only [this, hc1_mem.1, hSR]
    have h2 : 0 < r2 := by
      have : (0 : ℝ) < (z.c2.lo : ℝ) := by exact_mod_cast hpos1.2
      unfold memIv at hr2; nlinarith only [this, hr2.1, hSR]
    rw [hc0] at heq; simp only [Int.cast_zero, zero_add] at heq
    have : 0 < v * c1R + v ^ 2 * r2 := by nlinarith only [hv_pos, hv2_pos, h1, h2]
    dsimp [c1R] at this; linarith
  · rw [ieq_iff] at hc0; rw [Bool.and_eq_true, ile_iff, ilt_iff] at hneg1
    have h1 : c1R ≤ 0 := by
      have : (c1_iv.hi : ℝ) ≤ 0 := by exact_mod_cast hneg1.1
      unfold memIv at hc1_mem; nlinarith only [this, hc1_mem.2, hSR]
    have h2 : r2 < 0 := by
      have : (z.c2.hi : ℝ) < 0 := by exact_mod_cast hneg1.2
      unfold memIv at hr2; nlinarith only [this, hr2.2, hSR]
    rw [hc0] at heq; simp only [Int.cast_zero, zero_add] at heq
    have : v * c1R + v ^ 2 * r2 < 0 := by nlinarith only [hv_pos, hv2_pos, h1, h2]
    dsimp [c1R] at this; linarith
  · rw [ieq_iff] at hc0; simp only [Bool.and_eq_true, ieq_iff, ilt_iff, ile_iff, int_add_eq] at hpos2
    have hca : (z.c1a : ℝ) < 0 := by exact_mod_cast hpos2.1.2
    have h1 : 0 < c1R := by rw [hc1_eq, hpos2.1.1]; simp only [Int.cast_zero, zero_sub]; nlinarith only [hca, hd1_pos]
    have h2 : 0 ≤ r2 := by
      have : (0 : ℝ) ≤ (z.c2.lo : ℝ) := by exact_mod_cast hpos2.2
      unfold memIv at hr2; nlinarith only [this, hr2.1, hSR]
    rw [hc0] at heq; simp only [Int.cast_zero, zero_add] at heq
    have : 0 < v * c1R + v ^ 2 * r2 := by nlinarith only [hv_pos, hv2_pos, h1, h2]
    dsimp [c1R] at this; linarith
  · rw [ieq_iff] at hc0; simp only [Bool.and_eq_true, ieq_iff, ilt_iff, ile_iff, int_add_eq] at hneg2
    have hca : (0 : ℝ) < (z.c1a : ℝ) := by exact_mod_cast hneg2.1.2
    have h1 : c1R < 0 := by rw [hc1_eq, hneg2.1.1]; simp only [Int.cast_zero, zero_sub]; nlinarith only [hca, hd1_pos]
    have h2 : r2 ≤ 0 := by
      have : (z.c2.hi : ℝ) ≤ 0 := by exact_mod_cast hneg2.2
      unfold memIv at hr2; nlinarith only [this, hr2.2, hSR]
    rw [hc0] at heq; simp only [Int.cast_zero, zero_add] at heq
    have : v * c1R + v ^ 2 * r2 < 0 := by nlinarith only [hv_pos, hv2_pos, h1, h2]
    dsimp [c1R] at this; linarith
  · rw [ieq_iff] at hc0; rw [hc0] at heq; simp only [Int.cast_zero, zero_add] at heq
    have hsum0 : c1R + v * r2 = 0 := by
      apply mul_left_cancel₀ (ne_of_gt hv_pos)
      dsimp [c1R]; linear_combination -heq
    have hm := memIv_iadd hc1_mem (memIv_imul hV hr2)
    rw [hsum0] at hm; exact memIv_has0 hm
  · have hm := memIv_iadd (memIv_ic z.c0) (memIv_imul hV (memIv_iadd hc1_mem (memIv_imul hV hr2)))
    have h0 : (z.c0 : ℝ) + v * (c1R + v * r2) = 0 := by dsimp [c1R]; linear_combination -heq
    rw [h0] at hm; exact memIv_has0 hm

@[simp] private lemma forceL2Coeff_eq {α : Type} (L : L2Coeff) (k : L2Coeff → α) :
    forceL2Coeff L k = k L := by
  cases L; simp [forceL2Coeff]

/- Same check with the word destructured once (shared kernel reductions). -/

private lemma evalBWordF_eq (ctx : BCtx) (wd : W5) : evalBWordF ctx wd = evalBWord ctx wd := by
  cases wd; rfl

/- ### Part 6: Corner B Soundness, D5 Normalization, and Final Gluing -/

private lemma c2Step_sound {w1 w2 w4 : ℝ} {V V2sq W1 A1 C2 C2' : Iv}
    (hw41 : w4 < 1) (_hw10 : 0 < w1) (hw20 : 0 < w2)
    (hQ : w1 * w2 * (w1 + w2 - 3 - w4) + (1 - w4) ^ 2 = 0)
    (hV : memIv (1 - w4) V) (hV2 : memIv ((1 - w4) ^ 2) V2sq)
    (hW1 : memIv w1 W1) (hA1 : memIv ((1 - w1) / (1 - w4)) A1)
    (hC2 : memIv (w2 / (1 - w4) ^ 2) C2)
    (hs : c2Step V V2sq W1 A1 C2 = some C2') :
    memIv (w2 / (1 - w4) ^ 2) C2' := by
  set v := 1 - w4
  have hv_pos : 0 < v := by linarith
  have hv_ne : v ≠ 0 := ne_of_gt hv_pos
  set c2 := w2 / v ^ 2
  have hw2_eq : w2 = c2 * v ^ 2 := by dsimp [c2]; field_simp [hv_ne]
  have hden_eq : w1 * (3 + v * ((1 - w1) / v - 1) - w2) = 1 / c2 := by
    have h1 : 3 + v * ((1 - w1) / v - 1) - w2 = 3 + w4 - w1 - w2 := by
      field_simp [hv_ne]; dsimp [v]; ring
    rw [h1]
    have hq' : w1 * c2 * (3 + w4 - w1 - w2) = 1 := by
      apply mul_left_cancel₀ (ne_of_gt (sq_pos_of_pos hv_pos))
      have : v ^ 2 * (w1 * c2 * (3 + w4 - w1 - w2)) = w1 * w2 * (3 + w4 - w1 - w2) := by
        rw [hw2_eq]; ring
      rw [this]; dsimp [v]; linear_combination -hQ
    have hc2_pos : 0 < c2 := div_pos hw20 (sq_pos_of_pos hv_pos)
    field_simp [ne_of_gt hc2_pos]; linarith
  unfold c2Step at hs; simp only [forceIv_eq] at hs
  split_ifs at hs with hpos
  rw [ilt_iff] at hpos
  have hW2 : memIv w2 (imul C2 V2sq) := by rw [hw2_eq]; exact memIv_imul hC2 hV2
  have hden : memIv (1 / c2) (imul W1 (isub (iadd iv3 (imul V (isub A1 iv1))) (imul C2 V2sq))) := by
    rw [← hden_eq]
    exact memIv_imul hW1 (memIv_isub (memIv_iadd memIv_iv3 (memIv_imul hV (memIv_isub hA1 memIv_iv1))) hW2)
  have hc2_div : memIv c2 (idivPos iv1 (imul W1 (isub (iadd iv3 (imul V (isub A1 iv1))) (imul C2 V2sq)))) := by
    have := memIv_idivPos memIv_iv1 hden hpos
    rwa [one_div_one_div] at this
  exact memIv_inter hC2 hc2_div hs

private lemma buildBCtx_sound {p : Fin 5 → ℝ²} {s : ℝ} {w : Fin 5 → ℝ}
    (h : NormPent p s w) {V T : Iv}
    (hV : memIv (1 - w 4) V) (hT : memIv (Real.sqrt (w 3) / (1 - w 4)) T)
    {s1l s1h s0l s0h : Int} :
    match buildBCtx V T s1l s1h s0l s0h with
    | .bad => True
    | .empty => False
    | .ok ctx => BCtxValid ctx p s w := by
  obtain ⟨hu2, hk1p, hk0p, hsq1, hsq0, h1w1, h1w0⟩ := k_identities h
  set u := Real.sqrt (w 3); set v := 1 - w 4; set t := u / v
  set k1 := (1 - w 1) / u; set k0 := (1 - w 0) / u
  set a1 := (1 - w 1) / v; set a0 := (1 - w 0) / v
  set c2 := w 2 / v ^ 2; set b3 := w 3 / v ^ 2; set k0p := k0 / v
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (h.hw0 3)
  have hv_pos : 0 < v := by linarith [h.hw1 4]
  have hv_ne : v ≠ 0 := ne_of_gt hv_pos
  have hu_eq : u = t * v := by dsimp [t]; field_simp [hv_ne]
  have ha1_eq : a1 = t * k1 := by dsimp [a1, t, k1]; field_simp [ne_of_gt hu_pos, hv_ne]
  have ha1_lt1 : a1 < 1 := by dsimp [a1, v]; rw [div_lt_one hv_pos]; linarith [h.h14]
  have ha0_eq : a0 = t * k0 := by dsimp [a0, t, k0]; field_simp [ne_of_gt hu_pos, hv_ne]
  have hb3_eq : b3 = t ^ 2 := by dsimp [b3, t]; rw [div_pow, hu2]
  have hSR : (0 : ℝ) < (S : ℝ) := S_pos_R
  unfold buildBCtx; simp only [forceIv_eq, forceL2Coeff_eq, forceInt_eq]
  by_cases hdom : (!(ile 0 V.lo && ile V.hi 104858 && ile 0 T.lo && ile T.hi S)) = true
  · rw [if_pos hdom]; trivial
  · rw [if_neg hdom]
    have hV0 : 0 ≤ V.lo := by
      have : ile 0 V.lo = true := by cases h' : ile 0 V.lo <;> simp_all
      exact (ile_iff _ _).mp this
    have hV1 : V.hi ≤ 104858 := by
      have : ile V.hi 104858 = true := by cases h' : ile V.hi 104858 <;> simp_all
      exact (ile_iff _ _).mp this
    have hT0 : 0 ≤ T.lo := by
      have : ile 0 T.lo = true := by cases h' : ile 0 T.lo <;> simp_all
      exact (ile_iff _ _).mp this
    have hT1 : T.hi ≤ S := by
      have : ile T.hi S = true := by cases h' : ile T.hi S <;> simp_all
      exact (ile_iff _ _).mp this
    have hU : memIv u ⟨fdiv (Int.mul T.lo V.lo) S, cdiv (Int.mul T.hi V.hi) S⟩ := by
      rw [hu_eq]
      have hm := memIv_imul hT hV
      unfold imul at hm; rw [if_pos (by rw [Bool.and_eq_true, ile_iff, ile_iff]; exact ⟨hT0, hV0⟩)] at hm
      exact hm
    set U : Iv := ⟨fdiv (Int.mul T.lo V.lo) S, cdiv (Int.mul T.hi V.hi) S⟩
    have hU0 : 0 ≤ U.lo := Int.ediv_nonneg (mul_nonneg hT0 hV0) (by decide)
    have hW4 : memIv (w 4) ⟨Int.sub S V.hi, Int.sub S V.lo⟩ := by
      have := memIv_isub memIv_iv1 hV; rwa [show 1 - v = w 4 by dsimp [v]; ring] at this
    set W4 : Iv := ⟨Int.sub S V.hi, Int.sub S V.lo⟩
    have h40 : 0 ≤ W4.lo := by dsimp [W4]; unfold S at *; omega
    have h41 : W4.hi ≤ S := by dsimp [W4]; omega
    have hW3 : memIv (w 3) ⟨fdiv (Int.mul U.lo U.lo) S, cdiv (Int.mul U.hi U.hi) S⟩ := by
      rw [← hu2]
      have hs := memIv_isq hU; unfold isq at hs; rw [if_pos ((ile_iff _ _).mpr hU0)] at hs; exact hs
    set W3 : Iv := ⟨fdiv (Int.mul U.lo U.lo) S, cdiv (Int.mul U.hi U.hi) S⟩
    have h3hi : W3.hi ≤ S := by
      have hU1 : U.hi ≤ S := by
        have hVhi_le : V.hi ≤ S := by unfold S; omega
        have hVnn : 0 ≤ V.hi := le_trans hV0 (by unfold memIv at hV; exact_mod_cast (by linarith : (V.lo : ℝ) ≤ (V.hi : ℝ)))
        have hTnn : 0 ≤ T.hi := le_trans hT0 (by unfold memIv at hT; exact_mod_cast (by linarith : (T.lo : ℝ) ≤ (T.hi : ℝ)))
        have hmul : T.hi * V.hi ≤ S * S := by nlinarith only [hTnn, hVnn, hT1, hVhi_le]
        unfold U cdiv; dsimp only; simp only [int_mul_eq, int_neg_eq]
        have h1 : Int.ediv (-(S * S)) S ≤ Int.ediv (-(T.hi * V.hi)) S := Int.ediv_le_ediv (by decide) (by omega)
        have h2 : Int.ediv (-(S * S)) S = -S := by decide
        omega
      have hUnn : 0 ≤ U.hi := le_trans hU0 (by unfold memIv at hU; exact_mod_cast (by linarith : (U.lo : ℝ) ≤ (U.hi : ℝ)))
      have hmul : U.hi * U.hi ≤ S * S := by nlinarith only [hUnn, hU1]
      unfold W3 cdiv; dsimp only; simp only [int_mul_eq, int_neg_eq]
      have h1 : Int.ediv (-(S * S)) S ≤ Int.ediv (-(U.hi * U.hi)) S := Int.ediv_le_ediv (by decide) (by omega)
      have h2 : Int.ediv (-(S * S)) S = -S := by decide
      omega
    set r1 := imul ⟨Int.sub S4 W3.hi, Int.sub S4 W3.lo⟩ (f4Iv W4)
    have hr1 : memIv ((4 - w 3) * (w 4 * (4 - w 4))) r1 :=
      memIv_imul (memIv_sub_iv4 hW3) (memIv_f4Iv hW4 h40 h41)
    by_cases hsq1c : (!checkSqrt r1 s1l s1h) = true
    · rw [if_pos hsq1c]; trivial
    · rw [if_neg hsq1c]
      have hsq1t : checkSqrt r1 s1l s1h = true := by cases h' : checkSqrt r1 s1l s1h <;> simp_all
      have h2k1_eq : Real.sqrt ((4 - w 3) * (w 4 * (4 - w 4))) = 2 * k1 + u * w 4 := by
        rw [show (4 - w 3) * (w 4 * (4 - w 4)) = (2 * k1 + u * w 4) ^ 2 by linarith [hsq1]]
        exact Real.sqrt_sq (by nlinarith only [hk1p, hu_pos, h.hw0 4])
      have hs1_mem : memIv (2 * k1 + u * w 4) ⟨s1l, s1h⟩ := by
        rw [← h2k1_eq]
        exact checkSqrt_sound (mul_nonneg (by linarith [h.hw1 3]) (mul_nonneg (le_of_lt (h.hw0 4)) (by linarith [h.hw1 4]))) hr1 hsq1t
      have hK1 : memIv k1 ⟨fdiv (Int.sub s1l (imul U W4).hi) 2, cdiv (Int.sub s1h (imul U W4).lo) 2⟩ := by
        have hsub := memIv_isub hs1_mem (memIv_imul hU hW4)
        exact memIv_div2 hsub.1 hsub.2 (by ring)
      set K1 : Iv := ⟨fdiv (Int.sub s1l (imul U W4).hi) 2, cdiv (Int.sub s1h (imul U W4).lo) 2⟩
      have hA1raw : memIv a1 (imul T K1) := by rw [ha1_eq]; exact memIv_imul hT hK1
      set A1raw := imul T K1
      by_cases hltA1 : ilt S A1raw.lo = true
      · rw [if_pos hltA1]
        rw [ilt_iff] at hltA1
        have hR : (S : ℝ) < (A1raw.lo : ℝ) := by exact_mod_cast hltA1
        unfold memIv at hA1raw; nlinarith only [hR, hA1raw.1, ha1_lt1, hSR]
      · rw [if_neg hltA1]
        set A1 : Iv := ⟨A1raw.lo, imin S A1raw.hi⟩
        have hA1 : memIv a1 A1 := by
          unfold memIv at hA1raw ⊢; dsimp only [A1]; rw [imin_eq, Int.cast_min]
          exact ⟨hA1raw.1, le_min (by nlinarith only [ha1_lt1, hSR]) hA1raw.2⟩
        set D1 : Iv := ⟨imax 0 (Int.sub S A1.hi), Int.sub S A1.lo⟩
        have hD1 : memIv (1 - a1) D1 := by
          have hsub := memIv_isub memIv_iv1 hA1
          unfold memIv at hsub ⊢; dsimp only [D1]; rw [imax_eq, Int.cast_max, Int.cast_zero]
          exact ⟨max_le (by nlinarith only [ha1_lt1, hSR]) hsub.1, hsub.2⟩
        have hw1_va1 : memIv (w 1) ⟨Int.sub S (imul V A1).hi, Int.sub S (imul V A1).lo⟩ := by
          have := memIv_isub memIv_iv1 (memIv_imul hV hA1)
          have heq : 1 - v * a1 = w 1 := by dsimp [a1]; field_simp [hv_ne]; ring
          rwa [heq] at this
        have hw1_01 : memIv (w 1) iv01 := memIv_iv01 (le_of_lt (h.hw0 1)) (le_of_lt (h.hw1 1))
        cases hi1 : inter iv01 ⟨Int.sub S (imul V A1).hi, Int.sub S (imul V A1).lo⟩ with
        | none => exact inter_none_absurd hw1_01 hw1_va1 hi1
        | some W1 =>
          have hW1 : memIv (w 1) W1 := memIv_inter hw1_01 hw1_va1 hi1
          have h10 : 0 ≤ W1.lo := by
            unfold inter at hi1; dsimp only at hi1; split_ifs at hi1
            injection hi1 with heq; rw [← heq]; dsimp only [iv01]; rw [imax_eq]; exact le_max_left _ _
          have hV2sq : memIv (v ^ 2) ⟨fdiv (Int.mul V.lo V.lo) S, cdiv (Int.mul V.hi V.hi) S⟩ := by
            have hs := memIv_isq hV; unfold isq at hs; rw [if_pos ((ile_iff _ _).mpr hV0)] at hs; exact hs
          set V2sq : Iv := ⟨fdiv (Int.mul V.lo V.lo) S, cdiv (Int.mul V.hi V.hi) S⟩
          have hQ1 := pent_Q h.toPentData 1
          simp only [show (1 : Fin 5) + 1 = 2 by decide, show (1 : Fin 5) + 3 = 4 by decide] at hQ1
          have hc2_01 : memIv c2 iv01 := by
            apply memIv_iv01 (le_of_lt (div_pos (h.hw0 2) (sq_pos_of_pos hv_pos)))
            rw [div_le_one (sq_pos_of_pos hv_pos)]
            have hv_le : v ≤ 104858 / (S : ℝ) := by
              unfold memIv at hV
              have h1 : (V.hi : ℝ) ≤ 104858 := by exact_mod_cast hV1
              rw [le_div_iff₀ hSR]; linarith
            have hw4_ge : 8 / 10 ≤ w 4 := by
              have : (104858 : ℝ) / (S : ℝ) ≤ 2 / 10 := by unfold S; norm_num
              dsimp [v] at hv_le; linarith
            have hlb : (8 / 10 : ℝ) * (3 + 8 / 10 - 1 - 1) * w 2 ≤ w 1 * w 2 * (3 + w 4 - w 1 - w 2) := by
              have h1 : (8 / 10 : ℝ) * w 2 ≤ w 1 * w 2 := by nlinarith only [hw4_ge, h.h14, h.hw0 2]
              have h2 : (3 + 8 / 10 - 1 - 1 : ℝ) ≤ 3 + w 4 - w 1 - w 2 := by linarith [hw4_ge, h.hw1 1, h.hw1 2]
              have h3 := mul_le_mul h1 h2 (by norm_num) (mul_nonneg (le_of_lt (h.hw0 1)) (le_of_lt (h.hw0 2)))
              linarith
            dsimp [v]; nlinarith only [hQ1, hlb, h.hw0 2]
          dsimp only
          cases hs1 : c2Step V V2sq W1 A1 iv01 with
          | none => exact True.intro
          | some C2a =>
            dsimp only
            have hC2a := c2Step_sound (h.hw1 4) (h.hw0 1) (h.hw0 2) hQ1 hV hV2sq hW1 hA1 hc2_01 hs1
            cases hs2 : c2Step V V2sq W1 A1 C2a with
            | none => exact True.intro
            | some C2b =>
              dsimp only
              have hC2b := c2Step_sound (h.hw1 4) (h.hw0 1) (h.hw0 2) hQ1 hV hV2sq hW1 hA1 hC2a hs2
              cases hs3 : c2Step V V2sq W1 A1 C2b with
              | none => exact True.intro
              | some C2 =>
                dsimp only
                have hC2 := c2Step_sound (h.hw1 4) (h.hw0 1) (h.hw0 2) hQ1 hV hV2sq hW1 hA1 hC2b hs3
                set W2 := imul C2 V2sq
                have hW2 : memIv (w 2) W2 := by
                  rw [show w 2 = c2 * v ^ 2 by dsimp [c2]; field_simp [hv_ne]]
                  exact memIv_imul hC2 hV2sq
                set B3 : Iv := ⟨fdiv (Int.mul T.lo T.lo) S, cdiv (Int.mul T.hi T.hi) S⟩
                have hB3 : memIv b3 B3 := by
                  rw [hb3_eq]
                  have hs := memIv_isq hT; unfold isq at hs; rw [if_pos ((ile_iff _ _).mpr hT0)] at hs; exact hs
                have hB3lo : 0 ≤ B3.lo := Int.ediv_nonneg (mul_nonneg hT0 hT0) (by decide)
                by_cases hltc2 : ilt C2.hi (fdiv (Int.mul T.lo T.lo) S) = true
                · rw [if_pos hltc2]
                  rw [ilt_iff] at hltc2
                  have hR : (C2.hi : ℝ) < (B3.lo : ℝ) := by exact_mod_cast hltc2
                  have hlt_cb : b3 < c2 := div_lt_div_of_pos_right h.h23 (sq_pos_of_pos hv_pos)
                  have h1 : b3 * (S : ℝ) < c2 * (S : ℝ) := mul_lt_mul_of_pos_right hlt_cb hSR
                  have hC2' : c2 * (S : ℝ) ≤ (C2.hi : ℝ) := hC2.2
                  have hB3' : (B3.lo : ℝ) ≤ b3 * (S : ℝ) := hB3.1
                  linarith only [hR, hC2', hB3', h1]
                · rw [if_neg hltc2]
                  set r0 := imul (imul ⟨Int.sub S4 W3.hi, Int.sub S4 W3.lo⟩ C2) ⟨Int.sub S4 W2.hi, Int.sub S4 W2.lo⟩
                  have hr0 : memIv ((4 - w 3) * c2 * (4 - w 2)) r0 :=
                    memIv_imul (memIv_imul (memIv_sub_iv4 hW3) hC2) (memIv_sub_iv4 hW2)
                  by_cases hsq0c : (!checkSqrt r0 s0l s0h) = true
                  · rw [if_pos hsq0c]; trivial
                  · rw [if_neg hsq0c]
                    have hsq0t : checkSqrt r0 s0l s0h = true := by cases h' : checkSqrt r0 s0l s0h <;> simp_all
                    have h2k0p_sq : (2 * k0p + t * w 2) ^ 2 = (4 - w 3) * c2 * (4 - w 2) := by
                      apply mul_left_cancel₀ (ne_of_gt (sq_pos_of_pos hv_pos))
                      have h1 : v ^ 2 * (2 * k0p + t * w 2) ^ 2 = (2 * k0 + u * w 2) ^ 2 := by
                        dsimp [k0p]; rw [hu_eq]; field_simp [hv_ne]
                      have h2 : v ^ 2 * ((4 - w 3) * c2 * (4 - w 2)) = (4 - w 3) * w 2 * (4 - w 2) := by
                        dsimp [c2]; field_simp [hv_ne]
                      rw [h1, h2]; exact hsq0
                    have h2k0p_eq : Real.sqrt ((4 - w 3) * c2 * (4 - w 2)) = 2 * k0p + t * w 2 := by
                      rw [← h2k0p_sq]
                      exact Real.sqrt_sq (by
                        have hk0pp : 0 < k0p := div_pos hk0p hv_pos
                        have htp : 0 < t := div_pos hu_pos hv_pos
                        nlinarith only [hk0pp, htp, h.hw0 2])
                    have hs0_mem : memIv (2 * k0p + t * w 2) ⟨s0l, s0h⟩ := by
                      rw [← h2k0p_eq]
                      exact checkSqrt_sound (by
                        have hc2p : 0 < c2 := div_pos (h.hw0 2) (sq_pos_of_pos hv_pos)
                        have ha : 0 < 4 - w 3 := by linarith [h.hw1 3]
                        have hb : 0 < 4 - w 2 := by linarith [h.hw1 2]
                        exact le_of_lt (mul_pos (mul_pos ha hc2p) hb)) hr0 hsq0t
                    have hK0p : memIv k0p ⟨fdiv (Int.sub s0l (imul T W2).hi) 2, cdiv (Int.sub s0h (imul T W2).lo) 2⟩ := by
                      have hsub := memIv_isub hs0_mem (memIv_imul hT hW2)
                      exact memIv_div2 hsub.1 hsub.2 (by ring)
                    set K0p : Iv := ⟨fdiv (Int.sub s0l (imul T W2).hi) 2, cdiv (Int.sub s0h (imul T W2).lo) 2⟩
                    have hK0 : memIv k0 (imul V K0p) := by
                      rw [show k0 = v * k0p by dsimp [k0p]; field_simp [hv_ne]]
                      exact memIv_imul hV hK0p
                    set K0 := imul V K0p
                    have hA0 : memIv a0 (imul T K0) := by rw [ha0_eq]; exact memIv_imul hT hK0
                    set A0 := imul T K0
                    have hw0_va0 : memIv (w 0) ⟨Int.sub S (imul V A0).hi, Int.sub S (imul V A0).lo⟩ := by
                      have := memIv_isub memIv_iv1 (memIv_imul hV hA0)
                      have heq : 1 - v * a0 = w 0 := by dsimp [a0]; field_simp [hv_ne]; ring
                      rwa [heq] at this
                    have hw0_01 : memIv (w 0) iv01 := memIv_iv01 (le_of_lt (h.hw0 0)) (le_of_lt (h.hw1 0))
                    cases hi0 : inter iv01 ⟨Int.sub S (imul V A0).hi, Int.sub S (imul V A0).lo⟩ with
                    | none => exact inter_none_absurd hw0_01 hw0_va0 hi0
                    | some W0 =>
                      have hW0 : memIv (w 0) W0 := memIv_inter hw0_01 hw0_va0 hi0
                      have hK0p' : memIv ((1 - w 0) / (u * v)) K0p := by
                        have heq : (1 - w 0) / (u * v) = k0p := by dsimp [k0p, k0]; rw [div_div]
                        rw [heq]; exact hK0p
                      have hwv0 : memV2 (w 0) v a1 ⟨1, 0, 0, ineg (imul T K0p)⟩ := by
                        refine ⟨-(t * k0p), memIv_ineg (memIv_imul hT hK0p), ?_⟩
                        simp only [Int.cast_one, Int.cast_zero, zero_mul, add_zero, mul_zero]
                        dsimp [t, k0p, k0]; field_simp [ne_of_gt hu_pos, hv_ne]; ring
                      have hwv1 : memV2 (w 1) v a1 ⟨1, 0, -1, iv0⟩ := by
                        refine ⟨0, memIv_iv0, ?_⟩
                        simp only [Int.cast_one, Int.cast_zero, Int.cast_neg, zero_add, neg_one_mul, mul_zero, add_zero]
                        dsimp [a1]; field_simp [hv_ne]; ring
                      have hwv2 : memV2 (w 2) v a1 ⟨0, 0, 0, C2⟩ := by
                        refine ⟨c2, hC2, ?_⟩
                        simp only [Int.cast_zero, zero_mul, add_zero, zero_add, mul_zero]
                        dsimp [c2]; field_simp [hv_ne]
                      have hwv3 : memV2 (w 3) v a1 ⟨0, 0, 0, B3⟩ := by
                        refine ⟨b3, hB3, ?_⟩
                        simp only [Int.cast_zero, zero_mul, add_zero, zero_add, mul_zero]
                        dsimp [b3]; field_simp [hv_ne]
                      have hwv4 : memV2 (w 4) v a1 ⟨1, -1, 0, iv0⟩ := by
                        refine ⟨0, memIv_iv0, ?_⟩
                        simp only [Int.cast_one, Int.cast_neg, Int.cast_zero, zero_mul, add_zero, mul_zero]
                        dsimp [v]; ring
                      exact ⟨hV, hV2sq, hT, hU, hW0, hW1, hW2, hW3, hW4, hA0, hA1, hD1, hC2, hB3,
                        hK0p', hK0, hK1, h10, h3hi, hB3lo, hwv0, hwv1, hwv2, hwv3, hwv4,
                        rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma evalL2_sound {v a1 wi wi1 wi3 d0 d1 d2 d3 : ℝ} {V V2sq A1 D1 : Iv}
    {Wi Wi1 Wi3 D0 D1v D2 D3 : V2}
    (hv_pos : 0 < v) (hd1_pos : 0 < 1 - a1)
    (hV : memIv v V) (hV2 : memIv (v ^ 2) V2sq) (hA1 : memIv a1 A1) (hD1 : memIv (1 - a1) D1)
    (hi : memV2 wi v a1 Wi) (hi1 : memV2 wi1 v a1 Wi1) (hi3 : memV2 wi3 v a1 Wi3)
    (hd0 : memV2 d0 v a1 D0) (hd1 : memV2 d1 v a1 D1v) (hd2 : memV2 d2 v a1 D2) (hd3 : memV2 d3 v a1 D3)
    (hL : (2 - 2 * wi3 + wi * wi1) * d0 + wi * (3 - wi - 2 * wi1 + wi3) * d1
      + (wi * wi1 - (2 - wi) * (1 - wi3)) * d2 - wi * (4 - wi) * d3
      - wi * (1 - wi3 - 2 * wi1 + wi * wi1) = 0) :
    evalL2 V V2sq A1 D1 (mkL2Coeff V V2sq A1 Wi Wi1 Wi3) D0 D1v D2 D3 = true := by
  unfold evalL2 mkL2Coeff
  have h1 := memV2_const 1 v a1; have h2 := memV2_const 2 v a1
  have h3 := memV2_const 3 v a1; have h4 := memV2_const 4 v a1
  simp only [Int.cast_one, Int.cast_ofNat] at h1 h2 h3 h4
  have hww := memV2_mul hV hV2 hA1 hi hi1
  have hc0 := memV2_add (memV2_sub h2 (by simpa using memV2_scale 2 hi3)) hww
  have hc1 := memV2_mul hV hV2 hA1 hi (memV2_add (memV2_sub (memV2_sub h3 hi) (by simpa using memV2_scale 2 hi1)) hi3)
  have hc2 := memV2_sub hww (memV2_mul hV hV2 hA1 (memV2_sub h2 hi) (memV2_sub h1 hi3))
  have hc3 := memV2_mul hV hV2 hA1 hi (memV2_sub hi h4)
  have hcst := memV2_mul hV hV2 hA1 hi (memV2_add (memV2_sub (memV2_sub h1 hi3) (by simpa using memV2_scale 2 hi1)) hww)
  have htot := memV2_sub (memV2_add (memV2_add (memV2_mul hV hV2 hA1 hc0 hd0) (memV2_mul hV hV2 hA1 hc1 hd1))
    (memV2_add (memV2_mul hV hV2 hA1 hc2 hd2) (memV2_mul hV hV2 hA1 hc3 hd3))) hcst
  have hval : (((2 - 2 * wi3 + wi * wi1) * d0 + wi * (3 - wi - 2 * wi1 + wi3) * d1)
      + ((wi * wi1 - (2 - wi) * (1 - wi3)) * d2 + wi * (wi - 4) * d3))
      - wi * (1 - wi3 - 2 * wi1 + wi * wi1) = 0 := by linear_combination hL
  rw [hval] at htot
  exact memV2_has0 hv_pos hd1_pos hV hD1 htot

private lemma evalE2_sound {v a1 wi d0 d1 d2 : ℝ} {V V2sq A1 D1 : Iv}
    {Wi D0 D1v D2 : V2} {r0 r1 r2 : Nat}
    (hv_pos : 0 < v) (hd1_pos : 0 < 1 - a1)
    (hV : memIv v V) (hV2 : memIv (v ^ 2) V2sq) (hA1 : memIv a1 A1) (hD1 : memIv (1 - a1) D1)
    (hi : memV2 wi v a1 Wi) (hd0 : memV2 d0 v a1 D0) (hd1 : memV2 d1 v a1 D1v) (hd2 : memV2 d2 v a1 D2)
    (hs01 : r0 = r1 → d0 = d1) (hs12 : r1 = r2 → d1 = d2)
    (heq : if r0 = r2 then (4 - wi) * d1 - (1 + d1 - d0) ^ 2 = 0
           else wi * (4 - wi) * d1 - (d0 - d2) ^ 2 - wi * (1 + d1 - d0) * (1 + d1 - d2) = 0) :
    evalE2 V V2sq A1 D1 Wi D0 D1v D2 r0 r1 r2 = true := by
  have h1 : memV2 1 v a1 ⟨1, 0, 0, iv0⟩ := by simpa using memV2_const 1 v a1
  have h4 : memV2 4 v a1 ⟨4, 0, 0, iv0⟩ := by simpa using memV2_const 4 v a1
  have hp : memV2 (1 + d1 - d0) v a1 (if Nat.beq r0 r1 then ⟨1, 0, 0, iv0⟩ else v2Add ⟨1, 0, 0, iv0⟩ (v2Sub D1v D0)) := by
    split_ifs with h01
    · rw [hs01 (Nat.eq_of_beq_eq_true h01), add_sub_cancel_right]; exact h1
    · have := memV2_add h1 (memV2_sub hd1 hd0); rwa [show 1 + (d1 - d0) = 1 + d1 - d0 by ring] at this
  unfold evalE2; dsimp only
  split
  · rename_i h02
    have h02' := Nat.eq_of_beq_eq_true h02
    rw [if_pos h02'] at heq
    have htot := memV2_sub (memV2_mul hV hV2 hA1 (memV2_sub h4 hi) hd1) (memV2_mul hV hV2 hA1 hp hp)
    rw [show (4 - wi) * d1 - (1 + d1 - d0) * (1 + d1 - d0) = 0 by linear_combination heq] at htot
    exact memV2_has0 hv_pos hd1_pos hV hD1 htot
  · rename_i h02
    have h02' : r0 ≠ r2 := fun he => h02 ((nat_beq_iff _ _).mpr he)
    rw [if_neg h02'] at heq
    have hq : memV2 (1 + d1 - d2) v a1 (if Nat.beq r1 r2 then ⟨1, 0, 0, iv0⟩ else v2Add ⟨1, 0, 0, iv0⟩ (v2Sub D1v D2)) := by
      split_ifs with h12
      · rw [hs12 (Nat.eq_of_beq_eq_true h12), add_sub_cancel_right]; exact h1
      · have := memV2_add h1 (memV2_sub hd1 hd2); rwa [show 1 + (d1 - d2) = 1 + d1 - d2 by ring] at this
    have hdiff := memV2_sub hd0 hd2
    have htot := memV2_sub (memV2_sub (memV2_mul hV hV2 hA1 (memV2_mul hV hV2 hA1 hi (memV2_sub h4 hi)) hd1)
      (memV2_mul hV hV2 hA1 hdiff hdiff)) (memV2_mul hV hV2 hA1 hi (memV2_mul hV hV2 hA1 hp hq))
    rw [show wi * (4 - wi) * d1 - (d0 - d2) * (d0 - d2) - wi * ((1 + d1 - d0) * (1 + d1 - d2)) = 0 by linear_combination heq] at htot
    exact memV2_has0 hv_pos hd1_pos hV hD1 htot

private lemma L0_div_uv_eq {p : Fin 5 → ℝ²} {s : ℝ} {w : Fin 5 → ℝ}
    (h : NormPent p s w) (x : ℝ²) (b1 a2 : ℝ)
    (hd0 : s * dsq (p 0) x = w 0) (hd3 : s * dsq (p 3) x = w 1)
    (hd1 : s * dsq (p 1) x = (1 - w 4) ^ 2 * b1)
    (hd2 : s * dsq (p 2) x = 1 - (1 - w 4) * a2) :
    let u := Real.sqrt (w 3); let v := 1 - w 4; let t := u / v
    let k0 := (1 - w 0) / u; let k1 := (1 - w 1) / u; let k0p := k0 / v
    let d2 := s * dsq (p 2) x
    ((k1 * (a2 + t * k0) + k0p * (-3 + 2 * v * a2 - u * k0))
      + (t * (2 * k0 ^ 2 - 2) + t * u * (2 * k0 - 2 * k0 ^ 2 * k1)))
    + ((w 0 * (k0 + 2 * k1 + u) * (v * b1) + t * (1 + k0 * k1 + u * k0) * d2)
      + w 0 * t * (1 - k0 * k1)) = 0 := by
  intro u v t k0 k1 k0p d2
  obtain ⟨_, _, _, _, _, h1w1, h1w0⟩ := k_identities h
  have hv_pos : 0 < v := by linarith [h.hw1 4]
  have hv_ne : v ≠ 0 := ne_of_gt hv_pos
  have hL0 := L0_div_u_eq h x k0 k1 (by rw [hd0]; exact h1w0) (by rw [hd3]; exact h1w1)
  dsimp only at hL0
  apply mul_left_cancel₀ hv_ne
  rw [mul_zero]
  have hu_eq : u = t * v := by dsimp [t]; field_simp [hv_ne]
  have hk0_eq : k0 = v * k0p := by dsimp [k0p]; field_simp [hv_ne]
  have hw0_eq : w 0 = 1 - u * k0 := by linarith
  have hsub : v * (((k1 * (a2 + t * k0) + k0p * (-3 + 2 * v * a2 - u * k0))
      + (t * (2 * k0 ^ 2 - 2) + t * u * (2 * k0 - 2 * k0 ^ 2 * k1)))
    + ((w 0 * (k0 + 2 * k1 + u) * (v * b1) + t * (1 + k0 * k1 + u * k0) * d2)
      + w 0 * t * (1 - k0 * k1))) =
    (3 * (k1 - k0) + (k0 - k1)
      + u * (k0 * k1 - 2 + k0 ^ 2 + (k0 + k1) * k0 - 2 * k0 * k1
        + u * (-(k0 * (k0 * k1 - 2) + k1 * k0 ^ 2))))
    + w 0 * (k0 + 2 * k1 + u) * (s * dsq (p 1) x)
    + (u * (1 + k0 * k1 + u * k0) - (2 * k0 + k1)) * (s * dsq (p 2) x)
    - w 0 * (k1 - k0 + u * (k0 * k1 - 1)) := by
    dsimp [d2]
    rw [hd1, hd2, hw0_eq, hu_eq, hk0_eq]
    ring
  rw [hsub]; exact hL0

private lemma caseB_eq {wi d0 d1 d2 v bi ba bc ab : ℝ}
    (hv : 0 < v) (hbi : 0 < bi)
    (hwi : wi = v ^ 2 * bi) (hd0 : d0 = v ^ 2 * ba) (hd2 : d2 = v ^ 2 * bc) (hd1 : d1 = 1 - v * ab)
    (hE : wi * (4 - wi) * d1 - (d0 - d2) ^ 2 - wi * (1 + d1 - d0) * (1 + d1 - d2) = 0) :
    (ba = bc → (2 - v * ab) * (2 * ba) - bi * (1 - v * ab) - ab ^ 2 - v ^ 2 * ba ^ 2 = 0) ∧
    (bi * ((2 - v * ab) * (ba + bc) - bi * (1 - v * ab) - ab ^ 2 - v ^ 2 * (ba * bc)) - (ba - bc) ^ 2 = 0) := by
  have hv4 : v ^ 4 ≠ 0 := ne_of_gt (pow_pos hv 4)
  have hgen : bi * ((2 - v * ab) * (ba + bc) - bi * (1 - v * ab) - ab ^ 2 - v ^ 2 * (ba * bc)) - (ba - bc) ^ 2 = 0 := by
    apply mul_left_cancel₀ hv4
    rw [mul_zero]
    rw [hwi, hd0, hd1, hd2] at hE
    linear_combination hE
  refine ⟨fun hab => ?_, hgen⟩
  rw [hab] at hgen ⊢
  apply mul_left_cancel₀ (ne_of_gt hbi)
  rw [mul_zero]
  linear_combination hgen

private lemma evalBWord_sound {p : Fin 5 → ℝ²} {s : ℝ} {w : Fin 5 → ℝ}
    (h : NormPent p s w) {ctx : BCtx} (hctx : BCtxValid ctx p s w)
    {x : ℝ²} {wd : W5} (hr : realizes p s w x wd) :
    evalBWord ctx wd = true := by
  rcases hr with ⟨hr0, hr1, hr2, hr3, hr4, hd0, hd1, hd2, hd3, hd4⟩
  set v := 1 - w 4; set u := Real.sqrt (w 3); set t := u / v
  set a1 := (1 - w 1) / v
  have hv_pos : 0 < v := by linarith [h.hw1 4]
  have hv_ne : v ≠ 0 := ne_of_gt hv_pos
  have hd1_pos : 0 < 1 - a1 := by
    have : a1 < 1 := by dsimp [a1, v]; rw [div_lt_one hv_pos]; linarith [h.h14]
    linarith
  have hm_iv : ∀ r, memIv (wAt w r) (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 r) :=
    memIv_ivAt hctx.hW0 hctx.hW1 hctx.hW2 hctx.hW3 hctx.hW4
  have hm_wv : ∀ r, memV2 (wAt w r) v a1 (wvAt ctx r) := by
    intro r; match r with
    | 0 => exact hctx.hwv0
    | 1 => exact hctx.hwv1
    | 2 => exact hctx.hwv2
    | 3 => exact hctx.hwv3
    | _ + 4 => exact hctx.hwv4
  have hm_aAt : ∀ r, is014 r = true →
      ∃ a : ℝ, memIv a (aAt ctx r) ∧ wAt w r = 1 - v * a := by
    intro r h014
    unfold is014 at h014
    simp only [Bool.or_eq_true, nat_beq_iff] at h014
    rcases h014 with (rfl | rfl) | rfl
    · refine ⟨(1 - w 0) / v, hctx.hA0, ?_⟩; dsimp [wAt]; field_simp [hv_ne]; ring
    · refine ⟨(1 - w 1) / v, hctx.hA1, ?_⟩; dsimp [wAt]; field_simp [hv_ne]; ring
    · refine ⟨1, memIv_iv1, ?_⟩; change w 4 = 1 - (1 - w 4) * 1; ring
  have hm_bAt : ∀ r, is23 r = true →
      ∃ b : ℝ, 0 < b ∧ memIv b (bAt ctx r) ∧ wAt w r = v ^ 2 * b := by
    intro r h23
    unfold is23 at h23
    simp only [Bool.or_eq_true, nat_beq_iff] at h23
    rcases h23 with rfl | rfl
    · refine ⟨w 2 / v ^ 2, div_pos (h.hw0 2) (sq_pos_of_pos hv_pos), hctx.hC2, ?_⟩
      dsimp [wAt]; field_simp [hv_ne]
    · refine ⟨w 3 / v ^ 2, div_pos (h.hw0 3) (sq_pos_of_pos hv_pos), hctx.hB3, ?_⟩
      dsimp [wAt]; field_simp [hv_ne]
  unfold evalBWord; dsimp only
  -- 1. Killer 4 cannot fire
  have hk4_false : !(((Nat.beq wd.r0 2 && Nat.beq wd.r3 3) || (Nat.beq wd.r0 3 && Nat.beq wd.r3 2)) &&
      (Nat.beq wd.r4 0 || Nat.beq wd.r4 1) && ilt ctx.C2.hi ctx.k4Rhs) = true := by
    by_contra hne
    have ht : (((Nat.beq wd.r0 2 && Nat.beq wd.r3 3) || (Nat.beq wd.r0 3 && Nat.beq wd.r3 2)) &&
        (Nat.beq wd.r4 0 || Nat.beq wd.r4 1) && ilt ctx.C2.hi ctx.k4Rhs) = true := by
      cases hc : (((Nat.beq wd.r0 2 && Nat.beq wd.r3 3) || (Nat.beq wd.r0 3 && Nat.beq wd.r3 2)) &&
        (Nat.beq wd.r4 0 || Nat.beq wd.r4 1) && ilt ctx.C2.hi ctx.k4Rhs) <;> simp_all
    simp only [Bool.and_eq_true, Bool.or_eq_true, nat_beq_iff, ilt_iff] at ht
    rcases ht with ⟨⟨h03, h4c⟩, hlt⟩
    have h03' : (s * dsq (p 0) x = w 2 ∧ s * dsq (p 3) x = w 3) ∨
                (s * dsq (p 0) x = w 3 ∧ s * dsq (p 3) x = w 2) := by
      rcases h03 with ⟨a, b⟩ | ⟨a, b⟩
      · left; rw [hd0, hd3, a, b]; exact ⟨rfl, rfl⟩
      · right; rw [hd0, hd3, a, b]; exact ⟨rfl, rfl⟩
    have h4_ge : w 1 ≤ s * dsq (p 4) x := by
      rcases h4c with a | a
      · rw [hd4, a]; change w 1 ≤ w 0; linarith [h.h01]
      · rw [hd4, a]; change w 1 ≤ w 1; exact le_rfl
    have h4_lt : s * dsq (p 4) x < 1 := by
      rcases h4c with a | a
      · rw [hd4, a]; exact h.hw1 0
      · rw [hd4, a]; exact h.hw1 1
    have hw2_lt : w 2 < (2 + w 1 - w 3) * w 3 := by
      rw [hctx.hk4] at hlt
      have hS : (0 : Int) < S := by decide
      have hSR : (0 : ℝ) < (S : ℝ) := S_pos_R
      have hS2 : (S2 : ℝ) = 2 * (S : ℝ) := by unfold S2 S; norm_num
      have hfd := fdiv_le_R (a := (S2 + ctx.W1.lo - ctx.W3.hi) * ctx.B3.lo) hS
      have hltR : (ctx.C2.hi : ℝ) < ((fdiv (Int.mul (Int.sub (Int.add S2 ctx.W1.lo) ctx.W3.hi) ctx.B3.lo) S : Int) : ℝ) := by
        exact_mod_cast hlt
      simp only [int_mul_eq, int_sub_eq, int_add_eq] at hltR
      simp only [Int.cast_mul, Int.cast_sub, Int.cast_add, hS2] at hfd
      have h1m := hctx.hW1; have h3m := hctx.hW3; have hc2m := hctx.hC2; have hb3m := hctx.hB3
      unfold memIv at h1m h3m hc2m hb3m
      have hb3loR : (0 : ℝ) ≤ (ctx.B3.lo : ℝ) := by exact_mod_cast hctx.hB3lo
      have h1loR : (0 : ℝ) ≤ (ctx.W1.lo : ℝ) := by exact_mod_cast hctx.h1lo
      have h3hiR : (ctx.W3.hi : ℝ) ≤ (S : ℝ) := by exact_mod_cast hctx.h3hi
      have hprod : (2 * (S : ℝ) + (ctx.W1.lo : ℝ) - (ctx.W3.hi : ℝ)) * (ctx.B3.lo : ℝ)
          ≤ (2 * (S : ℝ) + w 1 * (S : ℝ) - w 3 * (S : ℝ)) * (w 3 / v ^ 2 * (S : ℝ)) :=
        mul_le_mul (by linarith [h1m.1, h3m.2]) hb3m.1 hb3loR (by linarith [h1m.1, h3m.2])
      have hid : (2 * (S : ℝ) + w 1 * (S : ℝ) - w 3 * (S : ℝ)) * (w 3 / v ^ 2 * (S : ℝ))
          = (2 + w 1 - w 3) * (w 3 / v ^ 2) * (S : ℝ) * (S : ℝ) := by ring
      have hdiv_lt : w 2 / v ^ 2 < (2 + w 1 - w 3) * (w 3 / v ^ 2) := by
        have h1 : w 2 / v ^ 2 * (S : ℝ) * (S : ℝ) <
            ((fdiv ((S2 + ctx.W1.lo - ctx.W3.hi) * ctx.B3.lo) S : Int) : ℝ) * (S : ℝ) :=
          mul_lt_mul_of_pos_right (lt_of_le_of_lt hc2m.2 hltR) hSR
        have hmul : w 2 / v ^ 2 * (S : ℝ) * (S : ℝ) < (2 + w 1 - w 3) * (w 3 / v ^ 2) * (S : ℝ) * (S : ℝ) :=
          lt_of_lt_of_le (lt_of_lt_of_le h1 hfd) (hid ▸ hprod)
        exact lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_right hmul (le_of_lt hSR)) (le_of_lt hSR)
      have hv2p : 0 < v ^ 2 := sq_pos_of_pos hv_pos
      have : w 2 / v ^ 2 * v ^ 2 < (2 + w 1 - w 3) * (w 3 / v ^ 2) * v ^ 2 := mul_lt_mul_of_pos_right hdiv_lt hv2p
      have heq1 : w 2 / v ^ 2 * v ^ 2 = w 2 := by field_simp [hv_ne]
      have heq2 : (2 + w 1 - w 3) * (w 3 / v ^ 2) * v ^ 2 = (2 + w 1 - w 3) * w 3 := by field_simp [hv_ne]
      linarith
    exact killer4 h x h03' h4_ge h4_lt hw2_lt
  rw [if_neg (by intro hc; rw [hc] at hk4_false; cases hk4_false)]
  -- 2. E3_01 check
  have he3ok : (if (Nat.beq wd.r0 0 || Nat.beq wd.r0 1) && (Nat.beq wd.r3 0 || Nat.beq wd.r3 1) && !Nat.beq wd.r0 wd.r3 then
      has0 (e301Iv ctx.W3 ctx.U ctx.K0 ctx.K1 (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r4)) else true) = true := by
    split_ifs with h01
    · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', nat_beq_iff, nat_beq_false_iff] at h01
      have h03 : (s * dsq (p 0) x = w 0 ∧ s * dsq (p 3) x = w 1) ∨
                 (s * dsq (p 0) x = w 1 ∧ s * dsq (p 3) x = w 0) := by
        rcases h01.1.1 with a | a <;> rcases h01.1.2 with b | b
        · exact False.elim (h01.2 (by omega))
        · left; rw [hd0, hd3, a, b]; exact ⟨rfl, rfl⟩
        · right; rw [hd0, hd3, a, b]; exact ⟨rfl, rfl⟩
        · exact False.elim (h01.2 (by omega))
      have he := E3_01_eq h x h03; dsimp only at he; rw [hd4] at he
      unfold e301Iv
      have hm := memIv_isub (memIv_isub (memIv_imul (memIv_sub_iv4 hctx.hW3) (hm_iv wd.r4))
        (memIv_isq (memIv_isub hctx.hK1 hctx.hK0)))
        (memIv_imul (memIv_iadd (hm_iv wd.r4) (memIv_imul hctx.hU hctx.hK0))
                    (memIv_iadd (hm_iv wd.r4) (memIv_imul hctx.hU hctx.hK1)))
      rw [he] at hm; exact memIv_has0 hm
    · rfl
  -- 3. L0_div_u / L0_div_uv check
  have hl0ok : (if (Nat.beq wd.r0 0 || Nat.beq wd.r0 1) && (Nat.beq wd.r3 0 || Nat.beq wd.r3 1) then
      if Nat.beq wd.r0 0 && Nat.beq wd.r3 1 && is23 wd.r1 && is014 wd.r2 then has0 (l0DivUVIv ctx wd.r1 wd.r2)
      else has0 (l0DivUIv ctx.W0 ctx.U ctx.K0 ctx.K1
        (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r1)
        (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r2) wd.r0 wd.r3)
    else true) = true := by
    split_ifs with h01 huv
    · simp only [Bool.and_eq_true, nat_beq_iff] at huv
      obtain ⟨b1, _, hb1_m, hb1_eq⟩ := hm_bAt wd.r1 huv.1.2
      obtain ⟨a2, ha2_m, ha2_eq⟩ := hm_aAt wd.r2 huv.2
      have h0eq : s * dsq (p 0) x = w 0 := by rw [hd0, huv.1.1.1]; rfl
      have h3eq : s * dsq (p 3) x = w 1 := by rw [hd3, huv.1.1.2]; rfl
      have h1eq : s * dsq (p 1) x = v ^ 2 * b1 := by rw [hd1, hb1_eq]
      have h2eq : s * dsq (p 2) x = 1 - v * a2 := by rw [hd2, ha2_eq]
      have heq := L0_div_uv_eq h x b1 a2 h0eq h3eq h1eq h2eq
      dsimp only at heq
      have hK0p' : memIv ((1 - w 0) / u / v) ctx.K0p := by
        have := hctx.hK0p; rwa [← div_div] at this
      unfold l0DivUVIv; simp only [forceIv_eq]
      have hk0k1 := memIv_imul hctx.hK0 hctx.hK1
      have hk0sq := memIv_isq hctx.hK0
      have hp1 := memIv_imul hctx.hK1 (memIv_iadd ha2_m (memIv_imul hctx.hT hctx.hK0))
      have hp2 := memIv_imul hK0p' (memIv_isub (memIv_iadd (by simpa using memIv_ic (-3))
        (memIv_imul (by simpa using memIv_iscale 2 hctx.hV) ha2_m)) (memIv_imul hctx.hU hctx.hK0))
      have hp3 := memIv_imul hctx.hT (memIv_isub (by simpa using memIv_iscale 2 hk0sq) memIv_iv2)
      have hp4 := memIv_imul (memIv_imul hctx.hT hctx.hU)
        (memIv_isub (by simpa using memIv_iscale 2 hctx.hK0) (memIv_imul (by simpa using memIv_iscale 2 hk0sq) hctx.hK1))
      have hp5 := memIv_imul (memIv_imul hctx.hW0 (memIv_iadd (memIv_iadd hctx.hK0 (by simpa using memIv_iscale 2 hctx.hK1)) hctx.hU))
        (memIv_imul hctx.hV hb1_m)
      have hdm2 : memIv (s * dsq (p 2) x) (ivAt ctx.W0 ctx.W1 ctx.W2 ctx.W3 ctx.W4 wd.r2) := by
        rw [hd2]; exact hm_iv wd.r2
      have hp6 := memIv_imul (memIv_imul hctx.hT (memIv_iadd (memIv_iadd memIv_iv1 hk0k1) (memIv_imul hctx.hU hctx.hK0))) hdm2
      have hp7 := memIv_imul (memIv_imul hctx.hW0 hctx.hT) (memIv_isub memIv_iv1 hk0k1)
      have htot := memIv_iadd (memIv_iadd (memIv_iadd hp1 hp2) (memIv_iadd hp3 hp4)) (memIv_iadd (memIv_iadd hp5 hp6) hp7)
      have hsimp : (((1 - w 1) / u * (a2 + u / v * ((1 - w 0) / u)) +
            (1 - w 0) / u / v * (-3 + 2 * v * a2 - u * ((1 - w 0) / u))) +
          (u / v * (2 * ((1 - w 0) / u) ^ 2 - 2) +
            u / v * u * (2 * ((1 - w 0) / u) - 2 * ((1 - w 0) / u) ^ 2 * ((1 - w 1) / u)))) +
        ((w 0 * ((1 - w 0) / u + 2 * ((1 - w 1) / u) + u) * (v * b1) +
            u / v * (1 + (1 - w 0) / u * ((1 - w 1) / u) + u * ((1 - w 0) / u)) * (s * dsq (p 2) x)) +
          w 0 * (u / v) * (1 - (1 - w 0) / u * ((1 - w 1) / u))) = 0 := by
        dsimp [u, v] at heq ⊢; linear_combination heq
      rw [hsimp] at htot; exact memIv_has0 htot
    · simp only [Bool.and_eq_true, Bool.or_eq_true, nat_beq_iff] at h01
      obtain ⟨_, _, _, _, _, h1w1, h1w0⟩ := k_identities h
      set k0 := (1 - w 0) / u; set k1 := (1 - w 1) / u
      set kd0 := if wd.r0 = 0 then k0 else k1; set kd3 := if wd.r3 = 0 then k0 else k1
      have hkd0_eq : 1 - s * dsq (p 0) x = u * kd0 := by
        dsimp [kd0]; rcases h01.1 with a | a <;> rw [hd0, a]
        · change 1 - w 0 = u * (if (0 : Nat) = 0 then k0 else k1); simp only [ite_true]; exact h1w0
        · change 1 - w 1 = u * (if (1 : Nat) = 0 then k0 else k1); simp only [show (1 : Nat) ≠ 0 by decide, ite_false]; exact h1w1
      have hkd3_eq : 1 - s * dsq (p 3) x = u * kd3 := by
        dsimp [kd3]; rcases h01.2 with a | a <;> rw [hd3, a]
        · change 1 - w 0 = u * (if (0 : Nat) = 0 then k0 else k1); simp only [ite_true]; exact h1w0
        · change 1 - w 1 = u * (if (1 : Nat) = 0 then k0 else k1); simp only [show (1 : Nat) ≠ 0 by decide, ite_false]; exact h1w1
      have hkd0_mem : memIv kd0 (if Nat.beq wd.r0 0 then ctx.K0 else ctx.K1) := by
        dsimp [kd0]; rcases h01.1 with a | a <;> rw [a]
        · exact hctx.hK0
        · exact hctx.hK1
      have hkd3_mem : memIv kd3 (if Nat.beq wd.r3 0 then ctx.K0 else ctx.K1) := by
        dsimp [kd3]; rcases h01.2 with a | a <;> rw [a]
        · exact hctx.hK0
        · exact hctx.hK1
      have hdiff3_mem : memIv (3 * (kd3 - kd0))
          (if Nat.beq wd.r0 wd.r3 then iv0
           else if Nat.beq wd.r0 0 then iscale 3 (isub ctx.K1 ctx.K0)
           else iscale 3 (isub ctx.K0 ctx.K1)) := by
        dsimp [kd0, kd3]; rcases h01.1 with a | a <;> rcases h01.2 with b | b <;> rw [a, b]
        · simp [memIv_iv0]
        · simp only [ite_true, show (1 : Nat) ≠ 0 by decide, ite_false]
          change memIv (3 * (k1 - k0)) (iscale 3 (isub ctx.K1 ctx.K0))
          simpa using memIv_iscale 3 (memIv_isub hctx.hK1 hctx.hK0)
        · simp only [ite_true, show (1 : Nat) ≠ 0 by decide, ite_false]
          change memIv (3 * (k0 - k1)) (iscale 3 (isub ctx.K0 ctx.K1))
          simpa using memIv_iscale 3 (memIv_isub hctx.hK0 hctx.hK1)
        · simp [memIv_iv0]
      have hL0 := L0_div_u_eq h x kd0 kd3 hkd0_eq hkd3_eq
      dsimp only at hL0; rw [hd1, hd2] at hL0
      unfold l0DivUIv; simp only [forceIv_eq]
      have hk0k1 := memIv_imul hctx.hK0 hctx.hK1; have hk0sq := memIv_isq hctx.hK0
      have hlin := memIv_iadd hdiff3_mem (memIv_isub hctx.hK0 hctx.hK1)
      have hu1 := memIv_isub (memIv_iadd (memIv_iadd (memIv_isub hk0k1 memIv_iv2) hk0sq)
        (memIv_imul (memIv_iadd hctx.hK0 hctx.hK1) hkd0_mem))
        (memIv_imul (by simpa using memIv_iscale 2 hctx.hK0) hkd3_mem)
      have hu2 := memIv_ineg (memIv_iadd (memIv_imul hkd0_mem (memIv_isub hk0k1 memIv_iv2))
        (memIv_imul hkd3_mem hk0sq))
      have ht03 := memIv_iadd hlin (memIv_imul hctx.hU (memIv_iadd hu1 (memIv_imul hctx.hU hu2)))
      have hc1u := memIv_imul hctx.hW0 (memIv_iadd (memIv_iadd hctx.hK0 (by simpa using memIv_iscale 2 hctx.hK1)) hctx.hU)
      have hc2u := memIv_isub (memIv_imul hctx.hU (memIv_iadd (memIv_iadd memIv_iv1 hk0k1) (memIv_imul hctx.hU hctx.hK0)))
        (memIv_iadd (by simpa using memIv_iscale 2 hctx.hK0) hctx.hK1)
      have hcstu := memIv_imul hctx.hW0 (memIv_iadd (memIv_isub hctx.hK1 hctx.hK0)
        (memIv_imul hctx.hU (memIv_isub hk0k1 memIv_iv1)))
      have htot := memIv_isub (memIv_iadd (memIv_iadd ht03 (memIv_imul hc1u (hm_iv wd.r1)))
        (memIv_imul hc2u (hm_iv wd.r2))) hcstu
      rw [hL0] at htot; exact memIv_has0 htot
    · rfl
  -- 4. Case B checks (i = 2, i = 3)
  have hcb_helper : ∀ (i : Fin 5) (ri r0 r1 r2 : Nat),
      is23 ri = true → w i = wAt w ri →
      s * dsq (p i) x = wAt w r0 → s * dsq (p (i + 1)) x = wAt w r1 → s * dsq (p (i + 2)) x = wAt w r2 →
      caseBCheck ctx ri r0 r1 r2 = true := by
    intro i ri r0 r1 r2 hri hwi h0e h1e h2e
    unfold caseBCheck; dsimp only
    split
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨bi, hbip, hbi_m, hbi_eq⟩ := hm_bAt ri hri
      obtain ⟨ba, _, hba_m, hba_eq⟩ := hm_bAt r0 hc.1.1
      obtain ⟨bc, _, hbc_m, hbc_eq⟩ := hm_bAt r2 hc.1.2
      obtain ⟨ab, hab_m, hab_eq⟩ := hm_aAt r1 hc.2
      have hE := pent_E_tri h.toPentData x i; dsimp only at hE
      rw [h0e, h1e, h2e] at hE
      have hcb := caseB_eq hv_pos hbip (by rw [hwi, hbi_eq]) hba_eq hbc_eq hab_eq hE
      simp only [forceIv_eq]
      have h2me := memIv_isub memIv_iv2 (memIv_imul hctx.hV hab_m)
      have h1me := memIv_isub memIv_iv1 (memIv_imul hctx.hV hab_m)
      split
      · rename_i h02
        have hba_bc : ba = bc := by
          have : v ^ 2 * ba = v ^ 2 * bc := by rw [← hba_eq, ← hbc_eq, Nat.eq_of_beq_eq_true h02]
          exact mul_left_cancel₀ (ne_of_gt (sq_pos_of_pos hv_pos)) this
        have hval := hcb.1 hba_bc
        have hm := memIv_isub (memIv_isub (memIv_isub (memIv_imul h2me (by simpa using memIv_iscale 2 hba_m))
          (memIv_imul hbi_m h1me)) (memIv_isq hab_m)) (memIv_imul hctx.hV2sq (memIv_isq hba_m))
        rw [hval] at hm; exact memIv_has0 hm
      · have hval := hcb.2
        have hinner := memIv_isub (memIv_isub (memIv_isub (memIv_imul h2me (memIv_iadd hba_m hbc_m))
          (memIv_imul hbi_m h1me)) (memIv_isq hab_m)) (memIv_imul hctx.hV2sq (memIv_imul hba_m hbc_m))
        have hm := memIv_isub (memIv_imul hbi_m hinner) (memIv_isq (memIv_isub hba_m hbc_m))
        rw [hval] at hm; exact memIv_has0 hm
    · rfl
  have hcb2 : caseBCheck ctx 2 wd.r2 wd.r3 wd.r4 = true :=
    hcb_helper 2 2 wd.r2 wd.r3 wd.r4 (by decide) rfl hd2
      (by simp only [show (2:Fin 5)+1=3 by decide]; exact hd3)
      (by simp only [show (2:Fin 5)+2=4 by decide]; exact hd4)
  have hcb3 : caseBCheck ctx 3 wd.r3 wd.r4 wd.r0 = true :=
    hcb_helper 3 3 wd.r3 wd.r4 wd.r0 (by decide) rfl hd3
      (by simp only [show (3:Fin 5)+1=4 by decide]; exact hd4)
      (by simp only [show (3:Fin 5)+2=0 by decide]; exact hd0)
  -- 5. All 5 evalL2 and 5 evalE2 checks!
  have hL2_0 : evalL2 ctx.V ctx.V2sq ctx.A1 ctx.D1 ctx.L0 (wvAt ctx wd.r0) (wvAt ctx wd.r1) (wvAt ctx wd.r2) (wvAt ctx wd.r3) = true := by
    rw [hctx.hL0]
    have hL := pent_L h.toPentData x 0; dsimp only at hL
    simp only [show (0:Fin 5)+1=1 by decide, show (0:Fin 5)+2=2 by decide, show (0:Fin 5)+3=3 by decide] at hL
    rw [hd0, hd1, hd2, hd3] at hL
    exact evalL2_sound hv_pos hd1_pos hctx.hV hctx.hV2sq hctx.hA1 hctx.hD1 hctx.hwv0 hctx.hwv1 hctx.hwv3 (hm_wv _) (hm_wv _) (hm_wv _) (hm_wv _) hL
  have hL2_1 : evalL2 ctx.V ctx.V2sq ctx.A1 ctx.D1 ctx.L1 (wvAt ctx wd.r1) (wvAt ctx wd.r2) (wvAt ctx wd.r3) (wvAt ctx wd.r4) = true := by
    rw [hctx.hL1]
    have hL := pent_L h.toPentData x 1; dsimp only at hL
    simp only [show (1:Fin 5)+1=2 by decide, show (1:Fin 5)+2=3 by decide, show (1:Fin 5)+3=4 by decide] at hL
    rw [hd1, hd2, hd3, hd4] at hL
    exact evalL2_sound hv_pos hd1_pos hctx.hV hctx.hV2sq hctx.hA1 hctx.hD1 hctx.hwv1 hctx.hwv2 hctx.hwv4 (hm_wv _) (hm_wv _) (hm_wv _) (hm_wv _) hL
  have hL2_2 : evalL2 ctx.V ctx.V2sq ctx.A1 ctx.D1 ctx.L2 (wvAt ctx wd.r2) (wvAt ctx wd.r3) (wvAt ctx wd.r4) (wvAt ctx wd.r0) = true := by
    rw [hctx.hL2]
    have hL := pent_L h.toPentData x 2; dsimp only at hL
    simp only [show (2:Fin 5)+1=3 by decide, show (2:Fin 5)+2=4 by decide, show (2:Fin 5)+3=0 by decide] at hL
    rw [hd2, hd3, hd4, hd0] at hL
    exact evalL2_sound hv_pos hd1_pos hctx.hV hctx.hV2sq hctx.hA1 hctx.hD1 hctx.hwv2 hctx.hwv3 hctx.hwv0 (hm_wv _) (hm_wv _) (hm_wv _) (hm_wv _) hL
  have hL2_3 : evalL2 ctx.V ctx.V2sq ctx.A1 ctx.D1 ctx.L3 (wvAt ctx wd.r3) (wvAt ctx wd.r4) (wvAt ctx wd.r0) (wvAt ctx wd.r1) = true := by
    rw [hctx.hL3]
    have hL := pent_L h.toPentData x 3; dsimp only at hL
    simp only [show (3:Fin 5)+1=4 by decide, show (3:Fin 5)+2=0 by decide, show (3:Fin 5)+3=1 by decide] at hL
    rw [hd3, hd4, hd0, hd1] at hL
    exact evalL2_sound hv_pos hd1_pos hctx.hV hctx.hV2sq hctx.hA1 hctx.hD1 hctx.hwv3 hctx.hwv4 hctx.hwv1 (hm_wv _) (hm_wv _) (hm_wv _) (hm_wv _) hL
  have hL2_4 : evalL2 ctx.V ctx.V2sq ctx.A1 ctx.D1 ctx.L4 (wvAt ctx wd.r4) (wvAt ctx wd.r0) (wvAt ctx wd.r1) (wvAt ctx wd.r2) = true := by
    rw [hctx.hL4]
    have hL := pent_L h.toPentData x 4; dsimp only at hL
    simp only [show (4:Fin 5)+1=0 by decide, show (4:Fin 5)+2=1 by decide, show (4:Fin 5)+3=2 by decide] at hL
    rw [hd4, hd0, hd1, hd2] at hL
    exact evalL2_sound hv_pos hd1_pos hctx.hV hctx.hV2sq hctx.hA1 hctx.hD1 hctx.hwv4 hctx.hwv0 hctx.hwv2 (hm_wv _) (hm_wv _) (hm_wv _) (hm_wv _) hL
  have hE2_0 : evalE2 ctx.V ctx.V2sq ctx.A1 ctx.D1 ctx.wv0 (wvAt ctx wd.r0) (wvAt ctx wd.r1) (wvAt ctx wd.r2) wd.r0 wd.r1 wd.r2 = true := by
    refine evalE2_sound hv_pos hd1_pos hctx.hV hctx.hV2sq hctx.hA1 hctx.hD1 hctx.hwv0 (hm_wv _) (hm_wv _) (hm_wv _) (fun h' => by rw [h']) (fun h' => by rw [h']) ?_
    split_ifs with h02
    · have he := pent_E_sym h.toPentData x 0 (by simp only [show (0:Fin 5)+2=2 by decide]; rw [hd0, hd2, h02])
      simp only [show (0:Fin 5)+1=1 by decide] at he; rw [hd0, hd1] at he; exact he
    · have he := pent_E_tri h.toPentData x 0; dsimp only at he
      simp only [show (0:Fin 5)+1=1 by decide, show (0:Fin 5)+2=2 by decide] at he; rw [hd0, hd1, hd2] at he; exact he
  have hE2_1 : evalE2 ctx.V ctx.V2sq ctx.A1 ctx.D1 ctx.wv1 (wvAt ctx wd.r1) (wvAt ctx wd.r2) (wvAt ctx wd.r3) wd.r1 wd.r2 wd.r3 = true := by
    refine evalE2_sound hv_pos hd1_pos hctx.hV hctx.hV2sq hctx.hA1 hctx.hD1 hctx.hwv1 (hm_wv _) (hm_wv _) (hm_wv _) (fun h' => by rw [h']) (fun h' => by rw [h']) ?_
    split_ifs with h02
    · have he := pent_E_sym h.toPentData x 1 (by simp only [show (1:Fin 5)+2=3 by decide]; rw [hd1, hd3, h02])
      simp only [show (1:Fin 5)+1=2 by decide] at he; rw [hd1, hd2] at he; exact he
    · have he := pent_E_tri h.toPentData x 1; dsimp only at he
      simp only [show (1:Fin 5)+1=2 by decide, show (1:Fin 5)+2=3 by decide] at he; rw [hd1, hd2, hd3] at he; exact he
  have hE2_2 : evalE2 ctx.V ctx.V2sq ctx.A1 ctx.D1 ctx.wv2 (wvAt ctx wd.r2) (wvAt ctx wd.r3) (wvAt ctx wd.r4) wd.r2 wd.r3 wd.r4 = true := by
    refine evalE2_sound hv_pos hd1_pos hctx.hV hctx.hV2sq hctx.hA1 hctx.hD1 hctx.hwv2 (hm_wv _) (hm_wv _) (hm_wv _) (fun h' => by rw [h']) (fun h' => by rw [h']) ?_
    split_ifs with h02
    · have he := pent_E_sym h.toPentData x 2 (by simp only [show (2:Fin 5)+2=4 by decide]; rw [hd2, hd4, h02])
      simp only [show (2:Fin 5)+1=3 by decide] at he; rw [hd2, hd3] at he; exact he
    · have he := pent_E_tri h.toPentData x 2; dsimp only at he
      simp only [show (2:Fin 5)+1=3 by decide, show (2:Fin 5)+2=4 by decide] at he; rw [hd2, hd3, hd4] at he; exact he
  have hE2_3 : evalE2 ctx.V ctx.V2sq ctx.A1 ctx.D1 ctx.wv3 (wvAt ctx wd.r3) (wvAt ctx wd.r4) (wvAt ctx wd.r0) wd.r3 wd.r4 wd.r0 = true := by
    refine evalE2_sound hv_pos hd1_pos hctx.hV hctx.hV2sq hctx.hA1 hctx.hD1 hctx.hwv3 (hm_wv _) (hm_wv _) (hm_wv _) (fun h' => by rw [h']) (fun h' => by rw [h']) ?_
    split_ifs with h02
    · have he := pent_E_sym h.toPentData x 3 (by simp only [show (3:Fin 5)+2=0 by decide]; rw [hd3, hd0, h02])
      simp only [show (3:Fin 5)+1=4 by decide] at he; rw [hd3, hd4] at he; exact he
    · have he := pent_E_tri h.toPentData x 3; dsimp only at he
      simp only [show (3:Fin 5)+1=4 by decide, show (3:Fin 5)+2=0 by decide] at he; rw [hd3, hd4, hd0] at he; exact he
  have hE2_4 : evalE2 ctx.V ctx.V2sq ctx.A1 ctx.D1 ctx.wv4 (wvAt ctx wd.r4) (wvAt ctx wd.r0) (wvAt ctx wd.r1) wd.r4 wd.r0 wd.r1 = true := by
    refine evalE2_sound hv_pos hd1_pos hctx.hV hctx.hV2sq hctx.hA1 hctx.hD1 hctx.hwv4 (hm_wv _) (hm_wv _) (hm_wv _) (fun h' => by rw [h']) (fun h' => by rw [h']) ?_
    split_ifs with h02
    · have he := pent_E_sym h.toPentData x 4 (by simp only [show (4:Fin 5)+2=1 by decide]; rw [hd4, hd1, h02])
      simp only [show (4:Fin 5)+1=0 by decide] at he; rw [hd4, hd0] at he; exact he
    · have he := pent_E_tri h.toPentData x 4; dsimp only at he
      simp only [show (4:Fin 5)+1=0 by decide, show (4:Fin 5)+2=1 by decide] at he; rw [hd4, hd0, hd1] at he; exact he
  simp only [he3ok, hl0ok, hcb2, hcb3, hL2_0, hL2_1, hL2_2, hL2_3, hL2_4, hE2_0, hE2_1, hE2_2, hE2_3, hE2_4,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private lemma evalBWordF_sound {p : Fin 5 → ℝ²} {s : ℝ} {w : Fin 5 → ℝ}
    (h : NormPent p s w) {ctx : BCtx} (hctx : BCtxValid ctx p s w)
    {x : ℝ²} {wd : W5} (hr : realizes p s w x wd) :
    evalBWordF ctx wd = true := by
  rw [evalBWordF_eq]; exact evalBWord_sound h hctx hr

private lemma checkBTree_sound {A : Finset ℝ²} (hNT : NonTrilinear (A : Set ℝ²))
    {p : Fin 5 → ℝ²} (hpA : ∀ i, p i ∈ A) (hp : Function.Injective p)
    {s : ℝ} {w : Fin 5 → ℝ} (h : NormPent p s w)
    {x y : ℝ²} (hxy : x ≠ y) {wx wy : W5}
    (hrx : realizes p s w x wx) (hry : realizes p s w y wy)
    (tr : BTree) :
    ∀ {V T : Iv} {ws : List W5},
      memIv (1 - w 4) V → memIv (Real.sqrt (w 3) / (1 - w 4)) T →
      wx ∈ ws → wy ∈ ws → checkBTree V T ws tr = true → False := by
  induction tr with
  | empty s1l s1h s0l s0h =>
    intro V T ws hV hT _ _ hck
    unfold checkBTree at hck
    have hb := buildBCtx_sound h hV hT (s1l := s1l) (s1h := s1h) (s0l := s0l) (s0h := s0h)
    cases hres : buildBCtx V T s1l s1h s0l s0h with
    | bad => rw [hres] at hck; cases hck
    | empty => rw [hres] at hb; exact hb
    | ok ctx => rw [hres] at hck; cases hck
  | leaf s1l s1h s0l s0h =>
    intro V T ws hV hT hxw hyw hck
    unfold checkBTree at hck
    have hb := buildBCtx_sound h hV hT (s1l := s1l) (s1h := s1h) (s0l := s0l) (s0h := s0h)
    cases hres : buildBCtx V T s1l s1h s0l s0h with
    | bad => rw [hres] at hck; cases hck
    | empty => rw [hres] at hb; exact hb
    | ok ctx =>
      rw [hres] at hck hb
      have hxf : wx ∈ filterB ctx ws := mem_myFilter hxw (evalBWordF_sound h hb hrx)
      have hyf : wy ∈ filterB ctx ws := mem_myFilter hyw (evalBWordF_sound h hb hry)
      have hnb : noCompatBulk (filterB ctx ws) = true := by unfold noCompatBulk; simp [hck]
      exact noCompatBulk_contradict hNT hpA hp h hxy hrx hry hxf hyf hnb
  | prune s1l s1h s0l s0h child ih =>
    intro V T ws hV hT hxw hyw hck
    unfold checkBTree at hck
    have hb := buildBCtx_sound h hV hT (s1l := s1l) (s1h := s1h) (s0l := s0l) (s0h := s0h)
    cases hres : buildBCtx V T s1l s1h s0l s0h with
    | bad => rw [hres] at hck; cases hck
    | empty => rw [hres] at hb; exact hb
    | ok ctx =>
      rw [hres] at hck hb; simp only [forceList_eq] at hck
      have hxf : wx ∈ filterB ctx ws := mem_myFilter hxw (evalBWordF_sound h hb hrx)
      have hyf : wy ∈ filterB ctx ws := mem_myFilter hyw (evalBWordF_sound h hb hry)
      exact ih hV hT hxf hyf hck
  | splitV m l r ihl ihr =>
    intro V T ws hV hT hxw hyw hck
    unfold checkBTree at hck
    simp only [Bool.and_eq_true, ile_iff] at hck
    by_cases hle : (1 - w 4) * (S : ℝ) ≤ (m : ℝ)
    · exact ihl (V := ⟨V.lo, m⟩) ⟨hV.1, hle⟩ hT hxw hyw hck.1.2
    · exact ihr (V := ⟨m, V.hi⟩) ⟨le_of_not_ge hle, hV.2⟩ hT hxw hyw hck.2
  | splitT m l r ihl ihr =>
    intro V T ws hV hT hxw hyw hck
    unfold checkBTree at hck
    simp only [Bool.and_eq_true, ile_iff] at hck
    by_cases hle : Real.sqrt (w 3) / (1 - w 4) * (S : ℝ) ≤ (m : ℝ)
    · exact ihl (T := ⟨T.lo, m⟩) hV ⟨hT.1, hle⟩ hxw hyw hck.1.2
    · exact ihr (T := ⟨m, T.hi⟩) hV ⟨le_of_not_ge hle, hT.2⟩ hxw hyw hck.2

/- #### Corner A check function and D5 normalization -/

private lemma cornerA_box_sound {p : Fin 5 → ℝ²} {s : ℝ} {w : Fin 5 → ℝ}
    (h : NormPent p s w) {x : ℝ²} {wx : W5} (hrx : realizes p s w x wx)
    (hu : Real.sqrt (w 3) ≤ 32768 / 1048576)
    (hw4_lo : 280576 / 1048576 ≤ w 4) (hw4_hi : w 4 ≤ 305152 / 1048576)
    {s1l s1h w2l w2h s0l s0h : Int} (hck : checkCornerABox s1l s1h w2l w2h s0l s0h = true) :
    False := by
  have hSR : (0 : ℝ) < (S : ℝ) := S_pos_R
  have hU : memIv (Real.sqrt (w 3)) ⟨0, 32768⟩ := by
    unfold memIv; dsimp only; unfold S
    constructor
    · simp only [Int.cast_zero]; positivity
    · norm_num; linarith
  have hW4 : memIv (w 4) ⟨280576, 305152⟩ := by
    unfold memIv; dsimp only; unfold S; norm_num; constructor <;> linarith
  unfold checkCornerABox at hck
  have hb := buildBulkCtx_sound h hU hW4 (s1l := s1l) (s1h := s1h) (w2l := w2l) (w2h := w2h) (s0l := s0l) (s0h := s0h)
  cases hres : buildBulkCtx ⟨0, 32768⟩ ⟨280576, 305152⟩ s1l s1h w2l w2h s0l s0h with
  | bad => rw [hres] at hck; cases hck
  | empty => rw [hres] at hb; exact hb
  | ok ctx =>
    rw [hres] at hck hb
    have hmem : wx ∈ allWords := mem_allWords_of_valid wx hrx.1 hrx.2.1 hrx.2.2.1 hrx.2.2.2.1 hrx.2.2.2.2.1
      (realizes_not_univKilled h hrx)
    have hxf : wx ∈ filterBulk ctx allWords := mem_myFilter hmem (evalBulkWordF_sound h hb hrx)
    have hca := (List.all_eq_true.mp hck) wx hxf
    unfold isCornerAWord at hca
    simp only [Bool.and_eq_true, Bool.or_eq_true, nat_beq_iff] at hca
    rcases hca with ⟨⟨⟨⟨h0, h3⟩, h1⟩, h2⟩, h4⟩
    exact cornerA_kill h x hu hw4_lo hw4_hi
      (by rcases h0 with a | a <;> rw [hrx.2.2.2.2.2.1, a] <;> [left; right] <;> rfl)
      (by rcases h3 with a | a <;> rw [hrx.2.2.2.2.2.2.2.2.1, a] <;> [left; right] <;> rfl)
      (by rcases h1 with a | a <;> rw [hrx.2.2.2.2.2.2.1, a] <;> [left; right] <;> rfl)
      (by rcases h2 with a | a <;> rw [hrx.2.2.2.2.2.2.2.1, a] <;> [left; right] <;> rfl)
      (by rw [hrx.2.2.2.2.2.2.2.2.2, h4]; rfl)

private lemma exists_normPent {A : Finset ℝ²} {p : Fin 5 → ℝ²} (hpA : ∀ i, p i ∈ A)
    (hp : Function.Injective p) {s : ℝ} (hs : 0 < s) {w : Fin 5 → ℝ}
    (hw01 : ∀ i, 0 < w i ∧ w i < 1) (hinj : Function.Injective w)
    (hdist : ∀ i j : Fin 5,
      (if i = j then 0 else if j = i + 1 ∨ i = j + 1 then 1 else if j = i + 2 then w i else w j)
        = s * dist (p i) (p j) ^ 2) :
    ∃ (p' : Fin 5 → ℝ²) (w' : Fin 5 → ℝ),
      (∀ i, p' i ∈ A) ∧ Function.Injective p' ∧ NormPent p' s w' ∧
      (∀ x : ℝ², (∀ i, ∃ j, w j = s * dist (p i) x ^ 2) → ∀ i, ∃ j, w' j = s * dsq (p' i) x) := by
  have hedge : ∀ i : Fin 5, s * dsq (p i) (p (i + 1)) = 1 := by
    intro i; rw [dsq_eq, ← hdist i (i + 1)]
    have hne : i ≠ i + 1 := by fin_cases i <;> decide
    simp [hne]
  have hchord : ∀ i : Fin 5, s * dsq (p i) (p (i + 2)) = w i := by
    intro i; rw [dsq_eq, ← hdist i (i + 2)]
    have h1 : i ≠ i + 2 := by fin_cases i <;> decide
    have h2a : i + 2 ≠ i + 1 := by fin_cases i <;> decide
    have h2b : i ≠ i + 2 + 1 := by fin_cases i <;> decide
    simp [h1, h2a, h2b]
  have hpd0 : PentData p s w := ⟨hs, fun i => (hw01 i).1, fun i => (hw01 i).2, hinj, hedge, hchord⟩
  -- Cyclic shift so w1 0 is the unique maximum
  obtain ⟨k, _, hk_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 5)) w ⟨0, Finset.mem_univ 0⟩
  let p1 : Fin 5 → ℝ² := fun i => p (i + k)
  let w1 : Fin 5 → ℝ := fun i => w (i + k)
  have hp1_inj : Function.Injective p1 := fun a b hab => by
    have := hp hab; exact add_right_cancel this
  have hw1_inj : Function.Injective w1 := fun a b hab => by
    have := hinj hab; exact add_right_cancel this
  have hpd1 : PentData p1 s w1 :=
    ⟨hs, fun i => (hw01 _).1, fun i => (hw01 _).2, hw1_inj,
     fun i => by dsimp [p1]; rw [add_right_comm]; exact hedge (i + k),
     fun i => by dsimp [p1, w1]; rw [add_right_comm]; exact hchord (i + k)⟩
  have hw1_0max : ∀ i : Fin 5, i ≠ 0 → w1 i < w1 0 := by
    intro i hi
    have hle : w1 i ≤ w1 0 := by
      dsimp [w1]; rw [zero_add]; exact hk_max (i + k) (Finset.mem_univ _)
    have hne : w1 i ≠ w1 0 := fun heq => hi (hw1_inj heq)
    exact lt_of_le_of_ne hle hne
  have h14_ne : w1 1 ≠ w1 4 := fun heq => by have := hw1_inj heq; simp at this
  rcases lt_or_gt_of_ne h14_ne with h1lt4 | h4lt1
  · -- Reflect: p2 i = p1 (2 - i), w2 i = w1 (-i)
    let p2 : Fin 5 → ℝ² := fun i => p1 (2 - i)
    let w2 : Fin 5 → ℝ := fun i => w1 (-i)
    have hp2_inj : Function.Injective p2 := fun a b hab => by
      have := hp1_inj hab; exact sub_right_inj.mp this
    have hw2_inj : Function.Injective w2 := fun a b hab => by
      have := hw1_inj hab; exact neg_inj.mp this
    have hpd2 : PentData p2 s w2 :=
      ⟨hs, fun i => hpd1.hw0 _, fun i => hpd1.hw1 _, hw2_inj,
       fun i => by
         dsimp [p2]; rw [dsq_comm]
         have := hpd1.hedge (2 - (i + 1))
         rwa [show 2 - (i + 1) + 1 = 2 - i by fin_cases i <;> decide] at this,
       fun i => by
         dsimp [p2, w2]; rw [dsq_comm]
         have := hpd1.hchord (-i)
         have ha : (-i) = 2 - (i + 2) := by fin_cases i <;> decide
         have hb : (-i) + 2 = 2 - i := by fin_cases i <;> decide
         rw [hb] at this
         rwa [← ha]⟩
    have h01 : w2 1 < w2 0 := by
      dsimp [w2]; rw [show -(0 : Fin 5) = 0 by decide, show -(1 : Fin 5) = 4 by decide]
      exact hw1_0max 4 (by decide)
    have h14 : w2 4 < w2 1 := by
      dsimp [w2]; rw [show -(4 : Fin 5) = 1 by decide, show -(1 : Fin 5) = 4 by decide]; exact h1lt4
    have hord := strict_order_from_Q hpd2 h01 h14
    refine ⟨p2, w2, fun i => hpA _, hp2_inj, ⟨hpd2, h01, h14, hord.2, hord.1⟩, ?_⟩
    intro x hx i
    obtain ⟨j, hj⟩ := hx (2 - i + k)
    refine ⟨-(j - k), ?_⟩
    dsimp [w2, w1, p2, p1]
    rw [neg_neg, sub_add_cancel, dsq_eq]; exact hj
  · have h01 : w1 1 < w1 0 := hw1_0max 1 (by decide)
    have hord := strict_order_from_Q hpd1 h01 h4lt1
    refine ⟨p1, w1, fun i => hpA _, hp1_inj, ⟨hpd1, h01, h4lt1, hord.2, hord.1⟩, ?_⟩
    intro x hx i
    obtain ⟨j, hj⟩ := hx (i + k)
    refine ⟨j - k, ?_⟩
    dsimp [w1, p1]; rw [sub_add_cancel, dsq_eq]; exact hj

/- ### Part 7: Precomputed Certificates and Final Proof -/

/- All kernel certificates live in one theorem. The `decide +kernel` calls run one after the
other, each with its own kernel cache, and the larger trees are cut into parts (`checkPart`),
so the peak memory stays bounded. -/

private lemma allWords_eq : allWords = allWordsL :=
  ok_all.1

private lemma ok_cornerA :
    checkCornerABox 2095547 2178791 257707 286895 2014189 2117562 = true :=
  ok_all.2.1

private lemma ok_bulk0 :
    forceList allWords (fun ws => checkBulkTree ⟨0, 163840⟩ ⟨280576, 550000⟩ ws tree_bulk0) = true := by
  rw [forceList_eq, allWords_eq]
  exact ok_all.2.2.2.2.2.2.2.2.2.2.1

private lemma ok_bulk1a :
    forceList allWords (fun ws => checkBulkTree ⟨0, 163840⟩ ⟨550000, 747064⟩ ws tree_bulk1a) = true := by
  rw [forceList_eq, allWords_eq]
  exact ok_all.2.2.2.2.2.2.1

private lemma ok_bulk1b :
    forceList allWords (fun ws => checkBulkTree ⟨0, 163840⟩ ⟨747064, 944128⟩ ws tree_bulk1b) = true := by
  rw [forceList_eq, allWords_eq, ← checkPart_nil]
  exact (checkPart_split [] ok_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (checkPart_split [true] (checkPart_split [true, false] ok_all.2.2.2.1 ok_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ok_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))

private lemma ok_bulk2 :
    forceList allWords (fun ws => checkBulkTree ⟨163840, 340000⟩ ⟨280576, 550000⟩ ws tree_bulk2) = true := by
  rw [forceList_eq, allWords_eq, ← checkPart_nil]
  exact (checkPart_split [] ok_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ok_all.2.2.2.2.2.2.2.2.2.2.2.1)

private lemma ok_bulk3a :
    forceList allWords (fun ws => checkBulkTree ⟨340000, 410000⟩ ⟨280576, 550000⟩ ws tree_bulk3a) = true := by
  rw [forceList_eq, allWords_eq, ← checkPart_nil]
  exact (checkPart_split [] ok_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ok_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private lemma ok_bulk3b1 :
    forceList allWords (fun ws => checkBulkTree ⟨410000, 480000⟩ ⟨280576, 415000⟩ ws tree_bulk3b1) = true := by
  rw [forceList_eq, allWords_eq, ← checkPart_nil]
  exact (checkPart_split [] ok_all.2.2.2.2.2.2.2.1 (checkPart_split [true] ok_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ok_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))

private lemma ok_bulk3b2 :
    forceList allWords (fun ws => checkBulkTree ⟨410000, 480000⟩ ⟨415000, 550000⟩ ws tree_bulk3b2) = true := by
  rw [forceList_eq, allWords_eq]
  exact ok_all.2.2.2.2.2.2.2.2.2.1

private lemma ok_bulk4a1 :
    forceList allWords (fun ws => checkBulkTree ⟨480000, 568000⟩ ⟨280576, 415000⟩ ws tree_bulk4a1) = true := by
  rw [forceList_eq, allWords_eq, ← checkPart_nil]
  exact (checkPart_split [] ok_all.2.2.2.2.2.1 (checkPart_split [true] ok_all.2.2.2.2.2.2.2.2.2.2.2.2.1 ok_all.2.2.2.2.2.2.2.2.2.2.2.2.2.1))

private lemma ok_bulk4a2 :
    forceList allWords (fun ws => checkBulkTree ⟨480000, 568000⟩ ⟨415000, 550000⟩ ws tree_bulk4a2) = true := by
  rw [forceList_eq, allWords_eq]
  exact ok_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma ok_bulk4b :
    forceList allWords (fun ws => checkBulkTree ⟨568000, 655360⟩ ⟨280576, 550000⟩ ws tree_bulk4b) = true := by
  rw [forceList_eq, allWords_eq]
  exact ok_all.2.2.2.2.2.2.2.2.1

private lemma ok_bulk5 :
    forceList allWords (fun ws => checkBulkTree ⟨163840, 655360⟩ ⟨550000, 944128⟩ ws tree_bulk5) = true := by
  rw [forceList_eq, allWords_eq, ← checkPart_nil]
  exact (checkPart_split [] (checkPart_split [false] ok_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ok_all.2.2.2.2.1) ok_all.2.2.1)

private lemma ok_cornerB :
    forceList allWords (fun ws => checkBTree ⟨0, 104858⟩ ⟨0, 681575⟩ ws tree_cornerB) = true := by
  rw [forceList_eq, allWords_eq]
  exact ok_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private lemma asym_card_le_one {A B : Finset ℝ²} (hNT : NonTrilinear (A : Set ℝ²))
    {p : Fin 5 → ℝ²} (hpA : ∀ i, p i ∈ A) (hp : Function.Injective p)
    {s : ℝ} {w : Fin 5 → ℝ} (h : NormPent p s w)
    (hB : ∀ x ∈ B, ∀ i, ∃ j, w j = s * dsq (p i) x) : B.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  by_contra hxy
  have mk_word : ∀ z ∈ B, ∃ wd : W5, realizes p s w z wd := by
    intro z hz
    obtain ⟨j0, hj0⟩ := hB z hz 0
    obtain ⟨j1, hj1⟩ := hB z hz 1
    obtain ⟨j2, hj2⟩ := hB z hz 2
    obtain ⟨j3, hj3⟩ := hB z hz 3
    obtain ⟨j4, hj4⟩ := hB z hz 4
    have hwAt : ∀ j : Fin 5, wAt w j.val = w j := by intro j; fin_cases j <;> rfl
    exact ⟨⟨j0.val, j1.val, j2.val, j3.val, j4.val⟩, j0.isLt, j1.isLt, j2.isLt, j3.isLt, j4.isLt,
      by rw [hwAt, hj0], by rw [hwAt, hj1], by rw [hwAt, hj2], by rw [hwAt, hj3], by rw [hwAt, hj4]⟩
  obtain ⟨wx, hrx⟩ := mk_word x hx
  obtain ⟨wy, hry⟩ := mk_word y hy
  have hxw : wx ∈ allWords := mem_allWords_of_valid wx hrx.1 hrx.2.1 hrx.2.2.1 hrx.2.2.2.1 hrx.2.2.2.2.1
    (realizes_not_univKilled h hrx)
  have hyw : wy ∈ allWords := mem_allWords_of_valid wy hry.1 hry.2.1 hry.2.2.1 hry.2.2.2.1 hry.2.2.2.2.1
    (realizes_not_univKilled h hry)
  obtain ⟨hu_pos, hu_hi, hw4_lo, hw4_lt1, hcornerB_t⟩ := pent_u_w4_bounds h
  have hSR : (0 : ℝ) < (S : ℝ) := S_pos_R
  have hCA : Real.sqrt (w 3) ≤ 32768 / 1048576 → w 4 ≤ 305152 / 1048576 → False :=
    fun hu hw4 => cornerA_box_sound h hrx hu hw4_lo hw4 ok_cornerA
  by_cases h90 : (943718 / 1048576 : ℝ) ≤ w 4
  · -- Corner B
    have hV : memIv (1 - w 4) ⟨0, 104858⟩ := by
      unfold memIv; dsimp only; unfold S
      constructor
      · simp only [Int.cast_zero]; nlinarith [hw4_lt1]
      · norm_num; linarith
    have hT : memIv (Real.sqrt (w 3) / (1 - w 4)) ⟨0, 681575⟩ := by
      have ht_hi := hcornerB_t h90
      have ht_nn : 0 ≤ Real.sqrt (w 3) / (1 - w 4) := div_nonneg (le_of_lt hu_pos) (by linarith)
      unfold memIv; dsimp only; unfold S
      constructor
      · simp only [Int.cast_zero]; positivity
      · norm_num; linarith
    exact checkBTree_sound hNT hpA hp h hxy hrx hry tree_cornerB hV hT hxw hyw (by simpa only [forceList_eq] using ok_cornerB)
  · -- Bulk: w 4 < 943718 / 1048576 <= 944128 / 1048576
    push Not at h90
    have hw4_hi : w 4 ≤ 944128 / 1048576 := by linarith
    have hU_mem : ∀ (a b : Int), (a : ℝ) ≤ Real.sqrt (w 3) * (S : ℝ) → Real.sqrt (w 3) * (S : ℝ) ≤ (b : ℝ) →
        memIv (Real.sqrt (w 3)) ⟨a, b⟩ := fun _ _ h1 h2 => ⟨h1, h2⟩
    have hW_mem : ∀ (a b : Int), (a : ℝ) ≤ w 4 * (S : ℝ) → w 4 * (S : ℝ) ≤ (b : ℝ) →
        memIv (w 4) ⟨a, b⟩ := fun _ _ h1 h2 => ⟨h1, h2⟩
    have huS0 : ((0 : Int) : ℝ) ≤ Real.sqrt (w 3) * (S : ℝ) := by simp only [Int.cast_zero]; exact mul_nonneg (le_of_lt hu_pos) (le_of_lt hSR)
    have huS1 : Real.sqrt (w 3) * (S : ℝ) ≤ ((655360 : Int) : ℝ) := by unfold S; norm_num; linarith
    have hwS0 : ((280576 : Int) : ℝ) ≤ w 4 * (S : ℝ) := by unfold S; norm_num; linarith
    have hwS1 : w 4 * (S : ℝ) ≤ ((944128 : Int) : ℝ) := by unfold S; norm_num; linarith
    by_cases hu1 : Real.sqrt (w 3) * (S : ℝ) ≤ ((163840 : Int) : ℝ)
    · by_cases hw1 : w 4 * (S : ℝ) ≤ ((550000 : Int) : ℝ)
      · exact checkBulkTree_sound hNT hpA hp h hxy hrx hry hCA tree_bulk0
          (hU_mem 0 163840 huS0 hu1) (hW_mem 280576 550000 hwS0 hw1) hxw hyw (by simpa only [forceList_eq] using ok_bulk0)
      · have hw1' : ((550000 : Int) : ℝ) ≤ w 4 * (S : ℝ) := le_of_not_ge hw1
        by_cases hwhi : w 4 * (S : ℝ) ≤ ((747064 : Int) : ℝ)
        · exact checkBulkTree_sound hNT hpA hp h hxy hrx hry hCA tree_bulk1a
            (hU_mem 0 163840 huS0 hu1) (hW_mem 550000 747064 hw1' hwhi) hxw hyw (by simpa only [forceList_eq] using ok_bulk1a)
        · exact checkBulkTree_sound hNT hpA hp h hxy hrx hry hCA tree_bulk1b
            (hU_mem 0 163840 huS0 hu1) (hW_mem 747064 944128 (le_of_not_ge hwhi) hwS1) hxw hyw (by simpa only [forceList_eq] using ok_bulk1b)
    · have hu1' : ((163840 : Int) : ℝ) ≤ Real.sqrt (w 3) * (S : ℝ) := le_of_not_ge hu1
      by_cases hw1 : w 4 * (S : ℝ) ≤ ((550000 : Int) : ℝ)
      · by_cases hu2 : Real.sqrt (w 3) * (S : ℝ) ≤ ((340000 : Int) : ℝ)
        · exact checkBulkTree_sound hNT hpA hp h hxy hrx hry hCA tree_bulk2
            (hU_mem 163840 340000 hu1' hu2) (hW_mem 280576 550000 hwS0 hw1) hxw hyw (by simpa only [forceList_eq] using ok_bulk2)
        · have hu2' : ((340000 : Int) : ℝ) ≤ Real.sqrt (w 3) * (S : ℝ) := le_of_not_ge hu2
          by_cases hu3 : Real.sqrt (w 3) * (S : ℝ) ≤ ((410000 : Int) : ℝ)
          · exact checkBulkTree_sound hNT hpA hp h hxy hrx hry hCA tree_bulk3a
              (hU_mem 340000 410000 hu2' hu3) (hW_mem 280576 550000 hwS0 hw1) hxw hyw (by simpa only [forceList_eq] using ok_bulk3a)
          · have hu3' : ((410000 : Int) : ℝ) ≤ Real.sqrt (w 3) * (S : ℝ) := le_of_not_ge hu3
            by_cases hu4 : Real.sqrt (w 3) * (S : ℝ) ≤ ((480000 : Int) : ℝ)
            · by_cases hwm : w 4 * (S : ℝ) ≤ ((415000 : Int) : ℝ)
              · exact checkBulkTree_sound hNT hpA hp h hxy hrx hry hCA tree_bulk3b1
                  (hU_mem 410000 480000 hu3' hu4) (hW_mem 280576 415000 hwS0 hwm) hxw hyw (by simpa only [forceList_eq] using ok_bulk3b1)
              · exact checkBulkTree_sound hNT hpA hp h hxy hrx hry hCA tree_bulk3b2
                  (hU_mem 410000 480000 hu3' hu4) (hW_mem 415000 550000 (le_of_not_ge hwm) hw1) hxw hyw (by simpa only [forceList_eq] using ok_bulk3b2)
            · have hu4' : ((480000 : Int) : ℝ) ≤ Real.sqrt (w 3) * (S : ℝ) := le_of_not_ge hu4
              by_cases hu5 : Real.sqrt (w 3) * (S : ℝ) ≤ ((568000 : Int) : ℝ)
              · by_cases hwm : w 4 * (S : ℝ) ≤ ((415000 : Int) : ℝ)
                · exact checkBulkTree_sound hNT hpA hp h hxy hrx hry hCA tree_bulk4a1
                    (hU_mem 480000 568000 hu4' hu5) (hW_mem 280576 415000 hwS0 hwm) hxw hyw (by simpa only [forceList_eq] using ok_bulk4a1)
                · exact checkBulkTree_sound hNT hpA hp h hxy hrx hry hCA tree_bulk4a2
                    (hU_mem 480000 568000 hu4' hu5) (hW_mem 415000 550000 (le_of_not_ge hwm) hw1) hxw hyw (by simpa only [forceList_eq] using ok_bulk4a2)
              · exact checkBulkTree_sound hNT hpA hp h hxy hrx hry hCA tree_bulk4b
                  (hU_mem 568000 655360 (le_of_not_ge hu5) huS1) (hW_mem 280576 550000 hwS0 hw1) hxw hyw (by simpa only [forceList_eq] using ok_bulk4b)
      · exact checkBulkTree_sound hNT hpA hp h hxy hrx hry hCA tree_bulk5
          (hU_mem 163840 655360 hu1' huS1) (hW_mem 550000 944128 (le_of_not_ge hw1) hwS1) hxw hyw (by simpa only [forceList_eq] using ok_bulk5)

end OMA.E1082AsymPent

theorem OMA.solution : OMA.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro A B hNT p hpA hp s hs w hw01 hinj hdist hB
  obtain ⟨p', w', hp'A, hp'inj, hnorm, hB'⟩ :=
    OMA.E1082AsymPent.exists_normPent hpA hp hs hw01 hinj hdist
  exact OMA.E1082AsymPent.asym_card_le_one hNT hp'A hp'inj hnorm (fun x hx => hB' x (hB x hx))
