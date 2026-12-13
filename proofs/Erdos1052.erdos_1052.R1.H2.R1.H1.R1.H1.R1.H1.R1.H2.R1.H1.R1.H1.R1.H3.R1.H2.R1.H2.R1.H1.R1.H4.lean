import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Transparently adapted from the Apache-2.0 open batch PR #187111 by @xor2k.

/-!
The balance equation bounds the exponent by 255 in the specified branch.
The dyadic search is adapted from `chunk_sound` in Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H2.R1.H3.lean.
-/

namespace OMA.H4Dyadic

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B two_pow_of_no_odd_prime three_dvd_two_pow_add_one prime_dvd_prime_pow)



def P47 : ℕ := 307444891294245705
def P97 : ℕ := 1152783981972759212376551073665878035
def NGAP_CAP : ℕ := 170141183460469231731687303715884105728

def MN0 : ℕ := 13803492693581127574869511724554050904902217944340773110325048447598592
def MD0 : ℕ := 12735221875782361632346668674483447062915938651074492134639552640840625
def MN1 : ℕ := 862718293348820473429344482784628181556388621521298319395315527974912
def MD1 : ℕ := 849014791718824108823111244965563137527729243404966142309303509389375
def MN2 : ℕ := 13479973333575319897333507543509815336818572211270286240551805124608
def MD2 : ℕ := 13476425265378160457509702301040684722662368942935970512846087450625
def MN3 : ℕ := 3291009114642412084309938365114701009965471731267159726697218048
def MD3 : ℕ := 3290946340751687535411404713318848528122678618543582542819557375
def MN4 : ℕ := 50216813883093446110686315385661331328818843555712276103168
def MD4 : ℕ := 50216622274382963842395738358416854018809470031946021863425
def MN5 : ℕ := 191561942608236107294793378393788647952342390272950272
def MD5 : ℕ := 191561942429830145540394892705190884436393380833918975
def MN6 : ℕ := 178405961588244985132285746181186892047843328
def MD6 : ℕ := 178405961588244984977543240117592853078605825
def MN7 : ℕ := 154742504910672534362390528
def MD7 : ℕ := 154742504910672534362390527

def smallComp (v : ℕ) : Bool :=
  cond (Nat.blt 97 v) (not (Nat.beq (Nat.gcd v P97) 1))
    (cond (Nat.blt 47 v) (not (Nat.beq (Nat.gcd v P47) 1))
      (cond (Nat.blt 7 v) (not (Nat.beq (Nat.gcd v 105) 1)) false))

def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => Nat.mod 1 v
  | Nat.succ _, _, 0 => Nat.mod 1 v
  | Nat.succ f, b, Nat.succ e0 =>
    Nat.mod (Nat.mul (Nat.pow (powMod v f b (Nat.div (Nat.succ e0) 256)) 256)
      (Nat.pow b (Nat.mod (Nat.succ e0) 256))) v

def comp (fu v : ℕ) : Bool :=
  and (Nat.blt 3 v) (not (Nat.beq (powMod v fu 3 (Nat.sub v 1)) 1))

def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => or (Nat.beq v x) (memB v t)

def isBad (v : ℕ) : Bool := or (Nat.beq v 17) (or (Nat.beq v 37) (Nat.beq v 607))
def isMust (v : ℕ) : Bool := or (Nat.beq v 47) (or (Nat.beq v 103) (Nat.beq v 751))
def mustKill (N Pi : ℕ) : Bool :=
  or (and (Nat.blt 47 N) (not (Nat.beq (Nat.mod Pi 47) 0)))
    (or (and (Nat.blt 103 N) (not (Nat.beq (Nat.mod Pi 103) 0)))
      (and (Nat.blt 751 N) (not (Nat.beq (Nat.mod Pi 751) 0))))

def stepP (N cw pc pw : ℕ) : ℕ :=
  cond (Nat.ble (Nat.mul (Nat.div pw pc) cw) (Nat.mul 2 N)) (Nat.div pw pc) (Nat.div (Nat.div pw pc) 2)

def genLeaf (N : ℕ) (acc : List ℕ) : ℕ → List ℕ
  | 0 => acc
  | Nat.succ y =>
    cond (and (Nat.blt N (Nat.succ y)) (Nat.blt (Nat.succ y) (Nat.mul 2 N)))
      (cond (smallComp y) acc (y :: acc))
      acc

def gen (N : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → List ℕ → List ℕ
  | [], w, pw, acc => genLeaf N acc (Nat.mul pw w)
  | e :: t, w, pw, acc =>
    cond (Nat.ble (Nat.mul e.1 w) N)
      (gen N t (Nat.mul e.1 w) (stepP N (Nat.mul e.1 w) e.2 pw) (gen N t w pw acc))
      (gen N t w pw acc)

def genZ (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, acc => acc
  | Nat.succ k, w, pw, acc =>
    cond (and (Nat.ble w N) (not (Nat.beq (Nat.mod (Nat.mul w S) (Nat.pow 3 7)) 0)))
      (genZ N OQ S k (Nat.mul 3 w) (stepP N (Nat.mul 3 w) 2 pw) (gen N OQ w pw acc))
      acc

def dead (fu ng : ℕ) (F : List ℕ) (v : ℕ) : Bool :=
  or (Nat.blt v ng) (or (comp fu v) (or (isBad v) (memB v F)))

def firstLive (fu ng : ℕ) (F : List ℕ) : List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | v :: r => cond (dead fu ng F v) (firstLive fu ng F r) (some (v, r))

def keepO (y1 : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | e :: t => cond (Nat.beq (Nat.mod y1 e.1) 0) (keepO y1 t) (e :: keepO y1 t)

def isClosed (y : ℕ) : Bool := Nat.beq y 547

def consO (y PN : ℕ) (OQ : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  cond (isClosed y) OQ ((y, cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN) :: OQ)

def insOQ (e : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [e]
  | a :: t => cond (Nat.blt e.1 a.1) (e :: a :: t) (a :: insOQ e t)

def sortOQ : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | e :: t => insOQ e (sortOQ t)

def keepR (y D S2 : ℕ) : List ℕ → List ℕ
  | [] => []
  | v :: t =>
    cond (and (not (Nat.beq v y)) (and (Nat.beq (Nat.gcd (Nat.succ v) D) 1)
        (not (Nat.beq (Nat.mod (Nat.mul (Nat.succ v) S2) (Nat.pow 3 7)) 0))))
      (v :: keepR y D S2 t) (keepR y D S2 t)

def keepGe (N : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: t => cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t)

def upOkA (Pi S : ℕ) : Bool := Nat.ble (Nat.mul 4374 Pi) (Nat.mul 2188 S)

def ledgerGo (S : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | Nat.succ k, r =>
    cond (Nat.beq (Nat.mod (Nat.mul (Nat.pow 3 (Nat.succ r)) S) (Nat.pow 3 7)) 0) r (ledgerGo S k (Nat.succ r))

def ledgerLeftA (S : ℕ) : ℕ := ledgerGo S 6 0

def mPair (N : ℕ) : ℕ × ℕ :=
  cond (Nat.ble N 524287)
    (cond (Nat.ble N 127)
      (cond (Nat.ble N 31) (MN0, MD0) (MN1, MD1))
      (cond (Nat.ble N 8191) (MN2, MD2)
        (cond (Nat.ble N 131071) (MN3, MD3) (MN4, MD4))))
    (cond (Nat.ble N 2305843009213693951)
      (cond (Nat.ble N 2147483647) (MN5, MD5) (MN6, MD6))
      (cond (Nat.ble N 618970019642690137449562111) (MN7, MD7) (Nat.succ N, Nat.sub N 3)))

def minNat (a b : ℕ) : ℕ := cond (Nat.ble a b) a b
def maxNat (a b : ℕ) : ℕ := cond (Nat.ble a b) b a

def ngap (Pi S : ℕ) : ℕ :=
  minNat (Nat.succ (Nat.div (Nat.mul 2188 S) (Nat.sub (Nat.mul 4374 Pi) (Nat.mul 2188 S)))) NGAP_CAP

def pow2Go (n : ℕ) : List ℕ → ℕ → ℕ
  | [], p => p
  | s :: rest, p =>
    cond (Nat.ble (Nat.mul p s) n) (pow2Go n rest (Nat.mul p s)) (pow2Go n rest p)

def pow2Of (n : ℕ) : ℕ :=
  pow2Go n [18446744073709551616, 4294967296, 65536, 256, 16, 4, 2] 1

def fuGo (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, fu, _ => fu
  | Nat.succ k, fu, p256 =>
    cond (Nat.ble (Nat.mul 2 n) p256) fu (fuGo n k (Nat.succ fu) (Nat.mul 256 p256))

def fuOf (n : ℕ) : ℕ := fuGo n 16 1 256

def liftQAux (N v1 : ℕ) : ℕ := cond (Nat.blt N v1) v1 (Nat.mul 2 v1)

def liftQ (N PN q pq : ℕ) : ℕ :=
  cond (Nat.blt N (Nat.mul 2 q)) (Nat.mul 2 q) (liftQAux N (Nat.mul (Nat.div PN pq) q))

def mod3Pair (Ljoint v : ℕ) : ℕ × ℕ :=
  cond (Nat.beq (Nat.mod (Nat.sub v 1) 3) 0)
    (cond (and (not (Nat.beq Ljoint 0)) (Nat.ble Ljoint (Nat.sub (Nat.mul 2 v) 1)))
      (Nat.succ Ljoint, Nat.sub Ljoint 1)
      (Nat.mul 2 v, Nat.sub (Nat.mul 2 v) 2))
    (cond (and (not (Nat.beq Ljoint 0)) (Nat.ble Ljoint (Nat.sub v 1)))
      (Nat.succ Ljoint, Nat.sub Ljoint 1)
      (v, Nat.sub v 2))

def lowMod3Loop (N PN : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], num, den => Nat.blt num den
  | [(q, pq)], num, den =>
    match mod3Pair 0 (liftQ N PN q pq) with
    | (fn, fd) => Nat.blt (Nat.mul num fn) (Nat.mul den fd)
  | (q, pq) :: (q2, pq2) :: rest, num, den =>
    cond (Nat.ble (Nat.sub (Nat.mul 2 (Nat.mul q q2)) 1) N)
      (lowMod3Loop N PN ((q2, pq2) :: rest) (Nat.mul num (Nat.succ N)) (Nat.mul den (Nat.sub N 1)))
      (match mod3Pair (Nat.sub (Nat.mul 2 (Nat.mul q q2)) 1) (liftQ N PN q pq) with
       | (fn, fd) => lowMod3Loop N PN ((q2, pq2) :: rest) (Nat.mul num fn) (Nat.mul den fd))

def badSolo (F : List ℕ) (y : ℕ) : Bool :=
  or (Nat.beq (Nat.mod y 3) 0) (or (isBad y) (or (memB y F) (smallComp y)))

def gcd3Pair (F : List ℕ) (Ljoint : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, v =>
    cond (and (not (Nat.beq Ljoint 0)) (Nat.ble Ljoint (Nat.sub v 1)))
      (Nat.succ Ljoint, Nat.sub Ljoint 1)
      (v, Nat.sub v 2)
  | Nat.succ k, v =>
    cond (and (not (Nat.beq Ljoint 0)) (Nat.ble Ljoint (Nat.sub v 1)))
      (Nat.succ Ljoint, Nat.sub Ljoint 1)
      (cond (badSolo F (Nat.sub v 1))
        (gcd3Pair F Ljoint k (Nat.mul 2 v))
        (cond (and (Nat.ble 8 (Nat.sub v 1))
              (and (or (Nat.beq Ljoint 0) (Nat.ble (Nat.mul 2 (Nat.sub v 1)) Ljoint))
                (smallComp (Nat.sub (Nat.mul 2 (Nat.sub v 1)) 1))))
          (Nat.mul 4 v, Nat.sub (Nat.mul 4 (Nat.sub v 1)) 1)
          (v, Nat.sub v 2)))

def lowGcd3Loop (N PN : ℕ) (F : List ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], num, den => Nat.blt num den
  | [(q, pq)], num, den =>
    match gcd3Pair F 0 3 (liftQ N PN q pq) with
    | (fn, fd) => Nat.blt (Nat.mul num fn) (Nat.mul den fd)
  | (q, pq) :: (q2, pq2) :: rest, num, den =>
    cond (Nat.ble (Nat.sub (Nat.mul 2 (Nat.mul q q2)) 1) N)
      (lowGcd3Loop N PN F ((q2, pq2) :: rest) (Nat.mul num (Nat.succ N)) (Nat.mul den (Nat.sub N 1)))
      (match gcd3Pair F (Nat.sub (Nat.mul 2 (Nat.mul q q2)) 1) 3 (liftQ N PN q pq) with
       | (fn, fd) => lowGcd3Loop N PN F ((q2, pq2) :: rest) (Nat.mul num fn) (Nat.mul den fd))

def lowOkFast (OQ : List (ℕ × ℕ)) (S Pi L : ℕ) : Bool :=
  and (Nat.ble 8 L)
    (match mPair L with
    | (mn, md) =>
      Nat.blt
        (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.add (Nat.pow 2 256) 1) 2188) S) mn)
          (Nat.pow (Nat.succ L) (Nat.add (List.length OQ) (ledgerLeftA S))))
        (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 (Nat.pow 2 256)) 2187) Pi) md)
          (Nat.pow (Nat.sub L 1) (Nat.add (List.length OQ) (ledgerLeftA S)))))

def lowOkBoundary (OQ : List (ℕ × ℕ)) (F : List ℕ) (S Pi N PN ng : ℕ) : Bool :=
  and (Nat.ble 8 N)
    (match mPair N with
    | (mn, md) =>
      or
        (Nat.blt
          (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.add (Nat.pow 2 256) 1) 2188) S) mn)
            (Nat.pow (Nat.succ N) (Nat.add (List.length OQ) (ledgerLeftA S))))
          (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 (Nat.pow 2 256)) 2187) Pi) md)
            (Nat.pow (Nat.sub N 1) (Nat.add (List.length OQ) (ledgerLeftA S)))))
        (and (Nat.beq (ledgerLeftA S) 0)
          (or (lowMod3Loop N PN (sortOQ OQ)
                (Nat.mul (Nat.mul (Nat.mul (Nat.add (Nat.pow 2 256) 1) 2188) S) mn)
                (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 (Nat.pow 2 256)) 2187) Pi) md))
            (and (Nat.ble (Nat.mul 2 ng) N)
              (lowGcd3Loop N PN F (sortOQ OQ)
                (Nat.mul (Nat.mul (Nat.mul (Nat.add (Nat.pow 2 256) 1) 2188) S) mn)
                (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 (Nat.pow 2 256)) 2187) Pi) md))))))

def advN (N : ℕ) : ℕ := Nat.sub (Nat.mul 2 N) 1
def advP (PN N' : ℕ) : ℕ := cond (Nat.ble (Nat.mul 2 PN) N') (Nat.mul 2 PN) PN
def advFu (fu N' : ℕ) : ℕ := cond (Nat.ble (Nat.mul 2 N') (Nat.pow 256 fu)) fu (Nat.succ fu)

def eqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: s, b :: t => and (Nat.beq a b) (eqL s t)
  | _, _ => false

def eqP : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], [] => true
  | a :: s, b :: t => and (Nat.beq a.1 b.1) (and (Nat.beq a.2 b.2) (eqP s t))
  | _, _ => false

abbrev Hole := ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)

def isHole : List Hole → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → Bool
  | [], _, _, _, _, _, _, _ => false
  | h :: t, Pi, N, S, PN, fu, F, OQ =>
    or (and (Nat.beq h.1 Pi) (and (Nat.beq h.2.1 N) (and (Nat.beq h.2.2.1 S) (and (Nat.beq h.2.2.2.1 PN)
        (and (Nat.beq h.2.2.2.2.1 fu) (and (eqL h.2.2.2.2.2.1 F) (eqP h.2.2.2.2.2.2 OQ)))))))
      (isHole t Pi N S PN fu F OQ)

def search (holes : List Hole) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _, _ => false
  | Nat.succ f, N, PN, fu, F, OQ, S, Pi, l =>
    or (upOkA Pi S)
      (match ngap Pi S with
      | 0 => false
      | Nat.succ ng0 =>
        cond (Nat.ble (advN N) (Nat.succ ng0))
          (match pow2Of (Nat.succ ng0), fuOf (Nat.succ ng0) with
          | 0, _ => false
          | _, 0 => false
          | Nat.succ pn0, Nat.succ fu0 =>
            or (mustKill (Nat.succ ng0) Pi)
              (or (lowOkBoundary OQ (keepGe (Nat.succ ng0) F) S Pi (Nat.succ ng0) (Nat.succ pn0) (Nat.succ ng0))
                (or (isHole holes Pi (Nat.succ ng0) S (Nat.succ pn0) (Nat.succ fu0) (keepGe (Nat.succ ng0) F) OQ)
                  (search holes f (Nat.succ ng0) (Nat.succ pn0) (Nat.succ fu0) (keepGe (Nat.succ ng0) F) OQ S Pi
                    (genZ (Nat.succ ng0) OQ S 7 1 (Nat.mul 2 (Nat.succ pn0)) [])))))
          (or (lowOkFast OQ S Pi (maxNat N (Nat.succ ng0)))
            (match firstLive fu (Nat.succ ng0) F l with
            | none =>
              match advN N with
              | 0 => false
              | Nat.succ n20 =>
                match advP PN (Nat.succ n20), advFu fu (Nat.succ n20) with
                | 0, _ => false
                | _, 0 => false
                | Nat.succ pn0, Nat.succ fu0 =>
                  or (mustKill (Nat.succ n20) Pi)
                    (or (lowOkBoundary OQ (keepGe (Nat.succ n20) F) S Pi (Nat.succ n20) (Nat.succ pn0) (Nat.succ ng0))
                      (or (isHole holes Pi (Nat.succ n20) S (Nat.succ pn0) (Nat.succ fu0) (keepGe (Nat.succ n20) F) OQ)
                        (search holes f (Nat.succ n20) (Nat.succ pn0) (Nat.succ fu0) (keepGe (Nat.succ n20) F) OQ S Pi
                          (genZ (Nat.succ n20) OQ S 7 1 (Nat.mul 2 (Nat.succ pn0)) []))))
            | some (y, r) =>
              and (search holes f N PN fu F (consO y PN (keepO (Nat.succ y) OQ)) (Nat.mul (Nat.succ y) S) (Nat.mul y Pi)
                    (keepR y (Nat.gcd (Nat.succ y) Pi) (Nat.mul (Nat.succ y) S) r))
                (or (isMust y) (search holes f N PN fu F OQ S Pi r)))))



theorem powMod_zero (v b e : ℕ) : powMod v 0 b e = 1 % v := rfl
theorem powMod_succ_zero (v f b : ℕ) : powMod v (f + 1) b 0 = 1 % v := rfl
theorem powMod_succ_succ (v f b e0 : ℕ) :
    powMod v (f + 1) b (e0 + 1) = (powMod v f b ((e0 + 1) / 256)) ^ 256 * b ^ ((e0 + 1) % 256) % v := rfl
theorem comp_eq (fu v : ℕ) : comp fu v = (Nat.blt 3 v && !(Nat.beq (powMod v fu 3 (v - 1)) 1)) := rfl
theorem memB_cons (v x : ℕ) (t : List ℕ) : memB v (x :: t) = (Nat.beq v x || memB v t) := rfl
theorem stepP_eq (N cw pc pw : ℕ) :
    stepP N cw pc pw = cond (Nat.ble (pw / pc * cw) (2 * N)) (pw / pc) (pw / pc / 2) := rfl
theorem genLeaf_zero (N : ℕ) (acc : List ℕ) : genLeaf N acc 0 = acc := rfl
theorem genLeaf_succ (N : ℕ) (acc : List ℕ) (y : ℕ) : genLeaf N acc (y + 1) =
    cond (Nat.blt N (y + 1) && Nat.blt (y + 1) (2 * N)) (cond (smallComp y) acc (y :: acc)) acc := rfl
theorem gen_nil (N w pw : ℕ) (acc : List ℕ) : gen N [] w pw acc = genLeaf N acc (pw * w) := rfl
theorem gen_cons (N : ℕ) (e : ℕ × ℕ) (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) : gen N (e :: t) w pw acc =
    cond (Nat.ble (e.1 * w) N) (gen N t (e.1 * w) (stepP N (e.1 * w) e.2 pw) (gen N t w pw acc))
      (gen N t w pw acc) := rfl
theorem genZ_zero (N : ℕ) (OQ : List (ℕ × ℕ)) (S w pw : ℕ) (acc : List ℕ) : genZ N OQ S 0 w pw acc = acc := rfl
theorem genZ_succ (N : ℕ) (OQ : List (ℕ × ℕ)) (S k w pw : ℕ) (acc : List ℕ) : genZ N OQ S (k + 1) w pw acc =
    cond (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 7) 0))
      (genZ N OQ S k (3 * w) (stepP N (3 * w) 2 pw) (gen N OQ w pw acc)) acc := rfl
theorem dead_eq (fu ng : ℕ) (F : List ℕ) (v : ℕ) :
    dead fu ng F v = (Nat.blt v ng || (comp fu v || (isBad v || memB v F))) := rfl
theorem firstLive_cons (fu ng : ℕ) (F : List ℕ) (v : ℕ) (r : List ℕ) :
    firstLive fu ng F (v :: r) = cond (dead fu ng F v) (firstLive fu ng F r) (some (v, r)) := rfl
theorem keepO_cons (y1 : ℕ) (e : ℕ × ℕ) (t : List (ℕ × ℕ)) :
    keepO y1 (e :: t) = cond (Nat.beq (y1 % e.1) 0) (keepO y1 t) (e :: keepO y1 t) := rfl
theorem consO_eq (y PN : ℕ) (OQ : List (ℕ × ℕ)) :
    consO y PN OQ = cond (isClosed y) OQ ((y, cond (Nat.ble (2 * PN) y) (2 * PN) PN) :: OQ) := rfl
theorem insOQ_nil (e : ℕ × ℕ) : insOQ e [] = [e] := rfl
theorem insOQ_cons (e a : ℕ × ℕ) (t : List (ℕ × ℕ)) :
    insOQ e (a :: t) = cond (Nat.blt e.1 a.1) (e :: a :: t) (a :: insOQ e t) := rfl
theorem sortOQ_nil : sortOQ [] = [] := rfl
theorem sortOQ_cons (e : ℕ × ℕ) (t : List (ℕ × ℕ)) : sortOQ (e :: t) = insOQ e (sortOQ t) := rfl
theorem keepR_cons (y D S2 v : ℕ) (t : List ℕ) : keepR y D S2 (v :: t) =
    cond (!(Nat.beq v y) && (Nat.beq (Nat.gcd (v + 1) D) 1 && !(Nat.beq ((v + 1) * S2 % 3 ^ 7) 0)))
      (v :: keepR y D S2 t) (keepR y D S2 t) := rfl
theorem keepGe_cons (N x : ℕ) (t : List ℕ) :
    keepGe N (x :: t) = cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t) := rfl
theorem upOkA_eq (Pi S : ℕ) : upOkA Pi S = Nat.ble (4374 * Pi) (2188 * S) := rfl
theorem ledgerGo_succ (S k r : ℕ) : ledgerGo S (k + 1) r =
    cond (Nat.beq (3 ^ (r + 1) * S % 3 ^ 7) 0) r (ledgerGo S k (r + 1)) := rfl
theorem ngap_eq (Pi S : ℕ) : ngap Pi S = minNat (2188 * S / (4374 * Pi - 2188 * S) + 1) NGAP_CAP := rfl
theorem advN_eq (N : ℕ) : advN N = 2 * N - 1 := rfl
theorem advP_eq (PN N' : ℕ) : advP PN N' = cond (Nat.ble (2 * PN) N') (2 * PN) PN := rfl
theorem advFu_eq (fu N' : ℕ) : advFu fu N' = cond (Nat.ble (2 * N') (256 ^ fu)) fu (fu + 1) := rfl
theorem liftQ_eq (N PN q pq : ℕ) :
    liftQ N PN q pq = cond (Nat.blt N (2 * q)) (2 * q) (liftQAux N (PN / pq * q)) := rfl
theorem liftQAux_eq (N v1 : ℕ) : liftQAux N v1 = cond (Nat.blt N v1) v1 (2 * v1) := rfl
theorem mod3Pair_eq (Ljoint v : ℕ) : mod3Pair Ljoint v =
    cond (Nat.beq ((v - 1) % 3) 0)
      (cond (!(Nat.beq Ljoint 0) && Nat.ble Ljoint (2 * v - 1)) (Ljoint + 1, Ljoint - 1) (2 * v, 2 * v - 2))
      (cond (!(Nat.beq Ljoint 0) && Nat.ble Ljoint (v - 1)) (Ljoint + 1, Ljoint - 1) (v, v - 2)) := rfl
theorem gcd3Pair_zero (F : List ℕ) (Ljoint v : ℕ) : gcd3Pair F Ljoint 0 v =
    cond (!(Nat.beq Ljoint 0) && Nat.ble Ljoint (v - 1)) (Ljoint + 1, Ljoint - 1) (v, v - 2) := rfl
theorem gcd3Pair_succ (F : List ℕ) (Ljoint k v : ℕ) : gcd3Pair F Ljoint (k + 1) v =
    cond (!(Nat.beq Ljoint 0) && Nat.ble Ljoint (v - 1))
      (Ljoint + 1, Ljoint - 1)
      (cond (badSolo F (v - 1))
        (gcd3Pair F Ljoint k (2 * v))
        (cond (Nat.ble 8 (v - 1) && ((Nat.beq Ljoint 0 || Nat.ble (2 * (v - 1)) Ljoint) && smallComp (2 * (v - 1) - 1)))
          (4 * v, 4 * (v - 1) - 1) (v, v - 2))) := rfl
theorem lowOkFast_eq (OQ : List (ℕ × ℕ)) (S Pi L : ℕ) : lowOkFast OQ S Pi L =
    (Nat.ble 8 L &&
      Nat.blt ((2 ^ 256 + 1) * 2188 * S * (mPair L).1 * (L + 1) ^ (OQ.length + ledgerLeftA S))
        (2 * 2 ^ 256 * 2187 * Pi * (mPair L).2 * (L - 1) ^ (OQ.length + ledgerLeftA S))) := by
  unfold lowOkFast; rcases mPair L with ⟨mn, md⟩; rfl
theorem lowOkBoundary_eq (OQ : List (ℕ × ℕ)) (F : List ℕ) (S Pi N PN ng : ℕ) :
    lowOkBoundary OQ F S Pi N PN ng =
    (Nat.ble 8 N &&
      (Nat.blt ((2 ^ 256 + 1) * 2188 * S * (mPair N).1 * (N + 1) ^ (OQ.length + ledgerLeftA S))
          (2 * 2 ^ 256 * 2187 * Pi * (mPair N).2 * (N - 1) ^ (OQ.length + ledgerLeftA S)) ||
        (Nat.beq (ledgerLeftA S) 0 &&
          (lowMod3Loop N PN (sortOQ OQ) ((2 ^ 256 + 1) * 2188 * S * (mPair N).1)
              (2 * 2 ^ 256 * 2187 * Pi * (mPair N).2) ||
            (Nat.ble (2 * ng) N &&
              lowGcd3Loop N PN F (sortOQ OQ) ((2 ^ 256 + 1) * 2188 * S * (mPair N).1)
                (2 * 2 ^ 256 * 2187 * Pi * (mPair N).2)))))) := by
  unfold lowOkBoundary; rcases mPair N with ⟨mn, md⟩; rfl

theorem beq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  constructor
  · intro h he; rw [he, Nat.beq_refl] at h; exact absurd h (by simp)
  · intro h
    cases hb : Nat.beq a b
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem ble_false {a b : ℕ} : Nat.ble a b = false ↔ b < a := by
  constructor
  · intro h; by_contra hlt; rw [Nat.ble_eq_true_of_le (not_lt.mp hlt)] at h; exact absurd h (by simp)
  · intro h
    cases hb : Nat.ble a b
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true hb) (not_le.mpr h)

theorem blt_false {a b : ℕ} : Nat.blt a b = false ↔ b ≤ a := by
  constructor
  · intro h; by_contra hlt
    have h2 : Nat.blt a b = true := by rw [Nat.blt_eq]; exact not_le.mp hlt
    rw [h2] at h; exact absurd h (by simp)
  · intro h
    cases hb : Nat.blt a b
    · rfl
    · rw [Nat.blt_eq] at hb; exact absurd hb (not_lt.mpr h)

theorem minNat_eq (a b : ℕ) : minNat a b = min a b := by
  unfold minNat
  cases hb : Nat.ble a b
  · rw [cond_false]; have := ble_false.mp hb; omega
  · rw [cond_true]; have := Nat.le_of_ble_eq_true hb; omega

theorem maxNat_eq (a b : ℕ) : maxNat a b = max a b := by
  unfold maxNat
  cases hb : Nat.ble a b
  · rw [cond_false]; have := ble_false.mp hb; omega
  · rw [cond_true]; have := Nat.le_of_ble_eq_true hb; omega



def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => !(isClosed c) && X.all (fun x => (x + 1) % c != 0))

structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  hz : 3 ∉ P
  hbad : ∀ p ∈ P, isBad p = false
  hmust : ∀ y, isMust y = true → y ∈ P
  hmust_kill : ∀ (N Pi : ℕ) (X : List ℕ), Pi = X.prod → (∀ p ∈ P, p < N → p ∈ X) → mustKill N Pi = true → False
  E : (2 ^ m + 1) * 2188 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc547 : ∀ p ∈ P, ¬ 547 ∣ p + 1
  led : ¬ 3 ^ 7 ∣ ∏ p ∈ P, (p + 1)
  hm : 256 ≤ m

structure Base (P : Finset ℕ) (X : List ℕ) (N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) : Prop where
  xP : ∀ x ∈ X, x ∈ P
  nd : X.Nodup
  hS : S = succProd X
  hPi : Pi = X.prod
  oq : ∀ e ∈ OQ, e.1 ∈ X ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2
  oq_nd : (OQ.map Prod.fst).Nodup
  op : ∀ c ∈ opens X, ∃ e ∈ OQ, e.1 = c
  fX : ∀ x ∈ F, x ∈ X
  pn : ∃ k, PN = 2 ^ k
  pn1 : PN ≤ N
  pn2 : N < 2 * PN
  hfu : 2 * N ≤ 256 ^ fu

structure Inv (P : Finset ℕ) (X : List ℕ) (N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) : Prop where
  base : Base P X N PN fu F OQ S Pi
  cl : ∀ p ∈ P, p < N → p ∈ X
  fge : ∀ x ∈ X, N ≤ x → x ∈ F

structure Win (P : Finset ℕ) (X : List ℕ) (N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ)
    (l : List ℕ) : Prop where
  base : Base P X N PN fu F OQ S Pi
  cov : ∀ p ∈ P, p + 1 < 2 * N → p ∈ X ∨ p ∈ l
  xb : ∀ x ∈ X, x ∈ F ∨ x + 1 < 2 * N
  lX : ∀ v ∈ l, v ∈ X → v ∈ F
  lb : ∀ v ∈ l, N ≤ v ∧ v + 1 < 2 * N



theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by rw [pow_zero] at h; omega
    rw [he, pow_zero, powMod_zero]
  | f + 1, b, 0, _ => by rw [powMod_succ_zero, pow_zero]
  | f + 1, b, e0 + 1, h => by
    have hlt : (e0 + 1) / 256 < 256 ^ f := by rw [pow_succ] at h; omega
    rw [powMod_succ_succ, powMod_eq v f b ((e0 + 1) / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod (e0 + 1) 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem prim105_coprime {p : ℕ} (hp : p.Prime) (h7 : 7 < p) : Nat.gcd p 105 = 1 := by
  have hP : (105 : ℕ) = ([3, 5, 7] : List ℕ).prod := by decide
  have hsm : ∀ a ∈ ([3, 5, 7] : List ℕ), 0 < a ∧ a ≤ 7 := by decide
  refine (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd => ?_
  rw [hP] at hd
  obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hp)).mp hd
  have h1 := Nat.le_of_dvd (hsm a ha).1 hpa
  have h2 := (hsm a ha).2
  omega

theorem prim47_coprime {p : ℕ} (hp : p.Prime) (h47 : 47 < p) : Nat.gcd p P47 = 1 := by
  have hP : P47 = ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ).prod := by decide
  have hsm : ∀ a ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ), 0 < a ∧ a ≤ 47 := by decide
  refine (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd => ?_
  rw [hP] at hd
  obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hp)).mp hd
  have h1 := Nat.le_of_dvd (hsm a ha).1 hpa
  have h2 := (hsm a ha).2
  omega

theorem prim97_coprime {p : ℕ} (hp : p.Prime) (h97 : 97 < p) : Nat.gcd p P97 = 1 := by
  have hP : P97 = ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] : List ℕ).prod := by decide
  have hsm : ∀ a ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] : List ℕ), 0 < a ∧ a ≤ 97 := by decide
  refine (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd => ?_
  rw [hP] at hd
  obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hp)).mp hd
  have h1 := Nat.le_of_dvd (hsm a ha).1 hpa
  have h2 := (hsm a ha).2
  omega

theorem not_smallComp {p : ℕ} (hp : p.Prime) : smallComp p = false := by
  unfold smallComp
  cases h97 : Nat.blt 97 p
  · rw [cond_false]
    cases h47 : Nat.blt 47 p
    · rw [cond_false]
      cases h7 : Nat.blt 7 p
      · rfl
      · rw [cond_true, prim105_coprime hp (Nat.blt_eq.mp h7)]; rfl
    · rw [cond_true, prim47_coprime hp (Nat.blt_eq.mp h47)]; rfl
  · rw [cond_true, prim97_coprime hp (Nat.blt_eq.mp h97)]; rfl

theorem not_comp {p fu : ℕ} (hp : p.Prime) (hfu : p - 1 < 256 ^ fu) : comp fu p = false := by
  rw [comp_eq, Bool.and_eq_false_iff]
  by_cases h3 : 3 < p
  · right
    have hcop : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at h
    have h1 : 3 ^ (p - 1) % p = 1 := by
      have h2 : 3 ^ (p - 1) % p = 1 % p := h
      rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at h2
      exact h2
    rw [powMod_eq p fu 3 (p - 1) hfu, h1]
    rfl
  · left; rw [blt_false]; omega

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    rw [memB_cons, Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem firstLive_none (fu ng : ℕ) (F : List ℕ) :
    ∀ l : List ℕ, firstLive fu ng F l = none → ∀ v ∈ l, dead fu ng F v = true
  | [], _, v, hv => absurd hv List.not_mem_nil
  | u :: r, h, v, hv => by
    rw [firstLive_cons] at h
    cases hd : dead fu ng F u
    · rw [hd, cond_false] at h; exact absurd h (by simp)
    · rw [hd, cond_true] at h
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hd
      · exact firstLive_none fu ng F r h v hv

theorem firstLive_some (fu ng : ℕ) (F : List ℕ) : ∀ (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive fu ng F l = some (y, r) →
    ∃ pre : List ℕ, l = pre ++ y :: r ∧ (∀ v ∈ pre, dead fu ng F v = true) ∧ dead fu ng F y = false
  | [], y, r, h => by
    have h0 : firstLive fu ng F [] = none := rfl
    rw [h0] at h; exact absurd h (by simp)
  | u :: t, y, r, h => by
    rw [firstLive_cons] at h
    cases hd : dead fu ng F u
    · rw [hd, cond_false, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], rfl, fun v hv => absurd hv List.not_mem_nil, hd⟩
    · rw [hd, cond_true] at h
      obtain ⟨pre, hl, hpre, hy⟩ := firstLive_some fu ng F t y r h
      refine ⟨u :: pre, by rw [hl]; rfl, fun v hv => ?_, hy⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hd
      · exact hpre v hv

theorem mem_keepO (y1 : ℕ) : ∀ (t : List (ℕ × ℕ)) (e : ℕ × ℕ), e ∈ keepO y1 t ↔ e ∈ t ∧ ¬ e.1 ∣ y1
  | [], e => by
    have h0 : keepO y1 [] = [] := rfl
    rw [h0]; simp
  | a :: t, e => by
    rw [keepO_cons]
    cases hd : Nat.beq (y1 % a.1) 0
    · have hna : ¬ a.1 ∣ y1 := fun hdv => beq_false_iff.mp hd (Nat.mod_eq_zero_of_dvd hdv)
      rw [cond_false, List.mem_cons, List.mem_cons, mem_keepO y1 t e]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, hna⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩
    · have ha : a.1 ∣ y1 := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hd)
      rw [cond_true, List.mem_cons, mem_keepO y1 t e]
      constructor
      · rintro ⟨h, h2⟩; exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd ha h2
        · exact ⟨h, h2⟩

theorem nodup_keepO (y1 : ℕ) : ∀ {t : List (ℕ × ℕ)},
    (t.map Prod.fst).Nodup → ((keepO y1 t).map Prod.fst).Nodup
  | [], _ => List.nodup_nil
  | a :: t, h => by
    rw [List.map_cons, List.nodup_cons] at h
    rw [keepO_cons]
    cases Nat.beq (y1 % a.1) 0
    · rw [cond_false, List.map_cons, List.nodup_cons]
      refine ⟨fun hm => h.1 ?_, nodup_keepO y1 h.2⟩
      obtain ⟨e, he, hea⟩ := List.mem_map.mp hm
      exact List.mem_map.mpr ⟨e, ((mem_keepO y1 t e).mp he).1, hea⟩
    · rw [cond_true]; exact nodup_keepO y1 h.2

theorem mem_insOQ (e : ℕ × ℕ) : ∀ (t : List (ℕ × ℕ)) (x : ℕ × ℕ), x ∈ insOQ e t ↔ x = e ∨ x ∈ t
  | [], x => by simp [insOQ_nil]
  | a :: t, x => by
    rw [insOQ_cons]
    cases Nat.blt e.1 a.1
    · rw [cond_false, List.mem_cons, List.mem_cons, mem_insOQ e t x]; tauto
    · rw [cond_true, List.mem_cons, List.mem_cons]

theorem pairwise_insOQ {e : ℕ × ℕ} : ∀ {t : List (ℕ × ℕ)},
    t.Pairwise (fun a b => a.1 < b.1) → (∀ a ∈ t, e.1 ≠ a.1) →
    (insOQ e t).Pairwise (fun a b => a.1 < b.1)
  | [], _, _ => List.pairwise_singleton _ _
  | a :: t, h, hne => by
    rw [List.pairwise_cons] at h
    rw [insOQ_cons]
    cases hb : Nat.blt e.1 a.1
    · have hle : a.1 ≤ e.1 := blt_false.mp hb
      have hlt : a.1 < e.1 := lt_of_le_of_ne hle (Ne.symm (hne a List.mem_cons_self))
      rw [cond_false, List.pairwise_cons]
      refine ⟨fun b hb' => ?_, pairwise_insOQ h.2 (fun b hb' => hne b (List.mem_cons_of_mem _ hb'))⟩
      rcases (mem_insOQ e t b).mp hb' with rfl | hb'
      · exact hlt
      · exact h.1 b hb'
    · have hlt : e.1 < a.1 := Nat.blt_eq.mp hb
      rw [cond_true, List.pairwise_cons]
      refine ⟨fun b hb' => ?_, List.pairwise_cons.mpr h⟩
      rcases List.mem_cons.mp hb' with rfl | hb'
      · exact hlt
      · exact lt_trans hlt (h.1 b hb')

theorem mem_sortOQ : ∀ (t : List (ℕ × ℕ)) (x : ℕ × ℕ), x ∈ sortOQ t ↔ x ∈ t
  | [], x => by simp [sortOQ_nil]
  | a :: t, x => by rw [sortOQ_cons, mem_insOQ, mem_sortOQ t x, List.mem_cons]

theorem pairwise_sortOQ : ∀ (t : List (ℕ × ℕ)),
    (t.map Prod.fst).Nodup → (sortOQ t).Pairwise (fun a b => a.1 < b.1)
  | [], _ => List.Pairwise.nil
  | a :: t, h => by
    rw [List.map_cons, List.nodup_cons] at h
    rw [sortOQ_cons]
    refine pairwise_insOQ (pairwise_sortOQ t h.2) fun b hb heq => ?_
    exact h.1 (List.mem_map.mpr ⟨b, (mem_sortOQ t b).mp hb, heq.symm⟩)

theorem mem_keepR (y D S2 : ℕ) : ∀ (t : List ℕ) (v : ℕ), v ∈ keepR y D S2 t ↔
    v ∈ t ∧ v ≠ y ∧ Nat.gcd (v + 1) D = 1 ∧ ¬ 3 ^ 7 ∣ (v + 1) * S2
  | [], v => by
    have h0 : keepR y D S2 [] = [] := rfl
    rw [h0]; simp
  | a :: t, v => by
    rw [keepR_cons]
    cases hd : (!(Nat.beq a y) && (Nat.beq (Nat.gcd (a + 1) D) 1 && !(Nat.beq ((a + 1) * S2 % 3 ^ 7) 0)))
    · have hna : ¬ (a ≠ y ∧ Nat.gcd (a + 1) D = 1 ∧ ¬ 3 ^ 7 ∣ (a + 1) * S2) := by
        rintro ⟨h1, h2, h3⟩
        have hb : (!(Nat.beq a y) && (Nat.beq (Nat.gcd (a + 1) D) 1 &&
            !(Nat.beq ((a + 1) * S2 % 3 ^ 7) 0))) = true := by
          rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', beq_false_iff, beq_false_iff]
          exact ⟨h1, by rw [h2]; rfl, fun h0 => h3 (Nat.dvd_of_mod_eq_zero h0)⟩
        rw [hb] at hd; exact absurd hd (by simp)
      rw [cond_false, List.mem_cons, mem_keepR y D S2 t v]
      constructor
      · rintro ⟨h, h2⟩; exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd h2 hna
        · exact ⟨h, h2⟩
    · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', beq_false_iff, beq_false_iff] at hd
      have ha : a ≠ y ∧ Nat.gcd (a + 1) D = 1 ∧ ¬ 3 ^ 7 ∣ (a + 1) * S2 :=
        ⟨hd.1, Nat.eq_of_beq_eq_true hd.2.1, fun h0 => hd.2.2 (Nat.mod_eq_zero_of_dvd h0)⟩
      rw [cond_true, List.mem_cons, List.mem_cons, mem_keepR y D S2 t v]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩

theorem mem_keepGe (N : ℕ) : ∀ (t : List ℕ) (x : ℕ), x ∈ keepGe N t ↔ x ∈ t ∧ N ≤ x
  | [], x => by
    have h0 : keepGe N [] = [] := rfl
    rw [h0]; simp
  | a :: t, x => by
    rw [keepGe_cons]
    cases hd : Nat.ble N a
    · have hna : ¬ N ≤ a := not_le.mpr (ble_false.mp hd)
      rw [cond_false, List.mem_cons, mem_keepGe N t x]
      constructor
      · rintro ⟨h, h2⟩; exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd h2 hna
        · exact ⟨h, h2⟩
    · have ha : N ≤ a := Nat.le_of_ble_eq_true hd
      rw [cond_true, List.mem_cons, List.mem_cons, mem_keepGe N t x]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩

theorem eqL_eq : ∀ (s t : List ℕ), eqL s t = true → s = t
  | [], [], _ => rfl
  | [], b :: t, h => by have h0 : eqL [] (b :: t) = false := rfl; rw [h0] at h; exact absurd h (by simp)
  | a :: s, [], h => by have h0 : eqL (a :: s) [] = false := rfl; rw [h0] at h; exact absurd h (by simp)
  | a :: s, b :: t, h => by
    have h0 : eqL (a :: s) (b :: t) = (Nat.beq a b && eqL s t) := rfl
    rw [h0, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, eqL_eq s t h.2]

theorem eqP_eq : ∀ (s t : List (ℕ × ℕ)), eqP s t = true → s = t
  | [], [], _ => rfl
  | [], b :: t, h => by have h0 : eqP [] (b :: t) = false := rfl; rw [h0] at h; exact absurd h (by simp)
  | a :: s, [], h => by have h0 : eqP (a :: s) [] = false := rfl; rw [h0] at h; exact absurd h (by simp)
  | (a1, a2) :: s, (b1, b2) :: t, h => by
    have h0 : eqP ((a1, a2) :: s) ((b1, b2) :: t) = (Nat.beq a1 b1 && (Nat.beq a2 b2 && eqP s t)) := rfl
    rw [h0, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2.1, eqP_eq s t h.2.2]

theorem isHole_mem : ∀ (hs : List Hole) (Pi N S PN fu : ℕ) (F : List ℕ)
    (OQ : List (ℕ × ℕ)), isHole hs Pi N S PN fu F OQ = true → (Pi, N, S, PN, fu, F, OQ) ∈ hs
  | [], Pi, N, S, PN, fu, F, OQ, h => by
    have h0 : isHole [] Pi N S PN fu F OQ = false := rfl
    rw [h0] at h; exact absurd h (by simp)
  | (a1, a2, a3, a4, a5, a6, a7) :: t, Pi, N, S, PN, fu, F, OQ, h => by
    have h0 : isHole ((a1, a2, a3, a4, a5, a6, a7) :: t) Pi N S PN fu F OQ =
        ((Nat.beq a1 Pi && (Nat.beq a2 N && (Nat.beq a3 S && (Nat.beq a4 PN && (Nat.beq a5 fu &&
          (eqL a6 F && eqP a7 OQ)))))) || isHole t Pi N S PN fu F OQ) := rfl
    rw [h0, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
        Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5, eqL_eq _ _ h6, eqP_eq _ _ h7]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (isHole_mem t _ _ _ _ _ _ _ h)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]; exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢; exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem isClosed_false {c : ℕ} : isClosed c = false ↔ c ≠ 547 := by
  unfold isClosed; exact beq_false_iff

theorem mem_opens_iff {X : List ℕ} {c : ℕ} :
    c ∈ opens X ↔ c ∈ X ∧ isClosed c = false ∧ ∀ x ∈ X, ¬ c ∣ x + 1 := by
  unfold opens
  rw [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx hd => ?_⟩
    have h4 := h3 x hx; rw [bne_iff_ne] at h4
    exact h4 (Nat.mod_eq_zero_of_dvd hd)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx => ?_⟩
    rw [bne_iff_ne]; exact fun h0 => h3 x hx (Nat.dvd_of_mod_eq_zero h0)

theorem succProd_cons (y : ℕ) (X : List ℕ) : succProd (y :: X) = (y + 1) * succProd X := by
  unfold succProd; rw [List.map_cons, List.prod_cons]

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 7 ∣ 3 ^ a * s) :
    3 ^ 7 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

theorem ledgerGo_spec (S : ℕ) : ∀ (k r c : ℕ), ¬ 3 ^ 7 ∣ 3 ^ c * S → c ≤ r + k → c ≤ ledgerGo S k r
  | 0, r, c, _, hc => by have h0 : ledgerGo S 0 r = r := rfl; rw [h0]; omega
  | k + 1, r, c, h, hc => by
    rw [ledgerGo_succ]
    cases hb : Nat.beq (3 ^ (r + 1) * S % 3 ^ 7) 0
    · rw [cond_false]; exact ledgerGo_spec S k (r + 1) c h (by omega)
    · rw [cond_true]; by_contra hlt
      exact h (pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)))

theorem ledger_spec {S c : ℕ} (h : ¬ 3 ^ 7 ∣ 3 ^ c * S) : c ≤ ledgerLeftA S := by
  refine ledgerGo_spec S 6 0 c h ?_
  by_contra hlt
  exact h (Dvd.dvd.mul_right (pow_dvd_pow 3 (by omega)) S)



theorem pow_unique {N w a i : ℕ} (h1 : N < 2 ^ a * w) (h2 : 2 ^ a * w ≤ 2 * N)
    (h3 : N < 2 ^ i * w) (h4 : 2 ^ i * w < 2 * N) : 2 ^ a * w = 2 ^ i * w := by
  rcases Nat.lt_trichotomy a i with h | h | h
  · have h5 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt h))
    have e : 2 ^ (a + 1) * w = 2 * (2 ^ a * w) := by rw [pow_succ]; ring
    rw [Nat.succ_eq_add_one, e] at h5; omega
  · rw [h]
  · have h5 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt h))
    have e : 2 ^ (i + 1) * w = 2 * (2 ^ i * w) := by rw [pow_succ]; ring
    rw [Nat.succ_eq_add_one, e] at h5; omega

theorem stepP_inv {N c pc w pw k : ℕ} (hpw : ∃ a, pw = 2 ^ a) (h1 : N < pw * w) (h2 : pw * w ≤ 2 * N)
    (hk : pc = 2 ^ k) (hk1 : pc ≤ c) (hk2 : c < 2 * pc) (hcw : c * w ≤ N) :
    (∃ a', stepP N (c * w) pc pw = 2 ^ a') ∧ N < stepP N (c * w) pc pw * (c * w) ∧
      stepP N (c * w) pc pw * (c * w) ≤ 2 * N := by
  obtain ⟨a, rfl⟩ := hpw; subst hk
  have hka : k < a := by
    by_contra hge
    have h3 : 2 ^ a ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
    have h4 : 2 ^ a * w ≤ c * w := Nat.mul_le_mul_right w (h3.trans hk1)
    omega
  obtain ⟨b, rfl⟩ : ∃ b, a = k + (b + 1) := ⟨a - k - 1, by omega⟩
  have hdiv : 2 ^ (k + (b + 1)) / 2 ^ k = 2 ^ (b + 1) := by
    rw [pow_add]; exact Nat.mul_div_cancel_left _ (by positivity)
  have hlow : 2 ^ (k + (b + 1)) * w ≤ 2 ^ (b + 1) * (c * w) := by
    have e : 2 ^ (k + (b + 1)) * w = 2 ^ (b + 1) * (2 ^ k * w) := by rw [pow_add]; ring
    rw [e]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w hk1)
  rw [stepP_eq, hdiv]
  cases hg : Nat.ble (2 ^ (b + 1) * (c * w)) (2 * N)
  · have hgt : 2 * N < 2 ^ (b + 1) * (c * w) := ble_false.mp hg
    have hhalf : 2 ^ (b + 1) / 2 = 2 ^ b := by rw [pow_succ]; exact Nat.mul_div_cancel _ (by norm_num)
    rw [cond_false, hhalf]
    refine ⟨⟨b, rfl⟩, ?_, ?_⟩
    · have e : 2 ^ (b + 1) * (c * w) = 2 * (2 ^ b * (c * w)) := by rw [pow_succ]; ring
      rw [e] at hgt; omega
    · have h5 : 2 ^ b * (c * w) ≤ 2 ^ b * (2 * 2 ^ k * w) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w (Nat.le_of_lt hk2))
      have e : 2 ^ b * (2 * 2 ^ k * w) = 2 ^ (k + (b + 1)) * w := by rw [pow_add, pow_succ]; ring
      rw [e] at h5; exact h5.trans h2
  · rw [cond_true]
    exact ⟨⟨b + 1, rfl⟩, lt_of_lt_of_le h1 hlow, Nat.le_of_ble_eq_true hg⟩

theorem acc_sub_genLeaf (N : ℕ) (acc : List ℕ) (v : ℕ) : ∀ m : ℕ, v ∈ acc → v ∈ genLeaf N acc m
  | 0, h => h
  | y + 1, h => by
    rw [genLeaf_succ]
    cases (Nat.blt N (y + 1) && Nat.blt (y + 1) (2 * N))
    · rw [cond_false]; exact h
    · rw [cond_true]
      cases smallComp y
      · rw [cond_false]; exact List.mem_cons_of_mem _ h
      · rw [cond_true]; exact h

theorem genLeaf_bounds (N : ℕ) (acc : List ℕ) (v : ℕ) : ∀ m : ℕ,
    v ∈ genLeaf N acc m → v ∈ acc ∨ (N ≤ v ∧ v + 1 < 2 * N)
  | 0, h => Or.inl h
  | y + 1, h => by
    rw [genLeaf_succ] at h
    cases hb : (Nat.blt N (y + 1) && Nat.blt (y + 1) (2 * N))
    · rw [hb, cond_false] at h; exact Or.inl h
    · rw [hb, cond_true] at h
      rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at hb
      cases hs : smallComp y
      · rw [hs, cond_false] at h
        rcases List.mem_cons.mp h with rfl | h
        · right; omega
        · exact Or.inl h
      · rw [hs, cond_true] at h; exact Or.inl h

theorem acc_sub_gen (N : ℕ) : ∀ (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ acc → v ∈ gen N t w pw acc
  | [], w, pw, acc, v, h => by rw [gen_nil]; exact acc_sub_genLeaf N acc v (pw * w) h
  | e :: t, w, pw, acc, v, h => by
    rw [gen_cons]
    cases Nat.ble (e.1 * w) N
    · rw [cond_false]; exact acc_sub_gen N t w pw acc v h
    · rw [cond_true]; exact acc_sub_gen N t _ _ _ v (acc_sub_gen N t w pw acc v h)

theorem gen_bounds (N : ℕ) : ∀ (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ gen N t w pw acc → v ∈ acc ∨ (N ≤ v ∧ v + 1 < 2 * N)
  | [], w, pw, acc, v, h => by rw [gen_nil] at h; exact genLeaf_bounds N acc v (pw * w) h
  | e :: t, w, pw, acc, v, h => by
    rw [gen_cons] at h
    cases hb : Nat.ble (e.1 * w) N
    · rw [hb, cond_false] at h; exact gen_bounds N t w pw acc v h
    · rw [hb, cond_true] at h
      rcases gen_bounds N t _ _ _ v h with h | h
      · exact gen_bounds N t w pw acc v h
      · exact Or.inr h

theorem mem_gen (N : ℕ) : ∀ (t : List (ℕ × ℕ)),
    (∀ e ∈ t, e.1.Prime ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2) →
    ∀ (w pw : ℕ) (acc : List ℕ), (∃ a, pw = 2 ^ a) → N < pw * w → pw * w ≤ 2 * N →
    ∀ d : ℕ, d ∣ (t.map Prod.fst).prod → d * w ≤ N →
    ∀ (T i : ℕ), T = 2 ^ i * (d * w) → N < T → T < 2 * N → (T - 1).Prime → T - 1 ∈ gen N t w pw acc
  | [], _, w, pw, acc, ⟨a, ha⟩, h1, h2, d, hd, _, T, i, hT, hNT, hT2, hTp => by
    rw [List.map_nil, List.prod_nil, Nat.dvd_one] at hd; subst hd; rw [one_mul] at hT
    have hEq : pw * w = T := by
      rw [ha, hT]; rw [ha] at h1 h2; rw [hT] at hNT hT2; exact pow_unique h1 h2 hNT hT2
    obtain ⟨y, rfl⟩ : ∃ y, T = y + 1 := ⟨T - 1, by omega⟩
    have hg : (Nat.blt N (y + 1) && Nat.blt (y + 1) (2 * N)) = true := by
      rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq]; exact ⟨hNT, hT2⟩
    rw [Nat.add_sub_cancel] at hTp ⊢
    rw [gen_nil, hEq, genLeaf_succ, hg, cond_true, not_smallComp hTp, cond_false]
    exact List.mem_cons_self
  | e :: t, hl, w, pw, acc, hpw, h1, h2, d, hd, hle, T, i, hT, hNT, hT2, hTp => by
    have he := hl e List.mem_cons_self
    have ht : ∀ x ∈ t, x.1.Prime ∧ ∃ k, x.2 = 2 ^ k ∧ x.2 ≤ x.1 ∧ x.1 < 2 * x.2 :=
      fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.map_cons, List.prod_cons] at hd; rw [gen_cons]
    by_cases hcd : e.1 ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd' : d' ∣ (t.map Prod.fst).prod := Nat.dvd_of_mul_dvd_mul_left he.1.pos hd
      have hd'0 : 0 < d' := by
        rcases Nat.eq_zero_or_pos d' with h0 | h0
        · rw [h0, mul_zero, zero_mul, mul_zero] at hT; omega
        · exact h0
      have hcw : e.1 * w ≤ N := (Nat.mul_le_mul_right w (Nat.le_mul_of_pos_right e.1 hd'0)).trans hle
      have hg : Nat.ble (e.1 * w) N = true := Nat.ble_eq_true_of_le hcw
      obtain ⟨k, hk, hk1, hk2⟩ := he.2
      obtain ⟨hpw', h1', h2'⟩ := stepP_inv hpw h1 h2 hk hk1 hk2 hcw
      rw [hg, cond_true]
      refine mem_gen N t ht (e.1 * w) (stepP N (e.1 * w) e.2 pw) _ hpw' h1' h2' d' hd' ?_ T i ?_ hNT hT2 hTp
      · have e2 : d' * (e.1 * w) = e.1 * d' * w := by ring
        rw [e2]; exact hle
      · rw [hT]; ring
    · have hcop : Nat.Coprime d e.1 := ((Nat.Prime.coprime_iff_not_dvd he.1).mpr hcd).symm
      rw [mul_comm] at hd
      have hd' : d ∣ (t.map Prod.fst).prod := Nat.Coprime.dvd_of_dvd_mul_right hcop hd
      have ih := mem_gen N t ht w pw acc hpw h1 h2 d hd' hle T i hT hNT hT2 hTp
      cases hg : Nat.ble (e.1 * w) N
      · rw [cond_false]; exact ih
      · rw [cond_true]; exact acc_sub_gen N t _ _ _ _ ih

theorem acc_sub_genZ (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ∀ (k w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ acc → v ∈ genZ N OQ S k w pw acc
  | 0, _, _, _, _, h => h
  | k + 1, w, pw, acc, v, h => by
    rw [genZ_succ]
    cases (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 7) 0))
    · rw [cond_false]; exact h
    · rw [cond_true]; exact acc_sub_genZ N OQ S k _ _ _ v (acc_sub_gen N OQ w pw acc v h)

theorem genZ_bounds (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ∀ (k w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ genZ N OQ S k w pw acc → v ∈ acc ∨ (N ≤ v ∧ v + 1 < 2 * N)
  | 0, _, _, _, _, h => Or.inl h
  | k + 1, w, pw, acc, v, h => by
    rw [genZ_succ] at h
    cases hb : (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 7) 0))
    · rw [hb, cond_false] at h; exact Or.inl h
    · rw [hb, cond_true] at h
      rcases genZ_bounds N OQ S k _ _ _ v h with h | h
      · exact gen_bounds N OQ w pw acc v h
      · exact Or.inr h

theorem mem_genZ (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ)
    (hOQ : ∀ e ∈ OQ, e.1.Prime ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2) :
    ∀ (k w pw : ℕ) (acc : List ℕ), (∃ a, pw = 2 ^ a) → N < pw * w → pw * w ≤ 2 * N →
    ∀ (j d : ℕ), j < k → d ∣ (OQ.map Prod.fst).prod → 3 ^ j * w * d ≤ N →
    ¬ 3 ^ 7 ∣ 3 ^ j * w * S →
    ∀ (T i : ℕ), T = 2 ^ i * (3 ^ j * w * d) → N < T → T < 2 * N → (T - 1).Prime →
      T - 1 ∈ genZ N OQ S k w pw acc
  | 0, _, _, _, _, _, _, _, _, hj, _, _, _, _, _, _, _, _, _ => absurd hj (Nat.not_lt_zero _)
  | k + 1, w, pw, acc, hpw, h1, h2, j, d, hj, hd, hle, hled, T, i, hT, hNT, hT2, hTp => by
    have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · rw [h0, mul_zero, mul_zero] at hT; omega
      · exact h0
    have hw0 : 0 < w := by
      rcases Nat.eq_zero_or_pos w with h0 | h0
      · rw [h0, mul_zero, zero_mul, mul_zero] at hT; omega
      · exact h0
    have hzj : 0 < 3 ^ j := by positivity
    have hwN : w ≤ N := by
      have h3 : w ≤ 3 ^ j * w := Nat.le_mul_of_pos_left w hzj
      exact (h3.trans (Nat.le_mul_of_pos_right _ hd0)).trans hle
    have hguard : (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 7) 0)) = true := by
      rw [Bool.and_eq_true, Bool.not_eq_true', beq_false_iff]
      refine ⟨Nat.ble_eq_true_of_le hwN, fun h0 => hled ?_⟩
      have e : 3 ^ j * w * S = 3 ^ j * (w * S) := by ring
      rw [e]; exact Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h0) _
    rw [genZ_succ, hguard, cond_true]
    rcases j with _ | j
    · apply acc_sub_genZ
      rw [pow_zero, one_mul] at hT hle
      refine mem_gen N OQ hOQ w pw acc hpw h1 h2 d hd ?_ T i ?_ hNT hT2 hTp
      · rw [mul_comm]; exact hle
      · rw [hT, mul_comm d w]
    · have hZw : 3 * w ≤ N := by
        have h3 : 3 * w ≤ 3 ^ (j + 1) * w :=
          Nat.mul_le_mul_right w (Nat.le_self_pow (by omega) 3)
        exact (h3.trans (Nat.le_mul_of_pos_right _ hd0)).trans hle
      obtain ⟨hpw', h1', h2'⟩ := stepP_inv (c := 3) (pc := 2) (k := 1) hpw h1 h2 (by norm_num)
        (by norm_num) (by norm_num) hZw
      have e : 3 ^ j * (3 * w) = 3 ^ (j + 1) * w := by rw [pow_succ]; ring
      refine mem_genZ N OQ S hOQ k (3 * w) (stepP N (3 * w) 2 pw) _ hpw' h1' h2' j d (by omega) hd ?_ ?_
        T i ?_ hNT hT2 hTp
      · rw [e]; exact hle
      · rw [e]; exact hled
      · rw [e]; exact hT

theorem cand_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hcl : ∀ p ∈ P, p < N → p ∈ X)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) :
    p ∈ genZ N OQ S 7 1 (2 * PN) [] := by
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := hpp.eq_two_or_odd.resolve_left hp2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hiu; omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr (fun e => C.hc547 p hp (e ▸ hcp)), fun x hx hcx => ?_⟩
    exact hpX ((C.s3 c hc hc2 hcz p hp x (b.xP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (OQ.map Prod.fst).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => by
      obtain ⟨e, he, hec⟩ := b.op c (hopen c hc hcd)
      exact hec ▸ List.dvd_prod (List.mem_map.mpr ⟨e, he, rfl⟩))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 7 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 7 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hpw : p + 1 = 2 ^ i * (3 ^ j * 1 * d) := by rw [hiu, hjd]; ring
  have hwN : 3 ^ j * 1 * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * 1 * d) ≤ 2 ^ i * (3 ^ j * 1 * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hled : ¬ 3 ^ 7 ∣ 3 ^ j * 1 * S := fun h2 => by
    rw [mul_one, b.hS] at h2
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd b.xP b.nd (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  obtain ⟨kp, hkp⟩ := b.pn
  have hmem := mem_genZ N OQ S
    (fun e he => ⟨(C.hP _ (b.xP _ (b.oq e he).1)).1, (b.oq e he).2⟩) 7 1 (2 * PN) []
    ⟨kp + 1, by rw [hkp, pow_succ]; ring⟩ (by have := b.pn2; omega) (by have := b.pn1; omega)
    j d hjL hdD hwN hled (p + 1) i hpw (by omega) hpN' (by simpa using hpp)
  rwa [Nat.add_sub_cancel] at hmem

theorem live_of_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N fu ng : ℕ} {F : List ℕ}
    (hfu : 2 * N ≤ 256 ^ fu) (hng : ∀ q ∈ P, q ∉ X → ng ≤ q) (hfX : ∀ x ∈ F, x ∈ X)
    {p : ℕ} (hp : p ∈ P) (hpb : p + 1 < 2 * N) (hd : dead fu ng F p = true) : p ∈ X := by
  rw [dead_eq, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at hd
  rcases hd with hlt | hd | hd | hd
  · by_contra hpX
    have := hng p hp hpX
    rw [Nat.blt_eq] at hlt; omega
  · rw [not_comp (C.hP p hp).1 (by omega)] at hd; exact absurd hd (by simp)
  · rw [C.hbad p hp] at hd; exact absurd hd (by simp)
  · exact hfX p ((memB_iff p F).mp hd)



theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hchk : upOkA Pi S = true) : False := by
  have hXP := b.xP; have hXn := b.nd
  rw [upOkA_eq, b.hS, b.hPi, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1; rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha; exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (4374 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem ngap_bounds (Pi S : ℕ) : 1 ≤ ngap Pi S ∧ ngap Pi S ≤ NGAP_CAP := by
  rw [ngap_eq, minNat_eq]
  exact ⟨le_min (Nat.succ_pos _) (by decide), min_le_right _ _⟩

theorem ngap_le {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hup : upOkA Pi S = false)
    {q : ℕ} (hqP : q ∈ P) (hqX : q ∉ X) : ngap Pi S ≤ q := by
  have hlt : 2188 * S < 4374 * Pi := by
    rw [upOkA_eq] at hup; exact ble_false.mp hup
  have hF : X.toFinset ⊆ P := fun x hx => b.xP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq b.nd, ← b.hS] at h1
  rw [prod_eq b.nd, ← b.hPi] at h2
  have hqS : q ∈ P \ X.toFinset := Finset.mem_sdiff.mpr ⟨hqP, fun h => hqX (List.mem_toFinset.mp h)⟩
  have hrest_le : ∏ p ∈ (P \ X.toFinset).erase q, p ≤ ∏ p ∈ (P \ X.toFinset).erase q, (p + 1) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hq_ineq : (∏ p ∈ P \ X.toFinset, p) * (q + 1) ≤ q * ∏ p ∈ P \ X.toFinset, (p + 1) := by
    rw [← Finset.mul_prod_erase _ _ hqS, ← Finset.mul_prod_erase _ _ hqS]
    calc q * (∏ p ∈ (P \ X.toFinset).erase q, p) * (q + 1)
        = q * (q + 1) * (∏ p ∈ (P \ X.toFinset).erase q, p) := by ring
      _ ≤ q * (q + 1) * (∏ p ∈ (P \ X.toFinset).erase q, (p + 1)) :=
          Nat.mul_le_mul_left _ hrest_le
      _ = q * ((q + 1) * ∏ p ∈ (P \ X.toFinset).erase q, (p + 1)) := by ring
  have hSpos : 0 < S := by
    rw [b.hS]; unfold succProd
    exact List.prod_pos (fun a ha => by obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha; exact Nat.succ_pos x)
  have hE := C.E
  rw [← h1, ← h2] at hE
  have hgt : 2 ^ m * (2188 * S * ∏ p ∈ P \ X.toFinset, (p + 1)) <
      2 ^ m * (4374 * Pi * ∏ p ∈ P \ X.toFinset, p) := by
    have h1' : 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * Pi) =
        2 ^ m * (4374 * Pi * ∏ p ∈ P \ X.toFinset, p) := by rw [pow_succ]; ring
    have h2' : (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * S) =
        2 ^ m * (2188 * S * ∏ p ∈ P \ X.toFinset, (p + 1)) +
          2188 * S * ∏ p ∈ P \ X.toFinset, (p + 1) := by ring
    have hpos2 : 0 < 2188 * S * ∏ p ∈ P \ X.toFinset, (p + 1) :=
      Nat.mul_pos (Nat.mul_pos (by norm_num) hSpos) (Finset.prod_pos fun p _ => Nat.succ_pos p)
    rw [h1', h2'] at hE; omega
  have hgt2 : 2188 * S * ∏ p ∈ P \ X.toFinset, (p + 1) < 4374 * Pi * ∏ p ∈ P \ X.toFinset, p :=
    Nat.lt_of_mul_lt_mul_left hgt
  have hqpos : 0 < q := (C.hP q hqP).1.pos
  have hmul : 2188 * S * (q + 1) * ∏ p ∈ P \ X.toFinset, p <
      4374 * Pi * q * ∏ p ∈ P \ X.toFinset, p :=
    calc 2188 * S * (q + 1) * ∏ p ∈ P \ X.toFinset, p
        = 2188 * S * ((∏ p ∈ P \ X.toFinset, p) * (q + 1)) := by ring
      _ ≤ 2188 * S * (q * ∏ p ∈ P \ X.toFinset, (p + 1)) := Nat.mul_le_mul_left _ hq_ineq
      _ = q * (2188 * S * ∏ p ∈ P \ X.toFinset, (p + 1)) := by ring
      _ < q * (4374 * Pi * ∏ p ∈ P \ X.toFinset, p) := Nat.mul_lt_mul_of_pos_left hgt2 hqpos
      _ = 4374 * Pi * q * ∏ p ∈ P \ X.toFinset, p := by ring
  have hq_strict : 2188 * S * (q + 1) < 4374 * Pi * q :=
    Nat.lt_of_mul_lt_mul_right hmul
  have hdiv_lt : 2188 * S / (4374 * Pi - 2188 * S) < q := by
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 4374 * Pi - 2188 * S)]
    have hsub : q * (4374 * Pi - 2188 * S) + q * (2188 * S) = q * (4374 * Pi) := by
      rw [Nat.mul_sub_left_distrib, Nat.sub_add_cancel (Nat.mul_le_mul_left q (by omega))]
    linarith
  rw [ngap_eq, minNat_eq]
  exact (min_le_left _ _).trans (by omega)

theorem pow2Go_step {n p k e : ℕ} (hp : p = 2 ^ k) (h1 : p ≤ n) (h2 : n < 2 ^ (2 * e) * p) :
    let p' := cond (Nat.ble (p * 2 ^ e) n) (p * 2 ^ e) p
    (∃ k', p' = 2 ^ k') ∧ p' ≤ n ∧ n < 2 ^ e * p' := by
  dsimp only
  cases hb : Nat.ble (p * 2 ^ e) n
  · rw [cond_false]
    have hgt := ble_false.mp hb
    exact ⟨⟨k, hp⟩, h1, by linarith⟩
  · rw [cond_true]
    have hle := Nat.le_of_ble_eq_true hb
    refine ⟨⟨k + e, by rw [hp, pow_add]⟩, hle, ?_⟩
    have e2 : 2 ^ e * (p * 2 ^ e) = 2 ^ (2 * e) * p := by
      rw [show 2 * e = e + e by omega, pow_add]; ring
    rw [e2]; exact h2

theorem pow2Of_spec {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n < 2 ^ 128) :
    (∃ k, pow2Of n = 2 ^ k) ∧ pow2Of n ≤ n ∧ n < 2 * pow2Of n := by
  have step : ∀ (e : ℕ) (rest : List ℕ) (p : ℕ),
      (∃ k, p = 2 ^ k) → p ≤ n → n < 2 ^ (2 * e) * p →
      (∀ p', (∃ k', p' = 2 ^ k') → p' ≤ n → n < 2 ^ e * p' →
        (∃ k, pow2Go n rest p' = 2 ^ k) ∧ pow2Go n rest p' ≤ n ∧ n < 2 * pow2Go n rest p') →
      (∃ k, pow2Go n (2 ^ e :: rest) p = 2 ^ k) ∧ pow2Go n (2 ^ e :: rest) p ≤ n ∧
        n < 2 * pow2Go n (2 ^ e :: rest) p := by
    intro e rest p ⟨k, hk⟩ h1 h2 hnext
    have h0 : pow2Go n (2 ^ e :: rest) p =
        cond (Nat.ble (p * 2 ^ e) n) (pow2Go n rest (p * 2 ^ e)) (pow2Go n rest p) := rfl
    rw [h0]
    have hs := pow2Go_step hk h1 h2
    cases hb : Nat.ble (p * 2 ^ e) n
    · rw [hb, cond_false] at hs; rw [cond_false]; exact hnext p hs.1 hs.2.1 hs.2.2
    · rw [hb, cond_true] at hs; rw [cond_true]; exact hnext (p * 2 ^ e) hs.1 hs.2.1 hs.2.2
  have hbase : ∀ p', (∃ k', p' = 2 ^ k') → p' ≤ n → n < 2 ^ 1 * p' →
      (∃ k, pow2Go n [] p' = 2 ^ k) ∧ pow2Go n [] p' ≤ n ∧ n < 2 * pow2Go n [] p' := by
    intro p' h1 h2 h3; simpa [pow2Go] using ⟨h1, h2, h3⟩
  unfold pow2Of
  have e64 : (18446744073709551616 : ℕ) = 2 ^ 64 := by norm_num
  have e32 : (4294967296 : ℕ) = 2 ^ 32 := by norm_num
  have e16 : (65536 : ℕ) = 2 ^ 16 := by norm_num
  have e8 : (256 : ℕ) = 2 ^ 8 := by norm_num
  have e4 : (16 : ℕ) = 2 ^ 4 := by norm_num
  have e2 : (4 : ℕ) = 2 ^ 2 := by norm_num
  have e1 : (2 : ℕ) = 2 ^ 1 := by norm_num
  rw [e64, e32, e16, e8, e4, e2, e1]
  exact step 64 _ 1 ⟨0, rfl⟩ hn1 (by simpa using hn2) fun _ h1 h2 h3 =>
    step 32 _ _ h1 h2 h3 fun _ h1 h2 h3 =>
      step 16 _ _ h1 h2 h3 fun _ h1 h2 h3 =>
        step 8 _ _ h1 h2 h3 fun _ h1 h2 h3 =>
          step 4 _ _ h1 h2 h3 fun _ h1 h2 h3 =>
            step 2 _ _ h1 h2 h3 fun _ h1 h2 h3 =>
              step 1 _ _ h1 h2 h3 hbase

theorem fuGo_spec (n : ℕ) : ∀ (k fu : ℕ), 2 * n ≤ 256 ^ (fu + k) → 2 * n ≤ 256 ^ fuGo n k fu (256 ^ fu)
  | 0, fu, h => by simpa [fuGo] using h
  | k + 1, fu, h => by
    have h0 : fuGo n (k + 1) fu (256 ^ fu) =
        cond (Nat.ble (2 * n) (256 ^ fu)) fu (fuGo n k (fu + 1) (256 * 256 ^ fu)) := rfl
    rw [h0]
    cases hb : Nat.ble (2 * n) (256 ^ fu)
    · rw [cond_false, show 256 * 256 ^ fu = 256 ^ (fu + 1) by rw [pow_succ]; ring]
      exact fuGo_spec n k (fu + 1) (by rw [show fu + 1 + k = fu + (k + 1) by omega]; exact h)
    · rw [cond_true]; exact Nat.le_of_ble_eq_true hb

theorem fuOf_spec {n : ℕ} (hn : n ≤ NGAP_CAP) : 2 * n ≤ 256 ^ fuOf n := by
  unfold fuOf
  have h : 2 * n ≤ 256 ^ (1 + 16) := by unfold NGAP_CAP at hn; omega
  simpa using fuGo_spec n 16 1 h



theorem mersenne_dvd {a : ℕ} (ha : 1 ≤ a) : ∀ b : ℕ, 2 ^ a - 1 ∣ 2 ^ (a * b) - 1
  | 0 => by simp
  | b + 1 => by
    have ih := mersenne_dvd ha b
    have h1 : 1 ≤ 2 ^ (a * b) := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by norm_num)
    have h12 : 1 ≤ 2 ^ a * 2 ^ (a * b) := Nat.mul_pos h2 h1
    have hsplit : 2 ^ (a * (b + 1)) - 1 = 2 ^ a * (2 ^ (a * b) - 1) + (2 ^ a - 1) := by
      have e : 2 ^ (a * (b + 1)) = 2 ^ a * 2 ^ (a * b) := by rw [mul_add, mul_one, pow_add, mul_comm]
      rw [e]; zify [h1, h2, h12]; ring
    rw [hsplit]
    exact Nat.dvd_add (ih.mul_left _) (dvd_refl _)

theorem mersenne_exp_prime {k : ℕ} (hp : (2 ^ k - 1).Prime) : k.Prime := by
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with rfl | rfl <;> exact absurd hp (by decide)
  by_contra hnp
  set a := k.minFac
  have ha_prime : a.Prime := Nat.minFac_prime (by omega)
  have ha2 : 2 ≤ a := ha_prime.two_le
  have ha_dvd : a ∣ k := Nat.minFac_dvd k
  have ha_lt : a < k := lt_of_le_of_ne (Nat.le_of_dvd (by omega) ha_dvd) fun he =>
    hnp (he ▸ ha_prime)
  obtain ⟨b, hb⟩ := ha_dvd
  have hdvd : 2 ^ a - 1 ∣ 2 ^ k - 1 := hb ▸ mersenne_dvd (by omega) b
  have hd1 : 1 < 2 ^ a - 1 := by
    have : 4 ≤ 2 ^ a := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) ha2)
    omega
  have hdlt : 2 ^ a - 1 < 2 ^ k - 1 := by
    have : 2 ^ a < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) ha_lt
    have : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by norm_num)
    omega
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | h2 <;> omega

theorem not_prime_of_dvd {n d : ℕ} (hd1 : 1 < d) (hdn : d < n) (hdvd : d ∣ n) : ¬ n.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega

theorem mersenne_lt_89 {k : ℕ} (hp : (2 ^ k - 1).Prime) (hk3 : 3 < k) (hk89 : k < 89) :
    k ∈ ({5, 7, 13, 17, 19, 31, 61} : Finset ℕ) := by
  have hkp := mersenne_exp_prime hp
  interval_cases k
  all_goals first
    | decide
    | exact absurd hkp (by decide)
    | exact absurd hp (not_prime_of_dvd (d := 23) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 47) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 233) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 223) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 13367) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 431) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 2351) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 6361) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 179951) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 193707721) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 228479) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 439) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 2687) (by decide) (by decide) (by decide))
    | exact absurd hp (not_prime_of_dvd (d := 167) (by decide) (by decide) (by decide))

def MSET : Finset ℕ := {31, 127, 8191, 131071, 524287, 2147483647, 2305843009213693951}

theorem one_le_prod_rat {s : Finset ℕ} {f : ℕ → ℚ} (h1 : ∀ x ∈ s, 1 ≤ f x) : 1 ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs1 := ih fun x hx => h1 x (Finset.mem_insert_of_mem hx)
    nlinarith

theorem prod_le_of_subset_one_le {s t : Finset ℕ} {f : ℕ → ℚ} (hst : s ⊆ t)
    (h1 : ∀ x ∈ t, 1 ≤ f x) : ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  have hs0 : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg fun x hx => le_trans zero_le_one (h1 x (hst hx))
  have hd1 : 1 ≤ ∏ x ∈ t \ s, f x := one_le_prod_rat fun x hx => h1 x (Finset.mem_sdiff.mp hx).1
  rw [← Finset.prod_sdiff hst]
  calc ∏ x ∈ s, f x = 1 * ∏ x ∈ s, f x := (one_mul _).symm
    _ ≤ (∏ x ∈ t \ s, f x) * ∏ x ∈ s, f x := mul_le_mul_of_nonneg_right hd1 hs0

theorem mPair_bound {N : ℕ} (hN : 8 ≤ N) {C : Finset ℕ} (hCp : ∀ q ∈ C, q.Prime)
    (hCN : ∀ q ∈ C, N ≤ q) (hCpow : ∀ q ∈ C, ∃ k, q + 1 = 2 ^ k) :
    ∏ q ∈ C, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((mPair N).1 : ℚ) / ((mPair N).2 : ℚ) ∧ 0 < (mPair N).2 := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not C (fun q => q < 618970019642690137449562111)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsub : C.filter (fun q => q < 618970019642690137449562111) ⊆ MSET.filter (fun p => N ≤ p) := by
    intro q hq
    obtain ⟨hqC, hq89⟩ := Finset.mem_filter.mp hq
    obtain ⟨k, hk⟩ := hCpow q hqC
    have hq_eq : q = 2 ^ k - 1 := by omega
    have hqN := hCN q hqC
    have hk3 : 3 < k := by
      by_contra hle
      have : 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (show k ≤ 3 by omega)
      omega
    have hk89 : k < 89 := by
      by_contra hge
      have h1 : 2 ^ 89 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (show 89 ≤ k by omega)
      have h2 : (2 ^ 89 : ℕ) = 618970019642690137449562112 := by norm_num
      omega
    have hkm := mersenne_lt_89 (hq_eq ▸ hCp q hqC) hk3 hk89
    refine Finset.mem_filter.mpr ⟨?_, hqN⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hkm
    rcases hkm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [hq_eq]; decide)
  have hlo : ∏ q ∈ C.filter (fun q => q < 618970019642690137449562111), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      ∏ p ∈ MSET.filter (fun p => N ≤ p), (((p : ℚ) + 1) / ((p : ℚ) - 1)) := by
    refine prod_le_of_subset_one_le hsub fun p hp => ?_
    have hpM := (Finset.mem_filter.mp hp).1
    have hp2 : (2 : ℚ) ≤ p := by
      have : 31 ≤ p := by
        simp only [MSET, Finset.mem_insert, Finset.mem_singleton] at hpM
        rcases hpM with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      exact_mod_cast (by omega : 2 ≤ p)
    rw [le_div_iff₀ (by linarith)]; linarith
  have hhi_bound : ∀ M : ℕ, 4 ≤ M → (∀ q ∈ C.filter (fun q => ¬ q < 618970019642690137449562111), M ≤ q) →
      ∏ q ∈ C.filter (fun q => ¬ q < 618970019642690137449562111), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        ((M : ℚ) + 1) / ((M : ℚ) - 3) := by
    intro M hM4 hM
    refine tail_bound _ _ M rfl hM4 hM fun q hq q' hq' hlt => ?_
    obtain ⟨k, hk⟩ := hCpow q (Finset.mem_filter.mp hq).1
    obtain ⟨k', hk'⟩ := hCpow q' (Finset.mem_filter.mp hq').1
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge); omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this; omega
  have hhi0 : 0 ≤ ∏ q ∈ C.filter (fun q => ¬ q < 618970019642690137449562111), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
    Finset.prod_nonneg fun q hq => B_nonneg (hCp q (Finset.mem_filter.mp hq).1).pos
  have hlo0 : 0 ≤ ∏ p ∈ MSET.filter (fun p => N ≤ p), (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
    Finset.prod_nonneg fun p hp => by
      have hpM := (Finset.mem_filter.mp hp).1
      have : 2 ≤ p := by
        simp only [MSET, Finset.mem_insert, Finset.mem_singleton] at hpM
        rcases hpM with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      exact B_nonneg (by omega)
  have hcomb : ∀ M : ℕ, 4 ≤ M → (∀ q ∈ C.filter (fun q => ¬ q < 618970019642690137449562111), M ≤ q) →
      ∏ q ∈ C, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        (∏ p ∈ MSET.filter (fun p => N ≤ p), (((p : ℚ) + 1) / ((p : ℚ) - 1))) * (((M : ℚ) + 1) / ((M : ℚ) - 3)) := by
    intro M hM4 hM
    rw [← hsplit]
    exact mul_le_mul hlo (hhi_bound M hM4 hM) hhi0 hlo0
  have hhi89 : ∀ q ∈ C.filter (fun q => ¬ q < 618970019642690137449562111), 618970019642690137449562111 ≤ q :=
    fun q hq => not_lt.mp (Finset.mem_filter.mp hq).2
  unfold mPair
  cases h524 : Nat.ble N 524287
  · rw [cond_false]
    have hgt524 := ble_false.mp h524
    cases h61 : Nat.ble N 2305843009213693951
    · rw [cond_false]
      have hgt61 := ble_false.mp h61
      have hfil : MSET.filter (fun p => N ≤ p) = ∅ := by
        ext p; simp only [MSET, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> omega
      cases h89 : Nat.ble N 618970019642690137449562111
      · rw [cond_false]
        have hgt89 := ble_false.mp h89
        refine ⟨?_, by change 0 < N - 3; omega⟩
        have hc := hcomb N (by omega) (fun q hq => hCN q (Finset.mem_filter.mp hq).1)
        rw [hfil, Finset.prod_empty, one_mul] at hc
        change ∏ q ∈ C, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N + 1 : ℕ) : ℚ) / ((N - 3 : ℕ) : ℚ)
        have e : ((N + 1 : ℕ) : ℚ) / ((N - 3 : ℕ) : ℚ) = ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
          rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 3 ≤ N)]; norm_num
        rw [e]; exact hc
      · rw [cond_true]
        refine ⟨?_, by unfold MD7; omega⟩
        have hc := hcomb 618970019642690137449562111 (by omega) hhi89
        rw [hfil, Finset.prod_empty, one_mul] at hc
        exact hc.trans (by unfold MN7 MD7; norm_num)
    · rw [cond_true]
      have hle61 := Nat.le_of_ble_eq_true h61
      cases h31 : Nat.ble N 2147483647
      · rw [cond_false]
        have hgt31 := ble_false.mp h31
        have hfil : MSET.filter (fun p => N ≤ p) = {2305843009213693951} := by
          ext p; simp only [MSET, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h⟩ <;> first | rfl | omega
          · rintro rfl; exact ⟨by decide, hle61⟩
        refine ⟨?_, by unfold MD6; omega⟩
        have hc := hcomb 618970019642690137449562111 (by omega) hhi89
        rw [hfil] at hc
        exact hc.trans (by unfold MN6 MD6; norm_num)
      · rw [cond_true]
        have hle31 := Nat.le_of_ble_eq_true h31
        have hfil : MSET.filter (fun p => N ≤ p) = {2147483647, 2305843009213693951} := by
          ext p; simp only [MSET, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h⟩ <;> first | tauto | omega
          · rintro (rfl | rfl) <;> exact ⟨by decide, by omega⟩
        refine ⟨?_, by unfold MD5; omega⟩
        have hc := hcomb 618970019642690137449562111 (by omega) hhi89
        rw [hfil] at hc
        exact hc.trans (by unfold MN5 MD5; norm_num)
  · rw [cond_true]
    have hle524 := Nat.le_of_ble_eq_true h524
    cases h127 : Nat.ble N 127
    · rw [cond_false]
      have hgt127 := ble_false.mp h127
      cases h8191 : Nat.ble N 8191
      · rw [cond_false]
        have hgt8191 := ble_false.mp h8191
        cases h131 : Nat.ble N 131071
        · rw [cond_false]
          have hgt131 := ble_false.mp h131
          have hfil : MSET.filter (fun p => N ≤ p) = {524287, 2147483647, 2305843009213693951} := by
            ext p; simp only [MSET, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h⟩ <;> first | tauto | omega
            · rintro (rfl | rfl | rfl) <;> exact ⟨by decide, by omega⟩
          refine ⟨?_, by unfold MD4; omega⟩
          have hc := hcomb 618970019642690137449562111 (by omega) hhi89
          rw [hfil] at hc
          exact hc.trans (by unfold MN4 MD4; norm_num)
        · rw [cond_true]
          have hle131 := Nat.le_of_ble_eq_true h131
          have hfil : MSET.filter (fun p => N ≤ p) = {131071, 524287, 2147483647, 2305843009213693951} := by
            ext p; simp only [MSET, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h⟩ <;> first | tauto | omega
            · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨by decide, by omega⟩
          refine ⟨?_, by unfold MD3; omega⟩
          have hc := hcomb 618970019642690137449562111 (by omega) hhi89
          rw [hfil] at hc
          exact hc.trans (by unfold MN3 MD3; norm_num)
      · rw [cond_true]
        have hle8191 := Nat.le_of_ble_eq_true h8191
        have hfil : MSET.filter (fun p => N ≤ p) = {8191, 131071, 524287, 2147483647, 2305843009213693951} := by
          ext p; simp only [MSET, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h⟩ <;> first | tauto | omega
          · rintro (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨by decide, by omega⟩
        refine ⟨?_, by unfold MD2; omega⟩
        have hc := hcomb 618970019642690137449562111 (by omega) hhi89
        rw [hfil] at hc
        exact hc.trans (by unfold MN2 MD2; norm_num)
    · rw [cond_true]
      have hle127 := Nat.le_of_ble_eq_true h127
      cases h31 : Nat.ble N 31
      · rw [cond_false]
        have hgt31 := ble_false.mp h31
        have hfil : MSET.filter (fun p => N ≤ p) = {127, 8191, 131071, 524287, 2147483647, 2305843009213693951} := by
          ext p; simp only [MSET, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h⟩ <;> first | tauto | omega
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact ⟨by decide, by omega⟩
        refine ⟨?_, by unfold MD1; omega⟩
        have hc := hcomb 618970019642690137449562111 (by omega) hhi89
        rw [hfil] at hc
        exact hc.trans (by unfold MN1 MD1; norm_num)
      · rw [cond_true]
        have hle31 := Nat.le_of_ble_eq_true h31
        have hfil : MSET.filter (fun p => N ≤ p) = MSET := by
          ext p; simp only [MSET, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨h, _⟩; exact h
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact ⟨by decide, by omega⟩
        refine ⟨?_, by unfold MD0; omega⟩
        have hc := hcomb 618970019642690137449562111 (by omega) hhi89
        rw [hfil] at hc
        exact hc.trans (by unfold MSET MN0 MD0; norm_num)



theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 2188 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E; push_cast at h; exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]; field_simp; rw [pow_succ] at hcast; linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast; field_simp

theorem base_ratio_eq {S Pi mn md : ℕ} (hPi : 0 < Pi) (hmd : 0 < md) :
    (((2 ^ 256 + 1) * 2188 * S * mn : ℕ) : ℚ) / (((2 * 2 ^ 256 * 2187 * Pi * md : ℕ) : ℚ)) =
      (1 + 1 / (2 : ℚ) ^ 256) * (2188 / 2187) * ((S : ℚ) / Pi) * ((mn : ℚ) / md) / 2 := by
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hmdq : (0 : ℚ) < md := by exact_mod_cast hmd
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  field_simp

theorem contra_from_bound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi mn md : ℕ} (b : Base P X N PN fu F OQ S Pi) (hmd : 0 < md)
    {B : ℚ} (hQle : ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤ ((mn : ℚ) / md) * B)
    (_hB0 : 0 ≤ B)
    (hlt : (((2 ^ 256 + 1) * 2188 * S * mn : ℕ) : ℚ) / (((2 * 2 ^ 256 * 2187 * Pi * md : ℕ) : ℚ)) * B < 1) :
    False := by
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (b.xP x hx)).1.pos
  have hPipos : 0 < Pi := b.hPi ▸ List.prod_pos hXpos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x; rw [Finset.mem_filter, List.mem_toFinset]; exact ⟨fun h => h.2, fun h => ⟨b.xP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ b.nd, weight_list X hXpos, ← b.hS, ← b.hPi] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 256 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (S : ℚ) / Pi := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have h1 : (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) ≤ (1 + 1 / (2 : ℚ) ^ 256) * (2188 / 2187) :=
    mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
  have h2 : (S : ℚ) / Pi * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
      (S : ℚ) / Pi * (((mn : ℚ) / md) * B) := mul_le_mul_of_nonneg_left hQle hSq
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) *
      ((S : ℚ) / Pi * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 256) * (2188 / 2187) * ((S : ℚ) / Pi) * ((mn : ℚ) / md) * B := by
    calc (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) *
        ((S : ℚ) / Pi * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 256) * (2188 / 2187) * ((S : ℚ) / Pi * (((mn : ℚ) / md) * B)) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  rw [base_ratio_eq hPipos hmd] at hlt
  linarith

theorem lowOkFast_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi L : ℕ} (b : Base P X N PN fu F OQ S Pi) (hcl : ∀ p ∈ P, p < L → p ∈ X)
    (hL8 : 8 ≤ L)
    (hnum : (2 ^ 256 + 1) * 2188 * S * (mPair L).1 * (L + 1) ^ (OQ.length + ledgerLeftA S) <
      2 * 2 ^ 256 * 2187 * Pi * (mPair L).2 * (L - 1) ^ (OQ.length + ledgerLeftA S)) : False := by
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQL : ∀ q ∈ P.filter (fun p => p ∉ X), L ≤ q := fun q hq => by
    by_contra hlt; exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1; rw [h1] at this; exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le; omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by rw [← hRdef] at hq; exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by rw [← hRdef] at hq; exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ OQ.map Prod.fst := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by by_contra hcX; exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    have hop : g q ∈ opens X := mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr (fun e => C.hc547 q hqP (e ▸ (hg q).1)),
      fun x hx hcx => hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (b.xP x hx) (hg q).1 hcx) ▸ hx)⟩
    obtain ⟨e, he, hec⟩ := b.op _ hop
    exact List.mem_map.mpr ⟨e, he, hec⟩
  have hβL : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((L : ℚ) + 1) / ((L : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQL q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hL2 : (2 : ℚ) ≤ L := by exact_mod_cast (by omega : 2 ≤ L)
  have hBL1 : (1 : ℚ) ≤ ((L : ℚ) + 1) / ((L : ℚ) - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ OQ.length := by
    have hlen : (OQ.map Prod.fst).toFinset.card ≤ OQ.length :=
      (List.toFinset_card_le _).trans (le_of_eq (List.length_map _))
    refine (Finset.card_le_card_of_injOn g (t := (OQ.map Prod.fst).toFinset) ?_ ?_).trans hlen
    · intro q hq; obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 7 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * S := fun hd => by
    rw [b.hS] at hd
    have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    have h1 := prod_mul_dvd b.xP b.nd (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
      (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
    have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
        ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
    exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeftA S :=
    ledger_spec hledB
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k := fun q hq => by
    obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
    obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
    refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
    have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
    rw [Finset.mem_singleton] at this
    exact hzq (this ▸ hcd)
  obtain ⟨hprodC, hmd⟩ := mPair_bound hL8
    (fun q hq => (C.hP q (hRP q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)).1)
    (fun q hq => hQL q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)) hpow
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((L : ℚ) + 1) / ((L : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβL q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((L : ℚ) + 1) / ((L : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβL q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1) (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hB0 : (0 : ℚ) ≤ ((L : ℚ) + 1) / ((L : ℚ) - 1) := le_trans zero_le_one hBL1
  have hpowle : (((L : ℚ) + 1) / ((L : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((L : ℚ) + 1) / ((L : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((L : ℚ) + 1) / ((L : ℚ) - 1)) ^ (OQ.length + ledgerLeftA S) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hBL1 (Nat.add_le_add hcardA hcardB)
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((mPair L).1 : ℚ) / ((mPair L).2 : ℚ)) * (((L : ℚ) + 1) / ((L : ℚ) - 1)) ^ (OQ.length + ledgerLeftA S) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc, mul_comm (((mPair L).1 : ℚ) / _)]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_ (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  refine contra_from_bound C b hmd (hpath.trans hRbound) (pow_nonneg hB0 _) ?_
  have hPipos : 0 < Pi := b.hPi ▸ List.prod_pos (fun x hx => (C.hP x (b.xP x hx)).1.pos)
  have hLm1 : (0 : ℚ) < (L : ℚ) - 1 := by linarith
  have hden_pos : (0 : ℚ) < (((2 * 2 ^ 256 * 2187 * Pi * (mPair L).2 : ℕ) : ℚ)) * ((L : ℚ) - 1) ^ (OQ.length + ledgerLeftA S) :=
    mul_pos (by exact_mod_cast (show 0 < 2 * 2 ^ 256 * 2187 * Pi * (mPair L).2 by positivity)) (pow_pos hLm1 _)
  rw [div_pow, div_mul_div_comm, div_lt_one hden_pos]
  have hq := (Nat.cast_lt (α := ℚ)).mpr hnum
  have hLsub : ((L - 1 : ℕ) : ℚ) = (L : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hLadd : ((L + 1 : ℕ) : ℚ) = (L : ℚ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
  rw [Nat.cast_mul (m := (2 ^ 256 + 1) * 2188 * S * (mPair L).1),
      Nat.cast_mul (m := 2 * 2 ^ 256 * 2187 * Pi * (mPair L).2),
      Nat.cast_pow, Nat.cast_pow, hLadd, hLsub] at hq
  exact hq

theorem lowOkFast_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi L : ℕ} (b : Base P X N PN fu F OQ S Pi) (hcl : ∀ p ∈ P, p < L → p ∈ X)
    (hchk : lowOkFast OQ S Pi L = true) : False := by
  rw [lowOkFast_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  exact lowOkFast_kill C b hcl hchk.1 hchk.2



noncomputable def β_sharp (q : ℕ) : ℚ :=
  if smallComp (2 * q - 1) = true ∧ 8 ≤ q then
    (4 * ((q : ℚ) + 1)) / (4 * (q : ℚ) - 1)
  else
    ((q : ℚ) + 1) / ((q : ℚ) - 1)

theorem β_sharp_le_B {q : ℕ} (_hq : 2 ≤ q) : β_sharp q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
  unfold β_sharp
  split_ifs with h
  · have hq8 : (8 : ℚ) ≤ q := by exact_mod_cast h.2
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · exact le_refl _

theorem β_sharp_nonneg {q : ℕ} (hq : 1 ≤ q) : 0 ≤ β_sharp q := by
  unfold β_sharp
  split_ifs with h
  · have hq8 : (8 : ℚ) ≤ q := by exact_mod_cast h.2
    exact div_nonneg (by linarith) (by linarith)
  · exact B_nonneg (by omega)

theorem one_add_le_β_sharp {q : ℕ} (hq : 2 ≤ q) : 1 + 1 / (q : ℚ) ≤ β_sharp q := by
  unfold β_sharp
  split_ifs with h
  · have hq8 : (8 : ℚ) ≤ q := by exact_mod_cast h.2
    have e : 1 + 1 / (q : ℚ) = ((q : ℚ) + 1) / (q : ℚ) := by field_simp
    rw [e, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · exact one_add_le_B hq

theorem β_sharp_step {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hpno3 : ¬ 3 ∣ p + 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hqno3 : ¬ 3 ∣ q + 1) (hdvd : q ∣ p + 1) :
    (1 + 1 / (q : ℚ)) * β_sharp p ≤ β_sharp q := by
  have h2q := two_mul_le hq hq2 hp hp2 hdvd
  have hble := β_sharp_le_B hp.two_le
  have h1q0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
  have hstepB : (1 + 1 / (q : ℚ)) * β_sharp p ≤ (1 + 1 / (q : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
    mul_le_mul_of_nonneg_left hble h1q0
  conv_rhs => unfold β_sharp
  split_ifs with h
  · obtain ⟨hsc, hq8⟩ := h
    have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    have hqodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
    have h2dvd : 2 ∣ p + 1 := ⟨(p + 1) / 2, by omega⟩
    have h2q_dvd : 2 * q ∣ p + 1 :=
      (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hqodd)).mul_dvd_of_dvd_of_dvd h2dvd hdvd
    obtain ⟨k, hk⟩ := h2q_dvd
    have hk4 : 4 ≤ k := by
      by_contra hlt
      have hqmod : q % 3 = 1 := by
        have h3nd : ¬ 3 ∣ q := fun hd => hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd).symm
        omega
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl
      · omega
      · have heq : p = 2 * q - 1 := by omega
        rw [← heq, not_smallComp hp] at hsc; exact absurd hsc (by simp)
      · have h3p : 3 ∣ p := by omega
        exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p).symm
      · exact hpno3 ⟨2 * q, by omega⟩
    have h8q : 8 * q - 1 ≤ p := by
      have : 2 * q * 4 ≤ 2 * q * k := Nat.mul_le_mul_left _ hk4
      omega
    have hB8 : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ (((8 * q - 1 : ℕ) : ℚ) + 1) / (((8 * q - 1 : ℕ) : ℚ) - 1) :=
      B_anti (by omega) h8q
    have hqq : (8 : ℚ) ≤ q := by exact_mod_cast hq8
    have he8 : (1 + 1 / (q : ℚ)) * ((((8 * q - 1 : ℕ) : ℚ) + 1) / (((8 * q - 1 : ℕ) : ℚ) - 1)) =
        4 * ((q : ℚ) + 1) / (4 * (q : ℚ) - 1) := by
      have hsub : ((8 * q - 1 : ℕ) : ℚ) = 8 * (q : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hsub, show (8 * (q : ℚ) - 1) - 1 = 2 * (4 * (q : ℚ) - 1) by ring,
          show (8 * (q : ℚ) - 1) + 1 = 8 * (q : ℚ) by ring]
      field_simp; ring
    exact hstepB.trans ((mul_le_mul_of_nonneg_left hB8 h1q0).trans (le_of_eq he8))
  · exact hstepB.trans (B_step hq.two_le h2q)

theorem sharp_of_ge_two_mul {q l0 : ℕ} (hl0 : 8 ≤ l0) (hq : 2 * l0 ≤ q) :
    β_sharp q ≤ 4 * ((l0 : ℚ) + 1) / (4 * (l0 : ℚ) - 1) := by
  have h1 : β_sharp q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := β_sharp_le_B (by omega)
  have h2 : ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ (((2 * l0 : ℕ) : ℚ) + 1) / (((2 * l0 : ℕ) : ℚ) - 1) :=
    B_anti (by omega) hq
  have hlq : (8 : ℚ) ≤ l0 := by exact_mod_cast hl0
  have h3 : (((2 * l0 : ℕ) : ℚ) + 1) / (((2 * l0 : ℕ) : ℚ) - 1) ≤ 4 * ((l0 : ℚ) + 1) / (4 * (l0 : ℚ) - 1) := by
    push_cast
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  exact h1.trans (h2.trans h3)

theorem liftQ_spec {N PN q pq a : ℕ} (hPN : ∃ m, PN = 2 ^ m) (hPN1 : PN ≤ N) (hPN2 : N < 2 * PN)
    (hpq : ∃ k, pq = 2 ^ k) (hpq1 : pq ≤ q) (hpq2 : q < 2 * pq) (ha : 1 ≤ a) (hgt : N < 2 ^ a * q) :
    (∃ b, 1 ≤ b ∧ liftQ N PN q pq = 2 ^ b * q) ∧ N < liftQ N PN q pq ∧ liftQ N PN q pq ≤ 2 ^ a * q := by
  rw [liftQ_eq]
  cases h2q : Nat.blt N (2 * q)
  · rw [cond_false, liftQAux_eq]
    have h2qle : 2 * q ≤ N := blt_false.mp h2q
    obtain ⟨m, rfl⟩ := hPN; obtain ⟨k, rfl⟩ := hpq
    have hkm : k < m := by
      by_contra hge
      have : 2 ^ m ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
      omega
    obtain ⟨d, rfl⟩ : ∃ d, m = k + (d + 1) := ⟨m - k - 1, by omega⟩
    have hdiv : 2 ^ (k + (d + 1)) / 2 ^ k = 2 ^ (d + 1) := by
      rw [pow_add]; exact Nat.mul_div_cancel_left _ (by positivity)
    rw [hdiv]
    cases hv1 : Nat.blt N (2 ^ (d + 1) * q)
    · rw [cond_false]
      have hv1le : 2 ^ (d + 1) * q ≤ N := blt_false.mp hv1
      have hgt2 : N < 2 * (2 ^ (d + 1) * q) := by
        have h1 : 2 ^ (k + (d + 1)) * 2 = 2 * (2 ^ (d + 1) * 2 ^ k) := by rw [pow_add]; ring
        have h2 : 2 * (2 ^ (d + 1) * 2 ^ k) ≤ 2 * (2 ^ (d + 1) * q) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpq1)
        omega
      have ha2 : d + 2 ≤ a := by
        by_contra hlt
        have : 2 ^ a ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (show a ≤ d + 1 by omega)
        have : 2 ^ a * q ≤ 2 ^ (d + 1) * q := Nat.mul_le_mul_right q this
        omega
      have heq : 2 * (2 ^ (d + 1) * q) = 2 ^ (d + 2) * q := by rw [pow_succ]; ring
      refine ⟨⟨d + 2, by omega, heq⟩, hgt2, ?_⟩
      rw [heq]; exact Nat.mul_le_mul_right q (Nat.pow_le_pow_right (by norm_num) ha2)
    · rw [cond_true]
      have hv1gt : N < 2 ^ (d + 1) * q := Nat.blt_eq.mp hv1
      have ha1 : d + 1 ≤ a := by
        by_contra hlt
        have h1 : 2 ^ a ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (show a ≤ d by omega)
        have h2 : 2 ^ a * q < 2 ^ d * (2 * 2 ^ k) :=
          lt_of_le_of_lt (Nat.mul_le_mul_right q h1) (Nat.mul_lt_mul_of_pos_left hpq2 (by positivity))
        have e : 2 ^ d * (2 * 2 ^ k) = 2 ^ (k + (d + 1)) := by rw [pow_add, pow_succ]; ring
        rw [e] at h2; omega
      exact ⟨⟨d + 1, by omega, rfl⟩, hv1gt, Nat.mul_le_mul_right q (Nat.pow_le_pow_right (by norm_num) ha1)⟩
  · rw [cond_true]
    have h2qgt : N < 2 * q := Nat.blt_eq.mp h2q
    refine ⟨⟨1, le_refl 1, by ring⟩, h2qgt, ?_⟩
    have : 2 ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    exact Nat.mul_le_mul_right q (by omega)

theorem mod3Pair_spec {Ljoint v : ℕ} (hv : 4 ≤ v) (hLj : Ljoint = 0 ∨ 4 ≤ Ljoint) :
    0 < (mod3Pair Ljoint v).2 ∧
    (1 : ℚ) ≤ ((mod3Pair Ljoint v).1 : ℚ) / ((mod3Pair Ljoint v).2 : ℚ) ∧
    (∀ q : ℕ, q.Prime → q ≠ 3 →
      ((∃ k, q + 1 = 2 ^ k * v) ∨ (Ljoint ≠ 0 ∧ Ljoint ≤ q)) →
      β_sharp q ≤ ((mod3Pair Ljoint v).1 : ℚ) / ((mod3Pair Ljoint v).2 : ℚ)) := by
  rw [mod3Pair_eq]
  have hB : ∀ L : ℕ, 3 ≤ L → 0 < L - 1 ∧ (1 : ℚ) ≤ ((L + 1 : ℕ) : ℚ) / ((L - 1 : ℕ) : ℚ) ∧
      (∀ q : ℕ, L ≤ q → β_sharp q ≤ ((L + 1 : ℕ) : ℚ) / ((L - 1 : ℕ) : ℚ)) := by
    intro L hL
    have hsub : ((L - 1 : ℕ) : ℚ) = (L : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hLq : (3 : ℚ) ≤ L := by exact_mod_cast hL
    refine ⟨by omega, ?_, fun q hq => ?_⟩
    · rw [Nat.cast_succ, hsub, le_div_iff₀ (by linarith)]; linarith
    · rw [Nat.cast_succ, hsub]
      exact (β_sharp_le_B (by omega)).trans (B_anti (by omega) hq)
  cases hm3 : Nat.beq ((v - 1) % 3) 0
  · rw [cond_false]
    cases hb : (!(Nat.beq Ljoint 0) && Nat.ble Ljoint (v - 1))
    · rw [cond_false]
      have hL := hB (v - 1) (by omega)
      have ep : (v, v - 2) = ((v - 1) + 1, (v - 1) - 1) := Prod.ext (by omega) (by omega)
      rw [ep]
      refine ⟨hL.1, hL.2.1, fun q _ _ hq => hL.2.2 q ?_⟩
      rcases hq with ⟨k, hk⟩ | ⟨hn0, hle⟩
      · have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
        have : v ≤ 2 ^ k * v := Nat.le_mul_of_pos_left _ h2k
        omega
      · rw [Bool.and_eq_false_iff, Bool.not_eq_false', Nat.beq_eq] at hb
        rcases hb with rfl | hgt
        · exact absurd rfl hn0
        · have := ble_false.mp hgt; omega
    · rw [cond_true]
      rw [Bool.and_eq_true, Bool.not_eq_true', beq_false_iff, Nat.ble_eq] at hb
      have hLj4 : 4 ≤ Ljoint := hLj.resolve_left hb.1
      have hL := hB Ljoint (by omega)
      refine ⟨hL.1, hL.2.1, fun q _ _ hq => hL.2.2 q ?_⟩
      rcases hq with ⟨k, hk⟩ | ⟨_, hle⟩
      · have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
        have : v ≤ 2 ^ k * v := Nat.le_mul_of_pos_left _ h2k
        omega
      · exact hle
  · rw [cond_true]
    have hv03 : 3 ∣ v - 1 := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hm3)
    have hsolo_ge : ∀ q : ℕ, q.Prime → q ≠ 3 → (∃ k, q + 1 = 2 ^ k * v) → 2 * v - 1 ≤ q := by
      intro q hqp hq3 ⟨k, hk⟩
      rcases k with _ | k
      · rw [pow_zero, one_mul] at hk
        have hqeq : q = v - 1 := by omega
        exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp (hqeq ▸ hv03)).symm hq3
      · have h2k : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (show 1 ≤ k + 1 by omega)
        have : 2 * v ≤ 2 ^ (k + 1) * v := Nat.mul_le_mul_right _ (by omega)
        omega
    cases hb : (!(Nat.beq Ljoint 0) && Nat.ble Ljoint (2 * v - 1))
    · rw [cond_false]
      have hL := hB (2 * v - 1) (by omega)
      have ep : (2 * v, 2 * v - 2) = ((2 * v - 1) + 1, (2 * v - 1) - 1) := Prod.ext (by omega) (by omega)
      rw [ep]
      refine ⟨hL.1, hL.2.1, fun q hqp hq3 hq => hL.2.2 q ?_⟩
      rcases hq with hs | ⟨hn0, hle⟩
      · exact hsolo_ge q hqp hq3 hs
      · rw [Bool.and_eq_false_iff, Bool.not_eq_false', Nat.beq_eq] at hb
        rcases hb with rfl | hgt
        · exact absurd rfl hn0
        · have := ble_false.mp hgt; omega
    · rw [cond_true]
      rw [Bool.and_eq_true, Bool.not_eq_true', beq_false_iff, Nat.ble_eq] at hb
      have hLj4 : 4 ≤ Ljoint := hLj.resolve_left hb.1
      have hL := hB Ljoint (by omega)
      refine ⟨hL.1, hL.2.1, fun q hqp hq3 hq => hL.2.2 q ?_⟩
      rcases hq with hs | ⟨_, hle⟩
      · exact hb.2.trans (hsolo_ge q hqp hq3 hs)
      · exact hle

theorem badSolo_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {F : List ℕ}
    (hfX : ∀ x ∈ F, x ∈ X) {q : ℕ} (hqP : q ∈ P) (hqX : q ∉ X) : badSolo F q = false := by
  unfold badSolo
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff]
  refine ⟨?_, C.hbad q hqP, ?_, not_smallComp (C.hP q hqP).1⟩
  · rw [beq_false_iff]
    intro h0
    have h3 : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (C.hP q hqP).1).mp h3
    exact C.hz (this ▸ hqP)
  · cases hb : memB q F
    · rfl
    · exact absurd (hfX q ((memB_iff q F).mp hb)) hqX

theorem gcd3Pair_spec {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {F : List ℕ}
    (hfX : ∀ x ∈ F, x ∈ X) (Ljoint : ℕ) (hLj : Ljoint = 0 ∨ 4 ≤ Ljoint) :
    ∀ (k v : ℕ), 4 ≤ v →
    0 < (gcd3Pair F Ljoint k v).2 ∧
    (1 : ℚ) ≤ ((gcd3Pair F Ljoint k v).1 : ℚ) / ((gcd3Pair F Ljoint k v).2 : ℚ) ∧
    (∀ q : ℕ, q ∈ P → q ∉ X →
      ((∃ a, q + 1 = 2 ^ a * v) ∨ (Ljoint ≠ 0 ∧ Ljoint ≤ q)) →
      β_sharp q ≤ ((gcd3Pair F Ljoint k v).1 : ℚ) / ((gcd3Pair F Ljoint k v).2 : ℚ)) := by
  have hB : ∀ L : ℕ, 3 ≤ L → 0 < L - 1 ∧ (1 : ℚ) ≤ ((L + 1 : ℕ) : ℚ) / ((L - 1 : ℕ) : ℚ) ∧
      (∀ q : ℕ, L ≤ q → β_sharp q ≤ ((L + 1 : ℕ) : ℚ) / ((L - 1 : ℕ) : ℚ)) := by
    intro L hL
    have hsub : ((L - 1 : ℕ) : ℚ) = (L : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hLq : (3 : ℚ) ≤ L := by exact_mod_cast hL
    refine ⟨by omega, ?_, fun q hq => ?_⟩
    · rw [Nat.cast_succ, hsub, le_div_iff₀ (by linarith)]; linarith
    · rw [Nat.cast_succ, hsub]
      exact (β_sharp_le_B (by omega)).trans (B_anti (by omega) hq)
  intro k
  induction k with
  | zero =>
    intro v hv
    rw [gcd3Pair_zero]
    cases hb : (!(Nat.beq Ljoint 0) && Nat.ble Ljoint (v - 1))
    · rw [cond_false]
      have hL := hB (v - 1) (by omega)
      have ep : (v, v - 2) = ((v - 1) + 1, (v - 1) - 1) := Prod.ext (by omega) (by omega)
      rw [ep]
      refine ⟨hL.1, hL.2.1, fun q _ _ hq => hL.2.2 q ?_⟩
      rcases hq with ⟨a, ha⟩ | ⟨hn0, hle⟩
      · have : v ≤ 2 ^ a * v := Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by norm_num))
        omega
      · rw [Bool.and_eq_false_iff, Bool.not_eq_false', Nat.beq_eq] at hb
        rcases hb with rfl | hgt
        · exact absurd rfl hn0
        · have := ble_false.mp hgt; omega
    · rw [cond_true]
      rw [Bool.and_eq_true, Bool.not_eq_true', beq_false_iff, Nat.ble_eq] at hb
      have hLj4 : 4 ≤ Ljoint := hLj.resolve_left hb.1
      have hL := hB Ljoint (by omega)
      refine ⟨hL.1, hL.2.1, fun q _ _ hq => hL.2.2 q ?_⟩
      rcases hq with ⟨a, ha⟩ | ⟨_, hle⟩
      · have : v ≤ 2 ^ a * v := Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by norm_num))
        omega
      · exact hle
  | succ k ih =>
    intro v hv
    rw [gcd3Pair_succ]
    cases hb : (!(Nat.beq Ljoint 0) && Nat.ble Ljoint (v - 1))
    · rw [cond_false]
      have hLj_gt : Ljoint ≠ 0 → v - 1 < Ljoint := by
        intro hn0
        rw [Bool.and_eq_false_iff, Bool.not_eq_false', Nat.beq_eq] at hb
        exact ble_false.mp (hb.resolve_left hn0)
      cases hbs : badSolo F (v - 1)
      · rw [cond_false]
        cases hsh : (Nat.ble 8 (v - 1) && ((Nat.beq Ljoint 0 || Nat.ble (2 * (v - 1)) Ljoint) && smallComp (2 * (v - 1) - 1)))
        · rw [cond_false]
          have hL := hB (v - 1) (by omega)
          have ep : (v, v - 2) = ((v - 1) + 1, (v - 1) - 1) := Prod.ext (by omega) (by omega)
          rw [ep]
          refine ⟨hL.1, hL.2.1, fun q _ _ hq => hL.2.2 q ?_⟩
          rcases hq with ⟨a, ha⟩ | ⟨hn0, hle⟩
          · have : v ≤ 2 ^ a * v := Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by norm_num))
            omega
          · have := hLj_gt hn0; omega
        · rw [cond_true]
          simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at hsh
          obtain ⟨hv8, hLj2, hsc⟩ := hsh
          set v0 := v - 1
          have hv_eq : v = v0 + 1 := by omega
          have hvq : (8 : ℚ) ≤ v0 := by exact_mod_cast hv8
          have he : ((4 * v : ℕ) : ℚ) / ((4 * v0 - 1 : ℕ) : ℚ) =
              4 * ((v0 : ℚ) + 1) / (4 * (v0 : ℚ) - 1) := by
            rw [hv_eq, Nat.cast_sub (by omega)]; push_cast; ring
          refine ⟨by omega, ?_, fun q _ _ hq => ?_⟩
          · rw [he, le_div_iff₀ (by linarith)]; linarith
          · rw [he]
            rcases hq with ⟨a, ha⟩ | ⟨hn0, hle⟩
            · rcases a with _ | a
              · rw [pow_zero, one_mul] at ha
                have hqv : q = v0 := by omega
                rw [hqv]; unfold β_sharp; rw [if_pos ⟨hsc, hv8⟩]
              · have h2a : 2 ^ 1 ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) (show 1 ≤ a + 1 by omega)
                have : 2 * v ≤ 2 ^ (a + 1) * v := Nat.mul_le_mul_right _ (by omega)
                exact sharp_of_ge_two_mul hv8 (by omega)
            · have h2le : 2 * v0 ≤ Ljoint := hLj2.resolve_left hn0
              exact sharp_of_ge_two_mul hv8 (h2le.trans hle)
      · rw [cond_true]
        have ih' := ih (2 * v) (by omega)
        refine ⟨ih'.1, ih'.2.1, fun q hqP hqX hq => ih'.2.2 q hqP hqX ?_⟩
        rcases hq with ⟨a, ha⟩ | hJ
        · left
          rcases a with _ | a
          · rw [pow_zero, one_mul] at ha
            have hqv : q = v - 1 := by omega
            rw [← hqv, badSolo_false C hfX hqP hqX] at hbs
            exact absurd hbs (by simp)
          · exact ⟨a, by rw [ha, pow_succ]; ring⟩
        · exact Or.inr hJ
    · rw [cond_true]
      rw [Bool.and_eq_true, Bool.not_eq_true', beq_false_iff, Nat.ble_eq] at hb
      have hLj4 : 4 ≤ Ljoint := hLj.resolve_left hb.1
      have hL := hB Ljoint (by omega)
      refine ⟨hL.1, hL.2.1, fun q _ _ hq => hL.2.2 q ?_⟩
      rcases hq with ⟨a, ha⟩ | ⟨_, hle⟩
      · have : v ≤ 2 ^ a * v := Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by norm_num))
        omega
      · exact hle



theorem led0_setup {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hcl : ∀ p ∈ P, p < N → p ∈ X)
    (hled0 : ledgerLeftA S = 0) :
    ∃ (g : ℕ → ℕ) (R : Finset ℕ),
      ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ R, β_sharp q ∧
      (∀ q ∈ R, q ∈ P ∧ q ∉ X ∧ N ≤ q) ∧
      (∀ q ∈ R, g q = 1 → ∃ k, q + 1 = 2 ^ k) ∧
      (∀ q ∈ R, g q ≠ 1 → g q ∈ OQ.map Prod.fst) ∧
      (∀ q ∈ R, ∀ q' ∈ R, g q ≠ 1 → g q = g q' → q = q') ∧
      (∀ q ∈ R, ∀ e ∈ OQ, g q = e.1 →
        (∃ a, 1 ≤ a ∧ q + 1 = 2 ^ a * e.1) ∨
        (∃ e' ∈ OQ, e.1 < e'.1 ∧ 2 * e.1 * e'.1 - 1 ≤ q)) := by
  classical
  set Q := P.filter (fun p => p ∉ X)
  have hQP : ∀ q ∈ Q, q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ Q, q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ Q, N ≤ q := fun q hq => by by_contra hlt; exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hno3 : ∀ q ∈ Q, ¬ 3 ∣ q + 1 := fun q hq h3 => by
    have h1 := prod_mul_dvd b.xP b.nd (T := {q}) (Finset.singleton_subset_iff.mpr (hQP q hq))
      (fun r hr => (Finset.mem_singleton.mp hr) ▸ hQX q hq)
    rw [Finset.prod_singleton, ← b.hS] at h1
    have h2 : ¬ 3 ^ 7 ∣ 3 ^ 1 * S := fun hd => by
      have h3' : 3 ^ 1 * S ∣ (q + 1) * S := Nat.mul_dvd_mul_right (by simpa using h3) S
      exact C.led (hd.trans (h3'.trans h1))
    have := ledger_spec h2
    omega
  let SQ : ℕ → Finset ℕ := fun q => (q + 1).primeFactors.filter (fun c => c ≠ 2 ∧ c ≠ 3 ∧ c ∉ X)
  let SX : ℕ → Finset ℕ := fun q => (q + 1).primeFactors.filter (fun c => c ≠ 2 ∧ c ≠ 3 ∧ c ∈ X)
  let g : ℕ → ℕ := fun q =>
    if h : (SQ q).Nonempty then (SQ q).min' h
    else if h' : (SX q).Nonempty then (SX q).min' h'
    else 1
  have hgdvd : ∀ q ∈ Q, g q ≠ 1 → (g q).Prime ∧ g q ≠ 2 ∧ g q ≠ 3 ∧ g q ∣ q + 1 ∧ g q ∈ P ∧ 2 * g q ≤ q + 1 := by
    intro q hq hg1
    have hmem : g q ∈ (q + 1).primeFactors ∧ g q ≠ 2 ∧ g q ≠ 3 := by
      dsimp only [g] at hg1 ⊢
      split_ifs at hg1 ⊢ with h1 h2
      · have hm := Finset.mem_filter.mp (Finset.min'_mem (SQ q) h1); exact ⟨hm.1, hm.2.1, hm.2.2.1⟩
      · have hm := Finset.mem_filter.mp (Finset.min'_mem (SX q) h2); exact ⟨hm.1, hm.2.1, hm.2.2.1⟩
      · exact absurd rfl hg1
    have hc := Nat.prime_of_mem_primeFactors hmem.1
    have hcd := Nat.dvd_of_mem_primeFactors hmem.1
    have hcP := C.s1 _ hc hmem.2.1 hmem.2.2 q (hQP q hq) hcd
    exact ⟨hc, hmem.2.1, hmem.2.2, hcd, hcP, two_mul_le hc hmem.2.1 (C.hP q (hQP q hq)).1 (C.hP q (hQP q hq)).2 hcd⟩
  have hgQ1 : ∀ q ∈ Q, g q ∈ Q → g q ≠ 1 := fun q _ hgq h1 => by
    have := (C.hP _ (hQP _ hgq)).1; rw [h1] at this; exact Nat.not_prime_one this
  have hpath := path_bound g β_sharp Q.card Q rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, -, h2⟩ := hgdvd q hq (hgQ1 q hq hgq)
      have := hc.two_le; omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hc3, hd, -, -⟩ := hgdvd q hq (hgQ1 q hq hgq)
      obtain ⟨-, -, -, hd', -, -⟩ := hgdvd q' hq' (he ▸ hgQ1 q hq hgq)
      exact C.s3 _ hc hc2 hc3 q (hQP q hq) q' (hQP q' hq') hd (he ▸ hd'))
    (fun q hq => one_add_le_β_sharp (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, hc2, hc3, hd, -, -⟩ := hgdvd q hq (hgQ1 q hq hgq)
      exact β_sharp_step (C.hP q (hQP q hq)).1 (C.hP q (hQP q hq)).2 (fun e => C.hz (e ▸ hQP q hq)) (hno3 q hq)
        hc hc2 hc3 (hno3 _ hgq) hd)
  set R := Q.filter (fun q => g q ∉ Q)
  have hRQ : ∀ q ∈ R, q ∈ Q := fun q hq => (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ Q := fun q hq => (Finset.mem_filter.mp hq).2
  have hSQ_empty : ∀ q ∈ R, ¬ (SQ q).Nonempty := fun q hq hne => by
    have hgq : g q = (SQ q).min' hne := by dsimp only [g]; rw [dif_pos hne]
    have hm := Finset.mem_filter.mp (Finset.min'_mem (SQ q) hne)
    have hc := Nat.prime_of_mem_primeFactors hm.1
    have hcd := Nat.dvd_of_mem_primeFactors hm.1
    have hcP := C.s1 _ hc hm.2.1 hm.2.2.1 q (hQP q (hRQ q hq)) hcd
    exact hRg q hq (hgq ▸ Finset.mem_filter.mpr ⟨hcP, hm.2.2.2⟩)
  refine ⟨g, R, hpath, fun q hq => ⟨hQP q (hRQ q hq), hQX q (hRQ q hq), hQN q (hRQ q hq)⟩, ?_, ?_, ?_, ?_⟩
  · intro q hq hg1
    refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
    by_cases hc3 : c = 3
    · exact hno3 q (hRQ q hq) (hc3 ▸ hcd)
    · have hpf : c ∈ (q + 1).primeFactors := Nat.mem_primeFactors.mpr ⟨hc, hcd, by omega⟩
      by_cases hcX : c ∈ X
      · have hne : (SX q).Nonempty := ⟨c, Finset.mem_filter.mpr ⟨hpf, hc2, hc3, hcX⟩⟩
        have hgq : g q = (SX q).min' hne := by dsimp only [g]; rw [dif_neg (hSQ_empty q hq), dif_pos hne]
        have hm := Finset.mem_filter.mp (Finset.min'_mem (SX q) hne)
        have hcp := Nat.prime_of_mem_primeFactors hm.1
        rw [hgq] at hg1; rw [hg1] at hcp; exact Nat.not_prime_one hcp
      · exact hSQ_empty q hq ⟨c, Finset.mem_filter.mpr ⟨hpf, hc2, hc3, hcX⟩⟩
  · intro q hq hg1
    obtain ⟨hc, hc2, hc3, hcd, hcP, -⟩ := hgdvd q (hRQ q hq) hg1
    have hcX : g q ∈ X := by by_contra hcX; exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    have hop : g q ∈ opens X := mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr (fun e => C.hc547 q (hQP q (hRQ q hq)) (e ▸ hcd)),
      fun x hx hcx => hQX q (hRQ q hq) ((C.s3 _ hc hc2 hc3 q (hQP q (hRQ q hq)) x (b.xP x hx) hcd hcx) ▸ hx)⟩
    obtain ⟨e, he, hec⟩ := b.op _ hop
    exact List.mem_map.mpr ⟨e, he, hec⟩
  · intro q hq q' hq' hg1 he
    obtain ⟨hc, hc2, hc3, hd, -, -⟩ := hgdvd q (hRQ q hq) hg1
    obtain ⟨-, -, -, hd', -, -⟩ := hgdvd q' (hRQ q' hq') (he ▸ hg1)
    exact C.s3 _ hc hc2 hc3 q (hQP q (hRQ q hq)) q' (hQP q' (hRQ q' hq')) hd (he ▸ hd')
  · intro q hq e he hge
    have hg1 : g q ≠ 1 := by
      have hp := (C.hP _ (b.xP _ (b.oq e he).1)).1
      rw [hge]; exact hp.ne_one
    obtain ⟨hc, hc2, hc3, hcd, -, -⟩ := hgdvd q (hRQ q hq) hg1
    have hSXne : (SX q).Nonempty := by
      by_contra hempty
      have : g q = 1 := by dsimp only [g]; rw [dif_neg (hSQ_empty q hq), dif_neg hempty]
      exact hg1 this
    have hgq_min : g q = (SX q).min' hSXne := by
      dsimp only [g]; rw [dif_neg (hSQ_empty q hq), dif_pos hSXne]
    by_cases hother : ∃ c : ℕ, c.Prime ∧ c ≠ 2 ∧ c ≠ 3 ∧ c ≠ e.1 ∧ c ∣ q + 1
    · right
      obtain ⟨c, hcp, hc2', hc3', hce, hcd'⟩ := hother
      have hpf : c ∈ (q + 1).primeFactors := Nat.mem_primeFactors.mpr ⟨hcp, hcd', by omega⟩
      have hcX : c ∈ X := by
        by_contra hcX
        exact hSQ_empty q hq ⟨c, Finset.mem_filter.mpr ⟨hpf, hc2', hc3', hcX⟩⟩
      have hcSX : c ∈ SX q := Finset.mem_filter.mpr ⟨hpf, hc2', hc3', hcX⟩
      have he_le_c : e.1 ≤ c := by rw [← hge, hgq_min]; exact Finset.min'_le (SX q) c hcSX
      have he_lt_c : e.1 < c := lt_of_le_of_ne he_le_c (Ne.symm hce)
      have hop : c ∈ opens X := mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr (fun heq => C.hc547 q (hQP q (hRQ q hq)) (heq ▸ hcd')),
        fun x hx hcx => hQX q (hRQ q hq) ((C.s3 _ hcp hc2' hc3' q (hQP q (hRQ q hq)) x (b.xP x hx) hcd' hcx) ▸ hx)⟩
      obtain ⟨e', he', he'c⟩ := b.op c hop
      refine ⟨e', he', he'c ▸ he_lt_c, ?_⟩
      have hqodd : q % 2 = 1 := (C.hP q (hQP q (hRQ q hq))).1.eq_two_or_odd.resolve_left (C.hP q (hQP q (hRQ q hq))).2
      have h2dvd : 2 ∣ q + 1 := ⟨(q + 1) / 2, by omega⟩
      have he_dvd : e.1 ∣ q + 1 := hge ▸ hcd
      have hcop1 : Nat.Coprime 2 e.1 := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ((hge ▸ hc).eq_two_or_odd.resolve_left (hge ▸ hc2)))
      have h2e : 2 * e.1 ∣ q + 1 := hcop1.mul_dvd_of_dvd_of_dvd h2dvd he_dvd
      have hcop2 : Nat.Coprime (2 * e.1) c := Nat.Coprime.mul_left
        ((Nat.coprime_primes Nat.prime_two hcp).mpr (Ne.symm hc2'))
        ((Nat.coprime_primes (hge ▸ hc) hcp).mpr (Ne.symm hce))
      have h2ec : 2 * e.1 * c ∣ q + 1 := hcop2.mul_dvd_of_dvd_of_dvd h2e hcd'
      have hle : 2 * e.1 * c ≤ q + 1 := Nat.le_of_dvd (by omega) h2ec
      rw [he'c]; omega
    · left
      have he_dvd : e.1 ∣ q + 1 := hge ▸ hcd
      obtain ⟨u, hu⟩ := he_dvd
      have hpow : ∃ a, u = 2 ^ a := by
        refine two_pow_of_no_odd_prime fun c hcp hc2' hcu => ?_
        have hcd' : c ∣ q + 1 := hu ▸ hcu.mul_left e.1
        by_cases hc3' : c = 3
        · exact hno3 q (hRQ q hq) (hc3' ▸ hcd')
        · have hce : c = e.1 := by
            by_contra hne; exact hother ⟨c, hcp, hc2', hc3', hne, hcd'⟩
          have hsq : e.1 * e.1 ∣ q + 1 := by rw [hu]; exact Nat.mul_dvd_mul_left e.1 (hce ▸ hcu)
          exact C.s6 e.1 (hge ▸ hc) (hge ▸ hc2) (hge ▸ hc3) q (hQP q (hRQ q hq)) hsq
      obtain ⟨a, ha⟩ := hpow
      have ha1 : 1 ≤ a := by
        by_contra h0
        have ha0 : a = 0 := by omega
        rw [ha0, pow_zero] at ha
        have hqodd : q % 2 = 1 := (C.hP q (hQP q (hRQ q hq))).1.eq_two_or_odd.resolve_left (C.hP q (hQP q (hRQ q hq))).2
        have heodd : e.1 % 2 = 1 := (hge ▸ hc).eq_two_or_odd.resolve_left (hge ▸ hc2)
        rw [ha, mul_one] at hu; omega
      exact ⟨a, ha1, by rw [hu, ha, mul_comm]⟩



def mod3Step (N PN : ℕ) : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (1, 1)
  | [(q, pq)] => mod3Pair 0 (liftQ N PN q pq)
  | (q, pq) :: (q2, _) :: _ =>
    cond (Nat.ble (2 * (q * q2) - 1) N) (N + 1, N - 1) (mod3Pair (2 * (q * q2) - 1) (liftQ N PN q pq))

def gcd3Step (N PN : ℕ) (F : List ℕ) : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (1, 1)
  | [(q, pq)] => gcd3Pair F 0 3 (liftQ N PN q pq)
  | (q, pq) :: (q2, _) :: _ =>
    cond (Nat.ble (2 * (q * q2) - 1) N) (N + 1, N - 1) (gcd3Pair F (2 * (q * q2) - 1) 3 (liftQ N PN q pq))

def stepProd (step : List (ℕ × ℕ) → ℕ × ℕ) : List (ℕ × ℕ) → ℚ
  | [] => 1
  | e :: rest => (((step (e :: rest)).1 : ℚ) / ((step (e :: rest)).2 : ℚ)) * stepProd step rest

theorem lowMod3Loop_lt (N PN : ℕ) : ∀ (T : List (ℕ × ℕ)) (num den : ℕ), 0 < den →
    (∀ (e : ℕ × ℕ) (rest : List (ℕ × ℕ)), (e :: rest).Sublist T → 0 < (mod3Step N PN (e :: rest)).2) →
    lowMod3Loop N PN T num den = true →
    ((num : ℚ) / (den : ℚ)) * stepProd (mod3Step N PN) T < 1
  | [], num, den, hden, _, h => by
    have h0 : lowMod3Loop N PN [] num den = Nat.blt num den := rfl
    rw [h0] at h; rw [stepProd, mul_one, div_lt_one (by exact_mod_cast hden)]
    exact_mod_cast Nat.blt_eq.mp h
  | [(q, pq)], num, den, hden, hpos, h => by
    have h0 : lowMod3Loop N PN [(q, pq)] num den =
        Nat.blt (num * (mod3Pair 0 (liftQ N PN q pq)).1) (den * (mod3Pair 0 (liftQ N PN q pq)).2) := by
      unfold lowMod3Loop; rcases mod3Pair 0 (liftQ N PN q pq) with ⟨fn, fd⟩; rfl
    rw [h0] at h
    have hfd : 0 < (mod3Pair 0 (liftQ N PN q pq)).2 := hpos (q, pq) [] (List.Sublist.refl _)
    have hlt := Nat.blt_eq.mp h
    have hsp : stepProd (mod3Step N PN) [(q, pq)] =
        ((mod3Pair 0 (liftQ N PN q pq)).1 : ℚ) / ((mod3Pair 0 (liftQ N PN q pq)).2 : ℚ) := by
      simp [stepProd, mod3Step]
    rw [hsp, div_mul_div_comm, div_lt_one (by exact_mod_cast Nat.mul_pos hden hfd)]
    exact_mod_cast hlt
  | (q, pq) :: (q2, pq2) :: rest, num, den, hden, hpos, h => by
    have h0 : lowMod3Loop N PN ((q, pq) :: (q2, pq2) :: rest) num den =
        cond (Nat.ble (2 * (q * q2) - 1) N)
          (lowMod3Loop N PN ((q2, pq2) :: rest) (num * (N + 1)) (den * (N - 1)))
          (lowMod3Loop N PN ((q2, pq2) :: rest) (num * (mod3Pair (2 * (q * q2) - 1) (liftQ N PN q pq)).1)
            (den * (mod3Pair (2 * (q * q2) - 1) (liftQ N PN q pq)).2)) := by
      conv_lhs => unfold lowMod3Loop
      change cond (Nat.ble (2 * (q * q2) - 1) N) _ _ = _
      cases Nat.ble (2 * (q * q2) - 1) N
      · rw [cond_false, cond_false]; rcases mod3Pair (2 * (q * q2) - 1) (liftQ N PN q pq) with ⟨fn, fd⟩; rfl
      · rfl
    rw [h0] at h
    have hstep_pos : 0 < (mod3Step N PN ((q, pq) :: (q2, pq2) :: rest)).2 := hpos _ _ (List.Sublist.refl _)
    have htail_pos : ∀ (e : ℕ × ℕ) (r : List (ℕ × ℕ)), (e :: r).Sublist ((q2, pq2) :: rest) →
        0 < (mod3Step N PN (e :: r)).2 := fun e r hs => hpos e r (List.Sublist.cons _ hs)
    have hstep_def : mod3Step N PN ((q, pq) :: (q2, pq2) :: rest) =
        cond (Nat.ble (2 * (q * q2) - 1) N) (N + 1, N - 1) (mod3Pair (2 * (q * q2) - 1) (liftQ N PN q pq)) := rfl
    rw [stepProd, hstep_def]; rw [hstep_def] at hstep_pos
    cases hb : Nat.ble (2 * (q * q2) - 1) N
    · rw [hb, cond_false] at h hstep_pos; rw [cond_false]
      have ih := lowMod3Loop_lt N PN ((q2, pq2) :: rest) _ _ (Nat.mul_pos hden hstep_pos) htail_pos h
      have e : (num : ℚ) / (den : ℚ) *
          ((((mod3Pair (2 * (q * q2) - 1) (liftQ N PN q pq)).1 : ℚ) /
            ((mod3Pair (2 * (q * q2) - 1) (liftQ N PN q pq)).2 : ℚ)) *
            stepProd (mod3Step N PN) ((q2, pq2) :: rest)) =
          ((num * (mod3Pair (2 * (q * q2) - 1) (liftQ N PN q pq)).1 : ℕ) : ℚ) /
            ((den * (mod3Pair (2 * (q * q2) - 1) (liftQ N PN q pq)).2 : ℕ) : ℚ) *
            stepProd (mod3Step N PN) ((q2, pq2) :: rest) := by push_cast; ring
      rw [e]; exact ih
    · rw [hb, cond_true] at h hstep_pos; rw [cond_true]
      have ih := lowMod3Loop_lt N PN ((q2, pq2) :: rest) _ _ (Nat.mul_pos hden hstep_pos) htail_pos h
      have e : (num : ℚ) / (den : ℚ) *
          ((((N + 1 : ℕ) : ℚ) / ((N - 1 : ℕ) : ℚ)) * stepProd (mod3Step N PN) ((q2, pq2) :: rest)) =
          ((num * (N + 1) : ℕ) : ℚ) / ((den * (N - 1) : ℕ) : ℚ) *
            stepProd (mod3Step N PN) ((q2, pq2) :: rest) := by push_cast; ring
      rw [e]; exact ih

theorem lowGcd3Loop_lt (N PN : ℕ) (F : List ℕ) : ∀ (T : List (ℕ × ℕ)) (num den : ℕ), 0 < den →
    (∀ (e : ℕ × ℕ) (rest : List (ℕ × ℕ)), (e :: rest).Sublist T → 0 < (gcd3Step N PN F (e :: rest)).2) →
    lowGcd3Loop N PN F T num den = true →
    ((num : ℚ) / (den : ℚ)) * stepProd (gcd3Step N PN F) T < 1
  | [], num, den, hden, _, h => by
    have h0 : lowGcd3Loop N PN F [] num den = Nat.blt num den := rfl
    rw [h0] at h; rw [stepProd, mul_one, div_lt_one (by exact_mod_cast hden)]
    exact_mod_cast Nat.blt_eq.mp h
  | [(q, pq)], num, den, hden, hpos, h => by
    have h0 : lowGcd3Loop N PN F [(q, pq)] num den =
        Nat.blt (num * (gcd3Pair F 0 3 (liftQ N PN q pq)).1) (den * (gcd3Pair F 0 3 (liftQ N PN q pq)).2) := by
      unfold lowGcd3Loop; rcases gcd3Pair F 0 3 (liftQ N PN q pq) with ⟨fn, fd⟩; rfl
    rw [h0] at h
    have hfd : 0 < (gcd3Pair F 0 3 (liftQ N PN q pq)).2 := hpos (q, pq) [] (List.Sublist.refl _)
    have hlt := Nat.blt_eq.mp h
    have hsp : stepProd (gcd3Step N PN F) [(q, pq)] =
        ((gcd3Pair F 0 3 (liftQ N PN q pq)).1 : ℚ) / ((gcd3Pair F 0 3 (liftQ N PN q pq)).2 : ℚ) := by
      simp [stepProd, gcd3Step]
    rw [hsp, div_mul_div_comm, div_lt_one (by exact_mod_cast Nat.mul_pos hden hfd)]
    exact_mod_cast hlt
  | (q, pq) :: (q2, pq2) :: rest, num, den, hden, hpos, h => by
    have h0 : lowGcd3Loop N PN F ((q, pq) :: (q2, pq2) :: rest) num den =
        cond (Nat.ble (2 * (q * q2) - 1) N)
          (lowGcd3Loop N PN F ((q2, pq2) :: rest) (num * (N + 1)) (den * (N - 1)))
          (lowGcd3Loop N PN F ((q2, pq2) :: rest) (num * (gcd3Pair F (2 * (q * q2) - 1) 3 (liftQ N PN q pq)).1)
            (den * (gcd3Pair F (2 * (q * q2) - 1) 3 (liftQ N PN q pq)).2)) := by
      conv_lhs => unfold lowGcd3Loop
      change cond (Nat.ble (2 * (q * q2) - 1) N) _ _ = _
      cases Nat.ble (2 * (q * q2) - 1) N
      · rw [cond_false, cond_false]; rcases gcd3Pair F (2 * (q * q2) - 1) 3 (liftQ N PN q pq) with ⟨fn, fd⟩; rfl
      · rfl
    rw [h0] at h
    have hstep_pos : 0 < (gcd3Step N PN F ((q, pq) :: (q2, pq2) :: rest)).2 := hpos _ _ (List.Sublist.refl _)
    have htail_pos : ∀ (e : ℕ × ℕ) (r : List (ℕ × ℕ)), (e :: r).Sublist ((q2, pq2) :: rest) →
        0 < (gcd3Step N PN F (e :: r)).2 := fun e r hs => hpos e r (List.Sublist.cons _ hs)
    have hstep_def : gcd3Step N PN F ((q, pq) :: (q2, pq2) :: rest) =
        cond (Nat.ble (2 * (q * q2) - 1) N) (N + 1, N - 1) (gcd3Pair F (2 * (q * q2) - 1) 3 (liftQ N PN q pq)) := rfl
    rw [stepProd, hstep_def]; rw [hstep_def] at hstep_pos
    cases hb : Nat.ble (2 * (q * q2) - 1) N
    · rw [hb, cond_false] at h hstep_pos; rw [cond_false]
      have ih := lowGcd3Loop_lt N PN F ((q2, pq2) :: rest) _ _ (Nat.mul_pos hden hstep_pos) htail_pos h
      have e : (num : ℚ) / (den : ℚ) *
          ((((gcd3Pair F (2 * (q * q2) - 1) 3 (liftQ N PN q pq)).1 : ℚ) /
            ((gcd3Pair F (2 * (q * q2) - 1) 3 (liftQ N PN q pq)).2 : ℚ)) *
            stepProd (gcd3Step N PN F) ((q2, pq2) :: rest)) =
          ((num * (gcd3Pair F (2 * (q * q2) - 1) 3 (liftQ N PN q pq)).1 : ℕ) : ℚ) /
            ((den * (gcd3Pair F (2 * (q * q2) - 1) 3 (liftQ N PN q pq)).2 : ℕ) : ℚ) *
            stepProd (gcd3Step N PN F) ((q2, pq2) :: rest) := by push_cast; ring
      rw [e]; exact ih
    · rw [hb, cond_true] at h hstep_pos; rw [cond_true]
      have ih := lowGcd3Loop_lt N PN F ((q2, pq2) :: rest) _ _ (Nat.mul_pos hden hstep_pos) htail_pos h
      have e : (num : ℚ) / (den : ℚ) *
          ((((N + 1 : ℕ) : ℚ) / ((N - 1 : ℕ) : ℚ)) * stepProd (gcd3Step N PN F) ((q2, pq2) :: rest)) =
          ((num * (N + 1) : ℕ) : ℚ) / ((den * (N - 1) : ℕ) : ℚ) *
            stepProd (gcd3Step N PN F) ((q2, pq2) :: rest) := by push_cast; ring
      rw [e]; exact ih

theorem suffix_mem_gt : ∀ {T : List (ℕ × ℕ)}, T.Pairwise (fun a b => a.1 < b.1) →
    ∀ {e : ℕ × ℕ} {rest : List (ℕ × ℕ)}, (e :: rest) <:+ T →
    ∀ e' ∈ T, e.1 < e'.1 → e' ∈ rest := by
  intro T
  induction T with
  | nil => intro _ _ _ hs; exact absurd (List.IsSuffix.length_le hs) (by simp)
  | cons a t ih =>
    intro hsort e rest hs e' he' hlt
    rw [List.pairwise_cons] at hsort
    rcases List.suffix_cons_iff.mp hs with heq | hs'
    · injection heq with h1 h2; subst h1; subst h2
      rcases List.mem_cons.mp he' with rfl | he'
      · omega
      · exact he'
    · rcases List.mem_cons.mp he' with rfl | he'
      · have hem : e ∈ t := hs'.subset List.mem_cons_self
        have := hsort.1 e hem; omega
      · exact ih hsort.2 hs' e' he' hlt

theorem list_prod_bound_suffix {R : Finset ℕ} {g : ℕ → ℕ}
    (hinj : ∀ q ∈ R, ∀ q' ∈ R, g q ≠ 1 → g q = g q' → q = q')
    (hβ0 : ∀ q ∈ R, 0 ≤ β_sharp q)
    (step : List (ℕ × ℕ) → ℕ × ℕ) :
    ∀ (T : List (ℕ × ℕ)), T.Pairwise (fun a b => a.1 < b.1) →
    (∀ e ∈ T, e.1 ≠ 1) →
    (∀ (e : ℕ × ℕ) (rest : List (ℕ × ℕ)), (e :: rest) <:+ T →
      0 < (step (e :: rest)).2 ∧
      (1 : ℚ) ≤ ((step (e :: rest)).1 : ℚ) / ((step (e :: rest)).2 : ℚ) ∧
      (∀ q ∈ R, g q = e.1 → β_sharp q ≤ ((step (e :: rest)).1 : ℚ) / ((step (e :: rest)).2 : ℚ))) →
    ∏ q ∈ R.filter (fun q => g q ∈ T.map Prod.fst), β_sharp q ≤ stepProd step T ∧
    0 ≤ stepProd step T := by
  intro T
  induction T with
  | nil => intro _ _ _; simp [stepProd]
  | cons e rest ih =>
    intro hsort hne1 hstep
    rw [List.pairwise_cons] at hsort
    have hs := hstep e rest (List.suffix_refl _)
    have hnotmem : e.1 ∉ rest.map Prod.fst := by
      intro hm; obtain ⟨b, hb, hbe⟩ := List.mem_map.mp hm
      have := hsort.1 b hb; omega
    have hpart : R.filter (fun q => g q ∈ (e :: rest).map Prod.fst) =
        R.filter (fun q => g q = e.1) ∪ R.filter (fun q => g q ∈ rest.map Prod.fst) := by
      ext q; simp only [List.map_cons, List.mem_cons, Finset.mem_filter, Finset.mem_union]; tauto
    have hdisj : Disjoint (R.filter (fun q => g q = e.1)) (R.filter (fun q => g q ∈ rest.map Prod.fst)) := by
      refine Finset.disjoint_left.mpr fun q h1 h2 => ?_
      exact hnotmem ((Finset.mem_filter.mp h1).2 ▸ (Finset.mem_filter.mp h2).2)
    rw [hpart, Finset.prod_union hdisj, stepProd]
    have hhead : ∏ q ∈ R.filter (fun q => g q = e.1), β_sharp q ≤
        ((step (e :: rest)).1 : ℚ) / ((step (e :: rest)).2 : ℚ) := by
      by_cases hne : (R.filter (fun q => g q = e.1)).Nonempty
      · obtain ⟨q, hq⟩ := hne
        have hsing : R.filter (fun q => g q = e.1) = {q} := by
          ext q'; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · intro ⟨hq'R, hq'g⟩
            have ⟨hqR, hqg⟩ := Finset.mem_filter.mp hq
            exact hinj q' hq'R q hqR (hq'g ▸ hne1 e List.mem_cons_self) (hq'g.trans hqg.symm)
          · rintro rfl; exact Finset.mem_filter.mp hq
        rw [hsing, Finset.prod_singleton]
        exact hs.2.2 q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]
        exact hs.2.1
    obtain ⟨htail, htail_nn⟩ := ih hsort.2 (fun x hx => hne1 x (List.mem_cons_of_mem _ hx))
      (fun x r hsuf => hstep x r (hsuf.trans (List.suffix_cons e rest)))
    have htail0 : 0 ≤ ∏ q ∈ R.filter (fun q => g q ∈ rest.map Prod.fst), β_sharp q :=
      Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp hq).1
    have hs0 : (0 : ℚ) ≤ ((step (e :: rest)).1 : ℚ) / ((step (e :: rest)).2 : ℚ) := le_trans zero_le_one hs.2.1
    exact ⟨mul_le_mul hhead htail htail0 hs0, mul_nonneg hs0 htail_nn⟩

theorem lowOkBoundary_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu ng : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hcl : ∀ p ∈ P, p < N → p ∈ X)
    (hchk : lowOkBoundary OQ F S Pi N PN ng = true) : False := by
  rw [lowOkBoundary_eq, Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true] at hchk
  obtain ⟨hN8, hfast | hrest⟩ := hchk
  · exact lowOkFast_kill C b hcl hN8 (Nat.blt_eq.mp hfast)
  · rw [Bool.and_eq_true, Nat.beq_eq, Bool.or_eq_true] at hrest
    obtain ⟨hled0, hmod_or_gcd⟩ := hrest
    obtain ⟨g, R, hpath, hRinfo, hR0pow, hR1oq, hinj, hR1dich⟩ := led0_setup C b hcl hled0
    set SOQ := sortOQ OQ
    have hSOQ_sort : SOQ.Pairwise (fun a b => a.1 < b.1) := pairwise_sortOQ OQ b.oq_nd
    have hSOQ_mem : ∀ e, e ∈ SOQ ↔ e ∈ OQ := mem_sortOQ OQ
    have hβ0 : ∀ q ∈ R, 0 ≤ β_sharp q := fun q hq => β_sharp_nonneg (C.hP q (hRinfo q hq).1).1.pos
    have hsplitR := Finset.prod_filter_mul_prod_filter_not R (fun q => g q = 1) β_sharp
    obtain ⟨hR0m, hmd⟩ := mPair_bound hN8
      (fun q hq => (C.hP q (hRinfo q (Finset.mem_filter.mp hq).1).1).1)
      (fun q hq => (hRinfo q (Finset.mem_filter.mp hq).1).2.2)
      (fun q hq => hR0pow q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2)
    have hR0le : ∏ q ∈ R.filter (fun q => g q = 1), β_sharp q ≤ (((mPair N).1 : ℚ) / ((mPair N).2 : ℚ)) := by
      have h1 : ∏ q ∈ R.filter (fun q => g q = 1), β_sharp q ≤
          ∏ q ∈ R.filter (fun q => g q = 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
        Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
          (fun q hq => β_sharp_le_B (C.hP q (hRinfo q (Finset.mem_filter.mp hq).1).1).1.two_le)
      exact h1.trans hR0m
    have hR1eq : R.filter (fun q => ¬ g q = 1) = R.filter (fun q => g q ∈ SOQ.map Prod.fst) := by
      ext q; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hqR, hne⟩
        obtain ⟨e, he, heq⟩ := List.mem_map.mp (hR1oq q hqR hne)
        exact ⟨hqR, List.mem_map.mpr ⟨e, (hSOQ_mem e).mpr he, heq⟩⟩
      · rintro ⟨hqR, hm⟩
        refine ⟨hqR, fun h1 => ?_⟩
        obtain ⟨e, he, he1⟩ := List.mem_map.mp hm
        have hp := (C.hP _ (b.xP _ (b.oq e ((hSOQ_mem e).mp he)).1)).1
        rw [he1, h1] at hp; exact Nat.not_prime_one hp
    have hne1 : ∀ e ∈ SOQ, e.1 ≠ 1 := fun e he => (C.hP _ (b.xP _ (b.oq e ((hSOQ_mem e).mp he)).1)).1.ne_one
    have hge2 : ∀ e ∈ SOQ, 2 ≤ e.1 := fun e he => (C.hP _ (b.xP _ (b.oq e ((hSOQ_mem e).mp he)).1)).1.two_le
    have hPipos : 0 < Pi := b.hPi ▸ List.prod_pos (fun x hx => (C.hP x (b.xP x hx)).1.pos)
    have hden_pos : 0 < 2 * 2 ^ 256 * 2187 * Pi * (mPair N).2 := by positivity
    have hlq_ok : ∀ e ∈ SOQ, 4 ≤ liftQ N PN e.1 e.2 ∧
        ∀ q ∈ R, g q = e.1 → (∃ a, 1 ≤ a ∧ q + 1 = 2 ^ a * e.1) →
          ∃ a', q + 1 = 2 ^ a' * liftQ N PN e.1 e.2 := by
      intro e he
      have heO := (hSOQ_mem e).mp he
      have hep := (C.hP _ (b.xP _ (b.oq e heO).1)).1
      obtain ⟨k, hk, hk1, hk2⟩ := (b.oq e heO).2
      have hlift4 : 4 ≤ liftQ N PN e.1 e.2 := by
        have := liftQ_spec b.pn b.pn1 b.pn2 ⟨k, hk⟩ hk1 hk2 (a := N + 1) (by omega)
          (by have h1 : N < 2 ^ (N + 1) := lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by norm_num) (by omega))
              have h2 : 2 ^ (N + 1) ≤ 2 ^ (N + 1) * e.1 := Nat.le_mul_of_pos_right _ hep.pos
              omega)
        omega
      refine ⟨hlift4, fun q hq hge ⟨a, ha1, haeq⟩ => ?_⟩
      have hqN := (hRinfo q hq).2.2
      obtain ⟨⟨b0, hb1, hbeq⟩, -, hble⟩ := liftQ_spec b.pn b.pn1 b.pn2 ⟨k, hk⟩ hk1 hk2 ha1 (by omega)
      have hb_le_a : b0 ≤ a := by
        by_contra hgt
        have : 2 ^ a < 2 ^ b0 := Nat.pow_lt_pow_right (by norm_num) (by omega)
        have : 2 ^ a * e.1 < 2 ^ b0 * e.1 := Nat.mul_lt_mul_of_pos_right this hep.pos
        omega
      refine ⟨a - b0, ?_⟩
      rw [hbeq, haeq, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hb_le_a]
    have hjoint_ok : ∀ (e : ℕ × ℕ) (rest : List (ℕ × ℕ)), (e :: rest) <:+ SOQ →
        ∀ q ∈ R, g q = e.1 →
          (∃ a', q + 1 = 2 ^ a' * liftQ N PN e.1 e.2) ∨
          match rest with
          | [] => False
          | e2 :: _ => 2 * (e.1 * e2.1) - 1 ≤ q := by
      intro e rest hsuf q hq hge
      have he : e ∈ SOQ := hsuf.subset List.mem_cons_self
      rcases hR1dich q hq e ((hSOQ_mem e).mp he) hge with hsolo | ⟨e', he', hlt, hle⟩
      · exact Or.inl ((hlq_ok e he).2 q hq hge hsolo)
      · right
        have he'r := suffix_mem_gt hSOQ_sort hsuf e' ((hSOQ_mem e').mpr he') hlt
        cases rest with
        | nil => exact absurd he'r List.not_mem_nil
        | cons e2 t =>
          have hsort_suf : (e :: e2 :: t).Pairwise (fun a b => a.1 < b.1) := hSOQ_sort.sublist hsuf.sublist
          have hsort_r := (List.pairwise_cons.mp hsort_suf).2
          have he2le : e2.1 ≤ e'.1 := by
            rcases List.mem_cons.mp he'r with rfl | hm
            · exact le_refl _
            · exact le_of_lt ((List.pairwise_cons.mp hsort_r).1 e' hm)
          have hmul : 2 * (e.1 * e2.1) ≤ 2 * e.1 * e'.1 := by
            rw [← mul_assoc]; exact Nat.mul_le_mul_left _ he2le
          omega
    rcases hmod_or_gcd with hmod | hgcd
    · have hstep_ok : ∀ (e : ℕ × ℕ) (rest : List (ℕ × ℕ)), (e :: rest) <:+ SOQ →
          0 < (mod3Step N PN (e :: rest)).2 ∧
          (1 : ℚ) ≤ ((mod3Step N PN (e :: rest)).1 : ℚ) / ((mod3Step N PN (e :: rest)).2 : ℚ) ∧
          (∀ q ∈ R, g q = e.1 → β_sharp q ≤ ((mod3Step N PN (e :: rest)).1 : ℚ) / ((mod3Step N PN (e :: rest)).2 : ℚ)) := by
        intro e rest hsuf
        have he : e ∈ SOQ := hsuf.subset List.mem_cons_self
        have hlv4 := (hlq_ok e he).1
        cases rest with
        | nil =>
          unfold mod3Step
          have hm := mod3Pair_spec (Ljoint := 0) (v := liftQ N PN e.1 e.2) hlv4 (Or.inl rfl)
          refine ⟨hm.1, hm.2.1, fun q hq hge => ?_⟩
          have hqP := (hRinfo q hq).1
          rcases hjoint_ok e [] hsuf q hq hge with hs | hf
          · exact hm.2.2 q (C.hP q hqP).1 (fun h3 => C.hz (h3 ▸ hqP)) (Or.inl hs)
          · exact False.elim hf
        | cons e2 t =>
          have he2 : e2 ∈ SOQ := hsuf.subset (List.mem_cons_of_mem _ List.mem_cons_self)
          have he_ge := hge2 e he; have he2_ge := hge2 e2 he2
          have h4 : 4 ≤ e.1 * e2.1 := by nlinarith
          have hLj4 : 4 ≤ 2 * (e.1 * e2.1) - 1 := by omega
          rcases e with ⟨q, pq⟩; rcases e2 with ⟨q2, pq2⟩
          unfold mod3Step
          dsimp only at he he2 he_ge he2_ge h4 hLj4 hlv4 ⊢
          cases hb : Nat.ble (2 * (q * q2) - 1) N
          · rw [cond_false]
            have hm := mod3Pair_spec (Ljoint := 2 * (q * q2) - 1) (v := liftQ N PN q pq) hlv4 (Or.inr hLj4)
            refine ⟨hm.1, hm.2.1, fun q' hq' hge => ?_⟩
            have hqP := (hRinfo q' hq').1
            rcases hjoint_ok (q, pq) ((q2, pq2) :: t) hsuf q' hq' hge with hs | hj
            · exact hm.2.2 q' (C.hP q' hqP).1 (fun h3 => C.hz (h3 ▸ hqP)) (Or.inl hs)
            · exact hm.2.2 q' (C.hP q' hqP).1 (fun h3 => C.hz (h3 ▸ hqP)) (Or.inr ⟨by omega, hj⟩)
          · rw [cond_true]
            have hsub : ((N - 1 : ℕ) : ℚ) = (N : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
            have hNq : (8 : ℚ) ≤ N := by exact_mod_cast hN8
            refine ⟨by omega, ?_, fun q' hq' _ => ?_⟩
            · rw [Nat.cast_succ, hsub, le_div_iff₀ (by linarith)]; linarith
            · rw [Nat.cast_succ, hsub]
              exact (β_sharp_le_B (C.hP q' (hRinfo q' hq').1).1.two_le).trans (B_anti (by omega) (hRinfo q' hq').2.2)
      obtain ⟨hR1le, hsp0⟩ := list_prod_bound_suffix hinj hβ0 (mod3Step N PN) SOQ hSOQ_sort hne1 hstep_ok
      have hstep_pos_sub : ∀ (e : ℕ × ℕ) (r : List (ℕ × ℕ)), (e :: r).Sublist SOQ → 0 < (mod3Step N PN (e :: r)).2 := by
        intro e r hs
        have he : e ∈ SOQ := hs.subset List.mem_cons_self
        have hlv4 := (hlq_ok e he).1
        cases r with
        | nil => exact (mod3Pair_spec (Ljoint := 0) hlv4 (Or.inl rfl)).1
        | cons e2 t =>
          have he2 : e2 ∈ SOQ := hs.subset (List.mem_cons_of_mem _ List.mem_cons_self)
          have he_ge := hge2 e he; have he2_ge := hge2 e2 he2
          have h4 : 4 ≤ e.1 * e2.1 := by nlinarith
          rcases e with ⟨q, pq⟩; rcases e2 with ⟨q2, pq2⟩
          unfold mod3Step
          dsimp only at h4 hlv4 ⊢
          cases Nat.ble (2 * (q * q2) - 1) N
          · rw [cond_false]; exact (mod3Pair_spec (Ljoint := 2 * (q * q2) - 1) hlv4 (Or.inr (by omega))).1
          · rw [cond_true]; omega
      have hlt := lowMod3Loop_lt N PN SOQ _ _ hden_pos hstep_pos_sub hmod
      have hRle : ∏ q ∈ R, β_sharp q ≤ (((mPair N).1 : ℚ) / ((mPair N).2 : ℚ)) * stepProd (mod3Step N PN) SOQ := by
        rw [← hsplitR, hR1eq]
        exact mul_le_mul hR0le hR1le (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      exact contra_from_bound C b hmd (hpath.trans hRle) hsp0 hlt
    · rw [Bool.and_eq_true] at hgcd
      have hstep_ok : ∀ (e : ℕ × ℕ) (rest : List (ℕ × ℕ)), (e :: rest) <:+ SOQ →
          0 < (gcd3Step N PN F (e :: rest)).2 ∧
          (1 : ℚ) ≤ ((gcd3Step N PN F (e :: rest)).1 : ℚ) / ((gcd3Step N PN F (e :: rest)).2 : ℚ) ∧
          (∀ q ∈ R, g q = e.1 → β_sharp q ≤ ((gcd3Step N PN F (e :: rest)).1 : ℚ) / ((gcd3Step N PN F (e :: rest)).2 : ℚ)) := by
        intro e rest hsuf
        have he : e ∈ SOQ := hsuf.subset List.mem_cons_self
        have hlv4 := (hlq_ok e he).1
        cases rest with
        | nil =>
          unfold gcd3Step
          have hg3 := gcd3Pair_spec C b.fX 0 (Or.inl rfl) 3 (liftQ N PN e.1 e.2) hlv4
          refine ⟨hg3.1, hg3.2.1, fun q hq hge => ?_⟩
          rcases hjoint_ok e [] hsuf q hq hge with hs | hf
          · exact hg3.2.2 q (hRinfo q hq).1 (hRinfo q hq).2.1 (Or.inl hs)
          · exact False.elim hf
        | cons e2 t =>
          have he2 : e2 ∈ SOQ := hsuf.subset (List.mem_cons_of_mem _ List.mem_cons_self)
          have he_ge := hge2 e he; have he2_ge := hge2 e2 he2
          have h4 : 4 ≤ e.1 * e2.1 := by nlinarith
          have hLj4 : 4 ≤ 2 * (e.1 * e2.1) - 1 := by omega
          rcases e with ⟨q, pq⟩; rcases e2 with ⟨q2, pq2⟩
          unfold gcd3Step
          dsimp only at he he2 he_ge he2_ge h4 hLj4 hlv4 ⊢
          cases hb : Nat.ble (2 * (q * q2) - 1) N
          · rw [cond_false]
            have hg3 := gcd3Pair_spec C b.fX (2 * (q * q2) - 1) (Or.inr hLj4) 3 (liftQ N PN q pq) hlv4
            refine ⟨hg3.1, hg3.2.1, fun q' hq' hge => ?_⟩
            rcases hjoint_ok (q, pq) ((q2, pq2) :: t) hsuf q' hq' hge with hs | hj
            · exact hg3.2.2 q' (hRinfo q' hq').1 (hRinfo q' hq').2.1 (Or.inl hs)
            · exact hg3.2.2 q' (hRinfo q' hq').1 (hRinfo q' hq').2.1 (Or.inr ⟨by omega, hj⟩)
          · rw [cond_true]
            have hsub : ((N - 1 : ℕ) : ℚ) = (N : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
            have hNq : (8 : ℚ) ≤ N := by exact_mod_cast hN8
            refine ⟨by omega, ?_, fun q' hq' _ => ?_⟩
            · rw [Nat.cast_succ, hsub, le_div_iff₀ (by linarith)]; linarith
            · rw [Nat.cast_succ, hsub]
              exact (β_sharp_le_B (C.hP q' (hRinfo q' hq').1).1.two_le).trans (B_anti (by omega) (hRinfo q' hq').2.2)
      obtain ⟨hR1le, hsp0⟩ := list_prod_bound_suffix hinj hβ0 (gcd3Step N PN F) SOQ hSOQ_sort hne1 hstep_ok
      have hstep_pos_sub : ∀ (e : ℕ × ℕ) (r : List (ℕ × ℕ)), (e :: r).Sublist SOQ → 0 < (gcd3Step N PN F (e :: r)).2 := by
        intro e r hs
        have he : e ∈ SOQ := hs.subset List.mem_cons_self
        have hlv4 := (hlq_ok e he).1
        cases r with
        | nil => exact (gcd3Pair_spec C b.fX 0 (Or.inl rfl) 3 _ hlv4).1
        | cons e2 t =>
          have he2 : e2 ∈ SOQ := hs.subset (List.mem_cons_of_mem _ List.mem_cons_self)
          have he_ge := hge2 e he; have he2_ge := hge2 e2 he2
          have h4 : 4 ≤ e.1 * e2.1 := by nlinarith
          rcases e with ⟨q, pq⟩; rcases e2 with ⟨q2, pq2⟩
          unfold gcd3Step
          dsimp only at h4 hlv4 ⊢
          cases Nat.ble (2 * (q * q2) - 1) N
          · rw [cond_false]; exact (gcd3Pair_spec C b.fX (2 * (q * q2) - 1) (Or.inr (by omega)) 3 _ hlv4).1
          · rw [cond_true]; omega
      have hlt := lowGcd3Loop_lt N PN F SOQ _ _ hden_pos hstep_pos_sub hgcd.2
      have hRle : ∏ q ∈ R, β_sharp q ≤ (((mPair N).1 : ℚ) / ((mPair N).2 : ℚ)) * stepProd (gcd3Step N PN F) SOQ := by
        rw [← hsplitR, hR1eq]
        exact mul_le_mul hR0le hR1le (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      exact contra_from_bound C b hmd (hpath.trans hRle) hsp0 hlt



theorem win_cl {P : Finset ℕ} {X : List ℕ} {N PN fu : ℕ} {F : List ℕ} {OQ : List (ℕ × ℕ)} {S Pi : ℕ}
    {l : List ℕ} (hN : 1 ≤ N) (w : Win P X N PN fu F OQ S Pi l) : ∀ p ∈ P, p < N → p ∈ X := fun p hp hpN => by
  rcases w.cov p hp (by omega) with h | h
  · exact h
  · have := (w.lb p h).1; omega

theorem win_of_inv {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (hN : 1 ≤ N) (i : Inv P X N PN fu F OQ S Pi) :
    Win P X N PN fu F OQ S Pi (genZ N OQ S 7 1 (2 * PN) []) := by
  have hbnd : ∀ v ∈ genZ N OQ S 7 1 (2 * PN) [], N ≤ v ∧ v + 1 < 2 * N := fun v hv => by
    rcases genZ_bounds N OQ S _ _ _ _ v hv with h | h
    · exact absurd h List.not_mem_nil
    · exact h
  refine ⟨i.base, fun p hp hp2 => ?_, fun x hx => ?_, fun v hv hvX => i.fge v hvX (hbnd v hv).1, hbnd⟩
  · by_cases hpN : p < N
    · exact Or.inl (i.cl p hp hpN)
    · by_cases hpX : p ∈ X
      · exact Or.inl hpX
      · exact Or.inr (cand_mem C i.base i.cl hp hpN hp2 hpX)
  · by_cases hxN : N ≤ x
    · exact Or.inl (i.fge x hx hxN)
    · right; omega

theorem tele_inv {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {l : List ℕ} (w : Win P X N PN fu F OQ S Pi l)
    (hup : upOkA Pi S = false) (hle : advN N ≤ ngap Pi S) :
    Inv P X (ngap Pi S) (pow2Of (ngap Pi S)) (fuOf (ngap Pi S)) (keepGe (ngap Pi S) F) OQ S Pi := by
  have b := w.base
  obtain ⟨hng_ge1, hng_le_cap⟩ := ngap_bounds Pi S
  have hng_lt : ngap Pi S < 2 ^ 128 := by unfold NGAP_CAP at hng_le_cap; omega
  obtain ⟨hpn, hpn1, hpn2⟩ := pow2Of_spec hng_ge1 hng_lt
  have hfu := fuOf_spec hng_le_cap
  refine ⟨⟨b.xP, b.nd, b.hS, b.hPi, b.oq, b.oq_nd, b.op,
    fun x hx => b.fX x ((mem_keepGe _ F x).mp hx).1, hpn, hpn1, hpn2, hfu⟩,
    fun p hp hplt => ?_, fun x hx hxng => ?_⟩
  · by_contra hpX
    have := ngap_le C b hup hp hpX; omega
  · rcases w.xb x hx with h | h
    · exact (mem_keepGe _ F x).mpr ⟨h, hxng⟩
    · rw [advN_eq] at hle; omega

theorem adv_inv {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu ng : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {l : List ℕ} (hN : 1 ≤ N) (w : Win P X N PN fu F OQ S Pi l)
    (hng : ∀ q ∈ P, q ∉ X → ng ≤ q) (hall : ∀ v ∈ l, dead fu ng F v = true) :
    Inv P X (advN N) (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ S Pi := by
  have b := w.base
  obtain ⟨kp, hkp⟩ := b.pn
  have hp1 := b.pn1; have hp2 := b.pn2; have hf := b.hfu
  rw [advN_eq]
  refine ⟨⟨b.xP, b.nd, b.hS, b.hPi, b.oq, b.oq_nd, b.op,
    fun x hx => b.fX x ((mem_keepGe _ F x).mp hx).1, ?_, ?_, ?_, ?_⟩,
    fun p hp hpN => ?_, fun x hx hxN => ?_⟩
  · rw [advP_eq]; cases Nat.ble (2 * PN) (2 * N - 1)
    · rw [cond_false]; exact ⟨kp, hkp⟩
    · rw [cond_true]; exact ⟨kp + 1, by rw [hkp, pow_succ]; ring⟩
  · rw [advP_eq]; cases hb : Nat.ble (2 * PN) (2 * N - 1)
    · rw [cond_false]; omega
    · rw [cond_true]; exact Nat.le_of_ble_eq_true hb
  · rw [advP_eq]; cases hb : Nat.ble (2 * PN) (2 * N - 1)
    · rw [cond_false]; exact ble_false.mp hb
    · rw [cond_true]; omega
  · rw [advFu_eq]; cases hb : Nat.ble (2 * (2 * N - 1)) (256 ^ fu)
    · rw [cond_false, pow_succ]; omega
    · rw [cond_true]; exact Nat.le_of_ble_eq_true hb
  · rcases w.cov p hp (by omega) with h | h
    · exact h
    · exact live_of_mem C hf hng b.fX hp (by omega) (hall p h)
  · rcases w.xb x hx with h | h
    · exact (mem_keepGe _ F x).mpr ⟨h, hxN⟩
    · omega

theorem incl_win {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu ng : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {pre r : List ℕ} {y : ℕ}
    (w : Win P X N PN fu F OQ S Pi (pre ++ y :: r))
    (hng : ∀ q ∈ P, q ∉ X → ng ≤ q) (hpre : ∀ v ∈ pre, dead fu ng F v = true)
    (hy : dead fu ng F y = false) (hyP : y ∈ P) :
    Win P (y :: X) N PN fu F (consO y PN (keepO (y + 1) OQ)) ((y + 1) * S) (y * Pi)
      (keepR y (Nat.gcd (y + 1) Pi) ((y + 1) * S) r) := by
  have b := w.base
  have hyl : y ∈ pre ++ y :: r := List.mem_append.mpr (Or.inr List.mem_cons_self)
  have hrl : ∀ v ∈ r, v ∈ pre ++ y :: r := fun v hv => List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hv))
  obtain ⟨hyN, hy2⟩ := w.lb y hyl
  have hyX : y ∉ X := fun hm => by
    have hF := w.lX y hyl hm
    rw [dead_eq, (memB_iff y F).mpr hF, Bool.or_true, Bool.or_true, Bool.or_true] at hy
    exact absurd hy (by simp)
  obtain ⟨kp, hkp⟩ := b.pn
  have hp1 := b.pn1; have hp2 := b.pn2
  have hXP' : ∀ x ∈ y :: X, x ∈ P := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hyP
    · exact b.xP x hx
  have hnd' : (y :: X).Nodup := List.nodup_cons.mpr ⟨hyX, b.nd⟩
  have hS' : (y + 1) * S = succProd (y :: X) := by rw [succProd_cons, b.hS]
  refine ⟨⟨hXP', hnd', hS', by rw [List.prod_cons, b.hPi], fun e he => ?_, ?_, fun c hc => ?_,
    fun x hx => List.mem_cons_of_mem _ (b.fX x hx), b.pn, b.pn1, b.pn2, b.hfu⟩, fun p hp hpb => ?_,
    fun x hx => ?_, fun v hv hvX => ?_, fun v hv => w.lb v (hrl v ((mem_keepR _ _ _ r v).mp hv).1)⟩
  · rw [consO_eq] at he
    cases hcl : isClosed y
    · rw [hcl, cond_false] at he
      rcases List.mem_cons.mp he with rfl | he
      · refine ⟨List.mem_cons_self, ?_⟩
        cases hb : Nat.ble (2 * PN) y
        · rw [cond_false]; exact ⟨kp, hkp, by omega, by have := ble_false.mp hb; omega⟩
        · rw [cond_true]; have := Nat.le_of_ble_eq_true hb
          exact ⟨kp + 1, by rw [hkp, pow_succ]; ring, this, by omega⟩
      · have h1 := ((mem_keepO _ OQ e).mp he).1
        exact ⟨List.mem_cons_of_mem _ (b.oq e h1).1, (b.oq e h1).2⟩
    · rw [hcl, cond_true] at he
      have h1 := ((mem_keepO _ OQ e).mp he).1
      exact ⟨List.mem_cons_of_mem _ (b.oq e h1).1, (b.oq e h1).2⟩
  · rw [consO_eq]
    cases isClosed y
    · rw [cond_false, List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, nodup_keepO (y + 1) b.oq_nd⟩
      obtain ⟨e, he, hey⟩ := List.mem_map.mp hm
      dsimp only at hey
      exact hyX (hey ▸ (b.oq e ((mem_keepO _ OQ e).mp he).1).1)
    · rw [cond_true]; exact nodup_keepO (y + 1) b.oq_nd
  · obtain ⟨hcm, hcc, hcd⟩ := mem_opens_iff.mp hc
    rw [consO_eq]
    rcases List.mem_cons.mp hcm with rfl | hcX
    · rw [hcc, cond_false]; exact ⟨_, List.mem_cons_self, rfl⟩
    · have hop : c ∈ opens X :=
        mem_opens_iff.mpr ⟨hcX, hcc, fun x hx => hcd x (List.mem_cons_of_mem _ hx)⟩
      obtain ⟨e, he, hec⟩ := b.op c hop
      have hk : e ∈ keepO (y + 1) OQ :=
        (mem_keepO _ OQ e).mpr ⟨he, by rw [hec]; exact hcd y List.mem_cons_self⟩
      cases isClosed y
      · rw [cond_false]; exact ⟨e, List.mem_cons_of_mem _ hk, hec⟩
      · rw [cond_true]; exact ⟨e, hk, hec⟩
  · rcases w.cov p hp hpb with h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · rcases List.mem_append.mp h with h | h
      · exact Or.inl (List.mem_cons_of_mem _ (live_of_mem C b.hfu hng b.fX hp hpb (hpre p h)))
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inl List.mem_cons_self
        · by_cases hpy : p = y
          · exact Or.inl (hpy ▸ List.mem_cons_self)
          · by_cases hpX : p ∈ X
            · exact Or.inl (List.mem_cons_of_mem _ hpX)
            · right
              refine (mem_keepR _ _ _ r p).mpr ⟨h, hpy, ?_, fun hd => ?_⟩
              · by_contra hg
                obtain ⟨c, hc, hcg⟩ := Nat.exists_prime_and_dvd hg
                have hcp : c ∣ p + 1 := hcg.trans (Nat.gcd_dvd_left _ _)
                have hcy : c ∣ y + 1 := (hcg.trans (Nat.gcd_dvd_right _ _)).trans (Nat.gcd_dvd_left _ _)
                have hcPi : c ∣ X.prod := by
                  rw [← b.hPi]; exact (hcg.trans (Nat.gcd_dvd_right _ _)).trans (Nat.gcd_dvd_right _ _)
                obtain ⟨x, hx, hcx⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hc)).mp hcPi
                have hxP := b.xP x hx
                have hcx' : c = x := (Nat.prime_dvd_prime_iff_eq hc (C.hP x hxP).1).mp hcx
                have hcP : c ∈ P := hcx' ▸ hxP
                exact hpy (C.s3 c hc (C.hP c hcP).2 (fun hz => C.hz (hz ▸ hcP)) p hp y hyP hcp hcy)
              · have h4 := prod_mul_dvd hXP' hnd' (T := {p}) (Finset.singleton_subset_iff.mpr hp)
                  (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact fun hm => (List.mem_cons.mp hm).elim hpy hpX)
                rw [Finset.prod_singleton, ← hS'] at h4
                exact C.led (hd.trans h4)
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inr hy2
    · exact w.xb x hx
  · obtain ⟨hvr, hvy, -, -⟩ := (mem_keepR _ _ _ r v).mp hv
    rcases List.mem_cons.mp hvX with h | h
    · exact absurd h hvy
    · exact w.lX v (hrl v hvr) h

theorem excl_win {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu ng : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {pre r : List ℕ} {y : ℕ}
    (w : Win P X N PN fu F OQ S Pi (pre ++ y :: r))
    (hng : ∀ q ∈ P, q ∉ X → ng ≤ q) (hpre : ∀ v ∈ pre, dead fu ng F v = true) (hyP : y ∉ P) :
    Win P X N PN fu F OQ S Pi r := by
  have b := w.base
  have hrl : ∀ v ∈ r, v ∈ pre ++ y :: r := fun v hv => List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hv))
  refine ⟨b, fun p hp hpb => ?_, w.xb, fun v hv hvX => w.lX v (hrl v hv) hvX, fun v hv => w.lb v (hrl v hv)⟩
  rcases w.cov p hp hpb with h | h
  · exact Or.inl h
  · rcases List.mem_append.mp h with h | h
    · exact Or.inl (live_of_mem C b.hfu hng b.fX hp hpb (hpre p h))
    · rcases List.mem_cons.mp h with rfl | h
      · exact absurd hp hyP
      · exact Or.inr h

theorem boundary_step_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List Hole)
    (hh : ∀ Pi N S PN fu F OQ, (Pi, N, S, PN, fu, F, OQ) ∈ holes → ∀ X, Inv P X N PN fu F OQ S Pi → False)
    {X : List ℕ} {N PN fu ng : ℕ} {F : List ℕ} {OQ : List (ℕ × ℕ)} {S Pi : ℕ}
    (hi : Inv P X N PN fu F OQ S Pi)
    (hrec_contra : search holes f N PN fu F OQ S Pi (genZ N OQ S 7 1 (Nat.mul 2 PN) []) = true → False)
    (h : (mustKill N Pi || (lowOkBoundary OQ F S Pi N PN ng ||
      (isHole holes Pi N S PN fu F OQ || search holes f N PN fu F OQ S Pi (genZ N OQ S 7 1 (Nat.mul 2 PN) [])))) = true) :
    False := by
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
  rcases h with hm | hlb | hh' | hrec
  · exact C.hmust_kill N Pi X hi.base.hPi hi.cl hm
  · exact lowOkBoundary_sound C hi.base hi.cl hlb
  · exact hh _ _ _ _ _ _ _ (isHole_mem _ _ _ _ _ _ _ _ hh') X hi
  · exact hrec_contra hrec

theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List Hole)
    (hh : ∀ Pi N S PN fu F OQ, (Pi, N, S, PN, fu, F, OQ) ∈ holes → ∀ X, Inv P X N PN fu F OQ S Pi → False) :
    ∀ (f N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) (l X : List ℕ), 8 ≤ N →
      Win P X N PN fu F OQ S Pi l → search holes f N PN fu F OQ S Pi l = true → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, h => by simp [search] at h
  | f + 1, N, PN, fu, F, OQ, S, Pi, l, X, hN, w, h => by
    unfold search at h
    cases hup : upOkA Pi S
    · rw [hup, Bool.false_or] at h
      have hng_le : ∀ q ∈ P, q ∉ X → ngap Pi S ≤ q := fun q hqP hqX => ngap_le C w.base hup hqP hqX
      cases hng : ngap Pi S with
      | zero => rw [hng] at h; simp at h
      | succ ng0 =>
        rw [hng] at h
        dsimp only at h
        cases htele : Nat.ble (advN N) (ng0 + 1)
        · rw [htele, cond_false, Bool.or_eq_true] at h
          rcases h with hlow | hfl
          · have hcl_max : ∀ p ∈ P, p < maxNat N (ng0 + 1) → p ∈ X := fun p hp hlt => by
              rw [maxNat_eq] at hlt
              rcases lt_max_iff.mp hlt with h1 | h2
              · exact win_cl (by omega) w p hp h1
              · by_contra hpX; have := hng_le p hp hpX; omega
            exact lowOkFast_sound C w.base hcl_max hlow
          · cases hfl_eq : firstLive fu (ng0 + 1) F l with
            | none =>
              rw [hfl_eq] at hfl; dsimp only at hfl
              have hi := adv_inv C (by omega) w (hng ▸ hng_le) (firstLive_none fu (ng0 + 1) F l hfl_eq)
              have hN' : 8 ≤ advN N := by rw [advN_eq]; omega
              cases hn2 : advN N with
              | zero => rw [hn2] at hfl; simp at hfl
              | succ n20 =>
                rw [hn2] at hfl hi hN'; dsimp only at hfl
                cases hpn2 : advP PN (n20 + 1) with
                | zero => rw [hpn2] at hfl; simp at hfl
                | succ pn0 =>
                  cases hfu2 : advFu fu (n20 + 1) with
                  | zero => rw [hpn2, hfu2] at hfl; simp at hfl
                  | succ fu0 =>
                    rw [hpn2, hfu2] at hfl hi; dsimp only at hfl
                    exact boundary_step_sound C holes hh hi
                      (fun hr => sound C holes hh f _ _ _ _ _ _ _ _ X hN' (win_of_inv C (by omega) hi) hr) hfl
            | some yr =>
              rcases yr with ⟨y, r⟩
              rw [hfl_eq] at hfl; dsimp only at hfl
              obtain ⟨pre, hl, hpre, hy⟩ := firstLive_some fu (ng0 + 1) F l y r hfl_eq
              subst hl
              rw [Bool.and_eq_true, Bool.or_eq_true] at hfl
              by_cases hyP : y ∈ P
              · exact sound C holes hh f _ _ _ _ _ _ _ _ (y :: X) hN
                  (incl_win C w (hng ▸ hng_le) hpre hy hyP) hfl.1
              · rcases hfl.2 with hmust | hexcl
                · exact absurd (C.hmust y hmust) hyP
                · exact sound C holes hh f _ _ _ _ _ _ _ _ X hN
                    (excl_win C w (hng ▸ hng_le) hpre hyP) hexcl
        · rw [htele, cond_true] at h
          have hle_tele : advN N ≤ ngap Pi S := hng.symm ▸ Nat.le_of_ble_eq_true htele
          have hi := tele_inv C w hup hle_tele
          have hN' : 8 ≤ ng0 + 1 := by rw [advN_eq] at hle_tele; omega
          rw [hng] at hi
          cases hpn2 : pow2Of (ng0 + 1) with
          | zero => rw [hpn2] at h; simp at h
          | succ pn0 =>
            cases hfu2 : fuOf (ng0 + 1) with
            | zero => rw [hpn2, hfu2] at h; simp at h
            | succ fu0 =>
              rw [hpn2, hfu2] at h hi; dsimp only at h
              exact boundary_step_sound C holes hh hi
                (fun hr => sound C holes hh f _ _ _ _ _ _ _ _ X hN' (win_of_inv C (by omega) hi) hr) h
    · exact up_kill C w.base hup

theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List Hole)
    (hh : ∀ Pi N S PN fu F OQ, (Pi, N, S, PN, fu, F, OQ) ∈ holes → ∀ X, Inv P X N PN fu F OQ S Pi → False)
    (f N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) (hN : 8 ≤ N)
    (h : search holes f N PN fu F OQ S Pi (genZ N OQ S 7 1 (2 * PN) []) = true) :
    ∀ X, Inv P X N PN fu F OQ S Pi → False :=
  fun X i => sound C holes hh f N PN fu F OQ S Pi _ X hN (win_of_inv C (by omega) i) h

def mkOQ (X : List ℕ) : List (ℕ × ℕ) := (opens X).map (fun c => (c, 2 ^ Nat.log2 c))

theorem inv_root {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N fu : ℕ} (hXP : ∀ x ∈ X, x ∈ P)
    (hn : X.Nodup) (hoq_nd : ((mkOQ X).map Prod.fst).Nodup)
    (hcl : ∀ p ∈ P, p < N → p ∈ X) (hN : 1 ≤ N) (hfu : 2 * N ≤ 256 ^ fu) :
    Inv P X N (2 ^ Nat.log2 N) fu (keepGe N X) (mkOQ X) (succProd X) X.prod := by
  have hN0 : N ≠ 0 := by omega
  refine ⟨⟨hXP, hn, rfl, rfl, fun e he => ?_, hoq_nd, fun c hc => ⟨(c, 2 ^ Nat.log2 c), ?_, rfl⟩,
    fun x hx => ((mem_keepGe N X x).mp hx).1, ⟨_, rfl⟩, Nat.log2_self_le hN0, ?_, hfu⟩, hcl,
    fun x hx hxN => (mem_keepGe N X x).mpr ⟨hx, hxN⟩⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
    have hcX := (mem_opens_iff.mp hc).1
    have hc0 : c ≠ 0 := (C.hP c (hXP c hcX)).1.ne_zero
    refine ⟨hcX, Nat.log2 c, rfl, Nat.log2_self_le hc0, ?_⟩
    have h1 : c < 2 ^ (Nat.log2 c + 1) := Nat.lt_log2_self
    rw [pow_succ] at h1; omega
  · exact List.mem_map.mpr ⟨c, hc, rfl⟩
  · have h1 : N < 2 ^ (Nat.log2 N + 1) := Nat.lt_log2_self
    rw [pow_succ] at h1; omega

def x0 : List ℕ := [5, 7, 11, 23, 137, 547]



private structure Certificate (P : Finset ℕ) (N PN fu : ℕ)
    (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) where
  valid : ∀ X, Inv P X N PN fu F OQ S Pi → False

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 9125395 8388608 4 [] [(524287, 262144), (249727, 131072), (131071, 65536), (28927, 16384), (16381, 8192), (6007, 4096), (103, 64), (43, 32)] 8544272850835649745803905946578584402312374908767670087188480 4274090316939341613397258150973028672025954550497078405978735 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 166077 131072 3 [] [(131071, 65536), (28927, 16384), (16381, 8192), (6007, 4096), (1951, 1024), (103, 64), (43, 32)] 65258629951060106559113087703137019564654927544320 32644431205320402570994175707282214883819992716015 where
  valid := by
    refine chunk_sound C [(4274090316939341613397258150973028672025954550497078405978735, 9125395, 8544272850835649745803905946578584402312374908767670087188480, 8388608, 4, [], [(524287, 262144), (249727, 131072), (131071, 65536), (28927, 16384), (16381, 8192), (6007, 4096), (103, 64), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert0 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert2 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 920251 524288 3 [] [(524287, 262144), (131071, 65536), (28927, 16384), (15607, 8192), (8191, 4096), (6007, 4096), (103, 64), (43, 32)] 32597793503676480839503364769940271343213492357342167040 16306367098985835175388853964280427835476438596961654835 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 334000 262144 3 [] [(131071, 65536), (28927, 16384), (15607, 8192), (8191, 4096), (6007, 4096), (103, 64), (43, 32)] 62175356871941529921538095035439055143763527598080 31101986314720439712197429965420519363395313248205 where
  valid := by
    refine chunk_sound C [(16306367098985835175388853964280427835476438596961654835, 920251, 32597793503676480839503364769940271343213492357342167040, 524288, 3, [], [(524287, 262144), (131071, 65536), (28927, 16384), (15607, 8192), (8191, 4096), (6007, 4096), (103, 64), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert2 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 188263 131072 3 [] [(28927, 16384), (15607, 8192), (8191, 4096), (6007, 4096), (103, 64), (43, 32)] 474360327697307814953140983851921502256496640 237291134688225768569686886995754357282658355 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 440329 262144 3 [] [(249727, 131072), (262111, 131072), (131071, 65536), (13183, 8192), (5503, 4096), (751, 512), (113, 64)] 108868555445704735834353223855898827138349746403451863040 54459315731501503114118193201646753635325974465006638755 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert6 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 5027 4096 2 [] [(1951, 1024), (751, 512), (103, 64), (113, 64), (43, 32)] 21346310759827855927683317760 10682284227547891123521591235 where
  valid := by
    refine chunk_sound C [(32644431205320402570994175707282214883819992716015, 166077, 65258629951060106559113087703137019564654927544320, 131072, 3, [], [(131071, 65536), (28927, 16384), (16381, 8192), (6007, 4096), (1951, 1024), (103, 64), (43, 32)]), (31101986314720439712197429965420519363395313248205, 334000, 62175356871941529921538095035439055143763527598080, 262144, 3, [], [(131071, 65536), (28927, 16384), (15607, 8192), (8191, 4096), (6007, 4096), (103, 64), (43, 32)]), (237291134688225768569686886995754357282658355, 188263, 474360327697307814953140983851921502256496640, 131072, 3, [], [(28927, 16384), (15607, 8192), (8191, 4096), (6007, 4096), (103, 64), (43, 32)]), (54459315731501503114118193201646753635325974465006638755, 440329, 108868555445704735834353223855898827138349746403451863040, 262144, 3, [], [(249727, 131072), (262111, 131072), (131071, 65536), (13183, 8192), (5503, 4096), (751, 512), (113, 64)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert1 C).valid
    · exact (cert3 C).valid
    · exact (cert4 C).valid
    · exact (cert5 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert7 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 15792 8192 2 [] [(13183, 8192), (4831, 4096), (6007, 4096), (383, 256), (61, 32), (43, 32)] 2142974578734301378035441170714449674240 1072045107377831121796976086233521895235 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert8 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 144953 131072 3 [] [(98047, 65536), (8191, 4096), (4831, 4096), (6007, 4096), (103, 64), (61, 32), (43, 32)] 130556502676965145794870018427159836371189760 65308550194448975022256017936126082929371965 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert9 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 6019691 4194304 3 [] [(524287, 262144), (262111, 131072), (210943, 131072), (154591, 131072), (6007, 4096), (383, 256), (61, 32), (43, 32)] 5967202597214236304498422663122772895160663894576629085634560 2984966038323438401778458744733033426125465631363693687755395 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert10 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 482283 262144 3 [] [(262111, 131072), (210943, 131072), (154591, 131072), (6007, 4096), (383, 256), (61, 32), (43, 32)] 11381535715511772736546368910069986143418624676850565120 5693381751451854426637430919959933063618715763243593085 where
  valid := by
    refine chunk_sound C [(2984966038323438401778458744733033426125465631363693687755395, 6019691, 5967202597214236304498422663122772895160663894576629085634560, 4194304, 3, [], [(524287, 262144), (262111, 131072), (210943, 131072), (154591, 131072), (6007, 4096), (383, 256), (61, 32), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert9 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert11 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 935777 524288 3 [] [(524287, 262144), (210943, 131072), (154591, 131072), (8191, 4096), (6007, 4096), (383, 256), (61, 32), (43, 32)] 22765850465504197840993249691440196920250365853439098880 11388175384945455939576968325377543964677047630063956445 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert12 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 467889 262144 3 [] [(210943, 131072), (154591, 131072), (8191, 4096), (6007, 4096), (383, 256), (61, 32), (43, 32)] 43422413760193248445497989066009897079945308405760 21721262180724404647792083964274422147940055027235 where
  valid := by
    refine chunk_sound C [(11388175384945455939576968325377543964677047630063956445, 935777, 22765850465504197840993249691440196920250365853439098880, 524288, 3, [], [(524287, 262144), (210943, 131072), (154591, 131072), (8191, 4096), (6007, 4096), (383, 256), (61, 32), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert11 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert13 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 2340303 2097152 3 [] [(1236727, 1048576), (566911, 524288), (131071, 65536), (8191, 4096), (6007, 4096), (383, 256), (61, 32)] 18916751292556082035348807613890694216279030653613395075399680 9462704507041369427193567164606781289069123253742625237437115 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert14 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 5260826 4194304 3 [] [(1236727, 1048576), (499711, 262144), (131071, 65536), (8191, 4096), (6007, 4096), (383, 256), (103, 64), (43, 32)] 16674417937714821464439319242408956924893505457599163326791680 8341022721235166997698624019277839528148193720444621818989115 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert15 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 44564681 33554432 4 [] [(1048447, 524288), (499711, 262144), (131071, 65536), (154591, 131072), (6007, 4096), (383, 256), (103, 64), (43, 32)] 14135897414759938430073933299048122198244679517249490261114880 7071180825688164916942970645210942285377766687085348999620515 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert16 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 16285811 8388608 4 [] [(4194271, 2097152), (1568767, 1048576), (499711, 262144), (154591, 131072), (8191, 4096), (6007, 4096), (103, 64), (43, 32)] 88713926642892144652230049911182354957247513751777432551070378229760 44377250876107182875830864326954045207033809539261324860181595075965 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert17 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 16371236 8388608 4 [] [(12867583, 8388608), (1048573, 524288), (131071, 65536), (154591, 131072), (8191, 4096), (6007, 4096), (383, 256), (43, 32)] 190863430391818030096347431425682308565923402165603143491102221271040 95475356928672447044399509113571532996988522211350792180030240355735 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert18 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 291431261 268435456 4 [] [(200800771, 134217728), (255852511, 134217728), (1048573, 524288), (154591, 131072), (8191, 4096), (6007, 4096), (103, 64), (43, 32)] 6092850723055924824910171253673641573086977273689947462304132465253623038135794401280 3047818346256634858496664681673966339230735479909189660422180597363024887480300247195 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert19 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 145715631 134217728 4 [] [(7995391, 4194304), (1048573, 524288), (131071, 65536), (154591, 131072), (8191, 4096), (6007, 4096), (383, 256), (103, 64), (43, 32)] 118594752864818970156953743798482211147758230471831079450781962731520 59324490816130373905244554130411889535146193157793054192002038259095 where
  valid := by
    refine chunk_sound C [(3047818346256634858496664681673966339230735479909189660422180597363024887480300247195, 291431261, 6092850723055924824910171253673641573086977273689947462304132465253623038135794401280, 268435456, 4, [], [(200800771, 134217728), (255852511, 134217728), (1048573, 524288), (154591, 131072), (8191, 4096), (6007, 4096), (103, 64), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert18 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert20 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 28818977 16777216 4 [] [(25100287, 16777216), (1048573, 524288), (131071, 65536), (154591, 131072), (8191, 4096), (6007, 4096), (103, 64), (61, 32), (43, 32)] 372309756944472668607485933400153171062224608776322159259422063329280 186240015730779972416477082091466678183026450516058807733831186603415 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert21 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 7204745 4194304 3 [] [(1048573, 524288), (131071, 65536), (154591, 131072), (8191, 4096), (6007, 4096), (383, 256), (103, 64), (61, 32), (43, 32)] 14832887851504838056339669624513996455428105397687953192386560 7419836105092343064303491115120184808365994003019121165181545 where
  valid := by
    refine chunk_sound C [(95475356928672447044399509113571532996988522211350792180030240355735, 16371236, 190863430391818030096347431425682308565923402165603143491102221271040, 8388608, 4, [], [(12867583, 8388608), (1048573, 524288), (131071, 65536), (154591, 131072), (8191, 4096), (6007, 4096), (383, 256), (43, 32)]), (59324490816130373905244554130411889535146193157793054192002038259095, 145715631, 118594752864818970156953743798482211147758230471831079450781962731520, 134217728, 4, [], [(7995391, 4194304), (1048573, 524288), (131071, 65536), (154591, 131072), (8191, 4096), (6007, 4096), (383, 256), (103, 64), (43, 32)]), (186240015730779972416477082091466678183026450516058807733831186603415, 28818977, 372309756944472668607485933400153171062224608776322159259422063329280, 16777216, 4, [], [(25100287, 16777216), (1048573, 524288), (131071, 65536), (154591, 131072), (8191, 4096), (6007, 4096), (103, 64), (61, 32), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert17 C).valid
    · exact (cert19 C).valid
    · exact (cert20 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert22 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 63834714 33554432 4 [] [(33554167, 16777216), (1236727, 1048576), (524287, 262144), (8191, 4096), (6007, 4096), (383, 256), (103, 64), (61, 32), (43, 32)] 2462089791938511215097729750172811008367518497040271619417584796043019550720 1231607807305008057692535842882553250811369138695075126484929646203662424435 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert23 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 21993483 16777216 4 [] [(4194271, 2097152), (1236727, 1048576), (524287, 262144), (8191, 4096), (6007, 4096), (383, 256), (103, 64), (61, 32), (43, 32)] 73376571039952807505098315958029744870071536181146605078021448663040 36705062810976891713405844433049202229081387676680369579281453960805 where
  valid := by
    refine chunk_sound C [(1231607807305008057692535842882553250811369138695075126484929646203662424435, 63834714, 2462089791938511215097729750172811008367518497040271619417584796043019550720, 33554432, 4, [], [(33554167, 16777216), (1236727, 1048576), (524287, 262144), (8191, 4096), (6007, 4096), (383, 256), (103, 64), (61, 32), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert22 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert24 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 14735487 8388608 4 [] [(6749383, 4194304), (1236727, 1048576), (524287, 262144), (131071, 65536), (6007, 4096), (383, 256), (61, 32), (43, 32)] 118076904538361088582235604213096010833380120592191445373098529914880 59065455463020783903401158036060837196386219107300406404860200396765 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert25 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 28180073 16777216 4 [] [(25100287, 16777216), (16777183, 8388608), (7995391, 4194304), (1236727, 1048576), (131071, 65536), (8191, 4096), (6007, 4096), (103, 64), (43, 32)] 58903127583666945842683640639585533270274642539920489308952782809098295016140308480 29465032191325707271983239381428260538650895632609711300159209217930479274075836005 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert26 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 14090037 8388608 4 [] [(7995391, 4194304), (1236727, 1048576), (524287, 262144), (131071, 65536), (8191, 4096), (6007, 4096), (383, 256), (103, 64), (43, 32)] 139875155707658053055167388911425715331817059029660002276431301181440 69969567739738166945659845996456045415181151932634094652172147070405 where
  valid := by
    refine chunk_sound C [(29465032191325707271983239381428260538650895632609711300159209217930479274075836005, 28180073, 58903127583666945842683640639585533270274642539920489308952782809098295016140308480, 16777216, 4, [], [(25100287, 16777216), (16777183, 8388608), (7995391, 4194304), (1236727, 1048576), (131071, 65536), (8191, 4096), (6007, 4096), (103, 64), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert25 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert27 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 7045019 4194304 3 [] [(1236727, 1048576), (524287, 262144), (131071, 65536), (8191, 4096), (6007, 4096), (383, 256), (103, 64), (61, 32), (43, 32)] 17494471278913911044657646418265135134314497529284368080568320 8751237774330006743342488940998138229284990806907891640592955 where
  valid := by
    refine chunk_sound C [(69969567739738166945659845996456045415181151932634094652172147070405, 14090037, 139875155707658053055167388911425715331817059029660002276431301181440, 8388608, 4, [], [(7995391, 4194304), (1236727, 1048576), (524287, 262144), (131071, 65536), (8191, 4096), (6007, 4096), (383, 256), (103, 64), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert26 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert28 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 3522510 2097152 3 [] [(1236727, 1048576), (524287, 262144), (131071, 65536), (8191, 4096), (6007, 4096), (383, 256), (103, 64), (61, 32), (43, 32)] 17494471278913911044657646418265135134314497529284368080568320 8751237774330006743342488940998138229284990806907891640592955 where
  valid := by
    refine chunk_sound C [(36705062810976891713405844433049202229081387676680369579281453960805, 21993483, 73376571039952807505098315958029744870071536181146605078021448663040, 16777216, 4, [], [(4194271, 2097152), (1236727, 1048576), (524287, 262144), (8191, 4096), (6007, 4096), (383, 256), (103, 64), (61, 32), (43, 32)]), (59065455463020783903401158036060837196386219107300406404860200396765, 14735487, 118076904538361088582235604213096010833380120592191445373098529914880, 8388608, 4, [], [(6749383, 4194304), (1236727, 1048576), (524287, 262144), (131071, 65536), (6007, 4096), (383, 256), (61, 32), (43, 32)]), (8751237774330006743342488940998138229284990806907891640592955, 7045019, 17494471278913911044657646418265135134314497529284368080568320, 4194304, 3, [], [(1236727, 1048576), (524287, 262144), (131071, 65536), (8191, 4096), (6007, 4096), (383, 256), (103, 64), (61, 32), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert23 C).valid
    · exact (cert24 C).valid
    · exact (cert27 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert29 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 28842793 16777216 4 [] [(25100287, 16777216), (16777183, 8388608), (1048447, 524288), (131071, 65536), (154591, 131072), (6007, 4096), (103, 64), (61, 32), (43, 32)] 6245558720782695687298902590424380670301556265957078643699560695255311319040 3124207365630772832916792767241015101244980063510207492555858066694813924355 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert30 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 14421397 8388608 4 [] [(1048447, 524288), (524287, 262144), (131071, 65536), (154591, 131072), (6007, 4096), (383, 256), (103, 64), (61, 32), (43, 32)] 14831105484338296057782487395722620011273106378753563552645120 7418944513043681087287010393338768404085267610822888371406755 where
  valid := by
    refine chunk_sound C [(3124207365630772832916792767241015101244980063510207492555858066694813924355, 28842793, 6245558720782695687298902590424380670301556265957078643699560695255311319040, 16777216, 4, [], [(25100287, 16777216), (16777183, 8388608), (1048447, 524288), (131071, 65536), (154591, 131072), (6007, 4096), (103, 64), (61, 32), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert29 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert31 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 7210699 4194304 3 [] [(1048447, 524288), (524287, 262144), (131071, 65536), (154591, 131072), (6007, 4096), (383, 256), (103, 64), (61, 32), (43, 32)] 14831105484338296057782487395722620011273106378753563552645120 7418944513043681087287010393338768404085267610822888371406755 where
  valid := by
    refine chunk_sound C [(7418944513043681087287010393338768404085267610822888371406755, 14421397, 14831105484338296057782487395722620011273106378753563552645120, 8388608, 4, [], [(1048447, 524288), (524287, 262144), (131071, 65536), (154591, 131072), (6007, 4096), (383, 256), (103, 64), (61, 32), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert30 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert32 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 3516731 2097152 3 [] [(1237441, 1048576), (524287, 262144), (131071, 65536), (154591, 131072), (8191, 4096), (383, 256), (61, 32), (43, 32)] 17504571359524315703148345714749601651192825303245909372436480 8756290129272424613102546364426164520209107029353210805316765 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert33 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 10795589 8388608 4 [] [(4194271, 2097152), (1495231, 1048576), (524287, 262144), (154591, 131072), (8191, 4096), (6007, 4096), (103, 64), (43, 32)] 88713926642892144652230049911182354957247513751777432551070378229760 44377253647668231366766905046524084699526728515824806676330821343165 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert34 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 31314902 16777216 4 [] [(16777183, 8388608), (7995391, 4194304), (4194271, 2097152), (1568767, 1048576), (154591, 131072), (8191, 4096), (6007, 4096), (103, 64), (43, 32)] 12485351403896103684151062258267162110453014199322597134072730940952776400405790720 6245530348442452547408767193010146039656174850167585911922546242420382233254855965 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert35 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 21848743 16777216 4 [] [(7995391, 4194304), (4194271, 2097152), (1568767, 1048576), (524287, 262144), (154591, 131072), (8191, 4096), (6007, 4096), (103, 64), (43, 32)] 744186354747978187766854214525343592253206151838270184917369383381190574080 372263350077450579600208640092329328449011663648634333423110795323647732355 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert36 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 9233163 8388608 4 [] [(4194271, 2097152), (1568767, 1048576), (524287, 262144), (154591, 131072), (8191, 4096), (6007, 4096), (103, 64), (61, 32), (43, 32)] 93076906641722905864634806464191323233833457051045175135549249290240 46559742991612365123883077149363843300347870873186106023221477889405 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert37 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 4395305 4194304 3 [] [(1568767, 1048576), (524287, 262144), (131071, 65536), (154591, 131072), (8191, 4096), (6007, 4096), (103, 64), (61, 32), (43, 32)] 22191433135886968194870243623730488445630959806861637761105920 11100795106375426176296924340216415033827778623075644378539555 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert38 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 915354 524288 3 [] [(524287, 262144), (131071, 65536), (154591, 131072), (8191, 4096), (6007, 4096), (383, 256), (103, 64), (61, 32), (43, 32)] 14145771163031734580811339614098763134912848685632061440 7076127370333150924450172868384160958145969811371379165 where
  valid := by
    refine chunk_sound C [(7419836105092343064303491115120184808365994003019121165181545, 7204745, 14832887851504838056339669624513996455428105397687953192386560, 4194304, 3, [], [(1048573, 524288), (131071, 65536), (154591, 131072), (8191, 4096), (6007, 4096), (383, 256), (103, 64), (61, 32), (43, 32)]), (8751237774330006743342488940998138229284990806907891640592955, 3522510, 17494471278913911044657646418265135134314497529284368080568320, 2097152, 3, [], [(1236727, 1048576), (524287, 262144), (131071, 65536), (8191, 4096), (6007, 4096), (383, 256), (103, 64), (61, 32), (43, 32)]), (7418944513043681087287010393338768404085267610822888371406755, 7210699, 14831105484338296057782487395722620011273106378753563552645120, 4194304, 3, [], [(1048447, 524288), (524287, 262144), (131071, 65536), (154591, 131072), (6007, 4096), (383, 256), (103, 64), (61, 32), (43, 32)]), (8756290129272424613102546364426164520209107029353210805316765, 3516731, 17504571359524315703148345714749601651192825303245909372436480, 2097152, 3, [], [(1237441, 1048576), (524287, 262144), (131071, 65536), (154591, 131072), (8191, 4096), (383, 256), (61, 32), (43, 32)]), (44377253647668231366766905046524084699526728515824806676330821343165, 10795589, 88713926642892144652230049911182354957247513751777432551070378229760, 8388608, 4, [], [(4194271, 2097152), (1495231, 1048576), (524287, 262144), (154591, 131072), (8191, 4096), (6007, 4096), (103, 64), (43, 32)]), (6245530348442452547408767193010146039656174850167585911922546242420382233254855965, 31314902, 12485351403896103684151062258267162110453014199322597134072730940952776400405790720, 16777216, 4, [], [(16777183, 8388608), (7995391, 4194304), (4194271, 2097152), (1568767, 1048576), (154591, 131072), (8191, 4096), (6007, 4096), (103, 64), (43, 32)]), (372263350077450579600208640092329328449011663648634333423110795323647732355, 21848743, 744186354747978187766854214525343592253206151838270184917369383381190574080, 16777216, 4, [], [(7995391, 4194304), (4194271, 2097152), (1568767, 1048576), (524287, 262144), (154591, 131072), (8191, 4096), (6007, 4096), (103, 64), (43, 32)]), (46559742991612365123883077149363843300347870873186106023221477889405, 9233163, 93076906641722905864634806464191323233833457051045175135549249290240, 8388608, 4, [], [(4194271, 2097152), (1568767, 1048576), (524287, 262144), (154591, 131072), (8191, 4096), (6007, 4096), (103, 64), (61, 32), (43, 32)]), (11100795106375426176296924340216415033827778623075644378539555, 4395305, 22191433135886968194870243623730488445630959806861637761105920, 4194304, 3, [], [(1568767, 1048576), (524287, 262144), (131071, 65536), (154591, 131072), (8191, 4096), (6007, 4096), (103, 64), (61, 32), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert21 C).valid
    · exact (cert28 C).valid
    · exact (cert31 C).valid
    · exact (cert32 C).valid
    · exact (cert33 C).valid
    · exact (cert34 C).valid
    · exact (cert35 C).valid
    · exact (cert36 C).valid
    · exact (cert37 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert39 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 8486205 8388608 4 [] [(4194271, 2097152), (2473453, 2097152), (2096893, 1048576), (6007, 4096), (383, 256), (103, 64), (61, 32), (43, 32)] 761052655855373690052364031661518759042713353427579331528201806276939604652195840 380700367451743348658614358989093514793171144959632477860808218335754066547560445 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert40 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 5109560 4194304 3 [] [(1568767, 1048576), (2473453, 2097152), (1048447, 524288), (131071, 65536), (6007, 4096), (103, 64), (61, 32), (43, 32)] 135750162953840400003964258425004352045496615827801296894469654871634083840 67906130469484898494585097098502349860956170582827324797307319611939707105 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert41 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 1333409 1048576 3 [] [(1048447, 524288), (1236727, 1048576), (131071, 65536), (6007, 4096), (383, 256), (103, 64), (61, 32), (43, 32)] 34984671446675743497751655715822686007121594058195375719710720 17500355703618385693403045474563883964468241166632318304487355 where
  valid := by
    refine chunk_sound C [(380700367451743348658614358989093514793171144959632477860808218335754066547560445, 8486205, 761052655855373690052364031661518759042713353427579331528201806276939604652195840, 8388608, 4, [], [(4194271, 2097152), (2473453, 2097152), (2096893, 1048576), (6007, 4096), (383, 256), (103, 64), (61, 32), (43, 32)]), (67906130469484898494585097098502349860956170582827324797307319611939707105, 5109560, 135750162953840400003964258425004352045496615827801296894469654871634083840, 4194304, 3, [], [(1568767, 1048576), (2473453, 2097152), (1048447, 524288), (131071, 65536), (6007, 4096), (103, 64), (61, 32), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert39 C).valid
    · exact (cert40 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert42 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 666705 524288 3 [] [(131071, 65536), (154591, 131072), (8191, 4096), (6007, 4096), (383, 256), (103, 64), (61, 32), (43, 32)] 26980917287887066995260886409947897214723298426880 13496667608262556432736598215069534354553841333795 where
  valid := by
    refine chunk_sound C [(17500355703618385693403045474563883964468241166632318304487355, 1333409, 34984671446675743497751655715822686007121594058195375719710720, 1048576, 3, [], [(1048447, 524288), (1236727, 1048576), (131071, 65536), (6007, 4096), (383, 256), (103, 64), (61, 32), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert41 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert43 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 333353 262144 3 [] [(131071, 65536), (154591, 131072), (8191, 4096), (6007, 4096), (383, 256), (103, 64), (61, 32), (43, 32)] 26980917287887066995260886409947897214723298426880 13496667608262556432736598215069534354553841333795 where
  valid := by
    refine chunk_sound C [(9462704507041369427193567164606781289069123253742625237437115, 2340303, 18916751292556082035348807613890694216279030653613395075399680, 2097152, 3, [], [(1236727, 1048576), (566911, 524288), (131071, 65536), (8191, 4096), (6007, 4096), (383, 256), (61, 32)]), (8341022721235166997698624019277839528148193720444621818989115, 5260826, 16674417937714821464439319242408956924893505457599163326791680, 4194304, 3, [], [(1236727, 1048576), (499711, 262144), (131071, 65536), (8191, 4096), (6007, 4096), (383, 256), (103, 64), (43, 32)]), (7071180825688164916942970645210942285377766687085348999620515, 44564681, 14135897414759938430073933299048122198244679517249490261114880, 33554432, 4, [], [(1048447, 524288), (499711, 262144), (131071, 65536), (154591, 131072), (6007, 4096), (383, 256), (103, 64), (43, 32)]), (44377250876107182875830864326954045207033809539261324860181595075965, 16285811, 88713926642892144652230049911182354957247513751777432551070378229760, 8388608, 4, [], [(4194271, 2097152), (1568767, 1048576), (499711, 262144), (154591, 131072), (8191, 4096), (6007, 4096), (103, 64), (43, 32)]), (7076127370333150924450172868384160958145969811371379165, 915354, 14145771163031734580811339614098763134912848685632061440, 524288, 3, [], [(524287, 262144), (131071, 65536), (154591, 131072), (8191, 4096), (6007, 4096), (383, 256), (103, 64), (61, 32), (43, 32)]), (13496667608262556432736598215069534354553841333795, 666705, 26980917287887066995260886409947897214723298426880, 524288, 3, [], [(131071, 65536), (154591, 131072), (8191, 4096), (6007, 4096), (383, 256), (103, 64), (61, 32), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert13 C).valid
    · exact (cert14 C).valid
    · exact (cert15 C).valid
    · exact (cert16 C).valid
    · exact (cert38 C).valid
    · exact (cert42 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert44 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 1002022 524288 3 [] [(524287, 262144), (499711, 262144), (524221, 262144), (154591, 131072), (6007, 4096), (383, 256), (103, 64), (43, 32)] 7410348414560284443690217461893604715008222385891562283662164623360 3706872087835103090938564943821310964736579218788193172844604428215 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert45 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 935777 524288 3 [] [(524287, 262144), (524221, 262144), (154591, 131072), (6007, 4096), (383, 256), (103, 64), (61, 32), (43, 32)] 14829238470479565116887762274857527365779133552709485230817280 7418031798049478780612323810805267374015339303693921432277065 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert46 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 467889 262144 3 [] [(262111, 131072), (154591, 131072), (6007, 4096), (383, 256), (103, 64), (61, 32), (43, 32)] 53955247437764395937056132955049615743603158548480 26990143078707776160562004522358803390578098174595 where
  valid := by
    refine chunk_sound C [(3706872087835103090938564943821310964736579218788193172844604428215, 1002022, 7410348414560284443690217461893604715008222385891562283662164623360, 524288, 3, [], [(524287, 262144), (499711, 262144), (524221, 262144), (154591, 131072), (6007, 4096), (383, 256), (103, 64), (43, 32)]), (7418031798049478780612323810805267374015339303693921432277065, 935777, 14829238470479565116887762274857527365779133552709485230817280, 524288, 3, [], [(524287, 262144), (524221, 262144), (154591, 131072), (6007, 4096), (383, 256), (103, 64), (61, 32), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert44 C).valid
    · exact (cert45 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert47 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 233945 131072 3 [] [(154591, 131072), (8191, 4096), (6007, 4096), (383, 256), (103, 64), (61, 32), (43, 32)] 205848062804314170801245776443083932607447040 102972187656022739070706702589203823534983645 where
  valid := by
    refine chunk_sound C [(26990143078707776160562004522358803390578098174595, 467889, 53955247437764395937056132955049615743603158548480, 262144, 3, [], [(262111, 131072), (154591, 131072), (6007, 4096), (383, 256), (103, 64), (61, 32), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert46 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert48 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 3632848 2097152 3 [] [(1568767, 1048576), (262111, 131072), (131071, 65536), (210943, 131072), (4831, 4096), (6007, 4096), (61, 32), (43, 32)] 15138487897217487093341475503877603933572572281500965860802560 7572707050013123745284084214848908750266236553699620913205795 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert49 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 26883343 16777216 4 [] [(4194271, 2097152), (1568767, 1048576), (1048447, 524288), (1048573, 524288), (210943, 131072), (4831, 4096), (6007, 4096), (61, 32), (43, 32)] 139626574358014484392109806710395267034106088143294235157208937857080219779727360 69845211719103715679232154536670928992406704903972840625036165859834410864629015 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert50 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 31933733 16777216 4 [] [(7401091, 4194304), (4194271, 2097152), (2096893, 1048576), (1048573, 524288), (210943, 131072), (6007, 4096), (61, 32), (43, 32)] 1381279737073598968241058529967283364757685496129707651144103761544287493438103837736960 690955705075221275236306427318450190481379485161152428405843869430574659863340500032335 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert51 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 14972417 8388608 4 [] [(7995391, 4194304), (4194271, 2097152), (2096893, 1048576), (1048573, 524288), (210943, 131072), (4831, 4096), (6007, 4096), (383, 256), (43, 32)] 1492195065209344324037968105521749719678755588266095802659439723519327130474133806120960 746438737985667046525017363281182569829651763941574515933425007346942735915477037627835 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert52 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 3743105 2097152 3 [] [(2096893, 1048576), (1048573, 524288), (131071, 65536), (210943, 131072), (4831, 4096), (6007, 4096), (383, 256), (61, 32), (43, 32)] 44496847871535934230761919759910347361042332049490540114124530275886039040 22258606677548030718530520076741708642437105161456013691369580832371142235 where
  valid := by
    refine chunk_sound C [(690955705075221275236306427318450190481379485161152428405843869430574659863340500032335, 31933733, 1381279737073598968241058529967283364757685496129707651144103761544287493438103837736960, 16777216, 4, [], [(7401091, 4194304), (4194271, 2097152), (2096893, 1048576), (1048573, 524288), (210943, 131072), (6007, 4096), (61, 32), (43, 32)]), (746438737985667046525017363281182569829651763941574515933425007346942735915477037627835, 14972417, 1492195065209344324037968105521749719678755588266095802659439723519327130474133806120960, 8388608, 4, [], [(7995391, 4194304), (4194271, 2097152), (2096893, 1048576), (1048573, 524288), (210943, 131072), (4831, 4096), (6007, 4096), (383, 256), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert50 C).valid
    · exact (cert51 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert53 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 935777 524288 3 [] [(524287, 262144), (131071, 65536), (210943, 131072), (8191, 4096), (4831, 4096), (6007, 4096), (383, 256), (61, 32), (43, 32)] 19302199028504490655497485145133315376805112509974446080 9655539687822614870570038458743135531785067112057706045 where
  valid := by
    refine chunk_sound C [(69845211719103715679232154536670928992406704903972840625036165859834410864629015, 26883343, 139626574358014484392109806710395267034106088143294235157208937857080219779727360, 16777216, 4, [], [(4194271, 2097152), (1568767, 1048576), (1048447, 524288), (1048573, 524288), (210943, 131072), (4831, 4096), (6007, 4096), (61, 32), (43, 32)]), (22258606677548030718530520076741708642437105161456013691369580832371142235, 3743105, 44496847871535934230761919759910347361042332049490540114124530275886039040, 2097152, 3, [], [(2096893, 1048576), (1048573, 524288), (131071, 65536), (210943, 131072), (4831, 4096), (6007, 4096), (383, 256), (61, 32), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert49 C).valid
    · exact (cert52 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert54 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 467889 262144 3 [] [(131071, 65536), (210943, 131072), (8191, 4096), (4831, 4096), (6007, 4096), (383, 256), (61, 32), (43, 32)] 36816022927292805968279810228602057221994614620160 18416515549351051753276427717534738667533368388035 where
  valid := by
    refine chunk_sound C [(9655539687822614870570038458743135531785067112057706045, 935777, 19302199028504490655497485145133315376805112509974446080, 524288, 3, [], [(524287, 262144), (131071, 65536), (210943, 131072), (8191, 4096), (4831, 4096), (6007, 4096), (383, 256), (61, 32), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert53 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert55 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 4044417 2097152 3 [] [(1568767, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (4831, 4096), (6007, 4096), (103, 64), (61, 32), (43, 32)] 20682334915544237377833702191680419793935043716209894436579628167840399360 10345898487472377440227055580038574226390185910603319200965404173584885115 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert56 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 935777 524288 3 [] [(524287, 262144), (524221, 262144), (131071, 65536), (4831, 4096), (6007, 4096), (383, 256), (103, 64), (61, 32), (43, 32)] 12573082338042703108833010614327557874194024225191068413460480 6289427235752037526464269551306720313469506878631136198420265 where
  valid := by
    refine chunk_sound C [(10345898487472377440227055580038574226390185910603319200965404173584885115, 4044417, 20682334915544237377833702191680419793935043716209894436579628167840399360, 2097152, 3, [], [(1568767, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (4831, 4096), (6007, 4096), (103, 64), (61, 32), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert55 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert57 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 935777 524288 3 [] [(524287, 262144), (499711, 262144), (262111, 131072), (131071, 65536), (4831, 4096), (6007, 4096), (383, 256), (103, 64), (43, 32)] 11985227863973650964517249180894454258747714200507951171502080 5995364499714598278945304750769298663281632654601100873198115 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert58 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 467889 262144 3 [] [(262111, 131072), (131071, 65536), (4831, 4096), (6007, 4096), (383, 256), (103, 64), (61, 32), (43, 32)] 45746365867332429260646226575012052594866184519680 22883771005228680383340702206144540880170656156195 where
  valid := by
    refine chunk_sound C [(6289427235752037526464269551306720313469506878631136198420265, 935777, 12573082338042703108833010614327557874194024225191068413460480, 524288, 3, [], [(524287, 262144), (524221, 262144), (131071, 65536), (4831, 4096), (6007, 4096), (383, 256), (103, 64), (61, 32), (43, 32)]), (5995364499714598278945304750769298663281632654601100873198115, 935777, 11985227863973650964517249180894454258747714200507951171502080, 524288, 3, [], [(524287, 262144), (499711, 262144), (262111, 131072), (131071, 65536), (4831, 4096), (6007, 4096), (383, 256), (103, 64), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert56 C).valid
    · exact (cert57 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert59 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 233945 131072 3 [] [(131071, 65536), (8191, 4096), (4831, 4096), (6007, 4096), (383, 256), (103, 64), (61, 32), (43, 32)] 174529841698710586545622583380432992746864640 87305649153330765909636383845563676763549245 where
  valid := by
    refine chunk_sound C [(22883771005228680383340702206144540880170656156195, 467889, 45746365867332429260646226575012052594866184519680, 262144, 3, [], [(262111, 131072), (131071, 65536), (4831, 4096), (6007, 4096), (383, 256), (103, 64), (61, 32), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert58 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert60 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 116973 65536 3 [] [(8191, 4096), (4831, 4096), (6007, 4096), (383, 256), (103, 64), (61, 32), (43, 32)] 1331557019796070759167652766269172613120 666094324094046477936663211889462022595 where
  valid := by
    refine chunk_sound C [(5693381751451854426637430919959933063618715763243593085, 482283, 11381535715511772736546368910069986143418624676850565120, 262144, 3, [], [(262111, 131072), (210943, 131072), (154591, 131072), (6007, 4096), (383, 256), (61, 32), (43, 32)]), (21721262180724404647792083964274422147940055027235, 467889, 43422413760193248445497989066009897079945308405760, 262144, 3, [], [(210943, 131072), (154591, 131072), (8191, 4096), (6007, 4096), (383, 256), (61, 32), (43, 32)]), (13496667608262556432736598215069534354553841333795, 333353, 26980917287887066995260886409947897214723298426880, 262144, 3, [], [(131071, 65536), (154591, 131072), (8191, 4096), (6007, 4096), (383, 256), (103, 64), (61, 32), (43, 32)]), (102972187656022739070706702589203823534983645, 233945, 205848062804314170801245776443083932607447040, 131072, 3, [], [(154591, 131072), (8191, 4096), (6007, 4096), (383, 256), (103, 64), (61, 32), (43, 32)]), (7572707050013123745284084214848908750266236553699620913205795, 3632848, 15138487897217487093341475503877603933572572281500965860802560, 2097152, 3, [], [(1568767, 1048576), (262111, 131072), (131071, 65536), (210943, 131072), (4831, 4096), (6007, 4096), (61, 32), (43, 32)]), (18416515549351051753276427717534738667533368388035, 467889, 36816022927292805968279810228602057221994614620160, 262144, 3, [], [(131071, 65536), (210943, 131072), (8191, 4096), (4831, 4096), (6007, 4096), (383, 256), (61, 32), (43, 32)]), (87305649153330765909636383845563676763549245, 233945, 174529841698710586545622583380432992746864640, 131072, 3, [], [(131071, 65536), (8191, 4096), (4831, 4096), (6007, 4096), (383, 256), (103, 64), (61, 32), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert10 C).valid
    · exact (cert12 C).valid
    · exact (cert43 C).valid
    · exact (cert47 C).valid
    · exact (cert48 C).valid
    · exact (cert54 C).valid
    · exact (cert59 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert61 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 152263853 134217728 4 [] [(1237441, 1048576), (524287, 262144), (131071, 65536), (31231, 16384), (8191, 4096), (5503, 4096), (383, 256), (151, 128)] 4028243920357166157472119344885535234487316282818191698165760 2015042925383289831951004434878198427068258859245014479041245 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert62 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 14041249 8388608 4 [] [(9431761, 8388608), (1568767, 1048576), (524287, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (6007, 4096), (103, 64)] 48166208712837371320603569512264826155748069094426371200385527316480 24094118008519573436453246381088205240167894619191270709928043525715 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert63 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 1227466 1048576 3 [] [(524287, 262144), (131071, 65536), (31231, 16384), (8191, 4096), (5503, 4096), (6007, 4096), (383, 256), (151, 128), (103, 64)] 3255299173906466854585604290856084757497576680618721280 1628395152078595934635271043127064989012210569429180445 where
  valid := by
    refine chunk_sound C [(2015042925383289831951004434878198427068258859245014479041245, 152263853, 4028243920357166157472119344885535234487316282818191698165760, 134217728, 4, [], [(1237441, 1048576), (524287, 262144), (131071, 65536), (31231, 16384), (8191, 4096), (5503, 4096), (383, 256), (151, 128)]), (24094118008519573436453246381088205240167894619191270709928043525715, 14041249, 48166208712837371320603569512264826155748069094426371200385527316480, 8388608, 4, [], [(9431761, 8388608), (1568767, 1048576), (524287, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (6007, 4096), (103, 64)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert61 C).valid
    · exact (cert62 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert64 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 96605 65536 3 [] [(31231, 16384), (8191, 4096), (5503, 4096), (6007, 4096), (383, 256), (151, 128), (103, 64)] 47370837621659547652024838183658499583508480 23696494198365504871678105573208527368544285 where
  valid := by
    refine chunk_sound C [(1628395152078595934635271043127064989012210569429180445, 1227466, 3255299173906466854585604290856084757497576680618721280, 1048576, 3, [], [(524287, 262144), (131071, 65536), (31231, 16384), (8191, 4096), (5503, 4096), (6007, 4096), (383, 256), (151, 128), (103, 64)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert63 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert65 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 2889321 2097152 3 [] [(524287, 262144), (131071, 65536), (98047, 65536), (9661, 8192), (5503, 4096), (751, 512), (103, 64), (61, 32)] 9694020692575301132297850869864868927633143517130260480 4849229985680183115467397029932675800917263162217866495 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert66 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 4725201 4194304 3 [] [(2096893, 1048576), (5503, 4096), (4831, 4096), (751, 512), (383, 256), (103, 64), (61, 32)] 2681832455611014206090551706445236357770337027358720 1341529926044080965671067988044061381864711626919105 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert67 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 1110916 1048576 3 [] [(1048447, 524288), (5503, 4096), (4831, 4096), (751, 512), (383, 256), (103, 64), (61, 32)] 1278954709017725362412478506994266928977018880 639770329742185684091209226242856159977982485 where
  valid := by
    refine chunk_sound C [(1341529926044080965671067988044061381864711626919105, 4725201, 2681832455611014206090551706445236357770337027358720, 4194304, 3, [], [(2096893, 1048576), (5503, 4096), (4831, 4096), (751, 512), (383, 256), (103, 64), (61, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert66 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert68 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 8069 4096 2 [] [(5503, 4096), (4831, 4096), (751, 512), (383, 256), (103, 64), (61, 32)] 148908101310833062802224817299783680 74497326583551391404315883189542805 where
  valid := by
    refine chunk_sound C [(4849229985680183115467397029932675800917263162217866495, 2889321, 9694020692575301132297850869864868927633143517130260480, 2097152, 3, [], [(524287, 262144), (131071, 65536), (98047, 65536), (9661, 8192), (5503, 4096), (751, 512), (103, 64), (61, 32)]), (639770329742185684091209226242856159977982485, 1110916, 1278954709017725362412478506994266928977018880, 1048576, 3, [], [(1048447, 524288), (5503, 4096), (4831, 4096), (751, 512), (383, 256), (103, 64), (61, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert65 C).valid
    · exact (cert67 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert69 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 5190161 4194304 3 [] [(262111, 131072), (13183, 8192), (9661, 8192), (751, 512), (383, 256), (61, 32), (43, 32)] 7399987331677407165801307182916258883610020413440 3701686904638780256340240008448044937229477583905 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert70 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 15448081 8388608 4 [] [(6152191, 4194304), (524287, 262144), (499711, 262144), (8191, 4096), (13183, 8192), (9661, 8192), (383, 256), (43, 32)] 45505474671272134846073675159235854733648603285415035918090240 22763143912012770524848975519107682196211275339224308863376385 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert71 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 10370845 8388608 4 [] [(7995391, 4194304), (6152191, 4194304), (1048447, 524288), (1048573, 524288), (13183, 8192), (9661, 8192), (383, 256), (43, 32)] 800441527469763320073821087133575060205301036614889138347836566748717383680 400403802898746080566573839275508940783399390732103344257237650423705679235 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert72 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 952261 524288 3 [] [(524287, 262144), (8191, 4096), (13183, 8192), (9661, 8192), (751, 512), (383, 256), (61, 32), (43, 32)] 14801781521450694543338861785484066115134485954560 7404291777805403757399939007936332836108485008385 where
  valid := by
    refine chunk_sound C [(400403802898746080566573839275508940783399390732103344257237650423705679235, 10370845, 800441527469763320073821087133575060205301036614889138347836566748717383680, 8388608, 4, [], [(7995391, 4194304), (6152191, 4194304), (1048447, 524288), (1048573, 524288), (13183, 8192), (9661, 8192), (383, 256), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert71 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert73 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 238066 131072 3 [] [(8191, 4096), (13183, 8192), (9661, 8192), (751, 512), (383, 256), (61, 32), (43, 32)] 28232157748128308378865932055442936163205120 14122592736049918760907554465276333069689855 where
  valid := by
    refine chunk_sound C [(3701686904638780256340240008448044937229477583905, 5190161, 7399987331677407165801307182916258883610020413440, 4194304, 3, [], [(262111, 131072), (13183, 8192), (9661, 8192), (751, 512), (383, 256), (61, 32), (43, 32)]), (22763143912012770524848975519107682196211275339224308863376385, 15448081, 45505474671272134846073675159235854733648603285415035918090240, 8388608, 4, [], [(6152191, 4194304), (524287, 262144), (499711, 262144), (8191, 4096), (13183, 8192), (9661, 8192), (383, 256), (43, 32)]), (7404291777805403757399939007936332836108485008385, 952261, 14801781521450694543338861785484066115134485954560, 524288, 3, [], [(524287, 262144), (8191, 4096), (13183, 8192), (9661, 8192), (751, 512), (383, 256), (61, 32), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert69 C).valid
    · exact (cert70 C).valid
    · exact (cert72 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert74 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 847549 524288 3 [] [(131071, 65536), (98047, 65536), (16381, 8192), (9661, 8192), (751, 512), (103, 64), (61, 32), (43, 32)] 450829643741394279016690682203074703546529106949570560 225518158288036940576351096073866187139329501979512445 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert75 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 105215 65536 3 [] [(16381, 8192), (9661, 8192), (751, 512), (383, 256), (103, 64), (61, 32), (43, 32)] 35080340430054455996858441969983781873909760 17548523978550687948299070749881788061487485 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert76 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 52608 32768 3 [] [(16381, 8192), (9661, 8192), (751, 512), (383, 256), (103, 64), (61, 32), (43, 32)] 35080340430054455996858441969983781873909760 17548523978550687948299070749881788061487485 where
  valid := by
    refine chunk_sound C [(225518158288036940576351096073866187139329501979512445, 847549, 450829643741394279016690682203074703546529106949570560, 524288, 3, [], [(131071, 65536), (98047, 65536), (16381, 8192), (9661, 8192), (751, 512), (103, 64), (61, 32), (43, 32)]), (17548523978550687948299070749881788061487485, 105215, 35080340430054455996858441969983781873909760, 65536, 3, [], [(16381, 8192), (9661, 8192), (751, 512), (383, 256), (103, 64), (61, 32), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert74 C).valid
    · exact (cert75 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert77 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 15601 8192 2 [] [(8191, 4096), (9661, 8192), (751, 512), (383, 256), (103, 64), (61, 32), (43, 32)] 2141395460264586497183398972651921735680 1071273058943329952280023853847859597185 where
  valid := by
    refine chunk_sound C [(17548523978550687948299070749881788061487485, 52608, 35080340430054455996858441969983781873909760, 32768, 3, [], [(16381, 8192), (9661, 8192), (751, 512), (383, 256), (103, 64), (61, 32), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert76 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert78 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 3685949 2097152 3 [] [(154591, 131072), (131071, 65536), (31231, 16384), (16381, 8192), (13183, 8192), (751, 512), (383, 256), (43, 32)] 30292889350038982571105507860393570789347578026728892661760 15153378569258251247179326043568377183245815924703526679905 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert79 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 3901 2048 2 [] [(751, 512), (383, 256), (151, 128), (103, 64), (61, 32), (43, 32)] 5599032330446650735130050560 2802232318945932820231168885 where
  valid := by
    refine chunk_sound C [(1072045107377831121796976086233521895235, 15792, 2142974578734301378035441170714449674240, 8192, 2, [], [(13183, 8192), (4831, 4096), (6007, 4096), (383, 256), (61, 32), (43, 32)]), (65308550194448975022256017936126082929371965, 144953, 130556502676965145794870018427159836371189760, 131072, 3, [], [(98047, 65536), (8191, 4096), (4831, 4096), (6007, 4096), (103, 64), (61, 32), (43, 32)]), (666094324094046477936663211889462022595, 116973, 1331557019796070759167652766269172613120, 65536, 3, [], [(8191, 4096), (4831, 4096), (6007, 4096), (383, 256), (103, 64), (61, 32), (43, 32)]), (23696494198365504871678105573208527368544285, 96605, 47370837621659547652024838183658499583508480, 65536, 3, [], [(31231, 16384), (8191, 4096), (5503, 4096), (6007, 4096), (383, 256), (151, 128), (103, 64)]), (74497326583551391404315883189542805, 8069, 148908101310833062802224817299783680, 4096, 2, [], [(5503, 4096), (4831, 4096), (751, 512), (383, 256), (103, 64), (61, 32)]), (14122592736049918760907554465276333069689855, 238066, 28232157748128308378865932055442936163205120, 131072, 3, [], [(8191, 4096), (13183, 8192), (9661, 8192), (751, 512), (383, 256), (61, 32), (43, 32)]), (1071273058943329952280023853847859597185, 15601, 2141395460264586497183398972651921735680, 8192, 2, [], [(8191, 4096), (9661, 8192), (751, 512), (383, 256), (103, 64), (61, 32), (43, 32)]), (15153378569258251247179326043568377183245815924703526679905, 3685949, 30292889350038982571105507860393570789347578026728892661760, 2097152, 3, [], [(154591, 131072), (131071, 65536), (31231, 16384), (16381, 8192), (13183, 8192), (751, 512), (383, 256), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert7 C).valid
    · exact (cert8 C).valid
    · exact (cert60 C).valid
    · exact (cert64 C).valid
    · exact (cert68 C).valid
    · exact (cert73 C).valid
    · exact (cert77 C).valid
    · exact (cert78 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert80 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 274475628 268435456 4 [] [(1048573, 524288), (499423, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (4933, 4096), (751, 512), (151, 128)] 5424482376720992867887287261091747930373575493846072799359519090980945920 2713481363398980392505773278693262121709074720166781056476691969669457695 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert81 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 410931 262144 3 [] [(131071, 65536), (15607, 8192), (8191, 4096), (5503, 4096), (4933, 4096), (751, 512), (151, 128)] 19756949571839705080529337388071938813553526813061283840 9883039792973721885109404138365384663777845474841460715 where
  valid := by
    refine chunk_sound C [(2713481363398980392505773278693262121709074720166781056476691969669457695, 274475628, 5424482376720992867887287261091747930373575493846072799359519090980945920, 268435456, 4, [], [(1048573, 524288), (499423, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (4933, 4096), (751, 512), (151, 128)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert80 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert82 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 340985 262144 3 [] [(262111, 131072), (131071, 65536), (154591, 131072), (15607, 8192), (6007, 4096), (2467, 2048), (43, 32)] 855801593162672197669895152322417907306681407338578767453418946560 428098828139616736316312026428412938688330450998188389892767636345 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert83 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 170493 131072 3 [] [(131071, 65536), (154591, 131072), (15607, 8192), (8191, 4096), (6007, 4096), (2467, 2048), (43, 32)] 3265022559679343935683582408750526138851641311113488766074880 1633273033713261695679738837471197083252249814003183345577895 where
  valid := by
    refine chunk_sound C [(428098828139616736316312026428412938688330450998188389892767636345, 340985, 855801593162672197669895152322417907306681407338578767453418946560, 262144, 3, [], [(262111, 131072), (131071, 65536), (154591, 131072), (15607, 8192), (6007, 4096), (2467, 2048), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert82 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert84 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 14337 8192 2 [] [(8191, 4096), (4831, 4096), (6007, 4096), (1951, 1024), (2467, 2048), (43, 32)] 10323857180137331323535347115799007025839472640 5164740933403781778010306824373366029698526385 where
  valid := by
    refine chunk_sound C [(1633273033713261695679738837471197083252249814003183345577895, 170493, 3265022559679343935683582408750526138851641311113488766074880, 131072, 3, [], [(131071, 65536), (154591, 131072), (15607, 8192), (8191, 4096), (6007, 4096), (2467, 2048), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert83 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert85 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 14337 8192 2 [] [(8191, 4096), (5503, 4096), (4831, 4096), (1951, 1024), (2467, 2048), (751, 512)] 9457807909366822837007082311144762761354936320 4731408249795407212317416090315737183524386665 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert86 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 3585 2048 2 [] [(1951, 1024), (2467, 2048), (751, 512), (151, 128), (43, 32)] 43410540643130242305926480862904320 21727859612452773774130714473350455 where
  valid := by
    refine chunk_sound C [(9883039792973721885109404138365384663777845474841460715, 410931, 19756949571839705080529337388071938813553526813061283840, 262144, 3, [], [(131071, 65536), (15607, 8192), (8191, 4096), (5503, 4096), (4933, 4096), (751, 512), (151, 128)]), (5164740933403781778010306824373366029698526385, 14337, 10323857180137331323535347115799007025839472640, 8192, 2, [], [(8191, 4096), (4831, 4096), (6007, 4096), (1951, 1024), (2467, 2048), (43, 32)]), (4731408249795407212317416090315737183524386665, 14337, 9457807909366822837007082311144762761354936320, 8192, 2, [], [(8191, 4096), (5503, 4096), (4831, 4096), (1951, 1024), (2467, 2048), (751, 512)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert81 C).valid
    · exact (cert84 C).valid
    · exact (cert85 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert87 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 945089 524288 3 [] [(524287, 262144), (131071, 65536), (154591, 131072), (65983, 65536), (16381, 8192), (1951, 1024), (751, 512), (823, 512)] 11001648443844839131748929371953792399803565479190298610678219407360 5503354302374302438262289847988525733215324950329605411236531814785 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert88 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 129737 65536 3 [] [(65983, 65536), (15607, 8192), (8191, 4096), (4831, 4096), (751, 512), (823, 512)] 986668442727576592129962680547359665165535878840320 493567533867710032140663889930642321335723695819485 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert89 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 3585 2048 2 [] [(1951, 1024), (1031, 1024), (751, 512), (823, 512), (151, 128)] 24202959450951058919349610075914240 12112147013736025706856584667974485 where
  valid := by
    refine chunk_sound C [(5503354302374302438262289847988525733215324950329605411236531814785, 945089, 11001648443844839131748929371953792399803565479190298610678219407360, 524288, 3, [], [(524287, 262144), (131071, 65536), (154591, 131072), (65983, 65536), (16381, 8192), (1951, 1024), (751, 512), (823, 512)]), (493567533867710032140663889930642321335723695819485, 129737, 986668442727576592129962680547359665165535878840320, 65536, 3, [], [(65983, 65536), (15607, 8192), (8191, 4096), (4831, 4096), (751, 512), (823, 512)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert87 C).valid
    · exact (cert88 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert90 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 1793 1024 2 [] [(751, 512), (823, 512), (151, 128), (61, 32), (43, 32)] 12014590209083438035799900160 6021507045672330838251310685 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert91 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 7737 4096 2 [] [(6007, 4096), (7243, 4096), (487, 256), (103, 64), (43, 32)] 561135999808852130264319491357886382080 280755900464896905144376972179787213915 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert92 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 758203 524288 3 [] [(524287, 262144), (131071, 65536), (15583, 8192), (8191, 4096), (5503, 4096), (7243, 4096), (751, 512), (103, 64)] 4509883883173215857379048001998736597190327747511393976320 2255975983283403406509714815189633205486741339446628924835 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert93 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 3869 2048 2 [] [(1811, 1024), (751, 512), (487, 256), (103, 64), (43, 32)] 12893171698936024980320723927040 6452867909453258674497705003415 where
  valid := by
    refine chunk_sound C [(280755900464896905144376972179787213915, 7737, 561135999808852130264319491357886382080, 4096, 2, [], [(6007, 4096), (7243, 4096), (487, 256), (103, 64), (43, 32)]), (2255975983283403406509714815189633205486741339446628924835, 758203, 4509883883173215857379048001998736597190327747511393976320, 524288, 3, [], [(524287, 262144), (131071, 65536), (15583, 8192), (8191, 4096), (5503, 4096), (7243, 4096), (751, 512), (103, 64)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert91 C).valid
    · exact (cert92 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert94 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 650529 524288 3 [] [(524287, 262144), (524221, 262144), (131071, 65536), (154591, 131072), (15583, 8192), (6007, 4096), (2063, 2048), (103, 64)] 79452214348445141266082224061191155884537438711273065360470727361424261120 39744385754740556118138869537341064100303339814304184652889446588803380815 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert95 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 325265 262144 3 [] [(262111, 131072), (131071, 65536), (154591, 131072), (15583, 8192), (6007, 4096), (2063, 2048), (103, 64)] 289081863049304561195486559780631569290470540791720288630865920 144607988655139454311326046085616792882684539367492405208835845 where
  valid := by
    refine chunk_sound C [(39744385754740556118138869537341064100303339814304184652889446588803380815, 650529, 79452214348445141266082224061191155884537438711273065360470727361424261120, 524288, 3, [], [(524287, 262144), (524221, 262144), (131071, 65536), (154591, 131072), (15583, 8192), (6007, 4096), (2063, 2048), (103, 64)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert94 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert96 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 162633 131072 3 [] [(131071, 65536), (154591, 131072), (15583, 8192), (8191, 4096), (6007, 4096), (2063, 2048), (103, 64)] 1102894423182855272538024049950523323199512196281438044160 551705150318527090855881844278251553283473564129290282395 where
  valid := by
    refine chunk_sound C [(144607988655139454311326046085616792882684539367492405208835845, 325265, 289081863049304561195486559780631569290470540791720288630865920, 262144, 3, [], [(262111, 131072), (131071, 65536), (154591, 131072), (15583, 8192), (6007, 4096), (2063, 2048), (103, 64)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert95 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert97 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 7481 4096 2 [] [(4831, 4096), (6007, 4096), (2063, 2048), (487, 256), (103, 64)] 426351814321910840002045069082524385280 213318353177269552839751434623786788315 where
  valid := by
    refine chunk_sound C [(551705150318527090855881844278251553283473564129290282395, 162633, 1102894423182855272538024049950523323199512196281438044160, 131072, 3, [], [(131071, 65536), (154591, 131072), (15583, 8192), (8191, 4096), (6007, 4096), (2063, 2048), (103, 64)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert96 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert98 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 1966681 1048576 3 [] [(1048447, 524288), (524287, 262144), (131071, 65536), (15583, 8192), (13183, 8192), (9661, 8192), (2063, 2048), (751, 512)] 83147279024674089732868727125377255460009100110427552642487570923520 41592699136213093031083672273938163271172442853788088892489126514345 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert99 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 7481 4096 2 [] [(4831, 4096), (2063, 2048), (751, 512), (487, 256), (103, 64)] 70964017030943881491685264494428160 35511628629477202070875883906074045 where
  valid := by
    refine chunk_sound C [(41592699136213093031083672273938163271172442853788088892489126514345, 1966681, 83147279024674089732868727125377255460009100110427552642487570923520, 1048576, 3, [], [(1048447, 524288), (524287, 262144), (131071, 65536), (15583, 8192), (13183, 8192), (9661, 8192), (2063, 2048), (751, 512)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert98 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert100 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 14961 8192 2 [] [(8191, 4096), (9661, 8192), (5503, 4096), (6007, 4096), (6143, 4096), (487, 256), (103, 64)] 552898015985373255691947695728854174954837591982080 276610097955490854932244170599809003069687458244895 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert101 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 3741 2048 2 [] [(751, 512), (487, 256), (151, 128), (103, 64), (43, 32)] 7115436919942618642561105920 3563151799808535988126838765 where
  valid := by
    refine chunk_sound C [(276610097955490854932244170599809003069687458244895, 14961, 552898015985373255691947695728854174954837591982080, 8192, 2, [], [(8191, 4096), (9661, 8192), (5503, 4096), (6007, 4096), (6143, 4096), (487, 256), (103, 64)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert100 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert102 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 449 256 2 [547] [(151, 128), (103, 64), (61, 32), (43, 32), (47, 32)] 19389379468800735313920 9742388108965010343845 where
  valid := by
    refine chunk_sound C [(21727859612452773774130714473350455, 3585, 43410540643130242305926480862904320, 2048, 2, [], [(1951, 1024), (2467, 2048), (751, 512), (151, 128), (43, 32)]), (12112147013736025706856584667974485, 3585, 24202959450951058919349610075914240, 2048, 2, [], [(1951, 1024), (1031, 1024), (751, 512), (823, 512), (151, 128)]), (6021507045672330838251310685, 1793, 12014590209083438035799900160, 1024, 2, [], [(751, 512), (823, 512), (151, 128), (61, 32), (43, 32)]), (6452867909453258674497705003415, 3869, 12893171698936024980320723927040, 2048, 2, [], [(1811, 1024), (751, 512), (487, 256), (103, 64), (43, 32)]), (213318353177269552839751434623786788315, 7481, 426351814321910840002045069082524385280, 4096, 2, [], [(4831, 4096), (6007, 4096), (2063, 2048), (487, 256), (103, 64)]), (35511628629477202070875883906074045, 7481, 70964017030943881491685264494428160, 4096, 2, [], [(4831, 4096), (2063, 2048), (751, 512), (487, 256), (103, 64)]), (3563151799808535988126838765, 3741, 7115436919942618642561105920, 2048, 2, [], [(751, 512), (487, 256), (151, 128), (103, 64), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert86 C).valid
    · exact (cert89 C).valid
    · exact (cert90 C).valid
    · exact (cert93 C).valid
    · exact (cert97 C).valid
    · exact (cert99 C).valid
    · exact (cert101 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert103 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 186854913 134217728 4 [] [(33554167, 16777216), (37087, 32768), (8191, 4096), (9871, 8192), (751, 512), (127, 64), (43, 32)] 419834481077526415847299543218237628957273610261419178065920 210013225769028345737233473315521017658334601665789754999795 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert104 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 126534 65536 3 [] [(37087, 32768), (8191, 4096), (9871, 8192), (751, 512), (127, 64), (43, 32)] 22759625532705468478089582798650380124160 11385106131940263334512786418376138780485 where
  valid := by
    refine chunk_sound C [(210013225769028345737233473315521017658334601665789754999795, 186854913, 419834481077526415847299543218237628957273610261419178065920, 134217728, 4, [], [(33554167, 16777216), (37087, 32768), (8191, 4096), (9871, 8192), (751, 512), (127, 64), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert103 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert105 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 351209 262144 3 [] [(31231, 16384), (8191, 4096), (9871, 8192), (751, 512), (127, 64), (43, 32), (19, 16)] 19166000448594078718391227619916109578240 9587409324200565270854176197381971856805 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert106 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 30969 16384 2 [] [(28537, 16384), (16381, 8192), (617, 512), (127, 64), (61, 32), (43, 32)] 29061431745716328787232282498877578280960 14537942701253001773248065560365310530585 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert107 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 25380109 16777216 4 [] [(10108927, 8388608), (6152191, 4194304), (4194271, 2097152), (1983103, 1048576), (524287, 262144), (16381, 8192), (43, 32), (19, 16)] 560885140101459802461489515961882792178076512444553984681484186028568362352640 280570812733305583909112341682582826842337464690371165838713251936027113643205 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert108 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 3833077 2097152 3 [] [(1983103, 1048576), (524287, 262144), (131071, 65536), (16381, 8192), (751, 512), (617, 512), (43, 32), (19, 16)] 2150217335732331130868004982731300682280277901569026949120 1075600838535862048064839337687400296572703175390700439515 where
  valid := by
    refine chunk_sound C [(280570812733305583909112341682582826842337464690371165838713251936027113643205, 25380109, 560885140101459802461489515961882792178076512444553984681484186028568362352640, 16777216, 4, [], [(10108927, 8388608), (6152191, 4194304), (4194271, 2097152), (1983103, 1048576), (524287, 262144), (16381, 8192), (43, 32), (19, 16)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert107 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert109 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 338880 262144 3 [] [(131071, 65536), (15493, 8192), (16381, 8192), (751, 512), (617, 512), (43, 32), (19, 16)] 2068078172177958435823144585564843814745538560 1034514950486118986006367411993675108290145115 where
  valid := by
    refine chunk_sound C [(1075600838535862048064839337687400296572703175390700439515, 3833077, 2150217335732331130868004982731300682280277901569026949120, 2097152, 3, [], [(1983103, 1048576), (524287, 262144), (131071, 65536), (16381, 8192), (751, 512), (617, 512), (43, 32), (19, 16)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert108 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert110 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 123873 65536 3 [] [(57073, 32768), (15493, 8192), (8191, 4096), (617, 512), (43, 32)] 1568743529277254488471704434381425183744327680 784745375172271201402824247655467803983994865 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert111 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 15485 8192 2 [] [(8191, 4096), (751, 512), (617, 512), (127, 64), (61, 32), (43, 32), (19, 16)] 62162225048091489087961757122560 31099558757073108946575617490805 where
  valid := by
    refine chunk_sound C [(14537942701253001773248065560365310530585, 30969, 29061431745716328787232282498877578280960, 16384, 2, [], [(28537, 16384), (16381, 8192), (617, 512), (127, 64), (61, 32), (43, 32)]), (1034514950486118986006367411993675108290145115, 338880, 2068078172177958435823144585564843814745538560, 262144, 3, [], [(131071, 65536), (15493, 8192), (16381, 8192), (751, 512), (617, 512), (43, 32), (19, 16)]), (784745375172271201402824247655467803983994865, 123873, 1568743529277254488471704434381425183744327680, 65536, 3, [], [(57073, 32768), (15493, 8192), (8191, 4096), (617, 512), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert106 C).valid
    · exact (cert109 C).valid
    · exact (cert110 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert112 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 3872 2048 2 [] [(751, 512), (617, 512), (127, 64), (61, 32), (43, 32), (19, 16)] 7588162237315855601557831680 3796796332202796843679113355 where
  valid := by
    refine chunk_sound C [(11385106131940263334512786418376138780485, 126534, 22759625532705468478089582798650380124160, 65536, 3, [], [(37087, 32768), (8191, 4096), (9871, 8192), (751, 512), (127, 64), (43, 32)]), (9587409324200565270854176197381971856805, 351209, 19166000448594078718391227619916109578240, 262144, 3, [], [(31231, 16384), (8191, 4096), (9871, 8192), (751, 512), (127, 64), (43, 32), (19, 16)]), (31099558757073108946575617490805, 15485, 62162225048091489087961757122560, 8192, 2, [], [(8191, 4096), (751, 512), (617, 512), (127, 64), (61, 32), (43, 32), (19, 16)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert104 C).valid
    · exact (cert105 C).valid
    · exact (cert111 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert113 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 35906515 33554432 4 [] [(7995391, 4194304), (1048573, 524288), (500953, 262144), (524221, 262144), (131071, 65536), (5503, 4096), (6007, 4096), (761, 512)] 1325156823610219549024679664173485323121807995198375835278120438829063830583702978560 662881410964497814825309737983598522869946729790541617444197293307245591086171190035 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert114 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 885357 524288 3 [] [(524287, 262144), (499711, 262144), (524221, 262144), (131071, 65536), (13183, 8192), (5503, 4096), (6007, 4096), (761, 512), (19, 16)] 157670469536420945356795655754787993976872447119237555470220355656744960 78871371056208539592548580129437460249146156300904581516319380831123815 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert115 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 435009 262144 3 [] [(262111, 131072), (131071, 65536), (13183, 8192), (5503, 4096), (6007, 4096), (761, 512), (61, 32), (19, 16)] 1148009340660790376925917444131000543953962654792417280 574271121090708450909957970648689929994678326041169395 where
  valid := by
    refine chunk_sound C [(662881410964497814825309737983598522869946729790541617444197293307245591086171190035, 35906515, 1325156823610219549024679664173485323121807995198375835278120438829063830583702978560, 33554432, 4, [], [(7995391, 4194304), (1048573, 524288), (500953, 262144), (524221, 262144), (131071, 65536), (5503, 4096), (6007, 4096), (761, 512)]), (78871371056208539592548580129437460249146156300904581516319380831123815, 885357, 157670469536420945356795655754787993976872447119237555470220355656744960, 524288, 3, [], [(524287, 262144), (499711, 262144), (524221, 262144), (131071, 65536), (13183, 8192), (5503, 4096), (6007, 4096), (761, 512), (19, 16)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert113 C).valid
    · exact (cert114 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert116 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 7085 4096 2 [] [(5503, 4096), (6007, 4096), (761, 512), (103, 64), (61, 32), (19, 16)] 309393690718092650550884376080547840 154801063080564958869852806349098515 where
  valid := by
    refine chunk_sound C [(574271121090708450909957970648689929994678326041169395, 435009, 1148009340660790376925917444131000543953962654792417280, 262144, 3, [], [(262111, 131072), (131071, 65536), (13183, 8192), (5503, 4096), (6007, 4096), (761, 512), (61, 32), (19, 16)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert115 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert117 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 8463868 8388608 4 [] [(4194271, 2097152), (26161, 16384), (16381, 8192), (6007, 4096), (1951, 1024), (1031, 1024), (19, 16)] 286834833427336805785546013890667397190374380834503513866240 143483010902807066149587046361087207146977813604672387154455 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert118 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 403331 262144 3 [] [(26161, 16384), (15607, 8192), (8191, 4096), (6007, 4096), (1031, 1024), (19, 16)] 497102226742738317053167396404248462699098275840 248665995772454947149651060538466512891470776485 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert119 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 12054880 8388608 4 [] [(4194271, 2097152), (2096893, 1048576), (1048573, 524288), (249727, 131072), (65983, 65536), (13183, 8192), (6007, 4096), (127, 64), (19, 16)] 175727397046528293559914840323159160774705292139527887007199994014258459497714481752965120 87903881260379577609807206959435268383803959235173726809625459394481847941777990803756565 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert120 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 1019009 524288 3 [] [(524287, 262144), (131071, 65536), (249727, 131072), (65983, 65536), (13183, 8192), (8191, 4096), (6007, 4096), (127, 64), (19, 16)] 18174414445830495584424601820194365630838197976335777366194257920 9091386923404937971915147778078421709264941291879201253103352205 where
  valid := by
    refine chunk_sound C [(87903881260379577609807206959435268383803959235173726809625459394481847941777990803756565, 12054880, 175727397046528293559914840323159160774705292139527887007199994014258459497714481752965120, 8388608, 4, [], [(4194271, 2097152), (2096893, 1048576), (1048573, 524288), (249727, 131072), (65983, 65536), (13183, 8192), (6007, 4096), (127, 64), (19, 16)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert119 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert121 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 116703273 67108864 4 [] [(39845887, 33554432), (1048573, 524288), (524221, 262144), (131071, 65536), (65983, 65536), (13183, 8192), (6007, 4096), (1951, 1024), (127, 64)] 417809134283997234438026367581839200262659336404589929956279885802328089192583659520 209000089996945587282051876832035768697152042172261079618148408867184267810064643115 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert122 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 59408117 33554432 4 [] [(1048573, 524288), (524221, 262144), (131071, 65536), (65983, 65536), (13183, 8192), (6007, 4096), (1951, 1024), (127, 64), (19, 16)] 10485627382278372976353955710105875925331601002457014634892310237942948823040 5245211130497498707509055497548235497860846771268037768067464751561039858645 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert123 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 1019009 524288 3 [] [(524287, 262144), (524221, 262144), (131071, 65536), (65983, 65536), (13183, 8192), (6007, 4096), (1951, 1024), (127, 64), (19, 16)] 9999892599166461285854842586318062364059762117367982264382208826408960 5002237450799800021084898712391255065561335997844725897069126089991865 where
  valid := by
    refine chunk_sound C [(209000089996945587282051876832035768697152042172261079618148408867184267810064643115, 116703273, 417809134283997234438026367581839200262659336404589929956279885802328089192583659520, 67108864, 4, [], [(39845887, 33554432), (1048573, 524288), (524221, 262144), (131071, 65536), (65983, 65536), (13183, 8192), (6007, 4096), (1951, 1024), (127, 64)]), (5245211130497498707509055497548235497860846771268037768067464751561039858645, 59408117, 10485627382278372976353955710105875925331601002457014634892310237942948823040, 33554432, 4, [], [(1048573, 524288), (524221, 262144), (131071, 65536), (65983, 65536), (13183, 8192), (6007, 4096), (1951, 1024), (127, 64), (19, 16)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert121 C).valid
    · exact (cert122 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert124 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 127377 65536 3 [] [(65983, 65536), (13183, 8192), (8191, 4096), (6007, 4096), (1951, 1024), (127, 64), (19, 16)] 1059042391485661546065573398155209904478213898240 529771924986744917857862612079140395890820529395 where
  valid := by
    refine chunk_sound C [(9091386923404937971915147778078421709264941291879201253103352205, 1019009, 18174414445830495584424601820194365630838197976335777366194257920, 524288, 3, [], [(524287, 262144), (131071, 65536), (249727, 131072), (65983, 65536), (13183, 8192), (8191, 4096), (6007, 4096), (127, 64), (19, 16)]), (5002237450799800021084898712391255065561335997844725897069126089991865, 1019009, 9999892599166461285854842586318062364059762117367982264382208826408960, 524288, 3, [], [(524287, 262144), (524221, 262144), (131071, 65536), (65983, 65536), (13183, 8192), (6007, 4096), (1951, 1024), (127, 64), (19, 16)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert120 C).valid
    · exact (cert123 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert125 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 10105 8192 2 [] [(8191, 4096), (6007, 4096), (1951, 1024), (1031, 1024), (127, 64), (103, 64), (19, 16)] 1217383779339523736945539632598131671040 609035530778370662498541306261999589555 where
  valid := by
    refine chunk_sound C [(143483010902807066149587046361087207146977813604672387154455, 8463868, 286834833427336805785546013890667397190374380834503513866240, 8388608, 4, [], [(4194271, 2097152), (26161, 16384), (16381, 8192), (6007, 4096), (1951, 1024), (1031, 1024), (19, 16)]), (248665995772454947149651060538466512891470776485, 403331, 497102226742738317053167396404248462699098275840, 262144, 3, [], [(26161, 16384), (15607, 8192), (8191, 4096), (6007, 4096), (1031, 1024), (19, 16)]), (529771924986744917857862612079140395890820529395, 127377, 1059042391485661546065573398155209904478213898240, 65536, 3, [], [(65983, 65536), (13183, 8192), (8191, 4096), (6007, 4096), (1951, 1024), (127, 64), (19, 16)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert117 C).valid
    · exact (cert118 C).valid
    · exact (cert124 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert126 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 336047 262144 3 [] [(131071, 65536), (13183, 8192), (5503, 4096), (1951, 1024), (751, 512), (911, 512), (127, 64)] 207901838616497828310351353732807476201390080 103998760068889085660757561626561927610167485 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert127 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 43600263 33554432 4 [] [(6152191, 4194304), (3348481, 2097152), (932863, 524288), (131071, 65536), (16381, 8192), (1951, 1024), (43, 32)] 97416596668812380639365560523568473303162015787816041080898537390080 48730571193423975264524491262804312115511466053497966693783832480585 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert128 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 12025294 8388608 4 [] [(6152191, 4194304), (4194271, 2097152), (932863, 524288), (16381, 8192), (13183, 8192), (1951, 1024), (127, 64), (43, 32)] 122022965553732420054530102974514597258757835425842146458145055047680 61039385192872102352294190259205145551382370763241890953749896995735 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert129 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 2065594 1048576 3 [] [(932863, 524288), (131071, 65536), (16381, 8192), (13183, 8192), (1951, 1024), (751, 512), (127, 64), (43, 32)] 4728845267711824078056371183899673704506293443960504320 2365504905081879550182485721077729893724684690901118135 where
  valid := by
    refine chunk_sound C [(48730571193423975264524491262804312115511466053497966693783832480585, 43600263, 97416596668812380639365560523568473303162015787816041080898537390080, 33554432, 4, [], [(6152191, 4194304), (3348481, 2097152), (932863, 524288), (131071, 65536), (16381, 8192), (1951, 1024), (43, 32)]), (61039385192872102352294190259205145551382370763241890953749896995735, 12025294, 122022965553732420054530102974514597258757835425842146458145055047680, 8388608, 4, [], [(6152191, 4194304), (4194271, 2097152), (932863, 524288), (16381, 8192), (13183, 8192), (1951, 1024), (127, 64), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert127 C).valid
    · exact (cert128 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert130 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 108867 65536 3 [] [(16381, 8192), (13183, 8192), (1951, 1024), (751, 512), (911, 512), (127, 64), (43, 32)] 38674690227737411693543058194618142204887040 19346364769569218140799542818576838263181495 where
  valid := by
    refine chunk_sound C [(2365504905081879550182485721077729893724684690901118135, 2065594, 4728845267711824078056371183899673704506293443960504320, 1048576, 3, [], [(932863, 524288), (131071, 65536), (16381, 8192), (13183, 8192), (1951, 1024), (751, 512), (127, 64), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert129 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert131 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 649533 524288 3 [] [(524287, 262144), (499423, 262144), (8191, 4096), (13183, 8192), (751, 512), (911, 512), (127, 64), (43, 32)] 9648204608240546556582242930948108077488477098339205120 4826318964497142151823468917783194298527568934751277765 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert132 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 162384 131072 3 [] [(15607, 8192), (8191, 4096), (13183, 8192), (751, 512), (911, 512), (127, 64), (43, 32)] 36847427974272098749409110749700888996085760 18432251691512532050757491286827954018281765 where
  valid := by
    refine chunk_sound C [(4826318964497142151823468917783194298527568934751277765, 649533, 9648204608240546556582242930948108077488477098339205120, 524288, 3, [], [(524287, 262144), (499423, 262144), (8191, 4096), (13183, 8192), (751, 512), (911, 512), (127, 64), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert131 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert133 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 25804343 16777216 4 [] [(16777183, 8388608), (6152191, 4194304), (626761, 524288), (131071, 65536), (15607, 8192), (16381, 8192), (127, 64), (103, 64)] 9994917816547937454504201427042323775866774494932133754926744549534788459362275819520 4999744176976508214659165598292587247469339825667484208698697239871537529829379630905 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert134 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 20333897 16777216 4 [] [(6152191, 4194304), (524287, 262144), (626761, 524288), (131071, 65536), (15607, 8192), (16381, 8192), (127, 64), (103, 64)] 595744662307329850736822188219567942740973365669240663685082344542134631137280 298008561805429923167623885266828599739857389984211545448285164432642686786535 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert135 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 381561 262144 3 [] [(313381, 262144), (131071, 65536), (15607, 8192), (16381, 8192), (751, 512), (127, 64), (103, 64)] 294684778713656720546636148935744650431889617407154208112640 147410316092290056457888254984059766784436764625395037883055 where
  valid := by
    refine chunk_sound C [(4999744176976508214659165598292587247469339825667484208698697239871537529829379630905, 25804343, 9994917816547937454504201427042323775866774494932133754926744549534788459362275819520, 16777216, 4, [], [(16777183, 8388608), (6152191, 4194304), (626761, 524288), (131071, 65536), (15607, 8192), (16381, 8192), (127, 64), (103, 64)]), (298008561805429923167623885266828599739857389984211545448285164432642686786535, 20333897, 595744662307329850736822188219567942740973365669240663685082344542134631137280, 16777216, 4, [], [(6152191, 4194304), (524287, 262144), (626761, 524288), (131071, 65536), (15607, 8192), (16381, 8192), (127, 64), (103, 64)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert133 C).valid
    · exact (cert134 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert136 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 451641 262144 3 [] [(210943, 131072), (131071, 65536), (156691, 131072), (15607, 8192), (16381, 8192), (751, 512), (127, 64)] 198358508022074028690191573865447663046073237947089294458880 99224823162399575530731991317605468694047962194181221823165 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert137 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 95391 65536 3 [] [(15607, 8192), (16381, 8192), (751, 512), (911, 512), (127, 64), (103, 64), (43, 32)] 45785388734414860566809773384526696263188480 22903642187564802209167751253093280343887855 where
  valid := by
    refine chunk_sound C [(147410316092290056457888254984059766784436764625395037883055, 381561, 294684778713656720546636148935744650431889617407154208112640, 262144, 3, [], [(313381, 262144), (131071, 65536), (15607, 8192), (16381, 8192), (751, 512), (127, 64), (103, 64)]), (99224823162399575530731991317605468694047962194181221823165, 451641, 198358508022074028690191573865447663046073237947089294458880, 262144, 3, [], [(210943, 131072), (131071, 65536), (156691, 131072), (15607, 8192), (16381, 8192), (751, 512), (127, 64)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert135 C).valid
    · exact (cert136 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert138 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 954369 524288 3 [] [(524287, 262144), (499423, 262144), (626761, 524288), (131071, 65536), (52321, 32768), (8191, 4096), (751, 512)] 4040992497613003860756961764535109486897428716002001800918219543221643367489208320 2021424090235556430907521678018712720386685247039995495739243506352839804647708355 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert139 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 238593 131072 3 [] [(131071, 65536), (156691, 131072), (52321, 32768), (15607, 8192), (8191, 4096), (751, 512)] 78572760630762778697613153443772961527948559584928506839040 39304762994889286898973780036248130655362384872297520180655 where
  valid := by
    refine chunk_sound C [(2021424090235556430907521678018712720386685247039995495739243506352839804647708355, 954369, 4040992497613003860756961764535109486897428716002001800918219543221643367489208320, 524288, 3, [], [(524287, 262144), (499423, 262144), (626761, 524288), (131071, 65536), (52321, 32768), (8191, 4096), (751, 512)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert138 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert140 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 3729 2048 2 [] [(1951, 1024), (751, 512), (911, 512), (127, 64), (103, 64), (43, 32)] 21858622218063724469947717386240 10937241046677950082460863195715 where
  valid := by
    refine chunk_sound C [(103998760068889085660757561626561927610167485, 336047, 207901838616497828310351353732807476201390080, 262144, 3, [], [(131071, 65536), (13183, 8192), (5503, 4096), (1951, 1024), (751, 512), (911, 512), (127, 64)]), (19346364769569218140799542818576838263181495, 108867, 38674690227737411693543058194618142204887040, 65536, 3, [], [(16381, 8192), (13183, 8192), (1951, 1024), (751, 512), (911, 512), (127, 64), (43, 32)]), (18432251691512532050757491286827954018281765, 162384, 36847427974272098749409110749700888996085760, 131072, 3, [], [(15607, 8192), (8191, 4096), (13183, 8192), (751, 512), (911, 512), (127, 64), (43, 32)]), (22903642187564802209167751253093280343887855, 95391, 45785388734414860566809773384526696263188480, 65536, 3, [], [(15607, 8192), (16381, 8192), (751, 512), (911, 512), (127, 64), (103, 64), (43, 32)]), (39304762994889286898973780036248130655362384872297520180655, 238593, 78572760630762778697613153443772961527948559584928506839040, 131072, 3, [], [(131071, 65536), (156691, 131072), (52321, 32768), (15607, 8192), (8191, 4096), (751, 512)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert126 C).valid
    · exact (cert130 C).valid
    · exact (cert132 C).valid
    · exact (cert137 C).valid
    · exact (cert139 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert141 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 1034325 524288 3 [] [(524287, 262144), (31231, 16384), (8191, 4096), (5503, 4096), (6007, 4096), (3643, 2048), (127, 64), (103, 64)] 181004488978808063020476410459588208867205343996805120 90543803859553844934964046240932513002389020356992665 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert142 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 258582 131072 3 [] [(31231, 16384), (8191, 4096), (5503, 4096), (6007, 4096), (3643, 2048), (127, 64), (103, 64)] 345238664586654783287957020682503144964609802240 172698929898231016475640338671247833729215144295 where
  valid := by
    refine chunk_sound C [(90543803859553844934964046240932513002389020356992665, 1034325, 181004488978808063020476410459588208867205343996805120, 524288, 3, [], [(524287, 262144), (31231, 16384), (8191, 4096), (5503, 4096), (6007, 4096), (3643, 2048), (127, 64), (103, 64)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert141 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert143 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 5121 4096 2 [] [(3643, 2048), (751, 512), (127, 64), (103, 64), (61, 32), (43, 32)] 40805747624295190557627808481280 20422536716067540825425384224495 where
  valid := by
    refine chunk_sound C [(172698929898231016475640338671247833729215144295, 258582, 345238664586654783287957020682503144964609802240, 131072, 3, [], [(31231, 16384), (8191, 4096), (5503, 4096), (6007, 4096), (3643, 2048), (127, 64), (103, 64)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert142 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert144 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 143540 131072 3 [] [(1523, 1024), (751, 512), (823, 512), (61, 32), (43, 32), (19, 16)] 15419145666225818582365513973760 7713151750205217901095409033135 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert145 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 13698679 8388608 4 [] [(4194271, 2097152), (2096893, 1048576), (1685503, 1048576), (524287, 262144), (46831, 32768), (6007, 4096), (127, 64), (43, 32), (19, 16)] 72928718896824951047473612894046154894969794740604860746666841612777897894871040 36481035344005156929897175140137084808347504000166726055743543307013857062643255 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert146 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 942781 524288 3 [] [(524287, 262144), (131071, 65536), (46831, 32768), (8191, 4096), (6007, 4096), (823, 512), (127, 64), (43, 32), (19, 16)] 4692333089085906583667966680746936623963083858866339840 2347244804780391007704262214026191069201033463356150685 where
  valid := by
    refine chunk_sound C [(36481035344005156929897175140137084808347504000166726055743543307013857062643255, 13698679, 72928718896824951047473612894046154894969794740604860746666841612777897894871040, 8388608, 4, [], [(4194271, 2097152), (2096893, 1048576), (1685503, 1048576), (524287, 262144), (46831, 32768), (6007, 4096), (127, 64), (43, 32), (19, 16)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert145 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert147 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 471391 262144 3 [] [(131071, 65536), (46831, 32768), (8191, 4096), (6007, 4096), (823, 512), (127, 64), (43, 32), (19, 16)] 8949915102168858687721188889974473236013572423680 4477022708517264413773872352406584693499998022755 where
  valid := by
    refine chunk_sound C [(2347244804780391007704262214026191069201033463356150685, 942781, 4692333089085906583667966680746936623963083858866339840, 524288, 3, [], [(524287, 262144), (131071, 65536), (46831, 32768), (8191, 4096), (6007, 4096), (823, 512), (127, 64), (43, 32), (19, 16)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert146 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert148 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 84231 65536 3 [] [(46831, 32768), (8191, 4096), (6007, 4096), (823, 512), (127, 64), (43, 32), (19, 16)] 68282433335638875486154090041919504058941440 34157233167651611826978296895625917964309405 where
  valid := by
    refine chunk_sound C [(4477022708517264413773872352406584693499998022755, 471391, 8949915102168858687721188889974473236013572423680, 262144, 3, [], [(131071, 65536), (46831, 32768), (8191, 4096), (6007, 4096), (823, 512), (127, 64), (43, 32), (19, 16)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert147 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert149 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 889793 524288 3 [] [(524287, 262144), (524221, 262144), (131071, 65536), (5503, 4096), (2927, 2048), (751, 512), (823, 512), (127, 64), (19, 16)] 12612372144445617740158443398716012374579915357269738221731840 6309086731465155387592461286071799160841952141195868619546865 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert150 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 111225 65536 3 [] [(8191, 4096), (5503, 4096), (2927, 2048), (751, 512), (823, 512), (127, 64), (19, 16)] 1335718021538971450390312459734834216960 668176402162240114511906707435665794395 where
  valid := by
    refine chunk_sound C [(6309086731465155387592461286071799160841952141195868619546865, 889793, 12612372144445617740158443398716012374579915357269738221731840, 524288, 3, [], [(524287, 262144), (524221, 262144), (131071, 65536), (5503, 4096), (2927, 2048), (751, 512), (823, 512), (127, 64), (19, 16)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert149 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert151 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 1179674 1048576 3 [] [(524287, 262144), (528127, 524288), (131071, 65536), (6007, 4096), (823, 512), (127, 64), (61, 32), (19, 16)] 4553381077528361832889694925854388140963290719191040 2277733480341783068736734576238577914649241801161555 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert152 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 1351317 1048576 3 [] [(524287, 262144), (499711, 262144), (131071, 65536), (6007, 4096), (2063, 2048), (823, 512), (127, 64), (19, 16)] 4308385779609967182646962915786604775162551373660160 2155179483713335540620915749103446724570581071788115 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert153 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 430243 262144 3 [] [(131071, 65536), (6007, 4096), (2063, 2048), (823, 512), (127, 64), (61, 32), (19, 16)] 16444659576651927200706961594440336015360 8226127666267946817973954632141704026195 where
  valid := by
    refine chunk_sound C [(2277733480341783068736734576238577914649241801161555, 1179674, 4553381077528361832889694925854388140963290719191040, 1048576, 3, [], [(524287, 262144), (528127, 524288), (131071, 65536), (6007, 4096), (823, 512), (127, 64), (61, 32), (19, 16)]), (2155179483713335540620915749103446724570581071788115, 1351317, 4308385779609967182646962915786604775162551373660160, 1048576, 3, [], [(524287, 262144), (499711, 262144), (131071, 65536), (6007, 4096), (2063, 2048), (823, 512), (127, 64), (19, 16)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert151 C).valid
    · exact (cert152 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert154 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 488293 262144 3 [] [(57073, 32768), (8191, 4096), (2063, 2048), (823, 512), (127, 64), (61, 32)] 278635742388731402625153646793447922141757440 139382144818773228274533534416556016203315085 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert155 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 17650 16384 2 [] [(8191, 4096), (2063, 2048), (751, 512), (823, 512), (127, 64), (61, 32), (19, 16)] 171070443332347777970070755601285120 85579181095847359727446459612878085 where
  valid := by
    refine chunk_sound C [(139382144818773228274533534416556016203315085, 488293, 278635742388731402625153646793447922141757440, 262144, 3, [], [(57073, 32768), (8191, 4096), (2063, 2048), (823, 512), (127, 64), (61, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert154 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert156 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 1455044765 1073741824 4 [] [(98435053, 67108864), (2096893, 1048576), (524287, 262144), (39503, 32768), (1951, 1024), (127, 64), (43, 32), (19, 16)] 219572994922885604877176144070358152552669455755396154703684712631282049598095360 109836697124246236503863655450841335408530414377745139757641321433642328209048795 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert157 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 5162412 4194304 3 [] [(2096893, 1048576), (524287, 262144), (39503, 32768), (1951, 1024), (751, 512), (127, 64), (43, 32), (19, 16)] 7366809916641000000313406008950741602442341412574687395840 3685089899384403412724629374010423412240650386395051094895 where
  valid := by
    refine chunk_sound C [(109836697124246236503863655450841335408530414377745139757641321433642328209048795, 1455044765, 219572994922885604877176144070358152552669455755396154703684712631282049598095360, 1073741824, 4, [], [(98435053, 67108864), (2096893, 1048576), (524287, 262144), (39503, 32768), (1951, 1024), (127, 64), (43, 32), (19, 16)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert156 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert158 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 615614 524288 3 [] [(524287, 262144), (39503, 32768), (8191, 4096), (1951, 1024), (751, 512), (127, 64), (43, 32), (19, 16)] 3350858520075940517981281059918737878359736320 1676198068467779144398013387728172438383118245 where
  valid := by
    refine chunk_sound C [(3685089899384403412724629374010423412240650386395051094895, 5162412, 7366809916641000000313406008950741602442341412574687395840, 4194304, 3, [], [(2096893, 1048576), (524287, 262144), (39503, 32768), (1951, 1024), (751, 512), (127, 64), (43, 32), (19, 16)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert157 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert159 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 2812641 2097152 3 [] [(131071, 65536), (48767, 32768), (8191, 4096), (1951, 1024), (751, 512), (823, 512), (43, 32), (19, 16)] 1034165326973619552329581274871639636820623360 517319466027978675882312084511562601657264565 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert160 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 959169 524288 3 [] [(524287, 262144), (262111, 131072), (48767, 32768), (1951, 1024), (751, 512), (823, 512), (43, 32), (19, 16)] 1084268568734837472400844828476620833945308920545280 542383593789975851928388830604830784129244059197355 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert161 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 479585 262144 3 [] [(262111, 131072), (48767, 32768), (1951, 1024), (751, 512), (823, 512), (43, 32), (19, 16)] 2068078172177958435823144585564843814745538560 1034516579259023878006490396681265764989870165 where
  valid := by
    refine chunk_sound C [(542383593789975851928388830604830784129244059197355, 959169, 1084268568734837472400844828476620833945308920545280, 524288, 3, [], [(524287, 262144), (262111, 131072), (48767, 32768), (1951, 1024), (751, 512), (823, 512), (43, 32), (19, 16)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert160 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert162 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 959169 524288 3 [] [(524287, 262144), (249727, 131072), (48767, 32768), (8191, 4096), (751, 512), (823, 512), (43, 32), (19, 16)] 1033040155097872254256646690444579292895762521784320 516757510086907072097396742221625865485400197516235 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert163 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 959169 524288 3 [] [(524287, 262144), (283111, 262144), (48767, 32768), (8191, 4096), (1951, 1024), (751, 512), (19, 16)] 1171138456200621514796529655565838563438241282785280 585838677588784344858850220789529047333436654102355 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert164 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 239793 131072 3 [] [(48767, 32768), (8191, 4096), (1951, 1024), (751, 512), (823, 512), (43, 32), (19, 16)] 7890055290020901125561380576108090490880 3946864417208830907541043285788333053515 where
  valid := by
    refine chunk_sound C [(1034516579259023878006490396681265764989870165, 479585, 2068078172177958435823144585564843814745538560, 262144, 3, [], [(262111, 131072), (48767, 32768), (1951, 1024), (751, 512), (823, 512), (43, 32), (19, 16)]), (516757510086907072097396742221625865485400197516235, 959169, 1033040155097872254256646690444579292895762521784320, 524288, 3, [], [(524287, 262144), (249727, 131072), (48767, 32768), (8191, 4096), (751, 512), (823, 512), (43, 32), (19, 16)]), (585838677588784344858850220789529047333436654102355, 959169, 1171138456200621514796529655565838563438241282785280, 524288, 3, [], [(524287, 262144), (283111, 262144), (48767, 32768), (8191, 4096), (1951, 1024), (751, 512), (19, 16)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert161 C).valid
    · exact (cert162 C).valid
    · exact (cert163 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert165 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 764010136805 549755813888 6 [] [(441843891487, 274877906944), (2147483647, 1073741824), (39845887, 33554432), (33554167, 16777216), (262111, 131072), (66047, 65536), (1951, 1024), (751, 512), (127, 64)] 17182085855706662328692694274582243712401351342335058128957789890627100718527810159417665514376483496263680 8594971159670306044785458837218382846904002897417989189902737918651288457153610786424858398495276487726365 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert166 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 382005068403 274877906944 5 [] [(2147483647, 1073741824), (39845887, 33554432), (33554167, 16777216), (16777183, 8388608), (262111, 131072), (66047, 65536), (1951, 1024), (751, 512), (823, 512), (127, 64)] 38887231863367990255565432339238368536938824613756879389432211813887410640584716756471628431360 19452506474049983848080671331954877946342314230501111895306698776190449022523346627997146147395 where
  valid := by
    refine chunk_sound C [(8594971159670306044785458837218382846904002897417989189902737918651288457153610786424858398495276487726365, 764010136805, 17182085855706662328692694274582243712401351342335058128957789890627100718527810159417665514376483496263680, 549755813888, 6, [], [(441843891487, 274877906944), (2147483647, 1073741824), (39845887, 33554432), (33554167, 16777216), (262111, 131072), (66047, 65536), (1951, 1024), (751, 512), (127, 64)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert165 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert167 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 192174229543 137438953472 5 [] [(4261412863, 2147483648), (4328456191, 4294967296), (39845887, 33554432), (33554167, 16777216), (16777183, 8388608), (262111, 131072), (1951, 1024), (751, 512), (823, 512)] 334013332854520768364528562107524012951980252934788790123823431983433082822138619931714118309648699228160 167083029787264369117697476381584684021057575746823674572900345785009294727991652298586750317296210089405 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert168 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 2123607460 1073741824 4 [] [(39845887, 33554432), (33554167, 16777216), (16777183, 8388608), (262111, 131072), (66047, 65536), (1951, 1024), (751, 512), (823, 512), (127, 64)] 18108278449330474369025524863618597638299141364990211738940426993131363131378179768320 9058279210286337443798318866525402671130242246031460418057702106539230388152681764285 where
  valid := by
    refine chunk_sound C [(19452506474049983848080671331954877946342314230501111895306698776190449022523346627997146147395, 382005068403, 38887231863367990255565432339238368536938824613756879389432211813887410640584716756471628431360, 274877906944, 5, [], [(2147483647, 1073741824), (39845887, 33554432), (33554167, 16777216), (16777183, 8388608), (262111, 131072), (66047, 65536), (1951, 1024), (751, 512), (823, 512), (127, 64)]), (167083029787264369117697476381584684021057575746823674572900345785009294727991652298586750317296210089405, 192174229543, 334013332854520768364528562107524012951980252934788790123823431983433082822138619931714118309648699228160, 137438953472, 5, [], [(4261412863, 2147483648), (4328456191, 4294967296), (39845887, 33554432), (33554167, 16777216), (16777183, 8388608), (262111, 131072), (1951, 1024), (751, 512), (823, 512)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert166 C).valid
    · exact (cert167 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert169 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 8697550 8388608 4 [] [(4194271, 2097152), (524287, 262144), (262111, 131072), (66047, 65536), (1951, 1024), (751, 512), (823, 512), (127, 64), (19, 16)] 807287284227342004116574042460170029557768285121440297747742720 403828253537892077611213320128623037515201724511531564495023755 where
  valid := by
    refine chunk_sound C [(9058279210286337443798318866525402671130242246031460418057702106539230388152681764285, 2123607460, 18108278449330474369025524863618597638299141364990211738940426993131363131378179768320, 1073741824, 4, [], [(39845887, 33554432), (33554167, 16777216), (16777183, 8388608), (262111, 131072), (66047, 65536), (1951, 1024), (751, 512), (823, 512), (127, 64)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert168 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert170 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 5659383 4194304 3 [] [(524287, 262144), (262111, 131072), (131071, 65536), (66047, 65536), (1951, 1024), (751, 512), (823, 512), (127, 64), (19, 16)] 192473755690461182325937383760559646479238419711797493760 96280915929822388112550028390779479321961247738053064405 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert171 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 2829692 2097152 3 [] [(524287, 262144), (262111, 131072), (131071, 65536), (66047, 65536), (1951, 1024), (751, 512), (823, 512), (127, 64), (19, 16)] 192473755690461182325937383760559646479238419711797493760 96280915929822388112550028390779479321961247738053064405 where
  valid := by
    refine chunk_sound C [(403828253537892077611213320128623037515201724511531564495023755, 8697550, 807287284227342004116574042460170029557768285121440297747742720, 8388608, 4, [], [(4194271, 2097152), (524287, 262144), (262111, 131072), (66047, 65536), (1951, 1024), (751, 512), (823, 512), (127, 64), (19, 16)]), (96280915929822388112550028390779479321961247738053064405, 5659383, 192473755690461182325937383760559646479238419711797493760, 4194304, 3, [], [(524287, 262144), (262111, 131072), (131071, 65536), (66047, 65536), (1951, 1024), (751, 512), (823, 512), (127, 64), (19, 16)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert169 C).valid
    · exact (cert170 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert172 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 442332 262144 3 [] [(262111, 131072), (131071, 65536), (66047, 65536), (1951, 1024), (751, 512), (823, 512), (127, 64), (19, 16)] 367114554768488278056978957673186581572033729003520 183641623633281748570058056733772684277812052822315 where
  valid := by
    refine chunk_sound C [(96280915929822388112550028390779479321961247738053064405, 2829692, 192473755690461182325937383760559646479238419711797493760, 2097152, 3, [], [(524287, 262144), (262111, 131072), (131071, 65536), (66047, 65536), (1951, 1024), (751, 512), (823, 512), (127, 64), (19, 16)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert171 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert173 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 1206903933 1073741824 4 [] [(6152191, 4194304), (524287, 262144), (249727, 131072), (131071, 65536), (66047, 65536), (8191, 4096), (823, 512), (127, 64), (19, 16)] 1128188675589865875269810394270067313650479796785150098386452480 564352269382995027396256010826314683338342594389204173475964235 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert174 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 482730 262144 3 [] [(249727, 131072), (131071, 65536), (66047, 65536), (8191, 4096), (751, 512), (823, 512), (127, 64), (19, 16)] 349769501332350448291620532985172516492266050682880 174965078707374170580993885544501570428731226522955 where
  valid := by
    refine chunk_sound C [(564352269382995027396256010826314683338342594389204173475964235, 1206903933, 1128188675589865875269810394270067313650479796785150098386452480, 1073741824, 4, [], [(6152191, 4194304), (524287, 262144), (249727, 131072), (131071, 65536), (66047, 65536), (8191, 4096), (823, 512), (127, 64), (19, 16)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert173 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert175 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 658333 524288 3 [] [(524287, 262144), (456607, 262144), (131071, 65536), (66047, 65536), (8191, 4096), (1951, 1024), (823, 512), (127, 64)] 335295814912366086022317241958176730022250398103728291840 167724895864608548168169709830677253967833320409785150485 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert176 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 164584 131072 3 [] [(131071, 65536), (66047, 65536), (8191, 4096), (1951, 1024), (751, 512), (823, 512), (127, 64), (19, 16)] 1400601860153248527564472277778913523883048960 700625397763854811778437596032874180319834165 where
  valid := by
    refine chunk_sound C [(183641623633281748570058056733772684277812052822315, 442332, 367114554768488278056978957673186581572033729003520, 262144, 3, [], [(262111, 131072), (131071, 65536), (66047, 65536), (1951, 1024), (751, 512), (823, 512), (127, 64), (19, 16)]), (174965078707374170580993885544501570428731226522955, 482730, 349769501332350448291620532985172516492266050682880, 262144, 3, [], [(249727, 131072), (131071, 65536), (66047, 65536), (8191, 4096), (751, 512), (823, 512), (127, 64), (19, 16)]), (167724895864608548168169709830677253967833320409785150485, 658333, 335295814912366086022317241958176730022250398103728291840, 524288, 3, [], [(524287, 262144), (456607, 262144), (131071, 65536), (66047, 65536), (8191, 4096), (1951, 1024), (823, 512), (127, 64)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert172 C).valid
    · exact (cert174 C).valid
    · exact (cert175 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert177 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 3133895238 2147483648 5 [] [(33554167, 16777216), (262111, 131072), (58367, 32768), (1951, 1024), (751, 512), (823, 512), (127, 64), (43, 32)] 45658307632209573097415313995521535751571666995797929533080862720 22839592393953344400110075184586295040426099914094454565768054755 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert178 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 53319845 33554432 4 [] [(49217527, 33554432), (14941951, 8388608), (262111, 131072), (131071, 65536), (1951, 1024), (823, 512), (127, 64), (43, 32)] 1467823236991096799161119413199309733954663670397901025830211416636784640 734247211424143195596101062690954359154573156559204310327191262272123005 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert179 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 51186623 33554432 4 [] [(14941951, 8388608), (6152191, 4194304), (262111, 131072), (131071, 65536), (1951, 1024), (823, 512), (127, 64), (43, 32)] 29823180818652590580354206598903336509600069113546316788405370880 14918409277738460845383415194569901067044127523091607392772726315 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert180 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 9434107 8388608 4 [] [(6152191, 4194304), (262111, 131072), (131071, 65536), (58367, 32768), (1951, 1024), (823, 512), (127, 64), (43, 32)] 1995936061008132711198256198313536043322858292781713981440 998424454593544099119547052093123653466948695193258724565 where
  valid := by
    refine chunk_sound C [(734247211424143195596101062690954359154573156559204310327191262272123005, 53319845, 1467823236991096799161119413199309733954663670397901025830211416636784640, 33554432, 4, [], [(49217527, 33554432), (14941951, 8388608), (262111, 131072), (131071, 65536), (1951, 1024), (823, 512), (127, 64), (43, 32)]), (14918409277738460845383415194569901067044127523091607392772726315, 51186623, 29823180818652590580354206598903336509600069113546316788405370880, 33554432, 4, [], [(14941951, 8388608), (6152191, 4194304), (262111, 131072), (131071, 65536), (1951, 1024), (823, 512), (127, 64), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert178 C).valid
    · exact (cert179 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert181 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 3723811 2097152 3 [] [(262111, 131072), (131071, 65536), (58367, 32768), (1951, 1024), (751, 512), (823, 512), (127, 64), (43, 32)] 324426815841919873631748846315839304645053062840320 162287623156294090856338343866944906857889928188715 where
  valid := by
    refine chunk_sound C [(22839592393953344400110075184586295040426099914094454565768054755, 3133895238, 45658307632209573097415313995521535751571666995797929533080862720, 2147483648, 5, [], [(33554167, 16777216), (262111, 131072), (58367, 32768), (1951, 1024), (751, 512), (823, 512), (127, 64), (43, 32)]), (998424454593544099119547052093123653466948695193258724565, 9434107, 1995936061008132711198256198313536043322858292781713981440, 8388608, 4, [], [(6152191, 4194304), (262111, 131072), (131071, 65536), (58367, 32768), (1951, 1024), (823, 512), (127, 64), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert177 C).valid
    · exact (cert180 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert182 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 24881679 16777216 4 [] [(9059551, 8388608), (6152191, 4194304), (4194271, 2097152), (58367, 32768), (8191, 4096), (1951, 1024), (127, 64)] 81918371765793066540110428115333594842225734345029998938762966844047360 40977916009863896276898293760136630578317381012904036719446207647680365 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert183 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 1813121 1048576 3 [] [(283111, 262144), (131071, 65536), (58367, 32768), (8191, 4096), (1951, 1024), (751, 512), (127, 64)] 350419380595461555608410448122061932367347785400320 175289901146466864635321695276103023243755796053715 where
  valid := by
    refine chunk_sound C [(40977916009863896276898293760136630578317381012904036719446207647680365, 24881679, 81918371765793066540110428115333594842225734345029998938762966844047360, 16777216, 4, [], [(9059551, 8388608), (6152191, 4194304), (4194271, 2097152), (58367, 32768), (8191, 4096), (1951, 1024), (127, 64)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert182 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert184 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 1340910 1048576 3 [] [(524287, 262144), (699007, 524288), (131071, 65536), (58367, 32768), (8191, 4096), (1951, 1024), (751, 512), (823, 512)] 453609251599153053793174857296281701335028501296122429440 226908500838105231206112049558455497501023023937076124085 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert185 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 55288052925 34359738368 5 [] [(1574961151, 1073741824), (33554167, 16777216), (1048447, 524288), (1048573, 524288), (58367, 32768), (1951, 1024), (823, 512), (127, 64), (43, 32)] 158131594365664956408583362471832172399565757733809872278421635719088996647267593093120 79101949813578166222337973689550851864123865610299658751740529056335549137449051174135 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert186 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 4867383535 4294967296 5 [] [(2147483647, 1073741824), (33554167, 16777216), (1048447, 524288), (1048573, 524288), (58367, 32768), (1951, 1024), (751, 512), (823, 512), (127, 64), (43, 32)] 215614850373423322719559737910993534669980473927325311868313921406587393564316931194880 107856719870593055992603696042167778621687073842333900170622823785200104607175032911095 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert187 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 2980135267 2147483648 5 [] [(33554167, 16777216), (1048447, 524288), (1048573, 524288), (58367, 32768), (1951, 1024), (751, 512), (823, 512), (127, 64), (43, 32)] 100403488787553889080677059437610923624588397297694027362537533699808359874560 50224699043118280840908166432322908683684646396906369630028118107108502981385 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert188 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 1490067634 1073741824 4 [] [(33554167, 16777216), (1048447, 524288), (1048573, 524288), (58367, 32768), (1951, 1024), (751, 512), (823, 512), (127, 64), (43, 32)] 100403488787553889080677059437610923624588397297694027362537533699808359874560 50224699043118280840908166432322908683684646396906369630028118107108502981385 where
  valid := by
    refine chunk_sound C [(79101949813578166222337973689550851864123865610299658751740529056335549137449051174135, 55288052925, 158131594365664956408583362471832172399565757733809872278421635719088996647267593093120, 34359738368, 5, [], [(1574961151, 1073741824), (33554167, 16777216), (1048447, 524288), (1048573, 524288), (58367, 32768), (1951, 1024), (823, 512), (127, 64), (43, 32)]), (107856719870593055992603696042167778621687073842333900170622823785200104607175032911095, 4867383535, 215614850373423322719559737910993534669980473927325311868313921406587393564316931194880, 4294967296, 5, [], [(2147483647, 1073741824), (33554167, 16777216), (1048447, 524288), (1048573, 524288), (58367, 32768), (1951, 1024), (751, 512), (823, 512), (127, 64), (43, 32)]), (50224699043118280840908166432322908683684646396906369630028118107108502981385, 2980135267, 100403488787553889080677059437610923624588397297694027362537533699808359874560, 2147483648, 5, [], [(33554167, 16777216), (1048447, 524288), (1048573, 524288), (58367, 32768), (1951, 1024), (751, 512), (823, 512), (127, 64), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert185 C).valid
    · exact (cert186 C).valid
    · exact (cert187 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert189 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 1076523395 1073741824 4 [] [(536866807, 268435456), (3995647, 2097152), (1048447, 524288), (1048573, 524288), (58367, 32768), (751, 512), (823, 512), (127, 64), (43, 32)] 102701334742467740747649830097765251263548052715370498695110706536368577578868911636480 51374147424324163932881797195680539716394706105528570046076702897661135324573029411095 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert190 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 40393788711 34359738368 5 [] [(32732348413, 17179869184), (2147477503, 1073741824), (119535607, 67108864), (98435053, 67108864), (1048447, 524288), (131071, 65536), (823, 512), (127, 64), (43, 32)] 43692086957637129276493402647976358427483663354720389616065306378413881529808656699625450854516535188581851775611757464404277329920 21856032525303314342189303448858255817478064913454851450965823363200589724106704947681316061265855257620093910259055101804719433705 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert191 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 8590420742 8589934592 5 [] [(2147477503, 1073741824), (119535607, 67108864), (98435053, 67108864), (1048447, 524288), (131071, 65536), (1951, 1024), (823, 512), (127, 64), (43, 32)] 81560232355562602177668894779299620152202280817693725360982681173774748539859329996546818854235288186818396160 40798762783434968698396044991532345605443976860918909986778672108335674162449544649805295590483536672885678755 where
  valid := by
    refine chunk_sound C [(21856032525303314342189303448858255817478064913454851450965823363200589724106704947681316061265855257620093910259055101804719433705, 40393788711, 43692086957637129276493402647976358427483663354720389616065306378413881529808656699625450854516535188581851775611757464404277329920, 34359738368, 5, [], [(32732348413, 17179869184), (2147477503, 1073741824), (119535607, 67108864), (98435053, 67108864), (1048447, 524288), (131071, 65536), (823, 512), (127, 64), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert190 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert192 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 80783230033 68719476736 5 [] [(32732348413, 17179869184), (2147483647, 1073741824), (119535607, 67108864), (98435053, 67108864), (1048447, 524288), (1048573, 524288), (131071, 65536), (823, 512), (127, 64), (43, 32)] 43692211962058254855149184820708198679974698743758696115630761712395526338176399742761311568413005486410964050632501690387964887040 21856095056092879248547867714143781272001880050823872944555511848062330091508944928956313638740305017858025873291584542759028461545 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert193 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 18080426083 17179869184 5 [] [(16366174207, 8589934592), (2147483647, 1073741824), (119535607, 67108864), (98435053, 67108864), (1048447, 524288), (1048573, 524288), (131071, 65536), (823, 512), (127, 64), (43, 32)] 1334832790163341772106470674472523005326418212913462730185356437480683060719433039295440501246676161767772757358396047360 667721569510499859060261302435617003891442723377437762475020610983325050662289763185660907768130477826403975999116911965 where
  valid := by
    refine chunk_sound C [(21856095056092879248547867714143781272001880050823872944555511848062330091508944928956313638740305017858025873291584542759028461545, 80783230033, 43692211962058254855149184820708198679974698743758696115630761712395526338176399742761311568413005486410964050632501690387964887040, 68719476736, 5, [], [(32732348413, 17179869184), (2147483647, 1073741824), (119535607, 67108864), (98435053, 67108864), (1048447, 524288), (1048573, 524288), (131071, 65536), (823, 512), (127, 64), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert192 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert194 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 1718002431 1073741824 4 [] [(119535607, 67108864), (98435053, 67108864), (1048447, 524288), (1048573, 524288), (131071, 65536), (1951, 1024), (823, 512), (127, 64), (43, 32)] 37979551452177914026553125084238191000953219213649897848235005852603682753111312683882167854474199040 18998458762170775904233556476764797850105336754682132745387215406063173162121617182690130184094197085 where
  valid := by
    refine chunk_sound C [(40798762783434968698396044991532345605443976860918909986778672108335674162449544649805295590483536672885678755, 8590420742, 81560232355562602177668894779299620152202280817693725360982681173774748539859329996546818854235288186818396160, 8589934592, 5, [], [(2147477503, 1073741824), (119535607, 67108864), (98435053, 67108864), (1048447, 524288), (131071, 65536), (1951, 1024), (823, 512), (127, 64), (43, 32)]), (667721569510499859060261302435617003891442723377437762475020610983325050662289763185660907768130477826403975999116911965, 18080426083, 1334832790163341772106470674472523005326418212913462730185356437480683060719433039295440501246676161767772757358396047360, 17179869184, 5, [], [(16366174207, 8589934592), (2147483647, 1073741824), (119535607, 67108864), (98435053, 67108864), (1048447, 524288), (1048573, 524288), (131071, 65536), (823, 512), (127, 64), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert191 C).valid
    · exact (cert193 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert195 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 475569167 268435456 4 [] [(67108351, 33554432), (49217527, 33554432), (14941951, 8388608), (1048447, 524288), (1048573, 524288), (1951, 1024), (823, 512), (127, 64), (43, 32)] 216610411011344373924254762560308739998070959814018581396215078102582278075151345543219773440 108354728231821011774192534550918260052142876242367633450316549298965568342941587112198801385 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert196 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 1957324429 1073741824 4 [] [(119535607, 67108864), (33292033, 16777216), (6152191, 4194304), (1048447, 524288), (1048573, 524288), (1951, 1024), (823, 512), (43, 32)] 260988024379821647375897980046725872942695829166880098876812478570696263371446453221489377280 130553680367293551436059762169336000174942992923164304107729306107324836778674827700379429655 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert197 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 25364792 16777216 4 [] [(14941951, 8388608), (6152191, 4194304), (1048447, 524288), (1048573, 524288), (131071, 65536), (1951, 1024), (823, 512), (127, 64), (43, 32)] 65581743087262779866253794906448261917635788921986541064207200923418875658240 32805866376794164385187868475256160111993715717856961524622508876135058849505 where
  valid := by
    refine chunk_sound C [(18998458762170775904233556476764797850105336754682132745387215406063173162121617182690130184094197085, 1718002431, 37979551452177914026553125084238191000953219213649897848235005852603682753111312683882167854474199040, 1073741824, 4, [], [(119535607, 67108864), (98435053, 67108864), (1048447, 524288), (1048573, 524288), (131071, 65536), (1951, 1024), (823, 512), (127, 64), (43, 32)]), (108354728231821011774192534550918260052142876242367633450316549298965568342941587112198801385, 475569167, 216610411011344373924254762560308739998070959814018581396215078102582278075151345543219773440, 268435456, 4, [], [(67108351, 33554432), (49217527, 33554432), (14941951, 8388608), (1048447, 524288), (1048573, 524288), (1951, 1024), (823, 512), (127, 64), (43, 32)]), (130553680367293551436059762169336000174942992923164304107729306107324836778674827700379429655, 1957324429, 260988024379821647375897980046725872942695829166880098876812478570696263371446453221489377280, 1073741824, 4, [], [(119535607, 67108864), (33292033, 16777216), (6152191, 4194304), (1048447, 524288), (1048573, 524288), (1951, 1024), (823, 512), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert194 C).valid
    · exact (cert195 C).valid
    · exact (cert196 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert198 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 9402880 8388608 4 [] [(6152191, 4194304), (1048447, 524288), (1048573, 524288), (131071, 65536), (58367, 32768), (1951, 1024), (823, 512), (127, 64), (43, 32)] 4389101443189134851072590442430029350759244101572976614046625295237120 2195554407640218093687221198574146047727884780097121287884193227252255 where
  valid := by
    refine chunk_sound C [(32805866376794164385187868475256160111993715717856961524622508876135058849505, 25364792, 65581743087262779866253794906448261917635788921986541064207200923418875658240, 16777216, 4, [], [(14941951, 8388608), (6152191, 4194304), (1048447, 524288), (1048573, 524288), (131071, 65536), (1951, 1024), (823, 512), (127, 64), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert197 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert199 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 3718936 2097152 3 [] [(1048447, 524288), (1048573, 524288), (131071, 65536), (58367, 32768), (1951, 1024), (751, 512), (823, 512), (127, 64), (43, 32)] 713420752016376415279723136473963971013785672094267638923919360 356873576850949213652050334356353053363896663822225494605774305 where
  valid := by
    refine chunk_sound C [(50224699043118280840908166432322908683684646396906369630028118107108502981385, 1490067634, 100403488787553889080677059437610923624588397297694027362537533699808359874560, 1073741824, 4, [], [(33554167, 16777216), (1048447, 524288), (1048573, 524288), (58367, 32768), (1951, 1024), (751, 512), (823, 512), (127, 64), (43, 32)]), (51374147424324163932881797195680539716394706105528570046076702897661135324573029411095, 1076523395, 102701334742467740747649830097765251263548052715370498695110706536368577578868911636480, 1073741824, 4, [], [(536866807, 268435456), (3995647, 2097152), (1048447, 524288), (1048573, 524288), (58367, 32768), (751, 512), (823, 512), (127, 64), (43, 32)]), (2195554407640218093687221198574146047727884780097121287884193227252255, 9402880, 4389101443189134851072590442430029350759244101572976614046625295237120, 8388608, 4, [], [(6152191, 4194304), (1048447, 524288), (1048573, 524288), (131071, 65536), (58367, 32768), (1951, 1024), (823, 512), (127, 64), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert188 C).valid
    · exact (cert189 C).valid
    · exact (cert198 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert200 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 29157866 16777216 4 [] [(14941951, 8388608), (4194271, 2097152), (1132447, 1048576), (1048573, 524288), (8191, 4096), (1951, 1024), (751, 512), (127, 64)] 48292650243394482945874561444952336516816770188053862829518185730458611875840 24157366793876846170019263449469166909127913001514586821507352435370398343905 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert201 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 7835969 4194304 3 [] [(6152191, 4194304), (4194271, 2097152), (1685503, 1048576), (1048573, 524288), (58367, 32768), (8191, 4096), (1951, 1024), (127, 64), (43, 32)] 29594779035123940178818979616662191352559047882741907607562088694734882078720 14804158966677857889158024545351716923996581598162262834282372596598377718145 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert202 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 3917985 2097152 3 [] [(1685503, 1048576), (1048573, 524288), (131071, 65536), (58367, 32768), (8191, 4096), (1951, 1024), (751, 512), (127, 64), (43, 32)] 1146908126303460461043022129299128014932185292410855361903329280 573716634606237084428847423578527231709383420012983524998894945 where
  valid := by
    refine chunk_sound C [(14804158966677857889158024545351716923996581598162262834282372596598377718145, 7835969, 29594779035123940178818979616662191352559047882741907607562088694734882078720, 4194304, 3, [], [(6152191, 4194304), (4194271, 2097152), (1685503, 1048576), (1048573, 524288), (58367, 32768), (8191, 4096), (1951, 1024), (127, 64), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert201 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert203 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 47124289 33554432 4 [] [(36238303, 33554432), (14941951, 8388608), (16777183, 8388608), (6152191, 4194304), (1048447, 524288), (131071, 65536), (1951, 1024), (127, 64)] 43061491801180975883787952205051919030951370385832268391532137714438087701165714867256033280 21540591269926844967662112413690043287430053274485561586459403835670427216522539409395808555 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert204 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 2945269 2097152 3 [] [(1132447, 1048576), (1048447, 524288), (524287, 262144), (131071, 65536), (58367, 32768), (1951, 1024), (751, 512), (127, 64)] 770486302139325826055854814685151025150937899272544616940830720 385419433348109177093653417540647094883031210278624182283756395 where
  valid := by
    refine chunk_sound C [(21540591269926844967662112413690043287430053274485561586459403835670427216522539409395808555, 47124289, 43061491801180975883787952205051919030951370385832268391532137714438087701165714867256033280, 33554432, 4, [], [(36238303, 33554432), (14941951, 8388608), (16777183, 8388608), (6152191, 4194304), (1048447, 524288), (131071, 65536), (1951, 1024), (127, 64)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert203 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert205 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 1388595793 1073741824 4 [] [(536866807, 268435456), (119535607, 67108864), (16777183, 8388608), (2096893, 1048576), (1685503, 1048576), (1951, 1024), (751, 512), (127, 64), (43, 32)] 2596090005151234808804050343723452340593457341007480064541260787116343472487500549661108803293083924493762560 1298638531175478134157159058464206185793246460785131427254959300468959820855765908385488654885450599827687505 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert206 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 91336550 67108864 4 [] [(67108351, 33554432), (14941951, 8388608), (16777183, 8388608), (2096893, 1048576), (1685503, 1048576), (1951, 1024), (751, 512), (127, 64), (43, 32)] 40453480774183642137959345810938582016724203993646220057446692340845283456402869646828503040 20235989232508352362580266013461862844455330097770607154163168956958716347119966737453215745 where
  valid := by
    refine chunk_sound C [(1298638531175478134157159058464206185793246460785131427254959300468959820855765908385488654885450599827687505, 1388595793, 2596090005151234808804050343723452340593457341007480064541260787116343472487500549661108803293083924493762560, 1073741824, 4, [], [(536866807, 268435456), (119535607, 67108864), (16777183, 8388608), (2096893, 1048576), (1685503, 1048576), (1951, 1024), (751, 512), (127, 64), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert205 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert207 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 7835969 4194304 3 [] [(6152191, 4194304), (4194271, 2097152), (1685503, 1048576), (1048447, 524288), (524287, 262144), (58367, 32768), (1951, 1024), (127, 64), (43, 32)] 29591222831977165972647044024675646353245291829250951813923725714939906621440 14802380049969339350063432265088240450415415986153019371865240380770608554155 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert208 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 3917985 2097152 3 [] [(1685503, 1048576), (1048447, 524288), (524287, 262144), (131071, 65536), (58367, 32768), (1951, 1024), (751, 512), (127, 64), (43, 32)] 1146770310160857043431969956740689897899070361707973383353794560 573647694917764859917403742713798791790374078449809920563009355 where
  valid := by
    refine chunk_sound C [(14802380049969339350063432265088240450415415986153019371865240380770608554155, 7835969, 29591222831977165972647044024675646353245291829250951813923725714939906621440, 4194304, 3, [], [(6152191, 4194304), (4194271, 2097152), (1685503, 1048576), (1048447, 524288), (524287, 262144), (58367, 32768), (1951, 1024), (127, 64), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert207 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert209 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 1958993 1048576 3 [] [(1685503, 1048576), (1048447, 524288), (524287, 262144), (131071, 65536), (58367, 32768), (1951, 1024), (751, 512), (127, 64), (43, 32)] 1146770310160857043431969956740689897899070361707973383353794560 573647694917764859917403742713798791790374078449809920563009355 where
  valid := by
    refine chunk_sound C [(20235989232508352362580266013461862844455330097770607154163168956958716347119966737453215745, 91336550, 40453480774183642137959345810938582016724203993646220057446692340845283456402869646828503040, 67108864, 4, [], [(67108351, 33554432), (14941951, 8388608), (16777183, 8388608), (2096893, 1048576), (1685503, 1048576), (1951, 1024), (751, 512), (127, 64), (43, 32)]), (573647694917764859917403742713798791790374078449809920563009355, 3917985, 1146770310160857043431969956740689897899070361707973383353794560, 2097152, 3, [], [(1685503, 1048576), (1048447, 524288), (524287, 262144), (131071, 65536), (58367, 32768), (1951, 1024), (751, 512), (127, 64), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert206 C).valid
    · exact (cert208 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert210 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 3917985 2097152 3 [] [(2096893, 1048576), (524287, 262144), (131071, 65536), (58367, 32768), (1951, 1024), (751, 512), (823, 512), (127, 64), (43, 32)] 1426668689456945916016952324331364507450099938679041485344604160 713661047140940544399377803700358699992638916977814500335585505 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert211 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 979497 524288 3 [] [(524287, 262144), (131071, 65536), (58367, 32768), (8191, 4096), (1951, 1024), (751, 512), (823, 512), (127, 64), (43, 32)] 648932847119279112389521804180040430631735976263680 324615491458748240298183064773965779314117060254155 where
  valid := by
    refine chunk_sound C [(356873576850949213652050334356353053363896663822225494605774305, 3718936, 713420752016376415279723136473963971013785672094267638923919360, 2097152, 3, [], [(1048447, 524288), (1048573, 524288), (131071, 65536), (58367, 32768), (1951, 1024), (751, 512), (823, 512), (127, 64), (43, 32)]), (24157366793876846170019263449469166909127913001514586821507352435370398343905, 29157866, 48292650243394482945874561444952336516816770188053862829518185730458611875840, 16777216, 4, [], [(14941951, 8388608), (4194271, 2097152), (1132447, 1048576), (1048573, 524288), (8191, 4096), (1951, 1024), (751, 512), (127, 64)]), (573716634606237084428847423578527231709383420012983524998894945, 3917985, 1146908126303460461043022129299128014932185292410855361903329280, 2097152, 3, [], [(1685503, 1048576), (1048573, 524288), (131071, 65536), (58367, 32768), (8191, 4096), (1951, 1024), (751, 512), (127, 64), (43, 32)]), (385419433348109177093653417540647094883031210278624182283756395, 2945269, 770486302139325826055854814685151025150937899272544616940830720, 2097152, 3, [], [(1132447, 1048576), (1048447, 524288), (524287, 262144), (131071, 65536), (58367, 32768), (1951, 1024), (751, 512), (127, 64)]), (573647694917764859917403742713798791790374078449809920563009355, 1958993, 1146770310160857043431969956740689897899070361707973383353794560, 1048576, 3, [], [(1685503, 1048576), (1048447, 524288), (524287, 262144), (131071, 65536), (58367, 32768), (1951, 1024), (751, 512), (127, 64), (43, 32)]), (713661047140940544399377803700358699992638916977814500335585505, 3917985, 1426668689456945916016952324331364507450099938679041485344604160, 2097152, 3, [], [(2096893, 1048576), (524287, 262144), (131071, 65536), (58367, 32768), (1951, 1024), (751, 512), (823, 512), (127, 64), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert199 C).valid
    · exact (cert200 C).valid
    · exact (cert202 C).valid
    · exact (cert204 C).valid
    · exact (cert209 C).valid
    · exact (cert210 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert212 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 244875 131072 3 [] [(131071, 65536), (58367, 32768), (8191, 4096), (1951, 1024), (751, 512), (823, 512), (127, 64), (43, 32)] 1237741178740080094126742943153458462966415360 619156094770132084713492924245624589803136565 where
  valid := by
    refine chunk_sound C [(162287623156294090856338343866944906857889928188715, 3723811, 324426815841919873631748846315839304645053062840320, 2097152, 3, [], [(262111, 131072), (131071, 65536), (58367, 32768), (1951, 1024), (751, 512), (823, 512), (127, 64), (43, 32)]), (175289901146466864635321695276103023243755796053715, 1813121, 350419380595461555608410448122061932367347785400320, 1048576, 3, [], [(283111, 262144), (131071, 65536), (58367, 32768), (8191, 4096), (1951, 1024), (751, 512), (127, 64)]), (226908500838105231206112049558455497501023023937076124085, 1340910, 453609251599153053793174857296281701335028501296122429440, 1048576, 3, [], [(524287, 262144), (699007, 524288), (131071, 65536), (58367, 32768), (8191, 4096), (1951, 1024), (751, 512), (823, 512)]), (324615491458748240298183064773965779314117060254155, 979497, 648932847119279112389521804180040430631735976263680, 524288, 3, [], [(524287, 262144), (131071, 65536), (58367, 32768), (8191, 4096), (1951, 1024), (751, 512), (823, 512), (127, 64), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert181 C).valid
    · exact (cert183 C).valid
    · exact (cert184 C).valid
    · exact (cert211 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert213 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 170747 131072 3 [] [(58367, 32768), (8191, 4096), (1951, 1024), (751, 512), (823, 512), (127, 64), (43, 32)] 9443215780182495835317557854869525626880 4723822163332331978191155360420112685515 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert214 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 277329 262144 3 [] [(249727, 131072), (262111, 131072), (131071, 65536), (115823, 65536), (751, 512), (823, 512), (43, 32)] 160771006297726761057707667787199430774074625502771937280 80422642274881142346376287060784785411016754501751403045 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert215 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 1313688 1048576 3 [] [(926581, 524288), (1048573, 524288), (524221, 262144), (131071, 65536), (1951, 1024), (751, 512), (823, 512), (43, 32)] 79645894990537027859017033623305935878377781975922061650864311508369104080732160 39841186761048056227320418065998589406167062377205546194201877501450487874308235 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert216 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 2218625 2097152 3 [] [(1685503, 1048576), (1853161, 1048576), (524287, 262144), (524221, 262144), (131071, 65536), (1951, 1024), (751, 512), (43, 32)] 237250690803314518828401215360873304233107211779413889951968771146251523567418416824320 118679655598088798091283319375765304791518177821474719865859369105724748470766894413185 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert217 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 1109313 1048576 3 [] [(926581, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (1951, 1024), (751, 512), (823, 512), (43, 32)] 75956389334979722803557053315556113234142542134291010125050126656172195840 37995625255512068522954928332122407697096017518289662421406881067365350695 where
  valid := by
    refine chunk_sound C [(118679655598088798091283319375765304791518177821474719865859369105724748470766894413185, 2218625, 237250690803314518828401215360873304233107211779413889951968771146251523567418416824320, 2097152, 3, [], [(1685503, 1048576), (1853161, 1048576), (524287, 262144), (524221, 262144), (131071, 65536), (1951, 1024), (751, 512), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert216 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert218 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 855036 524288 3 [] [(524287, 262144), (283111, 262144), (463291, 262144), (262111, 131072), (131071, 65536), (1951, 1024), (751, 512)] 44271423599729524078948998318602880439958004683771014712219161067520 22145859196380486569592029838546275828875870721778143775939754344145 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert219 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 277329 262144 3 [] [(262111, 131072), (131071, 65536), (115823, 65536), (1951, 1024), (751, 512), (823, 512), (43, 32)] 643784462686309749238001616907993620155027171573760 322042239224758005127103945751900216680682323103835 where
  valid := by
    refine chunk_sound C [(39841186761048056227320418065998589406167062377205546194201877501450487874308235, 1313688, 79645894990537027859017033623305935878377781975922061650864311508369104080732160, 1048576, 3, [], [(926581, 524288), (1048573, 524288), (524221, 262144), (131071, 65536), (1951, 1024), (751, 512), (823, 512), (43, 32)]), (37995625255512068522954928332122407697096017518289662421406881067365350695, 1109313, 75956389334979722803557053315556113234142542134291010125050126656172195840, 1048576, 3, [], [(926581, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (1951, 1024), (751, 512), (823, 512), (43, 32)]), (22145859196380486569592029838546275828875870721778143775939754344145, 855036, 44271423599729524078948998318602880439958004683771014712219161067520, 524288, 3, [], [(524287, 262144), (283111, 262144), (463291, 262144), (262111, 131072), (131071, 65536), (1951, 1024), (751, 512)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert215 C).valid
    · exact (cert217 C).valid
    · exact (cert218 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert220 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 1020047 524288 3 [] [(524287, 262144), (283111, 262144), (463291, 262144), (249727, 131072), (131071, 65536), (8191, 4096), (751, 512)] 42179732605577976548909532765031971548459561537315223881596671098880 21099530273565435138412767245520584118627926976500377743528913449265 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert221 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 1109313 1048576 3 [] [(1048447, 524288), (926581, 524288), (1048573, 524288), (249727, 131072), (131071, 65536), (751, 512), (823, 512), (43, 32)] 151766313235208220129461226523731890344438247439314371483432917995520978698895360 75917969828596451112353542695290097429308996056072799205140720546608939624374265 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert222 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 277329 262144 3 [] [(249727, 131072), (131071, 65536), (115823, 65536), (8191, 4096), (751, 512), (823, 512), (43, 32)] 613367592089361650964883972451468955156858997309440 306826658457222864917444468415231659148287383977595 where
  valid := by
    refine chunk_sound C [(21099530273565435138412767245520584118627926976500377743528913449265, 1020047, 42179732605577976548909532765031971548459561537315223881596671098880, 524288, 3, [], [(524287, 262144), (283111, 262144), (463291, 262144), (249727, 131072), (131071, 65536), (8191, 4096), (751, 512)]), (75917969828596451112353542695290097429308996056072799205140720546608939624374265, 1109313, 151766313235208220129461226523731890344438247439314371483432917995520978698895360, 1048576, 3, [], [(1048447, 524288), (926581, 524288), (1048573, 524288), (249727, 131072), (131071, 65536), (751, 512), (823, 512), (43, 32)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert220 C).valid
    · exact (cert221 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert223 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 277329 262144 3 [] [(190753, 131072), (249727, 131072), (262111, 131072), (131071, 65536), (823, 512), (43, 32), (19, 16)] 264778565196475433233198373921462220419583429281977466880 132450897333520997953759753120760817553574669724256713995 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert224 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 277329 262144 3 [] [(249727, 131072), (262111, 131072), (131071, 65536), (751, 512), (823, 512), (127, 64), (43, 32), (19, 16)] 1388062977428915950560399120969742288075654661406720 694358135041236562223187856132070360904282866975915 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert225 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 277329 262144 3 [] [(190753, 131072), (262111, 131072), (131071, 65536), (1951, 1024), (823, 512), (43, 32), (19, 16)] 1060267832187321538766971961179612299860582030376960 530382767315993056232444842250781123200833989613685 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert226 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 277329 262144 3 [] [(262111, 131072), (131071, 65536), (1951, 1024), (751, 512), (823, 512), (127, 64), (43, 32), (19, 16)] 5558299339396927659535170749654593349867274240 2780468812107767931473920946201533518219026645 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert227 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 277329 262144 3 [] [(190753, 131072), (249727, 131072), (131071, 65536), (8191, 4096), (823, 512), (43, 32), (19, 16)] 1010173380831382894461903209015467511672809445130240 505323688565229990171186074299670054112855506729045 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert228 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 277329 262144 3 [] [(249727, 131072), (131071, 65536), (8191, 4096), (751, 512), (823, 512), (127, 64), (43, 32), (19, 16)] 5295686490618193560616832197571047064139202560 2649099561030390034081697662944593553510851765 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert229 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 277329 262144 3 [] [(131071, 65536), (8191, 4096), (1951, 1024), (751, 512), (823, 512), (127, 64), (43, 32), (19, 16)] 21205817892339639770537673779356127723520 10607982160640980086581337472298123765195 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert230 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 138665 131072 3 [] [(131071, 65536), (8191, 4096), (1951, 1024), (751, 512), (823, 512), (127, 64), (43, 32), (19, 16)] 21205817892339639770537673779356127723520 10607982160640980086581337472298123765195 where
  valid := by
    refine chunk_sound C [(132450897333520997953759753120760817553574669724256713995, 277329, 264778565196475433233198373921462220419583429281977466880, 262144, 3, [], [(190753, 131072), (249727, 131072), (262111, 131072), (131071, 65536), (823, 512), (43, 32), (19, 16)]), (694358135041236562223187856132070360904282866975915, 277329, 1388062977428915950560399120969742288075654661406720, 262144, 3, [], [(249727, 131072), (262111, 131072), (131071, 65536), (751, 512), (823, 512), (127, 64), (43, 32), (19, 16)]), (530382767315993056232444842250781123200833989613685, 277329, 1060267832187321538766971961179612299860582030376960, 262144, 3, [], [(190753, 131072), (262111, 131072), (131071, 65536), (1951, 1024), (823, 512), (43, 32), (19, 16)]), (2780468812107767931473920946201533518219026645, 277329, 5558299339396927659535170749654593349867274240, 262144, 3, [], [(262111, 131072), (131071, 65536), (1951, 1024), (751, 512), (823, 512), (127, 64), (43, 32), (19, 16)]), (505323688565229990171186074299670054112855506729045, 277329, 1010173380831382894461903209015467511672809445130240, 262144, 3, [], [(190753, 131072), (249727, 131072), (131071, 65536), (8191, 4096), (823, 512), (43, 32), (19, 16)]), (2649099561030390034081697662944593553510851765, 277329, 5295686490618193560616832197571047064139202560, 262144, 3, [], [(249727, 131072), (131071, 65536), (8191, 4096), (751, 512), (823, 512), (127, 64), (43, 32), (19, 16)]), (10607982160640980086581337472298123765195, 277329, 21205817892339639770537673779356127723520, 262144, 3, [], [(131071, 65536), (8191, 4096), (1951, 1024), (751, 512), (823, 512), (127, 64), (43, 32), (19, 16)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert223 C).valid
    · exact (cert224 C).valid
    · exact (cert225 C).valid
    · exact (cert226 C).valid
    · exact (cert227 C).valid
    · exact (cert228 C).valid
    · exact (cert229 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert231 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 277329 262144 3 [] [(262111, 131072), (1951, 1024), (751, 512), (823, 512), (127, 64), (43, 32), (19, 16)] 42406458583045407558709493634449717329920 21213455395226769700955367291021915741995 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert232 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 138665 131072 3 [] [(8191, 4096), (1951, 1024), (751, 512), (823, 512), (127, 64), (43, 32), (19, 16)] 161787551058499448932935133204316160 80933098554531361526053341107477045 where
  valid := by
    refine chunk_sound C [(21213455395226769700955367291021915741995, 277329, 42406458583045407558709493634449717329920, 262144, 3, [], [(262111, 131072), (1951, 1024), (751, 512), (823, 512), (127, 64), (43, 32), (19, 16)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert231 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert233 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 69333 65536 3 [] [(8191, 4096), (1951, 1024), (751, 512), (823, 512), (127, 64), (43, 32), (19, 16)] 161787551058499448932935133204316160 80933098554531361526053341107477045 where
  valid := by
    refine chunk_sound C [(80422642274881142346376287060784785411016754501751403045, 277329, 160771006297726761057707667787199430774074625502771937280, 262144, 3, [], [(249727, 131072), (262111, 131072), (131071, 65536), (115823, 65536), (751, 512), (823, 512), (43, 32)]), (322042239224758005127103945751900216680682323103835, 277329, 643784462686309749238001616907993620155027171573760, 262144, 3, [], [(262111, 131072), (131071, 65536), (115823, 65536), (1951, 1024), (751, 512), (823, 512), (43, 32)]), (306826658457222864917444468415231659148287383977595, 277329, 613367592089361650964883972451468955156858997309440, 262144, 3, [], [(249727, 131072), (131071, 65536), (115823, 65536), (8191, 4096), (751, 512), (823, 512), (43, 32)]), (10607982160640980086581337472298123765195, 138665, 21205817892339639770537673779356127723520, 131072, 3, [], [(131071, 65536), (8191, 4096), (1951, 1024), (751, 512), (823, 512), (127, 64), (43, 32), (19, 16)]), (80933098554531361526053341107477045, 138665, 161787551058499448932935133204316160, 131072, 3, [], [(8191, 4096), (1951, 1024), (751, 512), (823, 512), (127, 64), (43, 32), (19, 16)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert214 C).valid
    · exact (cert219 C).valid
    · exact (cert222 C).valid
    · exact (cert230 C).valid
    · exact (cert232 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert234 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 34667 32768 3 [] [(8191, 4096), (1951, 1024), (751, 512), (823, 512), (127, 64), (43, 32), (19, 16)] 161787551058499448932935133204316160 80933098554531361526053341107477045 where
  valid := by
    refine chunk_sound C [(1676198068467779144398013387728172438383118245, 615614, 3350858520075940517981281059918737878359736320, 524288, 3, [], [(524287, 262144), (39503, 32768), (8191, 4096), (1951, 1024), (751, 512), (127, 64), (43, 32), (19, 16)]), (517319466027978675882312084511562601657264565, 2812641, 1034165326973619552329581274871639636820623360, 2097152, 3, [], [(131071, 65536), (48767, 32768), (8191, 4096), (1951, 1024), (751, 512), (823, 512), (43, 32), (19, 16)]), (3946864417208830907541043285788333053515, 239793, 7890055290020901125561380576108090490880, 131072, 3, [], [(48767, 32768), (8191, 4096), (1951, 1024), (751, 512), (823, 512), (43, 32), (19, 16)]), (700625397763854811778437596032874180319834165, 164584, 1400601860153248527564472277778913523883048960, 131072, 3, [], [(131071, 65536), (66047, 65536), (8191, 4096), (1951, 1024), (751, 512), (823, 512), (127, 64), (19, 16)]), (619156094770132084713492924245624589803136565, 244875, 1237741178740080094126742943153458462966415360, 131072, 3, [], [(131071, 65536), (58367, 32768), (8191, 4096), (1951, 1024), (751, 512), (823, 512), (127, 64), (43, 32)]), (4723822163332331978191155360420112685515, 170747, 9443215780182495835317557854869525626880, 131072, 3, [], [(58367, 32768), (8191, 4096), (1951, 1024), (751, 512), (823, 512), (127, 64), (43, 32)]), (80933098554531361526053341107477045, 69333, 161787551058499448932935133204316160, 65536, 3, [], [(8191, 4096), (1951, 1024), (751, 512), (823, 512), (127, 64), (43, 32), (19, 16)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert158 C).valid
    · exact (cert159 C).valid
    · exact (cert164 C).valid
    · exact (cert176 C).valid
    · exact (cert212 C).valid
    · exact (cert213 C).valid
    · exact (cert233 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert235 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 26501 16384 2 [] [(15607, 8192), (751, 512), (823, 512), (127, 64), (43, 32), (19, 16)] 308249523549934008660309028204707840 154208627657254420624724025719007965 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert236 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 6626 4096 2 [] [(1951, 1024), (751, 512), (823, 512), (127, 64), (43, 32), (19, 16)] 19749456916320733512321183252480 9880734776526841841784072897995 where
  valid := by
    refine chunk_sound C [(80933098554531361526053341107477045, 34667, 161787551058499448932935133204316160, 32768, 3, [], [(8191, 4096), (1951, 1024), (751, 512), (823, 512), (127, 64), (43, 32), (19, 16)]), (154208627657254420624724025719007965, 26501, 308249523549934008660309028204707840, 16384, 2, [], [(15607, 8192), (751, 512), (823, 512), (127, 64), (43, 32), (19, 16)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert234 C).valid
    · exact (cert235 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert237 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 296363 262144 3 [] [(37087, 32768), (8191, 4096), (6143, 4096), (5503, 4096), (6007, 4096), (823, 512), (127, 64)] 624537123203959476244295466613353658508975800320 312412399731757118473812720106572583597913840995 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert238 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 6025 4096 2 [] [(5503, 4096), (6007, 4096), (823, 512), (127, 64), (61, 32), (19, 16)] 334567455579669742852924837126471680 167412976235617557358592456800667645 where
  valid := by
    refine chunk_sound C [(312412399731757118473812720106572583597913840995, 296363, 624537123203959476244295466613353658508975800320, 262144, 3, [], [(37087, 32768), (8191, 4096), (6143, 4096), (5503, 4096), (6007, 4096), (823, 512), (127, 64)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert237 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert239 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 1199783 1048576 3 [] [(588733, 524288), (131071, 65536), (49141, 32768), (16381, 8192), (5503, 4096), (751, 512), (823, 512)] 66289962204757108242403687787953570892603384720906604253367532257280 33160164196308115539027543582137163758267130572175719431884747775495 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert240 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 31846409 16777216 4 [] [(1685503, 1048576), (524287, 262144), (131071, 65536), (49141, 32768), (15493, 8192), (16381, 8192), (5503, 4096), (751, 512), (19, 16)] 99501209303192931203562130270742986095746415635367398988291352400064675840 49773354547689383851470522720185620829580218455133799295789628131174576915 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert241 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 30888127 16777216 4 [] [(6152191, 4194304), (6290047, 4194304), (4194271, 2097152), (524287, 262144), (15493, 8192), (16381, 8192), (5503, 4096), (823, 512), (19, 16)] 9581621321383062854625160139049598751098746955316509768547008431920861121793306310737920 4793001556616138172777241986175877715340551520680888597798688358031407274311531815720435 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert242 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 3201561 2097152 3 [] [(524287, 262144), (131071, 65536), (49141, 32768), (15493, 8192), (16381, 8192), (5503, 4096), (751, 512), (823, 512), (19, 16)] 59033505291706772101141338300438910910769962951952293787669060648960 29530267550807909479526599905301634485124154899240048398483792749805 where
  valid := by
    refine chunk_sound C [(4793001556616138172777241986175877715340551520680888597798688358031407274311531815720435, 30888127, 9581621321383062854625160139049598751098746955316509768547008431920861121793306310737920, 16777216, 4, [], [(6152191, 4194304), (6290047, 4194304), (4194271, 2097152), (524287, 262144), (15493, 8192), (16381, 8192), (5503, 4096), (823, 512), (19, 16)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert241 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert243 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 394938 262144 3 [] [(131071, 65536), (49141, 32768), (15493, 8192), (16381, 8192), (5503, 4096), (751, 512), (823, 512), (19, 16)] 112597475608266395761759449578168699094333578018097484183633920 56324622870313224397184366397224486750814258028980402715466515 where
  valid := by
    refine chunk_sound C [(33160164196308115539027543582137163758267130572175719431884747775495, 1199783, 66289962204757108242403687787953570892603384720906604253367532257280, 1048576, 3, [], [(588733, 524288), (131071, 65536), (49141, 32768), (16381, 8192), (5503, 4096), (751, 512), (823, 512)]), (49773354547689383851470522720185620829580218455133799295789628131174576915, 31846409, 99501209303192931203562130270742986095746415635367398988291352400064675840, 16777216, 4, [], [(1685503, 1048576), (524287, 262144), (131071, 65536), (49141, 32768), (15493, 8192), (16381, 8192), (5503, 4096), (751, 512), (19, 16)]), (29530267550807909479526599905301634485124154899240048398483792749805, 3201561, 59033505291706772101141338300438910910769962951952293787669060648960, 2097152, 3, [], [(524287, 262144), (131071, 65536), (49141, 32768), (15493, 8192), (16381, 8192), (5503, 4096), (751, 512), (823, 512), (19, 16)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert239 C).valid
    · exact (cert240 C).valid
    · exact (cert242 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert244 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 48193 32768 3 [] [(31231, 16384), (28537, 16384), (24571, 16384), (16381, 8192), (5503, 4096), (823, 512), (127, 64)] 1005600957067942137776008942658085312476519956932062085120 503044464507402734730854509393415560370482067750225196835 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert245 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 6025 4096 2 [] [(5503, 4096), (751, 512), (823, 512), (127, 64), (61, 32), (19, 16)] 55686993272248625641299074088960 27869648116467048003761021608235 where
  valid := by
    refine chunk_sound C [(56324622870313224397184366397224486750814258028980402715466515, 394938, 112597475608266395761759449578168699094333578018097484183633920, 262144, 3, [], [(131071, 65536), (49141, 32768), (15493, 8192), (16381, 8192), (5503, 4096), (751, 512), (823, 512), (19, 16)]), (503044464507402734730854509393415560370482067750225196835, 48193, 1005600957067942137776008942658085312476519956932062085120, 32768, 3, [], [(31231, 16384), (28537, 16384), (24571, 16384), (16381, 8192), (5503, 4096), (823, 512), (127, 64)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert243 C).valid
    · exact (cert244 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert246 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 3013 2048 2 [] [(751, 512), (823, 512), (127, 64), (61, 32), (43, 32), (19, 16)] 10117549649754474135410442240 5064446323181364347403420245 where
  valid := by
    refine chunk_sound C [(167412976235617557358592456800667645, 6025, 334567455579669742852924837126471680, 4096, 2, [], [(5503, 4096), (6007, 4096), (823, 512), (127, 64), (61, 32), (19, 16)]), (27869648116467048003761021608235, 6025, 55686993272248625641299074088960, 4096, 2, [], [(5503, 4096), (751, 512), (823, 512), (127, 64), (61, 32), (19, 16)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert238 C).valid
    · exact (cert245 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert247 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 3016203 2097152 3 [] [(194911, 131072), (131071, 65536), (16381, 8192), (5503, 4096), (6007, 4096), (1951, 1024), (103, 64), (19, 16)] 25228215154330823552953707344816131047433431434106175928401920 12619883712745732694315924493606177567357468192215395288103695 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert248 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 7779485 4194304 3 [] [(4194271, 2097152), (524287, 262144), (296551, 262144), (16381, 8192), (5503, 4096), (6007, 4096), (6091, 4096), (103, 64)] 84406387717786823826840371059663273733948074416981695819982940780646891520 42222502801278668428878808022877465798113443534270725316105700421592714615 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert249 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 3825077 2097152 3 [] [(1244953, 1048576), (1048573, 524288), (131071, 65536), (5503, 4096), (6007, 4096), (6091, 4096), (1951, 1024), (103, 64)] 55143491755124092076058842897389379592426828058638116127259889345051642340311040 27584367408773973368547084772411674497296784122471644699337263171166803032708095 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert250 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 172604 131072 3 [] [(131071, 65536), (16381, 8192), (5503, 4096), (6007, 4096), (6091, 4096), (1951, 1024), (103, 64), (19, 16)] 129433873513846369402364694553522261571547321017208668160 64746903523894150121419132289127743264143471595832945745 where
  valid := by
    refine chunk_sound C [(12619883712745732694315924493606177567357468192215395288103695, 3016203, 25228215154330823552953707344816131047433431434106175928401920, 2097152, 3, [], [(194911, 131072), (131071, 65536), (16381, 8192), (5503, 4096), (6007, 4096), (1951, 1024), (103, 64), (19, 16)]), (42222502801278668428878808022877465798113443534270725316105700421592714615, 7779485, 84406387717786823826840371059663273733948074416981695819982940780646891520, 4194304, 3, [], [(4194271, 2097152), (524287, 262144), (296551, 262144), (16381, 8192), (5503, 4096), (6007, 4096), (6091, 4096), (103, 64)]), (27584367408773973368547084772411674497296784122471644699337263171166803032708095, 3825077, 55143491755124092076058842897389379592426828058638116127259889345051642340311040, 2097152, 3, [], [(1244953, 1048576), (1048573, 524288), (131071, 65536), (5503, 4096), (6007, 4096), (6091, 4096), (1951, 1024), (103, 64)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert247 C).valid
    · exact (cert248 C).valid
    · exact (cert249 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert251 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 722979 524288 3 [] [(131071, 65536), (15607, 8192), (8191, 4096), (5503, 4096), (6007, 4096), (6091, 4096), (103, 64), (19, 16)] 123318514088885003884269817640787172421481539887473623040 61687621225652646416274244407326578909925350173747926515 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert252 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 361490 262144 3 [] [(131071, 65536), (15607, 8192), (8191, 4096), (5503, 4096), (6007, 4096), (6091, 4096), (103, 64), (19, 16)] 123318514088885003884269817640787172421481539887473623040 61687621225652646416274244407326578909925350173747926515 where
  valid := by
    refine chunk_sound C [(61687621225652646416274244407326578909925350173747926515, 722979, 123318514088885003884269817640787172421481539887473623040, 524288, 3, [], [(131071, 65536), (15607, 8192), (8191, 4096), (5503, 4096), (6007, 4096), (6091, 4096), (103, 64), (19, 16)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert251 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert253 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 384769 262144 3 [] [(194911, 131072), (15607, 8192), (8191, 4096), (5503, 4096), (6007, 4096), (103, 64), (19, 16)] 183382097000829726235128774230965494926573256702783651840 91733456986771924877680259185299805616135223868860252115 where
  valid := by
    refine chunk_sound C [] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert254 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 192385 131072 3 [] [(15607, 8192), (8191, 4096), (5503, 4096), (6007, 4096), (6091, 4096), (103, 64), (19, 16)] 940845596991615325044783154608056430217602080440320 470642790744349599959367399404342523593513059133965 where
  valid := by
    refine chunk_sound C [(91733456986771924877680259185299805616135223868860252115, 384769, 183382097000829726235128774230965494926573256702783651840, 262144, 3, [], [(194911, 131072), (15607, 8192), (8191, 4096), (5503, 4096), (6007, 4096), (103, 64), (19, 16)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert253 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert255 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 4977 4096 2 [] [(1951, 1024), (1523, 1024), (751, 512), (103, 64), (43, 32), (19, 16)] 36526908180185434311623159316480 18284761925456111938076722993495 where
  valid := by
    refine chunk_sound C [(64746903523894150121419132289127743264143471595832945745, 172604, 129433873513846369402364694553522261571547321017208668160, 131072, 3, [], [(131071, 65536), (16381, 8192), (5503, 4096), (6007, 4096), (6091, 4096), (1951, 1024), (103, 64), (19, 16)]), (61687621225652646416274244407326578909925350173747926515, 361490, 123318514088885003884269817640787172421481539887473623040, 262144, 3, [], [(131071, 65536), (15607, 8192), (8191, 4096), (5503, 4096), (6007, 4096), (6091, 4096), (103, 64), (19, 16)]), (470642790744349599959367399404342523593513059133965, 192385, 940845596991615325044783154608056430217602080440320, 131072, 3, [], [(15607, 8192), (8191, 4096), (5503, 4096), (6007, 4096), (6091, 4096), (103, 64), (19, 16)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert250 C).valid
    · exact (cert252 C).valid
    · exact (cert254 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert256 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 1245 1024 2 [] [(751, 512), (127, 64), (103, 64), (61, 32), (43, 32), (19, 16)] 12278579672032128805109760 6153640732905667493807315 where
  valid := by
    refine chunk_sound C [(18284761925456111938076722993495, 4977, 36526908180185434311623159316480, 4096, 2, [], [(1951, 1024), (1523, 1024), (751, 512), (103, 64), (43, 32), (19, 16)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert255 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert257 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 623 512 2 [] [(127, 64), (103, 64), (61, 32), (43, 32), (47, 32), (19, 16)] 16327898500042724474880 8193929071778518633565 where
  valid := by
    refine chunk_sound C [(154801063080564958869852806349098515, 7085, 309393690718092650550884376080547840, 4096, 2, [], [(5503, 4096), (6007, 4096), (761, 512), (103, 64), (61, 32), (19, 16)]), (609035530778370662498541306261999589555, 10105, 1217383779339523736945539632598131671040, 8192, 2, [], [(8191, 4096), (6007, 4096), (1951, 1024), (1031, 1024), (127, 64), (103, 64), (19, 16)]), (10937241046677950082460863195715, 3729, 21858622218063724469947717386240, 2048, 2, [], [(1951, 1024), (751, 512), (911, 512), (127, 64), (103, 64), (43, 32)]), (20422536716067540825425384224495, 5121, 40805747624295190557627808481280, 4096, 2, [], [(3643, 2048), (751, 512), (127, 64), (103, 64), (61, 32), (43, 32)]), (7713151750205217901095409033135, 143540, 15419145666225818582365513973760, 131072, 3, [], [(1523, 1024), (751, 512), (823, 512), (61, 32), (43, 32), (19, 16)]), (34157233167651611826978296895625917964309405, 84231, 68282433335638875486154090041919504058941440, 65536, 3, [], [(46831, 32768), (8191, 4096), (6007, 4096), (823, 512), (127, 64), (43, 32), (19, 16)]), (668176402162240114511906707435665794395, 111225, 1335718021538971450390312459734834216960, 65536, 3, [], [(8191, 4096), (5503, 4096), (2927, 2048), (751, 512), (823, 512), (127, 64), (19, 16)]), (8226127666267946817973954632141704026195, 430243, 16444659576651927200706961594440336015360, 262144, 3, [], [(131071, 65536), (6007, 4096), (2063, 2048), (823, 512), (127, 64), (61, 32), (19, 16)]), (85579181095847359727446459612878085, 17650, 171070443332347777970070755601285120, 16384, 2, [], [(8191, 4096), (2063, 2048), (751, 512), (823, 512), (127, 64), (61, 32), (19, 16)]), (9880734776526841841784072897995, 6626, 19749456916320733512321183252480, 4096, 2, [], [(1951, 1024), (751, 512), (823, 512), (127, 64), (43, 32), (19, 16)]), (5064446323181364347403420245, 3013, 10117549649754474135410442240, 2048, 2, [], [(751, 512), (823, 512), (127, 64), (61, 32), (43, 32), (19, 16)]), (6153640732905667493807315, 1245, 12278579672032128805109760, 1024, 2, [], [(751, 512), (127, 64), (103, 64), (61, 32), (43, 32), (19, 16)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert116 C).valid
    · exact (cert125 C).valid
    · exact (cert140 C).valid
    · exact (cert143 C).valid
    · exact (cert144 C).valid
    · exact (cert148 C).valid
    · exact (cert150 C).valid
    · exact (cert153 C).valid
    · exact (cert155 C).valid
    · exact (cert236 C).valid
    · exact (cert246 C).valid
    · exact (cert256 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert258 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 97 64 1 [137, 547] [(61, 32), (43, 32), (47, 32), (13, 8), (19, 16)] 1226554875303690240 626399286887739365 where
  valid := by
    refine chunk_sound C [(10682284227547891123521591235, 5027, 21346310759827855927683317760, 4096, 2, [], [(1951, 1024), (751, 512), (103, 64), (113, 64), (43, 32)]), (2802232318945932820231168885, 3901, 5599032330446650735130050560, 2048, 2, [], [(751, 512), (383, 256), (151, 128), (103, 64), (61, 32), (43, 32)]), (9742388108965010343845, 449, 19389379468800735313920, 256, 2, [547], [(151, 128), (103, 64), (61, 32), (43, 32), (47, 32)]), (3796796332202796843679113355, 3872, 7588162237315855601557831680, 2048, 2, [], [(751, 512), (617, 512), (127, 64), (61, 32), (43, 32), (19, 16)]), (8193929071778518633565, 623, 16327898500042724474880, 512, 2, [], [(127, 64), (103, 64), (61, 32), (43, 32), (47, 32), (19, 16)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (cert6 C).valid
    · exact (cert79 C).valid
    · exact (cert102 C).valid
    · exact (cert112 C).valid
    · exact (cert257 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert259 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 25 16 1 [137, 547] [(13, 8), (19, 16), (11, 8)] 292719329280 163905456715 where
  valid := by
    refine chunk_sound C [(626399286887739365, 97, 1226554875303690240, 64, 1, [137, 547], [(61, 32), (43, 32), (47, 32), (13, 8), (19, 16)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert258 C).valid

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def cert260 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    Certificate P 13 8 1 [23, 137, 547] [(5, 4), (7, 4), (11, 8)] 1045426176 663584845 where
  valid := by
    refine chunk_sound C [(163905456715, 25, 292719329280, 16, 1, [137, 547], [(13, 8), (19, 16), (11, 8)])] ?_ 128 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact (cert259 C).valid

theorem root_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 13 (2 ^ Nat.log2 13) 1 (keepGe 13 x0) (mkOQ x0) (succProd x0) x0.prod → False :=
  (cert260 C).valid

theorem excluded {m : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h3P : 3 ∉ P) (hbad : ∀ p ∈ P, isBad p = false)
    (hmust : ∀ y, isMust y = true → y ∈ P)
    (hmust_kill : ∀ (N Pi : ℕ) (X : List ℕ), Pi = X.prod → (∀ p ∈ P, p < N → p ∈ X) → mustKill N Pi = true → False)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * (∏ p ∈ P, (p + 1)) = 2 ^ (m + 1) * 3 ^ 7 * (∏ p ∈ P, p))
    (hodd : Odd m) (hm256 : 256 ≤ m)
    (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h11 : 11 ∈ P) : False := by
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, _, S3, _, _, S6, S7, S8⟩ := facts hp (prime_dvd_prime_pow (z := 3) (e := 7) (by norm_num)) E
  have hdiv : 547 ∣ 1 + 3 ^ 7 := by decide
  have h547 := S7 547 (by norm_num) (by decide) (hn3 (by decide)) hdiv
  have h137 := S1 137 (by norm_num) (by decide) (hn3 (by decide)) 547 h547 (by decide)
  have h23 := S1 23 (by norm_num) (by decide) (hn3 (by decide)) 137 h137 (by decide)
  have closed := S8 547 (by norm_num) (by decide) (hn3 (by decide)) hdiv
  have hj := three_dvd_two_pow_add_one (Nat.odd_iff.mp hodd)
  have hled : ¬ 3 ^ 7 ∣ ∏ p ∈ P, (p + 1) := by
    intro h
    have hprod := Nat.mul_dvd_mul hj h
    have h8 : 3 ^ 7 * 3 ∣ (2 ^ m + 1) * (1 + 3 ^ 7) * (∏ p ∈ P, (p + 1)) := by
      convert Nat.dvd_mul_right_of_dvd hprod (1 + 3 ^ 7) using 1 <;> ring
    rw [E, show 2 ^ (m + 1) * 3 ^ 7 * (∏ p ∈ P, p) = 3 ^ 7 * (2 ^ (m + 1) * (∏ p ∈ P, p)) by ring] at h8
    have hh := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3 ^ 7) h8
    rcases Nat.prime_three.dvd_mul.mp hh with htwo | hsup
    · exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow htwo)
    obtain ⟨p, hpP, hd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp hsup
    exact h3P (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp p hpP).1).mp hd).symm ▸ hpP)
  have C : Ctx P m := {
    hP := hp, hz := h3P, hbad := hbad, hmust := hmust, hmust_kill := hmust_kill, E := E,
    s1 := fun c hc hc2 hcz => S1 c hc hc2 (hn3 hcz),
    s3 := fun c hc hc2 hcz => S3 c hc hc2 (hn3 hcz),
    s6 := fun c hc hc2 hcz => S6 c hc hc2 (hn3 hcz),
    hc547 := closed, led := hled, hm := hm256
  }
  apply root_false C x0
  apply inv_root C _ (by decide +kernel) (by decide +kernel) _ (by decide) (by decide)
  · intro x hx
    simp only [x0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro p hpP hlt
    have hpr := (hp p hpP).1
    have hn2 := (hp p hpP).2
    interval_cases p <;> first | decide | exact absurd hpr (by decide) | exact False.elim (h3P hpP) | exact False.elim (hn2 rfl)

end OMA.H4Dyadic

open OMA.H4Dyadic in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H4 := by
  refine ⟨255, ?_⟩
  intro R hR ho hv hw he h_47 h_37 h_103 h_751 h_607
  let b := ∑ x ∈ R, (x + 1).factorization 2
  change Odd (b + 13) at ho
  change (2 ^ (b + 13) + 1) * (∏ x ∈ R, (x + 1)) = 2 ^ b * 10395 * (∏ x ∈ R, x) at he
  change b + 13 ≤ 255
  by_contra! hbig
  let D : Finset ℕ := {5, 7, 11, 23, 137, 547}
  let P := D ∪ R
  have dis : Disjoint D R := by
    refine Finset.disjoint_left.mpr fun x hx h => (hR x h).2 ?_
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto
  have hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := by
    intro p h
    rcases Finset.mem_union.mp h with hd | hr
    · simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · exact ⟨(hR p hr).1, fun e => (hR p hr).2 (e.symm ▸ Finset.mem_insert_self 2 _)⟩
  have h3P : 3 ∉ P := fun h => (Finset.mem_union.mp h).elim (by decide) fun hr => (hR 3 hr).2 (by decide)
  have E : (2 ^ (b + 13) + 1) * (1 + 3 ^ 7) * (∏ p ∈ P, (p + 1)) = 2 ^ (b + 13 + 1) * 3 ^ 7 * (∏ p ∈ P, p) := by
    simp only [P, Finset.prod_union dis]
    calc
      _ = ((2 ^ (b + 13) + 1) * (∏ p ∈ R, (p + 1))) * ((1 + 3 ^ 7) * ∏ p ∈ D, (p + 1)) := by ring
      _ = _ := by
        rw [he]
        simp only [show (∏ p ∈ D, (p + 1)) = 1045426176 from by dsimp [D]; decide +kernel,
          show (∏ p ∈ D, p) = 663584845 from by dsimp [D]; decide +kernel, pow_add]
        ring
  have hbad : ∀ p ∈ P, isBad p = false := by
    intro p hpP
    rcases Finset.mem_union.mp hpP with hpD | hpR
    · simp only [D, Finset.mem_insert, Finset.mem_singleton] at hpD
      rcases hpD with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · have hne17 : p ≠ 17 := fun h => (hR p hpR).2 (by rw [h]; decide)
      have hne37 : p ≠ 37 := fun h => h_37 (h ▸ hpR)
      have hne607 : p ≠ 607 := fun h => h_607 (h ▸ hpR)
      unfold isBad
      rw [beq_false_iff.mpr hne17]
      rw [beq_false_iff.mpr hne37]
      rw [beq_false_iff.mpr hne607]
      rfl
  have hmust : ∀ y, isMust y = true → y ∈ P := by
    intro y hy
    unfold isMust at hy
    simp only [Bool.or_eq_true] at hy
    rcases hy with h0 | h1 | h2
    · rw [Nat.eq_of_beq_eq_true h0]; exact Finset.mem_union_right _ h_47
    · rw [Nat.eq_of_beq_eq_true h1]; exact Finset.mem_union_right _ h_103
    · rw [Nat.eq_of_beq_eq_true h2]; exact Finset.mem_union_right _ h_751
  have hmust_kill : ∀ (N Pi : ℕ) (X : List ℕ), Pi = X.prod → (∀ p ∈ P, p < N → p ∈ X) → mustKill N Pi = true → False := by
    intro N Pi X hPi hcl hm
    unfold mustKill at hm
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_false_iff, Nat.blt_eq] at hm
    rcases hm with h0 | h1 | h2
    · have hmem : 47 ∈ X := hcl 47 (Finset.mem_union_right _ h_47) h0.1
      exact h0.2 (Nat.mod_eq_zero_of_dvd (hPi ▸ List.dvd_prod hmem))
    · have hmem : 103 ∈ X := hcl 103 (Finset.mem_union_right _ h_103) h1.1
      exact h1.2 (Nat.mod_eq_zero_of_dvd (hPi ▸ List.dvd_prod hmem))
    · have hmem : 751 ∈ X := hcl 751 (Finset.mem_union_right _ h_751) h2.1
      exact h2.2 (Nat.mod_eq_zero_of_dvd (hPi ▸ List.dvd_prod hmem))
  exact excluded hp h3P hbad hmust hmust_kill E ho (by omega)
    (Finset.mem_union_left _ (by decide)) (Finset.mem_union_left _ (by decide)) (Finset.mem_union_left _ (by decide))
