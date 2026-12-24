import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1

/-! Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2 (5, 7, 11 peeled, 17 not in R, 3-weight 2).
Uses an accelerated dyadic search with exact Mersenne tail bounds up to 2^89 - 1,
gap teleportation, ordered-parent modular/trial-division bounds, and sharp child bounds,
building on the framework of @aroth01, @Raimo33, and @Saevarl.
@PastaPastaPasta supplied the mathematical argument, 242-region decomposition and earlier full
proof in OMA PR #136870. @vincentkoc separated the closed computations from the region lemmas
and added an inexpensive bounds test before exponentiating. -/

namespace OMA.H3H2_H2_H2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B two_pow_of_no_odd_prime three_dvd_two_pow_add_one prime_dvd_prime_pow)

-- Section 1. Kernel-evaluated search functions.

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

def isBad (v : ℕ) : Bool := or (Nat.beq v 17) (or (Nat.beq v 37) (Nat.beq v 751))
def isMust (v : ℕ) : Bool := or (Nat.beq v 47) (Nat.beq v 103)
def mustKill (N Pi : ℕ) : Bool := or (and (Nat.blt 47 N) (not (Nat.beq (Nat.mod Pi 47) 0))) (and (Nat.blt 103 N) (not (Nat.beq (Nat.mod Pi 103) 0)))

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

-- The original power comparison is sufficient for pruning. It can be skipped when the
-- linear part of the binomial expansion already consumes the available gap.
def worthwhile (OQ : List (ℕ × ℕ)) (L ng : ℕ) : Bool :=
  Nat.blt (2 * OQ.length * (ng - 1)) (L - 1)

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
        (and (worthwhile OQ N ng) (Nat.blt
          (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.add (Nat.pow 2 256) 1) 2188) S) mn)
            (Nat.pow (Nat.succ N) (Nat.add (List.length OQ) (ledgerLeftA S))))
          (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 (Nat.pow 2 256)) 2187) Pi) md)
            (Nat.pow (Nat.sub N 1) (Nat.add (List.length OQ) (ledgerLeftA S))))))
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
          (or (and (worthwhile OQ N (Nat.succ ng0)) (lowOkFast OQ S Pi (maxNat N (Nat.succ ng0))))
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

-- Section 2. Unfolding lemmas.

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
      ((worthwhile OQ N ng && Nat.blt ((2 ^ 256 + 1) * 2188 * S * (mPair N).1 * (N + 1) ^ (OQ.length + ledgerLeftA S))
          (2 * 2 ^ 256 * 2187 * Pi * (mPair N).2 * (N - 1) ^ (OQ.length + ledgerLeftA S))) ||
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

-- Section 3. The setting.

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

-- Section 4. Elementary lemmas.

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

-- Section 5. Candidates.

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

-- Section 6. Upper bound, gap teleportation, and Mersenne tail.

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

-- Mersenne prime tail bound up to 2^89 - 1.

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

-- Section 7. Lower bounds: Fast, Mod3, and Gcd3+Sharp.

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

-- Ordered-parent and β_sharp infrastructure (when ledgerLeftA S = 0).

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

-- Unified ordered-parent setup when ledgerLeftA S = 0.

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

-- Connect loop Bool check to rational product inequality.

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
  · exact lowOkFast_kill C b hcl hN8 (Nat.blt_eq.mp (Bool.and_eq_true_iff.mp hfast).2)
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

-- Section 8. Search soundness.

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
            exact lowOkFast_sound C w.base hcl_max (Bool.and_eq_true_iff.mp hlow).2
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

private def regionCheck (holes : List Hole) (fuel N PN fu : ℕ) (F : List ℕ)
    (OQ : List (ℕ × ℕ)) (S Pi : ℕ) : Bool :=
  search holes fuel N PN fu F OQ S Pi (genZ N OQ S 7 1 (2 * PN) [])

set_option maxHeartbeats 0 in
private def cert0 : PLift (regionCheck [] 1000 14806 8192 2 [] [(8191, 4096), (487, 256), (103, 64), (113, 64), (43, 32), (47, 32)] 58134633558680118271137546240 29082571867286744962552391995 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 14806 8192 2 [] [(8191, 4096), (487, 256), (103, 64), (113, 64), (43, 32), (47, 32)] 58134633558680118271137546240 29082571867286744962552391995 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert0.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert1 : PLift (regionCheck [] 1000 876769 524288 3 [] [(524287, 262144), (8191, 4096), (13183, 8192), (8221, 8192), (151, 128), (61, 32), (47, 32)] 9576818357515373258251246281185118783075778560 4790611384578626286119792473264710594842079265 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 876769 524288 3 [] [(524287, 262144), (8191, 4096), (13183, 8192), (8221, 8192), (151, 128), (61, 32), (47, 32)] 9576818357515373258251246281185118783075778560 4790611384578626286119792473264710594842079265 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert1.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert2 : PLift (regionCheck [] 1000 826001 524288 3 [] [(524287, 262144), (210943, 131072), (263071, 262144), (131071, 65536), (16381, 8192), (151, 128), (61, 32), (47, 32)] 86555108944570310665551089632503224242407431968975422467604480 43297398938310891461795524596558622595860450607752458176570365 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d2 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 826001 524288 3 [] [(524287, 262144), (210943, 131072), (263071, 262144), (131071, 65536), (16381, 8192), (151, 128), (61, 32), (47, 32)] 86555108944570310665551089632503224242407431968975422467604480 43297398938310891461795524596558622595860450607752458176570365 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert2.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert3 : PLift (regionCheck [(43297398938310891461795524596558622595860450607752458176570365, 826001, 86555108944570310665551089632503224242407431968975422467604480, 524288, 3, [], [(524287, 262144), (210943, 131072), (263071, 262144), (131071, 65536), (16381, 8192), (151, 128), (61, 32), (47, 32)])] 1000 206501 131072 3 [] [(131071, 65536), (16381, 8192), (8221, 8192), (151, 128), (103, 64), (61, 32), (47, 32)] 2974959009648377668322813952108135162021150720 1488177123043787354344800107529783351965055715 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 206501 131072 3 [] [(131071, 65536), (16381, 8192), (8221, 8192), (151, 128), (103, 64), (61, 32), (47, 32)] 2974959009648377668322813952108135162021150720 1488177123043787354344800107529783351965055715 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert3.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d2 C

set_option maxHeartbeats 0 in
private def cert4 : PLift (regionCheck [(1488177123043787354344800107529783351965055715, 206501, 2974959009648377668322813952108135162021150720, 131072, 3, [], [(131071, 65536), (16381, 8192), (8221, 8192), (151, 128), (103, 64), (61, 32), (47, 32)])] 1000 14097 8192 2 [] [(8191, 4096), (8221, 8192), (151, 128), (103, 64), (61, 32), (47, 32)] 1385492369607144949831321152840007680 693118675786086035811719708371522465 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 14097 8192 2 [] [(8191, 4096), (8221, 8192), (151, 128), (103, 64), (61, 32), (47, 32)] 1385492369607144949831321152840007680 693118675786086035811719708371522465 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert4.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d3 C

set_option maxHeartbeats 0 in
private def cert5 : PLift (regionCheck [(4790611384578626286119792473264710594842079265, 876769, 9576818357515373258251246281185118783075778560, 524288, 3, [], [(524287, 262144), (8191, 4096), (13183, 8192), (8221, 8192), (151, 128), (61, 32), (47, 32)]), (693118675786086035811719708371522465, 14097, 1385492369607144949831321152840007680, 8192, 2, [], [(8191, 4096), (8221, 8192), (151, 128), (103, 64), (61, 32), (47, 32)])] 1000 7049 4096 2 [] [(4111, 4096), (151, 128), (103, 64), (61, 32), (47, 32)] 20570115120932824891596472320 10293096081600475483551526315 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 7049 4096 2 [] [(4111, 4096), (151, 128), (103, 64), (61, 32), (47, 32)] 20570115120932824891596472320 10293096081600475483551526315 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert5.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d1 C
  · exact d4 C

set_option maxHeartbeats 0 in
private def cert6 : PLift (regionCheck [] 1000 7049 4096 2 [] [(4831, 4096), (257, 256), (103, 64), (61, 32), (47, 32)] 24171886251057249483510251520 12095827577283360997576605115 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d6 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 7049 4096 2 [] [(4831, 4096), (257, 256), (103, 64), (61, 32), (47, 32)] 24171886251057249483510251520 12095827577283360997576605115 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert6.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert7 : PLift (regionCheck [] 1000 1113 1024 2 [] [(281, 256), (151, 128), (103, 64), (61, 32), (43, 32)] 5467805010201807358525440 2737611058619167906620445 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d7 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1113 1024 2 [] [(281, 256), (151, 128), (103, 64), (61, 32), (43, 32)] 5467805010201807358525440 2737611058619167906620445 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert7.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert8 : PLift (regionCheck [] 1000 307814 262144 3 [] [(262111, 131072), (131071, 65536), (9661, 8192), (5503, 4096), (823, 512), (383, 256), (61, 32), (47, 32)] 443691904256571359761107278812825479030626612894760960 221948111650946965011558608203252382192844030042434215 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d8 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 307814 262144 3 [] [(262111, 131072), (131071, 65536), (9661, 8192), (5503, 4096), (823, 512), (383, 256), (61, 32), (47, 32)] 443691904256571359761107278812825479030626612894760960 221948111650946965011558608203252382192844030042434215 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert8.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert9 : PLift (regionCheck [] 1000 566257 524288 3 [] [(524287, 262144), (499711, 262144), (131071, 65536), (8191, 4096), (9661, 8192), (5503, 4096), (823, 512), (383, 256), (47, 32)] 443490474740561928408911359457663088318415716071699361300480 221847329807950899631911307295122230357587881622034038107705 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d9 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 566257 524288 3 [] [(524287, 262144), (499711, 262144), (131071, 65536), (8191, 4096), (9661, 8192), (5503, 4096), (823, 512), (383, 256), (47, 32)] 443490474740561928408911359457663088318415716071699361300480 221847329807950899631911307295122230357587881622034038107705 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert9.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert10 : PLift (regionCheck [(221948111650946965011558608203252382192844030042434215, 307814, 443691904256571359761107278812825479030626612894760960, 262144, 3, [], [(262111, 131072), (131071, 65536), (9661, 8192), (5503, 4096), (823, 512), (383, 256), (61, 32), (47, 32)]), (221847329807950899631911307295122230357587881622034038107705, 566257, 443490474740561928408911359457663088318415716071699361300480, 524288, 3, [], [(524287, 262144), (499711, 262144), (131071, 65536), (8191, 4096), (9661, 8192), (5503, 4096), (823, 512), (383, 256), (47, 32)])] 1000 68058 65536 3 [] [(8191, 4096), (9661, 8192), (5503, 4096), (823, 512), (383, 256), (61, 32), (47, 32)] 12914710459250183620119522110468577181040640 6460402762302948216574843346654443185091015 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d10 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 68058 65536 3 [] [(8191, 4096), (9661, 8192), (5503, 4096), (823, 512), (383, 256), (61, 32), (47, 32)] 12914710459250183620119522110468577181040640 6460402762302948216574843346654443185091015 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert10.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d8 C
  · exact d9 C

set_option maxHeartbeats 0 in
private def cert11 : PLift (regionCheck [(6460402762302948216574843346654443185091015, 68058, 12914710459250183620119522110468577181040640, 65536, 3, [], [(8191, 4096), (9661, 8192), (5503, 4096), (823, 512), (383, 256), (61, 32), (47, 32)])] 1000 1590 1024 2 [] [(823, 512), (383, 256), (151, 128), (61, 32), (43, 32), (47, 32)] 6135109894000053465089310720 3070888413438751945473038605 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d11 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1590 1024 2 [] [(823, 512), (383, 256), (151, 128), (61, 32), (43, 32), (47, 32)] 6135109894000053465089310720 3070888413438751945473038605 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert11.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d10 C

set_option maxHeartbeats 0 in
private def cert12 : PLift (regionCheck [] 1000 209102 131072 3 [] [(16381, 8192), (6121, 4096), (1951, 1024), (151, 128), (103, 64), (43, 32), (47, 32)] 56013033077517123551322221916060726376236318720 28019456443580119376851736384627889436309961185 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d12 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 209102 131072 3 [] [(16381, 8192), (6121, 4096), (1951, 1024), (151, 128), (103, 64), (43, 32), (47, 32)] 56013033077517123551322221916060726376236318720 28019456443580119376851736384627889436309961185 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert12.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert13 : PLift (regionCheck [] 1000 373357 262144 3 [] [(131071, 65536), (56773, 32768), (8191, 4096), (6121, 4096), (1951, 1024), (103, 64), (43, 32)] 722297954233796775974573293251147805845856927215979069440 361316047023275273504553048075452427076674817099397622085 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d13 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 373357 262144 3 [] [(131071, 65536), (56773, 32768), (8191, 4096), (6121, 4096), (1951, 1024), (103, 64), (43, 32)] 722297954233796775974573293251147805845856927215979069440 361316047023275273504553048075452427076674817099397622085 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert13.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert14 : PLift (regionCheck [(361316047023275273504553048075452427076674817099397622085, 373357, 722297954233796775974573293251147805845856927215979069440, 262144, 3, [], [(131071, 65536), (56773, 32768), (8191, 4096), (6121, 4096), (1951, 1024), (103, 64), (43, 32)])] 1000 77005 65536 3 [] [(56773, 32768), (8191, 4096), (6121, 4096), (1951, 1024), (103, 64), (43, 32)] 5510696061964391906544290872582609602705817620971520 2756643704734649720415294367750703260650142419752635 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d14 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 77005 65536 3 [] [(56773, 32768), (8191, 4096), (6121, 4096), (1951, 1024), (103, 64), (43, 32)] 5510696061964391906544290872582609602705817620971520 2756643704734649720415294367750703260650142419752635 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert14.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d13 C

set_option maxHeartbeats 0 in
private def cert15 : PLift (regionCheck [] 1000 360185 262144 3 [] [(262111, 131072), (131071, 65536), (154591, 131072), (3061, 2048), (1951, 1024), (103, 64), (43, 32), (47, 32)] 14333082981668954250773705362256119026013242494341223546880 7169849183074466444330041260879001250418102673847456148685 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d15 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 360185 262144 3 [] [(262111, 131072), (131071, 65536), (154591, 131072), (3061, 2048), (1951, 1024), (103, 64), (43, 32), (47, 32)] 14333082981668954250773705362256119026013242494341223546880 7169849183074466444330041260879001250418102673847456148685 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert15.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert16 : PLift (regionCheck [] 1000 29352554 16777216 4 [] [(2473453, 2097152), (1048573, 524288), (249727, 131072), (131071, 65536), (8191, 4096), (3061, 2048), (103, 64), (43, 32), (47, 32)] 22965028253353911480591858686571850295091847096369767759004305914518463489696071680 11487764867443769752049483963837024022614860746500841995532254938150492574040361645 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d16 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 29352554 16777216 4 [] [(2473453, 2097152), (1048573, 524288), (249727, 131072), (131071, 65536), (8191, 4096), (3061, 2048), (103, 64), (43, 32), (47, 32)] 22965028253353911480591858686571850295091847096369767759004305914518463489696071680 11487764867443769752049483963837024022614860746500841995532254938150492574040361645 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert16.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert17 : PLift (regionCheck [(11487764867443769752049483963837024022614860746500841995532254938150492574040361645, 29352554, 22965028253353911480591858686571850295091847096369767759004305914518463489696071680, 16777216, 4, [], [(2473453, 2097152), (1048573, 524288), (249727, 131072), (131071, 65536), (8191, 4096), (3061, 2048), (103, 64), (43, 32), (47, 32)])] 1000 720369 524288 3 [] [(524287, 262144), (249727, 131072), (131071, 65536), (154591, 131072), (8191, 4096), (3061, 2048), (103, 64), (43, 32), (47, 32)] 7159618270532113778944713122462073980396655181825690354172559360 3581453875005055818082039307278607681962936188135574186269880915 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d17 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 720369 524288 3 [] [(524287, 262144), (249727, 131072), (131071, 65536), (154591, 131072), (8191, 4096), (3061, 2048), (103, 64), (43, 32), (47, 32)] 7159618270532113778944713122462073980396655181825690354172559360 3581453875005055818082039307278607681962936188135574186269880915 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert17.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d16 C

set_option maxHeartbeats 0 in
private def cert18 : PLift (regionCheck [] 1000 720369 524288 3 [] [(524287, 262144), (210943, 131072), (131071, 65536), (154591, 131072), (8191, 4096), (3061, 2048), (1951, 1024), (43, 32), (47, 32)] 6047693956861570224346943734401587862477543690235129525205729280 3025234054608398328709669429397987963881789507477695345614721235 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d18 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 720369 524288 3 [] [(524287, 262144), (210943, 131072), (131071, 65536), (154591, 131072), (8191, 4096), (3061, 2048), (1951, 1024), (43, 32), (47, 32)] 6047693956861570224346943734401587862477543690235129525205729280 3025234054608398328709669429397987963881789507477695345614721235 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert18.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert19 : PLift (regionCheck [(7169849183074466444330041260879001250418102673847456148685, 360185, 14333082981668954250773705362256119026013242494341223546880, 262144, 3, [], [(262111, 131072), (131071, 65536), (154591, 131072), (3061, 2048), (1951, 1024), (103, 64), (43, 32), (47, 32)]), (3581453875005055818082039307278607681962936188135574186269880915, 720369, 7159618270532113778944713122462073980396655181825690354172559360, 524288, 3, [], [(524287, 262144), (249727, 131072), (131071, 65536), (154591, 131072), (8191, 4096), (3061, 2048), (103, 64), (43, 32), (47, 32)]), (3025234054608398328709669429397987963881789507477695345614721235, 720369, 6047693956861570224346943734401587862477543690235129525205729280, 524288, 3, [], [(524287, 262144), (210943, 131072), (131071, 65536), (154591, 131072), (8191, 4096), (3061, 2048), (1951, 1024), (43, 32), (47, 32)])] 1000 180093 131072 3 [] [(131071, 65536), (154591, 131072), (8191, 4096), (3061, 2048), (1951, 1024), (103, 64), (43, 32), (47, 32)] 54683047634862021772271797408192372062375024776970240 27354247563339449486400957078791051311917861798426835 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d19 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 180093 131072 3 [] [(131071, 65536), (154591, 131072), (8191, 4096), (3061, 2048), (1951, 1024), (103, 64), (43, 32), (47, 32)] 54683047634862021772271797408192372062375024776970240 27354247563339449486400957078791051311917861798426835 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert19.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d15 C
  · exact d17 C
  · exact d18 C

set_option maxHeartbeats 0 in
private def cert20 : PLift (regionCheck [] 1000 180093 131072 3 [] [(154591, 131072), (8191, 4096), (3061, 2048), (1951, 1024), (103, 64), (43, 32), (47, 32)] 417198544577499555757688884034670807360649297920 208697939005115162670620938871230488147018499885 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d20 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 180093 131072 3 [] [(154591, 131072), (8191, 4096), (3061, 2048), (1951, 1024), (103, 64), (43, 32), (47, 32)] 417198544577499555757688884034670807360649297920 208697939005115162670620938871230488147018499885 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert20.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert21 : PLift (regionCheck [(28019456443580119376851736384627889436309961185, 209102, 56013033077517123551322221916060726376236318720, 131072, 3, [], [(16381, 8192), (6121, 4096), (1951, 1024), (151, 128), (103, 64), (43, 32), (47, 32)]), (2756643704734649720415294367750703260650142419752635, 77005, 5510696061964391906544290872582609602705817620971520, 65536, 3, [], [(56773, 32768), (8191, 4096), (6121, 4096), (1951, 1024), (103, 64), (43, 32)]), (27354247563339449486400957078791051311917861798426835, 180093, 54683047634862021772271797408192372062375024776970240, 131072, 3, [], [(131071, 65536), (154591, 131072), (8191, 4096), (3061, 2048), (1951, 1024), (103, 64), (43, 32), (47, 32)]), (208697939005115162670620938871230488147018499885, 180093, 417198544577499555757688884034670807360649297920, 131072, 3, [], [(154591, 131072), (8191, 4096), (3061, 2048), (1951, 1024), (103, 64), (43, 32), (47, 32)])] 1000 4337 4096 2 [] [(3061, 2048), (1951, 1024), (151, 128), (103, 64), (43, 32), (47, 32)] 68177158967407873982003472802775040 34116148041522300941358819098486035 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d21 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 4337 4096 2 [] [(3061, 2048), (1951, 1024), (151, 128), (103, 64), (43, 32), (47, 32)] 68177158967407873982003472802775040 34116148041522300941358819098486035 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert21.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d12 C
  · exact d14 C
  · exact d19 C
  · exact d20 C

set_option maxHeartbeats 0 in
private def cert22 : PLift (regionCheck [] 1000 101661 65536 3 [] [(48991, 32768), (13183, 8192), (16381, 8192), (5503, 4096), (4831, 4096), (1951, 1024), (47, 32)] 51329648789888705735643452644244488044508004139474616320 25676812139095782475866658954852373142168181475181154165 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d22 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 101661 65536 3 [] [(48991, 32768), (13183, 8192), (16381, 8192), (5503, 4096), (4831, 4096), (1951, 1024), (47, 32)] 51329648789888705735643452644244488044508004139474616320 25676812139095782475866658954852373142168181475181154165 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert22.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert23 : PLift (regionCheck [(25676812139095782475866658954852373142168181475181154165, 101661, 51329648789888705735643452644244488044508004139474616320, 65536, 3, [], [(48991, 32768), (13183, 8192), (16381, 8192), (5503, 4096), (4831, 4096), (1951, 1024), (47, 32)])] 1000 8673 8192 2 [] [(8191, 4096), (5503, 4096), (4831, 4096), (1951, 1024), (1531, 1024), (103, 64), (47, 32)] 4850974679458304918547526111772108830801920 2427002015135250554790753085419944547806905 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d23 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 8673 8192 2 [] [(8191, 4096), (5503, 4096), (4831, 4096), (1951, 1024), (1531, 1024), (103, 64), (47, 32)] 4850974679458304918547526111772108830801920 2427002015135250554790753085419944547806905 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert23.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d22 C

set_option maxHeartbeats 0 in
private def cert24 : PLift (regionCheck [] 1000 67464 65536 3 [] [(31231, 16384), (12241, 8192), (16381, 8192), (5503, 4096), (4831, 4096), (103, 64), (47, 32)] 291787577768065454569144723573429061029079770360064791019520 145962661995335207141569085968339027247585669657651984984305 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d24 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 67464 65536 3 [] [(31231, 16384), (12241, 8192), (16381, 8192), (5503, 4096), (4831, 4096), (103, 64), (47, 32)] 291787577768065454569144723573429061029079770360064791019520 145962661995335207141569085968339027247585669657651984984305 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert24.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert25 : PLift (regionCheck [] 1000 912689 524288 3 [] [(524287, 262144), (770047, 524288), (12241, 8192), (9661, 8192), (8191, 4096), (5503, 4096), (103, 64), (61, 32)] 2224614835964954287328274329513619694398664671256419925361940234240 1112817327033765030301015813698142039931580421808262816103031586895 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d25 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 912689 524288 3 [] [(524287, 262144), (770047, 524288), (12241, 8192), (9661, 8192), (8191, 4096), (5503, 4096), (103, 64), (61, 32)] 2224614835964954287328274329513619694398664671256419925361940234240 1112817327033765030301015813698142039931580421808262816103031586895 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert25.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert26 : PLift (regionCheck [] 1000 97851 65536 3 [] [(13183, 8192), (9661, 8192), (8191, 4096), (5503, 4096), (6121, 4096), (61, 32), (47, 32)] 5934196643033384996544956065866947142037787784008171520 2968485355934794080565974276792155309500091894072698465 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d26 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 97851 65536 3 [] [(13183, 8192), (9661, 8192), (8191, 4096), (5503, 4096), (6121, 4096), (61, 32), (47, 32)] 5934196643033384996544956065866947142037787784008171520 2968485355934794080565974276792155309500091894072698465 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert26.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert27 : PLift (regionCheck [] 1000 499457 262144 3 [] [(262111, 131072), (131071, 65536), (154591, 131072), (97927, 65536), (13183, 8192), (5503, 4096), (61, 32), (47, 32)] 3910551474197441397982040015872379768796777011666468756781595324576149012480 1956177428369622436503915384123490444964526796840614054104628945542506059805 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d27 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 499457 262144 3 [] [(262111, 131072), (131071, 65536), (154591, 131072), (97927, 65536), (13183, 8192), (5503, 4096), (61, 32), (47, 32)] 3910551474197441397982040015872379768796777011666468756781595324576149012480 1956177428369622436503915384123490444964526796840614054104628945542506059805 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert27.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert28 : PLift (regionCheck [(1956177428369622436503915384123490444964526796840614054104628945542506059805, 499457, 3910551474197441397982040015872379768796777011666468756781595324576149012480, 262144, 3, [], [(262111, 131072), (131071, 65536), (154591, 131072), (97927, 65536), (13183, 8192), (5503, 4096), (61, 32), (47, 32)])] 1000 62433 32768 3 [] [(13183, 8192), (12241, 8192), (8191, 4096), (5503, 4096), (4831, 4096), (61, 32), (47, 32)] 7518778234735530855692750171635599970278058171375288320 3761228572818322569113765771888290357477551482801356165 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d28 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 62433 32768 3 [] [(13183, 8192), (12241, 8192), (8191, 4096), (5503, 4096), (4831, 4096), (61, 32), (47, 32)] 7518778234735530855692750171635599970278058171375288320 3761228572818322569113765771888290357477551482801356165 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert28.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d27 C

set_option maxHeartbeats 0 in
private def cert29 : PLift (regionCheck [] 1000 96695 65536 3 [] [(11467, 8192), (12241, 8192), (8191, 4096), (5503, 4096), (4831, 4096), (103, 64)] 6540150849207150170895362482426961503272813342637424640 3271638325457612447851593120400745318151792676422904585 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d29 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 96695 65536 3 [] [(11467, 8192), (12241, 8192), (8191, 4096), (5503, 4096), (4831, 4096), (103, 64)] 6540150849207150170895362482426961503272813342637424640 3271638325457612447851593120400745318151792676422904585 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert29.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert30 : PLift (regionCheck [(145962661995335207141569085968339027247585669657651984984305, 67464, 291787577768065454569144723573429061029079770360064791019520, 65536, 3, [], [(31231, 16384), (12241, 8192), (16381, 8192), (5503, 4096), (4831, 4096), (103, 64), (47, 32)]), (1112817327033765030301015813698142039931580421808262816103031586895, 912689, 2224614835964954287328274329513619694398664671256419925361940234240, 524288, 3, [], [(524287, 262144), (770047, 524288), (12241, 8192), (9661, 8192), (8191, 4096), (5503, 4096), (103, 64), (61, 32)]), (2968485355934794080565974276792155309500091894072698465, 97851, 5934196643033384996544956065866947142037787784008171520, 65536, 3, [], [(13183, 8192), (9661, 8192), (8191, 4096), (5503, 4096), (6121, 4096), (61, 32), (47, 32)]), (3761228572818322569113765771888290357477551482801356165, 62433, 7518778234735530855692750171635599970278058171375288320, 32768, 3, [], [(13183, 8192), (12241, 8192), (8191, 4096), (5503, 4096), (4831, 4096), (61, 32), (47, 32)]), (3271638325457612447851593120400745318151792676422904585, 96695, 6540150849207150170895362482426961503272813342637424640, 65536, 3, [], [(11467, 8192), (12241, 8192), (8191, 4096), (5503, 4096), (4831, 4096), (103, 64)])] 1000 8673 8192 2 [] [(8191, 4096), (5503, 4096), (4831, 4096), (6121, 4096), (103, 64), (61, 32), (47, 32)] 46585172293117387388395203775561075564939837440 23307654763373562749882585897157163529770828555 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d30 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 8673 8192 2 [] [(8191, 4096), (5503, 4096), (4831, 4096), (6121, 4096), (103, 64), (61, 32), (47, 32)] 46585172293117387388395203775561075564939837440 23307654763373562749882585897157163529770828555 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert30.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d24 C
  · exact d25 C
  · exact d26 C
  · exact d28 C
  · exact d29 C

set_option maxHeartbeats 0 in
private def cert31 : PLift (regionCheck [] 1000 20330 16384 2 [] [(13183, 8192), (12241, 8192), (9661, 8192), (16381, 8192), (61, 32), (43, 32), (47, 32)] 216223456240982703690050202590475610531599805466033227038720 108166482321127784246220014659815997976586957311104571540755 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d31 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 20330 16384 2 [] [(13183, 8192), (12241, 8192), (9661, 8192), (16381, 8192), (61, 32), (43, 32), (47, 32)] 216223456240982703690050202590475610531599805466033227038720 108166482321127784246220014659815997976586957311104571540755 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert31.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert32 : PLift (regionCheck [(23307654763373562749882585897157163529770828555, 8673, 46585172293117387388395203775561075564939837440, 8192, 2, [], [(8191, 4096), (5503, 4096), (4831, 4096), (6121, 4096), (103, 64), (61, 32), (47, 32)]), (108166482321127784246220014659815997976586957311104571540755, 20330, 216223456240982703690050202590475610531599805466033227038720, 16384, 2, [], [(13183, 8192), (12241, 8192), (9661, 8192), (16381, 8192), (61, 32), (43, 32), (47, 32)])] 1000 4337 4096 2 [] [(3061, 2048), (151, 128), (103, 64), (61, 32), (43, 32), (47, 32)] 34926823241499935441600139755520 17486493101754126571685709430285 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d32 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 4337 4096 2 [] [(3061, 2048), (151, 128), (103, 64), (61, 32), (43, 32), (47, 32)] 34926823241499935441600139755520 17486493101754126571685709430285 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert32.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d30 C
  · exact d31 C

set_option maxHeartbeats 0 in
private def cert33 : PLift (regionCheck [] 1000 14069 8192 2 [] [(8191, 4096), (5503, 4096), (2467, 2048), (487, 256), (151, 128), (47, 32)] 650707378927084537604954827355030814720 325525594049133502591613830560206134705 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d33 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 14069 8192 2 [] [(8191, 4096), (5503, 4096), (2467, 2048), (487, 256), (151, 128), (47, 32)] 650707378927084537604954827355030814720 325525594049133502591613830560206134705 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert33.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert34 : PLift (regionCheck [] 1000 3199 2048 2 [] [(487, 256), (563, 512), (151, 128), (103, 64), (43, 32)] 5336577689956963981920829440 2671177714104135501085765945 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d34 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 3199 2048 2 [] [(487, 256), (563, 512), (151, 128), (103, 64), (43, 32)] 5336577689956963981920829440 2671177714104135501085765945 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert34.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert35 : PLift (regionCheck [] 1000 10673 8192 2 [] [(8191, 4096), (1031, 1024), (487, 256), (823, 512), (151, 128), (47, 32)] 65914442760036926418654257228021760 32975380404662732319380025540857245 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d35 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 10673 8192 2 [] [(8191, 4096), (1031, 1024), (487, 256), (823, 512), (151, 128), (47, 32)] 65914442760036926418654257228021760 32975380404662732319380025540857245 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert35.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert36 : PLift (regionCheck [(325525594049133502591613830560206134705, 14069, 650707378927084537604954827355030814720, 8192, 2, [], [(8191, 4096), (5503, 4096), (2467, 2048), (487, 256), (151, 128), (47, 32)]), (2671177714104135501085765945, 3199, 5336577689956963981920829440, 2048, 2, [], [(487, 256), (563, 512), (151, 128), (103, 64), (43, 32)]), (32975380404662732319380025540857245, 10673, 65914442760036926418654257228021760, 8192, 2, [], [(8191, 4096), (1031, 1024), (487, 256), (823, 512), (151, 128), (47, 32)])] 1000 449 256 2 [547] [(151, 128), (103, 64), (61, 32), (43, 32), (47, 32)] 19389379468800735313920 9742388108965010343845 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d36 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 449 256 2 [547] [(151, 128), (103, 64), (61, 32), (43, 32), (47, 32)] 19389379468800735313920 9742388108965010343845 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert36.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d33 C
  · exact d34 C
  · exact d35 C

set_option maxHeartbeats 0 in
private def cert37 : PLift (regionCheck [(10293096081600475483551526315, 7049, 20570115120932824891596472320, 4096, 2, [], [(4111, 4096), (151, 128), (103, 64), (61, 32), (47, 32)]), (12095827577283360997576605115, 7049, 24171886251057249483510251520, 4096, 2, [], [(4831, 4096), (257, 256), (103, 64), (61, 32), (47, 32)]), (2737611058619167906620445, 1113, 5467805010201807358525440, 1024, 2, [], [(281, 256), (151, 128), (103, 64), (61, 32), (43, 32)]), (3070888413438751945473038605, 1590, 6135109894000053465089310720, 1024, 2, [], [(823, 512), (383, 256), (151, 128), (61, 32), (43, 32), (47, 32)]), (34116148041522300941358819098486035, 4337, 68177158967407873982003472802775040, 4096, 2, [], [(3061, 2048), (1951, 1024), (151, 128), (103, 64), (43, 32), (47, 32)]), (2427002015135250554790753085419944547806905, 8673, 4850974679458304918547526111772108830801920, 8192, 2, [], [(8191, 4096), (5503, 4096), (4831, 4096), (1951, 1024), (1531, 1024), (103, 64), (47, 32)]), (17486493101754126571685709430285, 4337, 34926823241499935441600139755520, 4096, 2, [], [(3061, 2048), (151, 128), (103, 64), (61, 32), (43, 32), (47, 32)]), (9742388108965010343845, 449, 19389379468800735313920, 256, 2, [547], [(151, 128), (103, 64), (61, 32), (43, 32), (47, 32)])] 1000 225 128 2 [547] [(151, 128), (103, 64), (61, 32), (43, 32), (47, 32)] 19389379468800735313920 9742388108965010343845 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d37 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 225 128 2 [547] [(151, 128), (103, 64), (61, 32), (43, 32), (47, 32)] 19389379468800735313920 9742388108965010343845 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert37.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d5 C
  · exact d6 C
  · exact d7 C
  · exact d11 C
  · exact d21 C
  · exact d23 C
  · exact d32 C
  · exact d36 C

set_option maxHeartbeats 0 in
private def cert38 : PLift (regionCheck [] 1000 379079 262144 3 [] [(131071, 65536), (42787, 32768), (16381, 8192), (823, 512), (127, 64), (61, 32), (43, 32)] 5711173927400960730089112593723282376747909120 2856907746134962408602955984702504356620703895 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d38 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 379079 262144 3 [] [(131071, 65536), (42787, 32768), (16381, 8192), (823, 512), (127, 64), (61, 32), (43, 32)] 5711173927400960730089112593723282376747909120 2856907746134962408602955984702504356620703895 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert38.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert39 : PLift (regionCheck [(2856907746134962408602955984702504356620703895, 379079, 5711173927400960730089112593723282376747909120, 262144, 3, [], [(131071, 65536), (42787, 32768), (16381, 8192), (823, 512), (127, 64), (61, 32), (43, 32)])] 1000 10275 8192 2 [] [(8191, 4096), (823, 512), (563, 512), (127, 64), (61, 32), (43, 32), (19, 16)] 62162225048091489087961757122560 31098350660558624065345321934335 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d39 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 10275 8192 2 [] [(8191, 4096), (823, 512), (563, 512), (127, 64), (61, 32), (43, 32), (19, 16)] 62162225048091489087961757122560 31098350660558624065345321934335 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert39.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d38 C

set_option maxHeartbeats 0 in
private def cert40 : PLift (regionCheck [(31098350660558624065345321934335, 10275, 62162225048091489087961757122560, 8192, 2, [], [(8191, 4096), (823, 512), (563, 512), (127, 64), (61, 32), (43, 32), (19, 16)])] 1000 4558 4096 2 [] [(823, 512), (563, 512), (127, 64), (61, 32), (43, 32), (19, 16)] 7588162237315855601557831680 3796648841479504830343709185 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d40 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 4558 4096 2 [] [(823, 512), (563, 512), (127, 64), (61, 32), (43, 32), (19, 16)] 7588162237315855601557831680 3796648841479504830343709185 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert40.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d39 C

set_option maxHeartbeats 0 in
private def cert41 : PLift (regionCheck [] 1000 478321 262144 3 [] [(131071, 65536), (144061, 131072), (13183, 8192), (15607, 8192), (8191, 4096), (5503, 4096), (127, 64), (19, 16)] 510863946968666644816183059434221146694101474773494332118794240 255550045613593839098677007823539426517544608779272569607058335 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d41 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 478321 262144 3 [] [(131071, 65536), (144061, 131072), (13183, 8192), (15607, 8192), (8191, 4096), (5503, 4096), (127, 64), (19, 16)] 510863946968666644816183059434221146694101474773494332118794240 255550045613593839098677007823539426517544608779272569607058335 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert41.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert42 : PLift (regionCheck [(255550045613593839098677007823539426517544608779272569607058335, 478321, 510863946968666644816183059434221146694101474773494332118794240, 262144, 3, [], [(131071, 65536), (144061, 131072), (13183, 8192), (15607, 8192), (8191, 4096), (5503, 4096), (127, 64), (19, 16)])] 1000 11137 8192 2 [] [(8191, 4096), (5503, 4096), (1951, 1024), (2251, 2048), (127, 64), (103, 64), (19, 16)] 1825265160501070210120742511725028311040 913208191120140719531962745578284652435 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d42 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 11137 8192 2 [] [(8191, 4096), (5503, 4096), (1951, 1024), (2251, 2048), (127, 64), (103, 64), (19, 16)] 1825265160501070210120742511725028311040 913208191120140719531962745578284652435 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert42.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d41 C

set_option maxHeartbeats 0 in
private def cert43 : PLift (regionCheck [] 1000 32768959 16777216 4 [] [(4194271, 2097152), (770047, 524288), (1048573, 524288), (499423, 262144), (98047, 65536), (127, 64), (103, 64), (43, 32), (19, 16)] 2176958005081703120099417539544501381339280884732362001887380590517288960 1088976773166883566640298687535514083503803273335928825514671643750619055 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d43 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 32768959 16777216 4 [] [(4194271, 2097152), (770047, 524288), (1048573, 524288), (499423, 262144), (98047, 65536), (127, 64), (103, 64), (43, 32), (19, 16)] 2176958005081703120099417539544501381339280884732362001887380590517288960 1088976773166883566640298687535514083503803273335928825514671643750619055 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert43.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert44 : PLift (regionCheck [(1088976773166883566640298687535514083503803273335928825514671643750619055, 32768959, 2176958005081703120099417539544501381339280884732362001887380590517288960, 16777216, 4, [], [(4194271, 2097152), (770047, 524288), (1048573, 524288), (499423, 262144), (98047, 65536), (127, 64), (103, 64), (43, 32), (19, 16)])] 1000 329345 262144 3 [] [(131071, 65536), (98047, 65536), (15607, 8192), (127, 64), (103, 64), (43, 32), (47, 32), (19, 16)] 2454919477558349418197404088695974600376320 1228028926291123127162132687094577984510555 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d44 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 329345 262144 3 [] [(131071, 65536), (98047, 65536), (15607, 8192), (127, 64), (103, 64), (43, 32), (47, 32), (19, 16)] 2454919477558349418197404088695974600376320 1228028926291123127162132687094577984510555 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert44.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d43 C

set_option maxHeartbeats 0 in
private def cert45 : PLift (regionCheck [(1228028926291123127162132687094577984510555, 329345, 2454919477558349418197404088695974600376320, 262144, 3, [], [(131071, 65536), (98047, 65536), (15607, 8192), (127, 64), (103, 64), (43, 32), (47, 32), (19, 16)])] 1000 82337 65536 3 [] [(15607, 8192), (383, 256), (127, 64), (103, 64), (43, 32), (47, 32), (19, 16)] 191024286438711428626508383518720 95558136972054179844887742791515 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d45 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 82337 65536 3 [] [(15607, 8192), (383, 256), (127, 64), (103, 64), (43, 32), (47, 32), (19, 16)] 191024286438711428626508383518720 95558136972054179844887742791515 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert45.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d44 C

set_option maxHeartbeats 0 in
private def cert46 : PLift (regionCheck [] 1000 464351 262144 3 [] [(366787, 262144), (131071, 65536), (13183, 8192), (383, 256), (127, 64), (43, 32), (19, 16)] 7757353257741494473559812789410713472860160 3880458500289580697415335002789403931416695 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d46 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 464351 262144 3 [] [(366787, 262144), (131071, 65536), (13183, 8192), (383, 256), (127, 64), (43, 32), (19, 16)] 7757353257741494473559812789410713472860160 3880458500289580697415335002789403931416695 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert46.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert47 : PLift (regionCheck [] 1000 140797581 134217728 4 [] [(64121983, 33554432), (1048573, 524288), (131071, 65536), (1951, 1024), (383, 256), (127, 64), (43, 32), (47, 32)] 373484216315475037329274176464060438047161885663219507517194240 186827496822638082433465896537302940654116709584507226352839265 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d47 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 140797581 134217728 4 [] [(64121983, 33554432), (1048573, 524288), (131071, 65536), (1951, 1024), (383, 256), (127, 64), (43, 32), (47, 32)] 373484216315475037329274176464060438047161885663219507517194240 186827496822638082433465896537302940654116709584507226352839265 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert47.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert48 : PLift (regionCheck [(186827496822638082433465896537302940654116709584507226352839265, 140797581, 373484216315475037329274176464060438047161885663219507517194240, 134217728, 4, [], [(64121983, 33554432), (1048573, 524288), (131071, 65536), (1951, 1024), (383, 256), (127, 64), (43, 32), (47, 32)])] 1000 1024197 524288 3 [] [(524287, 262144), (500953, 262144), (131071, 65536), (1951, 1024), (383, 256), (127, 64), (43, 32), (47, 32)] 5554771730835906682850332670499418865459150192640 2778658530812033083910914761811157450095097397835 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d48 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1024197 524288 3 [] [(524287, 262144), (500953, 262144), (131071, 65536), (1951, 1024), (383, 256), (127, 64), (43, 32), (47, 32)] 5554771730835906682850332670499418865459150192640 2778658530812033083910914761811157450095097397835 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert48.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d47 C

set_option maxHeartbeats 0 in
private def cert49 : PLift (regionCheck [] 1000 3535133 2097152 3 [] [(1048573, 524288), (576031, 524288), (131071, 65536), (13183, 8192), (1951, 1024), (127, 64), (43, 32), (19, 16)] 6697520677505682663599448938668685666556323375748218880 3350292498326310254808152203982107016554293149811935785 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d49 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 3535133 2097152 3 [] [(1048573, 524288), (576031, 524288), (131071, 65536), (13183, 8192), (1951, 1024), (127, 64), (43, 32), (19, 16)] 6697520677505682663599448938668685666556323375748218880 3350292498326310254808152203982107016554293149811935785 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert49.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert50 : PLift (regionCheck [] 1000 819681 524288 3 [] [(524287, 262144), (770047, 524288), (131071, 65536), (13183, 8192), (1951, 1024), (383, 256), (127, 64), (43, 32), (19, 16)] 8538590093674725163020023739211058297785999687680 4271254320617330648117384624083289971261534447165 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d50 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 819681 524288 3 [] [(524287, 262144), (770047, 524288), (131071, 65536), (13183, 8192), (1951, 1024), (383, 256), (127, 64), (43, 32), (19, 16)] 8538590093674725163020023739211058297785999687680 4271254320617330648117384624083289971261534447165 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert50.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert51 : PLift (regionCheck [(2778658530812033083910914761811157450095097397835, 1024197, 5554771730835906682850332670499418865459150192640, 524288, 3, [], [(524287, 262144), (500953, 262144), (131071, 65536), (1951, 1024), (383, 256), (127, 64), (43, 32), (47, 32)]), (3350292498326310254808152203982107016554293149811935785, 3535133, 6697520677505682663599448938668685666556323375748218880, 2097152, 3, [], [(1048573, 524288), (576031, 524288), (131071, 65536), (13183, 8192), (1951, 1024), (127, 64), (43, 32), (19, 16)]), (4271254320617330648117384624083289971261534447165, 819681, 8538590093674725163020023739211058297785999687680, 524288, 3, [], [(524287, 262144), (770047, 524288), (131071, 65536), (13183, 8192), (1951, 1024), (383, 256), (127, 64), (43, 32), (19, 16)])] 1000 409841 262144 3 [] [(131071, 65536), (13183, 8192), (1951, 1024), (383, 256), (127, 64), (43, 32), (47, 32), (19, 16)] 21149419440498310941360711881006776320 10579596605903646250863130380273575485 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d51 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 409841 262144 3 [] [(131071, 65536), (13183, 8192), (1951, 1024), (383, 256), (127, 64), (43, 32), (47, 32), (19, 16)] 21149419440498310941360711881006776320 10579596605903646250863130380273575485 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert51.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d48 C
  · exact d49 C
  · exact d50 C

set_option maxHeartbeats 0 in
private def cert52 : PLift (regionCheck [(3880458500289580697415335002789403931416695, 464351, 7757353257741494473559812789410713472860160, 262144, 3, [], [(366787, 262144), (131071, 65536), (13183, 8192), (383, 256), (127, 64), (43, 32), (19, 16)]), (10579596605903646250863130380273575485, 409841, 21149419440498310941360711881006776320, 262144, 3, [], [(131071, 65536), (13183, 8192), (1951, 1024), (383, 256), (127, 64), (43, 32), (47, 32), (19, 16)])] 1000 204921 131072 3 [] [(131071, 65536), (13183, 8192), (1951, 1024), (383, 256), (127, 64), (43, 32), (47, 32), (19, 16)] 21149419440498310941360711881006776320 10579596605903646250863130380273575485 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d52 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 204921 131072 3 [] [(131071, 65536), (13183, 8192), (1951, 1024), (383, 256), (127, 64), (43, 32), (47, 32), (19, 16)] 21149419440498310941360711881006776320 10579596605903646250863130380273575485 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert52.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d46 C
  · exact d51 C

set_option maxHeartbeats 0 in
private def cert53 : PLift (regionCheck [(10579596605903646250863130380273575485, 204921, 21149419440498310941360711881006776320, 131072, 3, [], [(131071, 65536), (13183, 8192), (1951, 1024), (383, 256), (127, 64), (43, 32), (47, 32), (19, 16)])] 1000 79940 65536 3 [] [(13183, 8192), (1951, 1024), (383, 256), (127, 64), (43, 32), (47, 32), (19, 16)] 161357265018450248270879454658560 80716532306182498423473769028035 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d53 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 79940 65536 3 [] [(13183, 8192), (1951, 1024), (383, 256), (127, 64), (43, 32), (47, 32), (19, 16)] 161357265018450248270879454658560 80716532306182498423473769028035 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert53.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d52 C

set_option maxHeartbeats 0 in
private def cert54 : PLift (regionCheck [] 1000 7244892 4194304 3 [] [(1048573, 524288), (262111, 131072), (98047, 65536), (3571, 2048), (5503, 4096), (127, 64), (103, 64), (61, 32)] 14267109074435738071587681512548451984345454139011854499840 7136817321357298431985837510579165119718695400437314163595 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d54 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 7244892 4194304 3 [] [(1048573, 524288), (262111, 131072), (98047, 65536), (3571, 2048), (5503, 4096), (127, 64), (103, 64), (61, 32)] 14267109074435738071587681512548451984345454139011854499840 7136817321357298431985837510579165119718695400437314163595 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert54.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert55 : PLift (regionCheck [(7136817321357298431985837510579165119718695400437314163595, 7244892, 14267109074435738071587681512548451984345454139011854499840, 4194304, 3, [], [(1048573, 524288), (262111, 131072), (98047, 65536), (3571, 2048), (5503, 4096), (127, 64), (103, 64), (61, 32)])] 1000 146752 131072 3 [] [(98047, 65536), (8191, 4096), (3571, 2048), (5503, 4096), (127, 64), (103, 64), (61, 32)] 99010231216823507185640528608528548495360 49528089186789323199915114495543231789895 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d55 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 146752 131072 3 [] [(98047, 65536), (8191, 4096), (3571, 2048), (5503, 4096), (127, 64), (103, 64), (61, 32)] 99010231216823507185640528608528548495360 49528089186789323199915114495543231789895 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert55.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d54 C

set_option maxHeartbeats 0 in
private def cert56 : PLift (regionCheck [] 1000 1360861 1048576 3 [] [(524287, 262144), (499711, 262144), (131071, 65536), (210943, 131072), (8191, 4096), (3571, 2048), (5503, 4096), (383, 256), (127, 64)] 7314895647835161056444268564903818301843609217751643586560 3659122871148047991555390105224487515548951424100704940985 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d56 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1360861 1048576 3 [] [(524287, 262144), (499711, 262144), (131071, 65536), (210943, 131072), (8191, 4096), (3571, 2048), (5503, 4096), (383, 256), (127, 64)] 7314895647835161056444268564903818301843609217751643586560 3659122871148047991555390105224487515548951424100704940985 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert56.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert57 : PLift (regionCheck [] 1000 5233604 4194304 3 [] [(1568767, 1048576), (1048447, 524288), (1048573, 524288), (131071, 65536), (210943, 131072), (3571, 2048), (5503, 4096), (127, 64), (61, 32)] 25246027955864525764489573943858078933934292151249386167246773739847680 12628788230904608647363766097287771334279373181524339459683593836724395 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d57 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 5233604 4194304 3 [] [(1568767, 1048576), (1048447, 524288), (1048573, 524288), (131071, 65536), (210943, 131072), (3571, 2048), (5503, 4096), (127, 64), (61, 32)] 25246027955864525764489573943858078933934292151249386167246773739847680 12628788230904608647363766097287771334279373181524339459683593836724395 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert57.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert58 : PLift (regionCheck [] 1000 1880833 1048576 3 [] [(1397761, 1048576), (1048447, 524288), (524287, 262144), (131071, 65536), (210943, 131072), (3571, 2048), (383, 256), (61, 32)] 21452034234027216406977346721987651479334407504790361310368890880 10730933007495435280516192827107040011709874777005195891745727545 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d58 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1880833 1048576 3 [] [(1397761, 1048576), (1048447, 524288), (524287, 262144), (131071, 65536), (210943, 131072), (3571, 2048), (383, 256), (61, 32)] 21452034234027216406977346721987651479334407504790361310368890880 10730933007495435280516192827107040011709874777005195891745727545 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert58.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert59 : PLift (regionCheck [(12628788230904608647363766097287771334279373181524339459683593836724395, 5233604, 25246027955864525764489573943858078933934292151249386167246773739847680, 4194304, 3, [], [(1568767, 1048576), (1048447, 524288), (1048573, 524288), (131071, 65536), (210943, 131072), (3571, 2048), (5503, 4096), (127, 64), (61, 32)]), (10730933007495435280516192827107040011709874777005195891745727545, 1880833, 21452034234027216406977346721987651479334407504790361310368890880, 1048576, 3, [], [(1397761, 1048576), (1048447, 524288), (524287, 262144), (131071, 65536), (210943, 131072), (3571, 2048), (383, 256), (61, 32)])] 1000 940417 524288 3 [] [(524287, 262144), (131071, 65536), (210943, 131072), (8191, 4096), (3571, 2048), (5503, 4096), (383, 256), (127, 64), (61, 32)] 14638222912067673092589868894290748074578175464570880 7322478134657928265648324942265604550528108094680135 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d59 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 940417 524288 3 [] [(524287, 262144), (131071, 65536), (210943, 131072), (8191, 4096), (3571, 2048), (5503, 4096), (383, 256), (127, 64), (61, 32)] 14638222912067673092589868894290748074578175464570880 7322478134657928265648324942265604550528108094680135 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert59.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d57 C
  · exact d58 C

set_option maxHeartbeats 0 in
private def cert60 : PLift (regionCheck [(3659122871148047991555390105224487515548951424100704940985, 1360861, 7314895647835161056444268564903818301843609217751643586560, 1048576, 3, [], [(524287, 262144), (499711, 262144), (131071, 65536), (210943, 131072), (8191, 4096), (3571, 2048), (5503, 4096), (383, 256), (127, 64)]), (7322478134657928265648324942265604550528108094680135, 940417, 14638222912067673092589868894290748074578175464570880, 524288, 3, [], [(524287, 262144), (131071, 65536), (210943, 131072), (8191, 4096), (3571, 2048), (5503, 4096), (383, 256), (127, 64), (61, 32)])] 1000 235105 131072 3 [] [(131071, 65536), (210943, 131072), (8191, 4096), (3571, 2048), (5503, 4096), (383, 256), (127, 64), (61, 32)] 27920194458136888680629480160314079426914549760 13966545298010304023651787937266429551997490105 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d60 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 235105 131072 3 [] [(131071, 65536), (210943, 131072), (8191, 4096), (3571, 2048), (5503, 4096), (383, 256), (127, 64), (61, 32)] 27920194458136888680629480160314079426914549760 13966545298010304023651787937266429551997490105 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert60.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d56 C
  · exact d59 C

set_option maxHeartbeats 0 in
private def cert61 : PLift (regionCheck [] 1000 7523329 4194304 3 [] [(4194271, 2097152), (2795521, 2097152), (524287, 262144), (457087, 262144), (262111, 131072), (383, 256), (103, 64), (61, 32)] 136257569660706610659432889019662472514030469893023098738642141230373231656960 68159947586100352008711719793077873455205297138047599657033505041151691764615 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d61 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 7523329 4194304 3 [] [(4194271, 2097152), (2795521, 2097152), (524287, 262144), (457087, 262144), (262111, 131072), (383, 256), (103, 64), (61, 32)] 136257569660706610659432889019662472514030469893023098738642141230373231656960 68159947586100352008711719793077873455205297138047599657033505041151691764615 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert61.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert62 : PLift (regionCheck [(68159947586100352008711719793077873455205297138047599657033505041151691764615, 7523329, 136257569660706610659432889019662472514030469893023098738642141230373231656960, 4194304, 3, [], [(4194271, 2097152), (2795521, 2097152), (524287, 262144), (457087, 262144), (262111, 131072), (383, 256), (103, 64), (61, 32)])] 1000 940417 524288 3 [] [(524287, 262144), (457087, 262144), (262111, 131072), (131071, 65536), (5503, 4096), (383, 256), (127, 64), (103, 64), (61, 32)] 8313959477855865516239074041553532678000857895289351045120 4158886635741607519068035111386413259620063316126157931865 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d62 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 940417 524288 3 [] [(524287, 262144), (457087, 262144), (262111, 131072), (131071, 65536), (5503, 4096), (383, 256), (127, 64), (103, 64), (61, 32)] 8313959477855865516239074041553532678000857895289351045120 4158886635741607519068035111386413259620063316126157931865 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert62.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d61 C

set_option maxHeartbeats 0 in
private def cert63 : PLift (regionCheck [] 1000 38500062 33554432 4 [] [(7313407, 4194304), (1568767, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (5503, 4096), (127, 64), (103, 64), (61, 32)] 114709909191116192091723439334130809591906327252186565921295026446459920711680 57381181488168716321808694111126010838010175960768782387970491356601209408415 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d63 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 38500062 33554432 4 [] [(7313407, 4194304), (1568767, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (5503, 4096), (127, 64), (103, 64), (61, 32)] 114709909191116192091723439334130809591906327252186565921295026446459920711680 57381181488168716321808694111126010838010175960768782387970491356601209408415 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert63.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert64 : PLift (regionCheck [] 1000 355148434 268435456 4 [] [(67108351, 33554432), (50200543, 33554432), (7995391, 4194304), (1048573, 524288), (524221, 262144), (3571, 2048), (5503, 4096), (127, 64), (103, 64)] 422479744684779771367661266123777287981236201563974537604266857158126633797835804809269084160 211336461813697570097042609242084181997133415010959020369245408829951313488072258028943844735 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d64 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 355148434 268435456 4 [] [(67108351, 33554432), (50200543, 33554432), (7995391, 4194304), (1048573, 524288), (524221, 262144), (3571, 2048), (5503, 4096), (127, 64), (103, 64)] 422479744684779771367661266123777287981236201563974537604266857158126633797835804809269084160 211336461813697570097042609242084181997133415010959020369245408829951313488072258028943844735 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert64.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert65 : PLift (regionCheck [] 1000 1880833 1048576 3 [] [(1048573, 524288), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (383, 256), (127, 64), (103, 64), (61, 32)] 9998213618924417648778811592349977527995879482366759956874526720 5001396639784443940766913311437218412028364058746156967844037535 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d65 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1880833 1048576 3 [] [(1048573, 524288), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (383, 256), (127, 64), (103, 64), (61, 32)] 9998213618924417648778811592349977527995879482366759956874526720 5001396639784443940766913311437218412028364058746156967844037535 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert65.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert66 : PLift (regionCheck [] 1000 2494039 2097152 3 [] [(1568767, 1048576), (1397761, 1048576), (524287, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (103, 64), (61, 32)] 20908134151253264627433579243745288702646906787785871346414217834004480 10458851363850898030369283817234135059378004793413436540476503605114165 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d66 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 2494039 2097152 3 [] [(1568767, 1048576), (1397761, 1048576), (524287, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (103, 64), (61, 32)] 20908134151253264627433579243745288702646906787785871346414217834004480 10458851363850898030369283817234135059378004793413436540476503605114165 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert66.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert67 : PLift (regionCheck [] 1000 3761665 2097152 3 [] [(2795521, 2097152), (524287, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (383, 256), (103, 64), (61, 32)] 37257994170444469059677641508899542165954995357633974327670227253329920 18637527831426735973382899223427179737543854082912200174448733199176395 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d67 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 3761665 2097152 3 [] [(2795521, 2097152), (524287, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (383, 256), (103, 64), (61, 32)] 37257994170444469059677641508899542165954995357633974327670227253329920 18637527831426735973382899223427179737543854082912200174448733199176395 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert67.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert68 : PLift (regionCheck [(57381181488168716321808694111126010838010175960768782387970491356601209408415, 38500062, 114709909191116192091723439334130809591906327252186565921295026446459920711680, 33554432, 4, [], [(7313407, 4194304), (1568767, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (5503, 4096), (127, 64), (103, 64), (61, 32)]), (211336461813697570097042609242084181997133415010959020369245408829951313488072258028943844735, 355148434, 422479744684779771367661266123777287981236201563974537604266857158126633797835804809269084160, 268435456, 4, [], [(67108351, 33554432), (50200543, 33554432), (7995391, 4194304), (1048573, 524288), (524221, 262144), (3571, 2048), (5503, 4096), (127, 64), (103, 64)]), (5001396639784443940766913311437218412028364058746156967844037535, 1880833, 9998213618924417648778811592349977527995879482366759956874526720, 1048576, 3, [], [(1048573, 524288), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (383, 256), (127, 64), (103, 64), (61, 32)]), (10458851363850898030369283817234135059378004793413436540476503605114165, 2494039, 20908134151253264627433579243745288702646906787785871346414217834004480, 2097152, 3, [], [(1568767, 1048576), (1397761, 1048576), (524287, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (103, 64), (61, 32)]), (18637527831426735973382899223427179737543854082912200174448733199176395, 3761665, 37257994170444469059677641508899542165954995357633974327670227253329920, 2097152, 3, [], [(2795521, 2097152), (524287, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (383, 256), (103, 64), (61, 32)])] 1000 940417 524288 3 [] [(524287, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (383, 256), (127, 64), (103, 64), (61, 32)] 9535057724990718488899030104074655225092248598922689249280 4769717167793223686635945529245191714862354894457664814795 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d68 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 940417 524288 3 [] [(524287, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (383, 256), (127, 64), (103, 64), (61, 32)] 9535057724990718488899030104074655225092248598922689249280 4769717167793223686635945529245191714862354894457664814795 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert68.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d63 C
  · exact d64 C
  · exact d65 C
  · exact d66 C
  · exact d67 C

set_option maxHeartbeats 0 in
private def cert69 : PLift (regionCheck [] 1000 1880833 1048576 3 [] [(1397761, 1048576), (524287, 262144), (499711, 262144), (262111, 131072), (131071, 65536), (3571, 2048), (383, 256), (103, 64)] 12704602798792817483743865534381036313003872405749631455655362560 6355211977134606224385143214595411396961348054970263219191715545 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d69 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1880833 1048576 3 [] [(1397761, 1048576), (524287, 262144), (499711, 262144), (262111, 131072), (131071, 65536), (3571, 2048), (383, 256), (103, 64)] 12704602798792817483743865534381036313003872405749631455655362560 6355211977134606224385143214595411396961348054970263219191715545 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert69.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert70 : PLift (regionCheck [(6355211977134606224385143214595411396961348054970263219191715545, 1880833, 12704602798792817483743865534381036313003872405749631455655362560, 1048576, 3, [], [(1397761, 1048576), (524287, 262144), (499711, 262144), (262111, 131072), (131071, 65536), (3571, 2048), (383, 256), (103, 64)])] 1000 940417 524288 3 [] [(524287, 262144), (499711, 262144), (262111, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (383, 256), (127, 64), (103, 64)] 9089246093965079522653975093314195344417627897846436986880 4546708612655959226495189960655227465182780214192743408345 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d70 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 940417 524288 3 [] [(524287, 262144), (499711, 262144), (262111, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (383, 256), (127, 64), (103, 64)] 9089246093965079522653975093314195344417627897846436986880 4546708612655959226495189960655227465182780214192743408345 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert70.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d69 C

set_option maxHeartbeats 0 in
private def cert71 : PLift (regionCheck [(4769717167793223686635945529245191714862354894457664814795, 940417, 9535057724990718488899030104074655225092248598922689249280, 524288, 3, [], [(524287, 262144), (524221, 262144), (131071, 65536), (3571, 2048), (5503, 4096), (383, 256), (127, 64), (103, 64), (61, 32)]), (4546708612655959226495189960655227465182780214192743408345, 940417, 9089246093965079522653975093314195344417627897846436986880, 524288, 3, [], [(524287, 262144), (499711, 262144), (262111, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (383, 256), (127, 64), (103, 64)])] 1000 470209 262144 3 [] [(262111, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (383, 256), (127, 64), (103, 64), (61, 32)] 34692705219447702545970277911579585040330260480 17354380826132077376084505236129386214776570585 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d71 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 470209 262144 3 [] [(262111, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (383, 256), (127, 64), (103, 64), (61, 32)] 34692705219447702545970277911579585040330260480 17354380826132077376084505236129386214776570585 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert71.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d68 C
  · exact d70 C

set_option maxHeartbeats 0 in
private def cert72 : PLift (regionCheck [] 1000 940417 524288 3 [] [(524287, 262144), (499711, 262144), (457087, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (383, 256), (127, 64), (103, 64)] 15850420120400097167817040682810397546045830410552863621120 7928859909096048754005008921968234665382229131035013815865 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d72 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 940417 524288 3 [] [(524287, 262144), (499711, 262144), (457087, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (383, 256), (127, 64), (103, 64)] 15850420120400097167817040682810397546045830410552863621120 7928859909096048754005008921968234665382229131035013815865 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert72.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert73 : PLift (regionCheck [(4158886635741607519068035111386413259620063316126157931865, 940417, 8313959477855865516239074041553532678000857895289351045120, 524288, 3, [], [(524287, 262144), (457087, 262144), (262111, 131072), (131071, 65536), (5503, 4096), (383, 256), (127, 64), (103, 64), (61, 32)]), (17354380826132077376084505236129386214776570585, 470209, 34692705219447702545970277911579585040330260480, 262144, 3, [], [(262111, 131072), (131071, 65536), (3571, 2048), (5503, 4096), (383, 256), (127, 64), (103, 64), (61, 32)]), (7928859909096048754005008921968234665382229131035013815865, 940417, 15850420120400097167817040682810397546045830410552863621120, 524288, 3, [], [(524287, 262144), (499711, 262144), (457087, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (383, 256), (127, 64), (103, 64)])] 1000 235105 131072 3 [] [(131071, 65536), (8191, 4096), (3571, 2048), (5503, 4096), (383, 256), (127, 64), (103, 64), (61, 32)] 132358324759826725010569061742993777623040 66210043936088441065367364346133455729735 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d73 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 235105 131072 3 [] [(131071, 65536), (8191, 4096), (3571, 2048), (5503, 4096), (383, 256), (127, 64), (103, 64), (61, 32)] 132358324759826725010569061742993777623040 66210043936088441065367364346133455729735 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert73.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d62 C
  · exact d71 C
  · exact d72 C

set_option maxHeartbeats 0 in
private def cert74 : PLift (regionCheck [(49528089186789323199915114495543231789895, 146752, 99010231216823507185640528608528548495360, 131072, 3, [], [(98047, 65536), (8191, 4096), (3571, 2048), (5503, 4096), (127, 64), (103, 64), (61, 32)]), (13966545298010304023651787937266429551997490105, 235105, 27920194458136888680629480160314079426914549760, 131072, 3, [], [(131071, 65536), (210943, 131072), (8191, 4096), (3571, 2048), (5503, 4096), (383, 256), (127, 64), (61, 32)]), (66210043936088441065367364346133455729735, 235105, 132358324759826725010569061742993777623040, 131072, 3, [], [(131071, 65536), (8191, 4096), (3571, 2048), (5503, 4096), (383, 256), (127, 64), (103, 64), (61, 32)])] 1000 3327 2048 2 [] [(383, 256), (127, 64), (103, 64), (61, 32), (43, 32), (47, 32), (19, 16)] 6269913024016406198353920 3138274834491172636655395 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d74 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 3327 2048 2 [] [(383, 256), (127, 64), (103, 64), (61, 32), (43, 32), (47, 32), (19, 16)] 6269913024016406198353920 3138274834491172636655395 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert74.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d55 C
  · exact d60 C
  · exact d73 C

set_option maxHeartbeats 0 in
private def cert75 : PLift (regionCheck [] 1000 347965 262144 3 [] [(131071, 65536), (16381, 8192), (13183, 8192), (15583, 8192), (6091, 4096), (43, 32), (47, 32), (19, 16)] 267354747905318380358104724111016671927549724626780160 133739266271827008543934692405970496851689059051588335 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d75 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 347965 262144 3 [] [(131071, 65536), (16381, 8192), (13183, 8192), (15583, 8192), (6091, 4096), (43, 32), (47, 32), (19, 16)] 267354747905318380358104724111016671927549724626780160 133739266271827008543934692405970496851689059051588335 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert75.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert76 : PLift (regionCheck [(133739266271827008543934692405970496851689059051588335, 347965, 267354747905318380358104724111016671927549724626780160, 262144, 3, [], [(131071, 65536), (16381, 8192), (13183, 8192), (15583, 8192), (6091, 4096), (43, 32), (47, 32), (19, 16)])] 1000 3993 2048 2 [] [(1523, 1024), (487, 256), (103, 64), (43, 32), (47, 32), (19, 16)] 12143254049263774704661954560 6077445386467199049033794065 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d76 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 3993 2048 2 [] [(1523, 1024), (487, 256), (103, 64), (43, 32), (47, 32), (19, 16)] 12143254049263774704661954560 6077445386467199049033794065 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert76.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d75 C

set_option maxHeartbeats 0 in
private def cert77 : PLift (regionCheck [] 1000 15260 8192 2 [] [(8191, 4096), (1031, 1024), (487, 256), (127, 64), (103, 64), (47, 32), (19, 16)] 67362741706731657045124432527360 33698979757406411727094889828755 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d77 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 15260 8192 2 [] [(8191, 4096), (1031, 1024), (487, 256), (127, 64), (103, 64), (47, 32), (19, 16)] 67362741706731657045124432527360 33698979757406411727094889828755 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert77.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert78 : PLift (regionCheck [(6077445386467199049033794065, 3993, 12143254049263774704661954560, 2048, 2, [], [(1523, 1024), (487, 256), (103, 64), (43, 32), (47, 32), (19, 16)]), (33698979757406411727094889828755, 15260, 67362741706731657045124432527360, 8192, 2, [], [(8191, 4096), (1031, 1024), (487, 256), (127, 64), (103, 64), (47, 32), (19, 16)])] 1000 864 512 2 [] [(487, 256), (127, 64), (103, 64), (43, 32), (47, 32), (19, 16)] 7968014468020849543741440 3990443457956138574546155 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d78 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 864 512 2 [] [(487, 256), (127, 64), (103, 64), (43, 32), (47, 32), (19, 16)] 7968014468020849543741440 3990443457956138574546155 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert78.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d76 C
  · exact d77 C

set_option maxHeartbeats 0 in
private def cert79 : PLift (regionCheck [] 1000 125973 65536 3 [] [(19423, 16384), (5503, 4096), (761, 512), (103, 64), (61, 32), (47, 32)] 808734438632577848271150411499438080 404558537956446420598603602507051595 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d79 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 125973 65536 3 [] [(19423, 16384), (5503, 4096), (761, 512), (103, 64), (61, 32), (47, 32)] 808734438632577848271150411499438080 404558537956446420598603602507051595 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert79.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert80 : PLift (regionCheck [] 1000 6537539 4194304 3 [] [(4194271, 2097152), (155383, 131072), (16381, 8192), (761, 512), (103, 64), (61, 32), (43, 32), (47, 32)] 1684446383754419786307296163337495249065760552389999329280 842608425105038090088870216536571032104388326484034276745 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d80 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 6537539 4194304 3 [] [(4194271, 2097152), (155383, 131072), (16381, 8192), (761, 512), (103, 64), (61, 32), (43, 32), (47, 32)] 1684446383754419786307296163337495249065760552389999329280 842608425105038090088870216536571032104388326484034276745 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert80.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert81 : PLift (regionCheck [] 1000 41259642 33554432 4 [] [(33548287, 16777216), (7995391, 4194304), (524287, 262144), (210943, 131072), (131071, 65536), (19423, 16384), (761, 512), (43, 32), (47, 32)] 76672835060655349934863522369856398680687059226181337049385350274744320 38353947686025752167947341576198763313586526884493427518591028274347105 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d81 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 41259642 33554432 4 [] [(33548287, 16777216), (7995391, 4194304), (524287, 262144), (210943, 131072), (131071, 65536), (19423, 16384), (761, 512), (43, 32), (47, 32)] 76672835060655349934863522369856398680687059226181337049385350274744320 38353947686025752167947341576198763313586526884493427518591028274347105 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert81.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert82 : PLift (regionCheck [(38353947686025752167947341576198763313586526884493427518591028274347105, 41259642, 76672835060655349934863522369856398680687059226181337049385350274744320, 33554432, 4, [], [(33548287, 16777216), (7995391, 4194304), (524287, 262144), (210943, 131072), (131071, 65536), (19423, 16384), (761, 512), (43, 32), (47, 32)])] 1000 5582956 4194304 3 [] [(524287, 262144), (210943, 131072), (131071, 65536), (19423, 16384), (16381, 8192), (761, 512), (61, 32), (43, 32), (47, 32)] 285845525360778708400077417198957938734803214005090385920 142988139349401928217953424268864512596811205345223124065 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d82 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 5582956 4194304 3 [] [(524287, 262144), (210943, 131072), (131071, 65536), (19423, 16384), (16381, 8192), (761, 512), (61, 32), (43, 32), (47, 32)] 285845525360778708400077417198957938734803214005090385920 142988139349401928217953424268864512596811205345223124065 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert82.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d81 C

set_option maxHeartbeats 0 in
private def cert83 : PLift (regionCheck [(842608425105038090088870216536571032104388326484034276745, 6537539, 1684446383754419786307296163337495249065760552389999329280, 4194304, 3, [], [(4194271, 2097152), (155383, 131072), (16381, 8192), (761, 512), (103, 64), (61, 32), (43, 32), (47, 32)]), (142988139349401928217953424268864512596811205345223124065, 5582956, 285845525360778708400077417198957938734803214005090385920, 4194304, 3, [], [(524287, 262144), (210943, 131072), (131071, 65536), (19423, 16384), (16381, 8192), (761, 512), (61, 32), (43, 32), (47, 32)])] 1000 146476 131072 3 [] [(131071, 65536), (19423, 16384), (16381, 8192), (761, 512), (103, 64), (61, 32), (43, 32), (47, 32)] 2584605734187519271831610621603783931970191360 1292902595892244829398512874331032512584506465 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d83 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 146476 131072 3 [] [(131071, 65536), (19423, 16384), (16381, 8192), (761, 512), (103, 64), (61, 32), (43, 32), (47, 32)] 2584605734187519271831610621603783931970191360 1292902595892244829398512874331032512584506465 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert83.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d80 C
  · exact d82 C

set_option maxHeartbeats 0 in
private def cert84 : PLift (regionCheck [(1292902595892244829398512874331032512584506465, 146476, 2584605734187519271831610621603783931970191360, 131072, 3, [], [(131071, 65536), (19423, 16384), (16381, 8192), (761, 512), (103, 64), (61, 32), (43, 32), (47, 32)])] 1000 16057 8192 2 [] [(8191, 4096), (761, 512), (607, 512), (103, 64), (61, 32), (43, 32), (47, 32)] 61969613319993705089548324700160 31002911035914318448151972973205 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d84 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 16057 8192 2 [] [(8191, 4096), (761, 512), (607, 512), (103, 64), (61, 32), (43, 32), (47, 32)] 61969613319993705089548324700160 31002911035914318448151972973205 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert84.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d83 C

set_option maxHeartbeats 0 in
private def cert85 : PLift (regionCheck [] 1000 72818 65536 3 [] [(65983, 65536), (19423, 16384), (1951, 1024), (127, 64), (103, 64), (47, 32)] 25631303347422464733541251290512710696960 12821687674203985990868008041528310465195 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d85 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 72818 65536 3 [] [(65983, 65536), (19423, 16384), (1951, 1024), (127, 64), (103, 64), (47, 32)] 25631303347422464733541251290512710696960 12821687674203985990868008041528310465195 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert85.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert86 : PLift (regionCheck [(12821687674203985990868008041528310465195, 72818, 25631303347422464733541251290512710696960, 65536, 3, [], [(65983, 65536), (19423, 16384), (1951, 1024), (127, 64), (103, 64), (47, 32)])] 1000 12442 8192 2 [] [(1951, 1024), (1031, 1024), (607, 512), (127, 64), (103, 64), (47, 32)] 19998313944185960685271315906560 10004533114440686748814109577355 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d86 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 12442 8192 2 [] [(1951, 1024), (1031, 1024), (607, 512), (127, 64), (103, 64), (47, 32)] 19998313944185960685271315906560 10004533114440686748814109577355 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert86.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d85 C

set_option maxHeartbeats 0 in
private def cert87 : PLift (regionCheck [] 1000 727797 524288 3 [] [(524287, 262144), (528127, 524288), (131071, 65536), (52321, 32768), (16381, 8192), (1213, 1024), (61, 32), (47, 32)] 165841581706037049949855403735958008598402611769679056702296555520 82958846796427747559806968361995877518330842976812794754616663205 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d87 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 727797 524288 3 [] [(524287, 262144), (528127, 524288), (131071, 65536), (52321, 32768), (16381, 8192), (1213, 1024), (61, 32), (47, 32)] 165841581706037049949855403735958008598402611769679056702296555520 82958846796427747559806968361995877518330842976812794754616663205 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert87.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert88 : PLift (regionCheck [] 1000 1577715 1048576 3 [] [(1048573, 524288), (499711, 262144), (131071, 65536), (52321, 32768), (16381, 8192), (2063, 2048), (1213, 1024), (47, 32)] 164540609402933851059021626557653660221297087879950305835862932240465920 82307974751058430374152598902622432448383252899882194322719792692201745 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d88 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1577715 1048576 3 [] [(1048573, 524288), (499711, 262144), (131071, 65536), (52321, 32768), (16381, 8192), (2063, 2048), (1213, 1024), (47, 32)] 164540609402933851059021626557653660221297087879950305835862932240465920 82307974751058430374152598902622432448383252899882194322719792692201745 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert88.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert89 : PLift (regionCheck [(82958846796427747559806968361995877518330842976812794754616663205, 727797, 165841581706037049949855403735958008598402611769679056702296555520, 524288, 3, [], [(524287, 262144), (528127, 524288), (131071, 65536), (52321, 32768), (16381, 8192), (1213, 1024), (61, 32), (47, 32)]), (82307974751058430374152598902622432448383252899882194322719792692201745, 1577715, 164540609402933851059021626557653660221297087879950305835862932240465920, 1048576, 3, [], [(1048573, 524288), (499711, 262144), (131071, 65536), (52321, 32768), (16381, 8192), (2063, 2048), (1213, 1024), (47, 32)])] 1000 15769 8192 2 [] [(8191, 4096), (2063, 2048), (1213, 1024), (127, 64), (103, 64), (61, 32), (47, 32)] 203775606584586544446274119432929280 101947797150567244226946139363514695 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d89 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 15769 8192 2 [] [(8191, 4096), (2063, 2048), (1213, 1024), (127, 64), (103, 64), (61, 32), (47, 32)] 203775606584586544446274119432929280 101947797150567244226946139363514695 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert89.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d87 C
  · exact d88 C

set_option maxHeartbeats 0 in
private def cert90 : PLift (regionCheck [] 1000 766442 524288 3 [] [(524287, 262144), (131071, 65536), (79087, 65536), (1951, 1024), (1213, 1024), (127, 64), (43, 32), (47, 32)] 632122531137517456084761472915843391615812019159040 316206196314928262992321809287560175430745917740905 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d90 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 766442 524288 3 [] [(524287, 262144), (131071, 65536), (79087, 65536), (1951, 1024), (1213, 1024), (127, 64), (43, 32), (47, 32)] 632122531137517456084761472915843391615812019159040 316206196314928262992321809287560175430745917740905 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert90.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert91 : PLift (regionCheck [] 1000 512574 262144 3 [] [(49141, 32768), (1951, 1024), (1213, 1024), (127, 64), (103, 64), (43, 32), (47, 32)] 174532742345326744018471744793981492102430720 87306443820826047985562116969094802596186545 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d91 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 512574 262144 3 [] [(49141, 32768), (1951, 1024), (1213, 1024), (127, 64), (103, 64), (43, 32), (47, 32)] 174532742345326744018471744793981492102430720 87306443820826047985562116969094802596186545 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert91.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert92 : PLift (regionCheck [] 1000 179365 131072 3 [] [(131071, 65536), (24571, 16384), (1951, 1024), (1213, 1024), (127, 64), (103, 64), (43, 32), (47, 32)] 465515355595756521753065168972299502113259520 232867521988553162034057349937042894346569395 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d92 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 179365 131072 3 [] [(131071, 65536), (24571, 16384), (1951, 1024), (1213, 1024), (127, 64), (103, 64), (43, 32), (47, 32)] 465515355595756521753065168972299502113259520 232867521988553162034057349937042894346569395 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert92.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert93 : PLift (regionCheck [] 1000 1541679 1048576 3 [] [(524287, 262144), (9887, 8192), (8191, 4096), (1951, 1024), (1213, 1024), (127, 64), (43, 32), (47, 32)] 999080978052165714275176817146475115718901760 499769226773232690385810313566828532060940535 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d93 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1541679 1048576 3 [] [(524287, 262144), (9887, 8192), (8191, 4096), (1951, 1024), (1213, 1024), (127, 64), (43, 32), (47, 32)] 999080978052165714275176817146475115718901760 499769226773232690385810313566828532060940535 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert93.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert94 : PLift (regionCheck [] 1000 21512034 16777216 4 [] [(16907767, 16777216), (1048573, 524288), (770047, 524288), (131071, 65536), (16381, 8192), (1951, 1024), (1213, 1024), (127, 64), (103, 64)] 206727578127164353055448076292849312445712918099868967861217569005293261176176640 103411056691496111956983267124458324549789464846540703277465904275923489216253255 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d94 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 21512034 16777216 4 [] [(16907767, 16777216), (1048573, 524288), (770047, 524288), (131071, 65536), (16381, 8192), (1951, 1024), (1213, 1024), (127, 64), (103, 64)] 206727578127164353055448076292849312445712918099868967861217569005293261176176640 103411056691496111956983267124458324549789464846540703277465904275923489216253255 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert94.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert95 : PLift (regionCheck [(103411056691496111956983267124458324549789464846540703277465904275923489216253255, 21512034, 206727578127164353055448076292849312445712918099868967861217569005293261176176640, 16777216, 4, [], [(16907767, 16777216), (1048573, 524288), (770047, 524288), (131071, 65536), (16381, 8192), (1951, 1024), (1213, 1024), (127, 64), (103, 64)])] 1000 211040 131072 3 [] [(131071, 65536), (33023, 32768), (16381, 8192), (1951, 1024), (1213, 1024), (127, 64), (103, 64), (47, 32)] 13665604214473298746485547662043162715833069731840 6835958779694498515704147935186984760703336761595 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d95 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 211040 131072 3 [] [(131071, 65536), (33023, 32768), (16381, 8192), (1951, 1024), (1213, 1024), (127, 64), (103, 64), (47, 32)] 13665604214473298746485547662043162715833069731840 6835958779694498515704147935186984760703336761595 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert95.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d94 C

set_option maxHeartbeats 0 in
private def cert96 : PLift (regionCheck [] 1000 451955 262144 3 [] [(26161, 16384), (16381, 8192), (1951, 1024), (1213, 1024), (43, 32), (47, 32)] 82596221048483192875762987953372062401167360 41317176813699713909323401357770084319823115 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d96 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 451955 262144 3 [] [(26161, 16384), (16381, 8192), (1951, 1024), (1213, 1024), (43, 32), (47, 32)] 82596221048483192875762987953372062401167360 41317176813699713909323401357770084319823115 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert96.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert97 : PLift (regionCheck [] 1000 93785 65536 3 [] [(16381, 8192), (1951, 1024), (1213, 1024), (127, 64), (103, 64), (43, 32), (47, 32)] 3157106530406054310670552249574652641280 1579342410981985165296563638919387038715 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d97 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 93785 65536 3 [] [(16381, 8192), (1951, 1024), (1213, 1024), (127, 64), (103, 64), (43, 32), (47, 32)] 3157106530406054310670552249574652641280 1579342410981985165296563638919387038715 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert97.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert98 : PLift (regionCheck [(6835958779694498515704147935186984760703336761595, 211040, 13665604214473298746485547662043162715833069731840, 131072, 3, [], [(131071, 65536), (33023, 32768), (16381, 8192), (1951, 1024), (1213, 1024), (127, 64), (103, 64), (47, 32)]), (41317176813699713909323401357770084319823115, 451955, 82596221048483192875762987953372062401167360, 262144, 3, [], [(26161, 16384), (16381, 8192), (1951, 1024), (1213, 1024), (43, 32), (47, 32)]), (1579342410981985165296563638919387038715, 93785, 3157106530406054310670552249574652641280, 65536, 3, [], [(16381, 8192), (1951, 1024), (1213, 1024), (127, 64), (103, 64), (43, 32), (47, 32)])] 1000 23447 16384 2 [] [(16381, 8192), (1951, 1024), (1213, 1024), (127, 64), (103, 64), (43, 32), (47, 32)] 3157106530406054310670552249574652641280 1579342410981985165296563638919387038715 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d98 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 23447 16384 2 [] [(16381, 8192), (1951, 1024), (1213, 1024), (127, 64), (103, 64), (43, 32), (47, 32)] 3157106530406054310670552249574652641280 1579342410981985165296563638919387038715 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert98.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d95 C
  · exact d96 C
  · exact d97 C

set_option maxHeartbeats 0 in
private def cert99 : PLift (regionCheck [] 1000 209241 131072 3 [] [(131071, 65536), (48767, 32768), (15607, 8192), (8191, 4096), (1213, 1024), (103, 64), (43, 32), (47, 32)] 19227129126122832169783338735697255514367558942720 9618070823775749825891275330900922022724322127985 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d99 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 209241 131072 3 [] [(131071, 65536), (48767, 32768), (15607, 8192), (8191, 4096), (1213, 1024), (103, 64), (43, 32), (47, 32)] 19227129126122832169783338735697255514367558942720 9618070823775749825891275330900922022724322127985 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert99.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert100 : PLift (regionCheck [] 1000 345549 262144 3 [] [(262111, 131072), (131071, 65536), (39551, 32768), (15607, 8192), (1213, 1024), (127, 64), (43, 32), (47, 32)] 4087284336686218125399085037143158589372729840852008960 2044582535260079658108018789092278045727025601893670255 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d100 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 345549 262144 3 [] [(262111, 131072), (131071, 65536), (39551, 32768), (15607, 8192), (1213, 1024), (127, 64), (43, 32), (47, 32)] 4087284336686218125399085037143158589372729840852008960 2044582535260079658108018789092278045727025601893670255 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert100.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert101 : PLift (regionCheck [] 1000 298101 262144 3 [] [(131071, 65536), (39551, 32768), (15607, 8192), (8191, 4096), (1213, 1024), (127, 64), (43, 32), (47, 32)] 15593655905438202468406959762022183606140618670080 7800445365742298713552726856531309428932878062705 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d101 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 298101 262144 3 [] [(131071, 65536), (39551, 32768), (15607, 8192), (8191, 4096), (1213, 1024), (127, 64), (43, 32), (47, 32)] 15593655905438202468406959762022183606140618670080 7800445365742298713552726856531309428932878062705 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert101.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert102 : PLift (regionCheck [] 1000 841404867 536870912 4 [] [(67631071, 67108864), (33554167, 16777216), (1048447, 524288), (15607, 8192), (1213, 1024), (127, 64), (103, 64), (47, 32)] 274600867270200459636477697843980715006763272368956000479152558689980673978133381120 137363214060647969909783994244876816850587500224112491533405815824194965919689856135 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d102 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 841404867 536870912 4 [] [(67631071, 67108864), (33554167, 16777216), (1048447, 524288), (15607, 8192), (1213, 1024), (127, 64), (103, 64), (47, 32)] 274600867270200459636477697843980715006763272368956000479152558689980673978133381120 137363214060647969909783994244876816850587500224112491533405815824194965919689856135 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert102.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert103 : PLift (regionCheck [(137363214060647969909783994244876816850587500224112491533405815824194965919689856135, 841404867, 274600867270200459636477697843980715006763272368956000479152558689980673978133381120, 536870912, 4, [], [(67631071, 67108864), (33554167, 16777216), (1048447, 524288), (15607, 8192), (1213, 1024), (127, 64), (103, 64), (47, 32)])] 1000 107060 65536 3 [] [(33023, 32768), (15607, 8192), (8191, 4096), (1213, 1024), (127, 64), (103, 64), (47, 32)] 99334302577615786971527287717201291436359680 49690325596828722669237194755917280265382415 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d103 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 107060 65536 3 [] [(33023, 32768), (15607, 8192), (8191, 4096), (1213, 1024), (127, 64), (103, 64), (47, 32)] 99334302577615786971527287717201291436359680 49690325596828722669237194755917280265382415 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert103.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d102 C

set_option maxHeartbeats 0 in
private def cert104 : PLift (regionCheck [] 1000 201897 131072 3 [] [(131071, 65536), (15607, 8192), (8191, 4096), (1213, 1024), (127, 64), (103, 64), (43, 32), (47, 32)] 394257076897203743638930010164395823375319040 197224984595643566877012638277952755402717455 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d104 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 201897 131072 3 [] [(131071, 65536), (15607, 8192), (8191, 4096), (1213, 1024), (127, 64), (103, 64), (43, 32), (47, 32)] 394257076897203743638930010164395823375319040 197224984595643566877012638277952755402717455 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert104.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert105 : PLift (regionCheck [] 1000 201897 131072 3 [] [(15607, 8192), (8191, 4096), (1213, 1024), (127, 64), (103, 64), (43, 32), (47, 32)] 3007942786386136960135879594149748408320 1504718698992481684560372914511621605105 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d105 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 201897 131072 3 [] [(15607, 8192), (8191, 4096), (1213, 1024), (127, 64), (103, 64), (43, 32), (47, 32)] 3007942786386136960135879594149748408320 1504718698992481684560372914511621605105 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert105.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert106 : PLift (regionCheck [(197224984595643566877012638277952755402717455, 201897, 394257076897203743638930010164395823375319040, 131072, 3, [], [(131071, 65536), (15607, 8192), (8191, 4096), (1213, 1024), (127, 64), (103, 64), (43, 32), (47, 32)]), (1504718698992481684560372914511621605105, 201897, 3007942786386136960135879594149748408320, 131072, 3, [], [(15607, 8192), (8191, 4096), (1213, 1024), (127, 64), (103, 64), (43, 32), (47, 32)])] 1000 50475 32768 3 [] [(15607, 8192), (8191, 4096), (1213, 1024), (127, 64), (103, 64), (43, 32), (47, 32)] 3007942786386136960135879594149748408320 1504718698992481684560372914511621605105 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d106 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 50475 32768 3 [] [(15607, 8192), (8191, 4096), (1213, 1024), (127, 64), (103, 64), (43, 32), (47, 32)] 3007942786386136960135879594149748408320 1504718698992481684560372914511621605105 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert106.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d104 C
  · exact d105 C

set_option maxHeartbeats 0 in
private def cert107 : PLift (regionCheck [(9618070823775749825891275330900922022724322127985, 209241, 19227129126122832169783338735697255514367558942720, 131072, 3, [], [(131071, 65536), (48767, 32768), (15607, 8192), (8191, 4096), (1213, 1024), (103, 64), (43, 32), (47, 32)]), (2044582535260079658108018789092278045727025601893670255, 345549, 4087284336686218125399085037143158589372729840852008960, 262144, 3, [], [(262111, 131072), (131071, 65536), (39551, 32768), (15607, 8192), (1213, 1024), (127, 64), (43, 32), (47, 32)]), (7800445365742298713552726856531309428932878062705, 298101, 15593655905438202468406959762022183606140618670080, 262144, 3, [], [(131071, 65536), (39551, 32768), (15607, 8192), (8191, 4096), (1213, 1024), (127, 64), (43, 32), (47, 32)]), (49690325596828722669237194755917280265382415, 107060, 99334302577615786971527287717201291436359680, 65536, 3, [], [(33023, 32768), (15607, 8192), (8191, 4096), (1213, 1024), (127, 64), (103, 64), (47, 32)]), (1504718698992481684560372914511621605105, 50475, 3007942786386136960135879594149748408320, 32768, 3, [], [(15607, 8192), (8191, 4096), (1213, 1024), (127, 64), (103, 64), (43, 32), (47, 32)])] 1000 25238 16384 2 [] [(15607, 8192), (8191, 4096), (1213, 1024), (127, 64), (103, 64), (43, 32), (47, 32)] 3007942786386136960135879594149748408320 1504718698992481684560372914511621605105 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d107 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 25238 16384 2 [] [(15607, 8192), (8191, 4096), (1213, 1024), (127, 64), (103, 64), (43, 32), (47, 32)] 3007942786386136960135879594149748408320 1504718698992481684560372914511621605105 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert107.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d99 C
  · exact d100 C
  · exact d101 C
  · exact d103 C
  · exact d106 C

set_option maxHeartbeats 0 in
private def cert108 : PLift (regionCheck [] 1000 78735 65536 3 [] [(66047, 65536), (13183, 8192), (8191, 4096), (1951, 1024), (1213, 1024), (127, 64), (47, 32)] 167814383032199709819658606005071992093409280 83946624040020178111306172636038125083917015 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d108 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 78735 65536 3 [] [(66047, 65536), (13183, 8192), (8191, 4096), (1951, 1024), (1213, 1024), (127, 64), (47, 32)] 167814383032199709819658606005071992093409280 83946624040020178111306172636038125083917015 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert108.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert109 : PLift (regionCheck [] 1000 287337 262144 3 [] [(249727, 131072), (262111, 131072), (131071, 65536), (116447, 65536), (13183, 8192), (127, 64), (43, 32), (47, 32)] 2538432461004995884087854156827981500881470104040185276661760 1269801407723970085523160694822292380706595999159255230147305 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d109 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 287337 262144 3 [] [(249727, 131072), (262111, 131072), (131071, 65536), (116447, 65536), (13183, 8192), (127, 64), (43, 32), (47, 32)] 2538432461004995884087854156827981500881470104040185276661760 1269801407723970085523160694822292380706595999159255230147305 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert109.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert110 : PLift (regionCheck [(1269801407723970085523160694822292380706595999159255230147305, 287337, 2538432461004995884087854156827981500881470104040185276661760, 262144, 3, [], [(249727, 131072), (262111, 131072), (131071, 65536), (116447, 65536), (13183, 8192), (127, 64), (43, 32), (47, 32)])] 1000 143669 131072 3 [] [(131071, 65536), (116447, 65536), (13183, 8192), (8191, 4096), (1951, 1024), (127, 64), (43, 32), (47, 32)] 38780327244072864365305263334357578091744890716160 19399255227120972223664811287266873487151707381065 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d110 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 143669 131072 3 [] [(131071, 65536), (116447, 65536), (13183, 8192), (8191, 4096), (1951, 1024), (127, 64), (43, 32), (47, 32)] 38780327244072864365305263334357578091744890716160 19399255227120972223664811287266873487151707381065 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert110.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d109 C

set_option maxHeartbeats 0 in
private def cert111 : PLift (regionCheck [] 1000 287337 262144 3 [] [(249727, 131072), (262111, 131072), (144383, 131072), (131071, 65536), (13183, 8192), (1213, 1024), (127, 64), (43, 32)] 3147405128896548895027314634682014985429291868488407795630080 1574430742324061357167557005337424242819140468596105935699145 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d111 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 287337 262144 3 [] [(249727, 131072), (262111, 131072), (144383, 131072), (131071, 65536), (13183, 8192), (1213, 1024), (127, 64), (43, 32)] 3147405128896548895027314634682014985429291868488407795630080 1574430742324061357167557005337424242819140468596105935699145 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert111.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert112 : PLift (regionCheck [] 1000 287337 262144 3 [] [(249727, 131072), (262111, 131072), (131071, 65536), (13183, 8192), (1213, 1024), (127, 64), (43, 32), (47, 32)] 21798849795659830002128453531430179143321225817877381120 10904543764321709322895056934247274560156946930013269815 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d112 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 287337 262144 3 [] [(249727, 131072), (262111, 131072), (131071, 65536), (13183, 8192), (1213, 1024), (127, 64), (43, 32), (47, 32)] 21798849795659830002128453531430179143321225817877381120 10904543764321709322895056934247274560156946930013269815 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert112.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert113 : PLift (regionCheck [(1574430742324061357167557005337424242819140468596105935699145, 287337, 3147405128896548895027314634682014985429291868488407795630080, 262144, 3, [], [(249727, 131072), (262111, 131072), (144383, 131072), (131071, 65536), (13183, 8192), (1213, 1024), (127, 64), (43, 32)]), (10904543764321709322895056934247274560156946930013269815, 287337, 21798849795659830002128453531430179143321225817877381120, 262144, 3, [], [(249727, 131072), (262111, 131072), (131071, 65536), (13183, 8192), (1213, 1024), (127, 64), (43, 32), (47, 32)])] 1000 143669 131072 3 [] [(131071, 65536), (13183, 8192), (8191, 4096), (1951, 1024), (1213, 1024), (127, 64), (43, 32), (47, 32)] 333026992684055238091725605715491705239633920 166593001340704116238845236779538103061063895 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d113 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 143669 131072 3 [] [(131071, 65536), (13183, 8192), (8191, 4096), (1951, 1024), (1213, 1024), (127, 64), (43, 32), (47, 32)] 333026992684055238091725605715491705239633920 166593001340704116238845236779538103061063895 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert113.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d111 C
  · exact d112 C

set_option maxHeartbeats 0 in
private def cert114 : PLift (regionCheck [] 1000 143669 131072 3 [] [(13183, 8192), (8191, 4096), (1951, 1024), (1213, 1024), (127, 64), (43, 32), (47, 32)] 2540794316742364792569928022121366159360 1271013430436207217758659327994278696745 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d114 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 143669 131072 3 [] [(13183, 8192), (8191, 4096), (1951, 1024), (1213, 1024), (127, 64), (43, 32), (47, 32)] 2540794316742364792569928022121366159360 1271013430436207217758659327994278696745 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert114.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert115 : PLift (regionCheck [(83946624040020178111306172636038125083917015, 78735, 167814383032199709819658606005071992093409280, 65536, 3, [], [(66047, 65536), (13183, 8192), (8191, 4096), (1951, 1024), (1213, 1024), (127, 64), (47, 32)]), (19399255227120972223664811287266873487151707381065, 143669, 38780327244072864365305263334357578091744890716160, 131072, 3, [], [(131071, 65536), (116447, 65536), (13183, 8192), (8191, 4096), (1951, 1024), (127, 64), (43, 32), (47, 32)]), (166593001340704116238845236779538103061063895, 143669, 333026992684055238091725605715491705239633920, 131072, 3, [], [(131071, 65536), (13183, 8192), (8191, 4096), (1951, 1024), (1213, 1024), (127, 64), (43, 32), (47, 32)]), (1271013430436207217758659327994278696745, 143669, 2540794316742364792569928022121366159360, 131072, 3, [], [(13183, 8192), (8191, 4096), (1951, 1024), (1213, 1024), (127, 64), (43, 32), (47, 32)])] 1000 35918 32768 3 [] [(13183, 8192), (8191, 4096), (1951, 1024), (1213, 1024), (127, 64), (43, 32), (47, 32)] 2540794316742364792569928022121366159360 1271013430436207217758659327994278696745 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d115 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 35918 32768 3 [] [(13183, 8192), (8191, 4096), (1951, 1024), (1213, 1024), (127, 64), (43, 32), (47, 32)] 2540794316742364792569928022121366159360 1271013430436207217758659327994278696745 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert115.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d108 C
  · exact d110 C
  · exact d113 C
  · exact d114 C

set_option maxHeartbeats 0 in
private def cert116 : PLift (regionCheck [] 1000 2916064 2097152 3 [] [(2113471, 2097152), (524287, 262144), (524221, 262144), (131071, 65536), (52321, 32768), (1951, 1024), (1213, 1024), (47, 32)] 173854428638903123888018108852826425743397894880138188774712523430516458782720 86966991383065828063885683454802667588014290378567286015172327438273358843765 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d116 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 2916064 2097152 3 [] [(2113471, 2097152), (524287, 262144), (524221, 262144), (131071, 65536), (52321, 32768), (1951, 1024), (1213, 1024), (47, 32)] 173854428638903123888018108852826425743397894880138188774712523430516458782720 86966991383065828063885683454802667588014290378567286015172327438273358843765 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert116.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert117 : PLift (regionCheck [(86966991383065828063885683454802667588014290378567286015172327438273358843765, 2916064, 173854428638903123888018108852826425743397894880138188774712523430516458782720, 2097152, 3, [], [(2113471, 2097152), (524287, 262144), (524221, 262144), (131071, 65536), (52321, 32768), (1951, 1024), (1213, 1024), (47, 32)])] 1000 154289 131072 3 [] [(131071, 65536), (52321, 32768), (33023, 32768), (8191, 4096), (1951, 1024), (1213, 1024), (47, 32)] 1141871397810550434388367926365662054225451790557511680 571201582211805629131026192517105048913971527672545095 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d117 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 154289 131072 3 [] [(131071, 65536), (52321, 32768), (33023, 32768), (8191, 4096), (1951, 1024), (1213, 1024), (47, 32)] 1141871397810550434388367926365662054225451790557511680 571201582211805629131026192517105048913971527672545095 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert117.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d116 C

set_option maxHeartbeats 0 in
private def cert118 : PLift (regionCheck [(499769226773232690385810313566828532060940535, 1541679, 999080978052165714275176817146475115718901760, 1048576, 3, [], [(524287, 262144), (9887, 8192), (8191, 4096), (1951, 1024), (1213, 1024), (127, 64), (43, 32), (47, 32)]), (1579342410981985165296563638919387038715, 23447, 3157106530406054310670552249574652641280, 16384, 2, [], [(16381, 8192), (1951, 1024), (1213, 1024), (127, 64), (103, 64), (43, 32), (47, 32)]), (1504718698992481684560372914511621605105, 25238, 3007942786386136960135879594149748408320, 16384, 2, [], [(15607, 8192), (8191, 4096), (1213, 1024), (127, 64), (103, 64), (43, 32), (47, 32)]), (1271013430436207217758659327994278696745, 35918, 2540794316742364792569928022121366159360, 32768, 3, [], [(13183, 8192), (8191, 4096), (1951, 1024), (1213, 1024), (127, 64), (43, 32), (47, 32)]), (571201582211805629131026192517105048913971527672545095, 154289, 1141871397810550434388367926365662054225451790557511680, 131072, 3, [], [(131071, 65536), (52321, 32768), (33023, 32768), (8191, 4096), (1951, 1024), (1213, 1024), (47, 32)])] 1000 9644 8192 2 [] [(8191, 4096), (1951, 1024), (1213, 1024), (127, 64), (103, 64), (43, 32), (47, 32)] 192718015529608980018956919153623040 96413064585921809736680522490653015 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d118 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 9644 8192 2 [] [(8191, 4096), (1951, 1024), (1213, 1024), (127, 64), (103, 64), (43, 32), (47, 32)] 192718015529608980018956919153623040 96413064585921809736680522490653015 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert118.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d93 C
  · exact d98 C
  · exact d107 C
  · exact d115 C
  · exact d117 C

set_option maxHeartbeats 0 in
private def cert119 : PLift (regionCheck [(316206196314928262992321809287560175430745917740905, 766442, 632122531137517456084761472915843391615812019159040, 524288, 3, [], [(524287, 262144), (131071, 65536), (79087, 65536), (1951, 1024), (1213, 1024), (127, 64), (43, 32), (47, 32)]), (87306443820826047985562116969094802596186545, 512574, 174532742345326744018471744793981492102430720, 262144, 3, [], [(49141, 32768), (1951, 1024), (1213, 1024), (127, 64), (103, 64), (43, 32), (47, 32)]), (232867521988553162034057349937042894346569395, 179365, 465515355595756521753065168972299502113259520, 131072, 3, [], [(131071, 65536), (24571, 16384), (1951, 1024), (1213, 1024), (127, 64), (103, 64), (43, 32), (47, 32)]), (96413064585921809736680522490653015, 9644, 192718015529608980018956919153623040, 8192, 2, [], [(8191, 4096), (1951, 1024), (1213, 1024), (127, 64), (103, 64), (43, 32), (47, 32)])] 1000 4429 4096 2 [] [(1951, 1024), (1213, 1024), (127, 64), (103, 64), (43, 32), (47, 32)] 23525148380079221193720327045120 11770609765098499540554330666665 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d119 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 4429 4096 2 [] [(1951, 1024), (1213, 1024), (127, 64), (103, 64), (43, 32), (47, 32)] 23525148380079221193720327045120 11770609765098499540554330666665 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert119.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d90 C
  · exact d91 C
  · exact d92 C
  · exact d118 C

set_option maxHeartbeats 0 in
private def cert120 : PLift (regionCheck [] 1000 10833 8192 2 [] [(8191, 4096), (5503, 4096), (2927, 2048), (1213, 1024), (127, 64), (103, 64), (47, 32)] 1591079936212451739036508324532311818240 795977613201738202694643353656467445465 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d120 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 10833 8192 2 [] [(8191, 4096), (5503, 4096), (2927, 2048), (1213, 1024), (127, 64), (103, 64), (47, 32)] 1591079936212451739036508324532311818240 795977613201738202694643353656467445465 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert120.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert121 : PLift (regionCheck [(795977613201738202694643353656467445465, 10833, 1591079936212451739036508324532311818240, 8192, 2, [], [(8191, 4096), (5503, 4096), (2927, 2048), (1213, 1024), (127, 64), (103, 64), (47, 32)])] 1000 2709 2048 2 [] [(1213, 1024), (127, 64), (103, 64), (61, 32), (43, 32), (47, 32)] 12051817817663535447602626560 6033116230188877263226207415 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d121 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 2709 2048 2 [] [(1213, 1024), (127, 64), (103, 64), (61, 32), (43, 32), (47, 32)] 12051817817663535447602626560 6033116230188877263226207415 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert121.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d120 C

set_option maxHeartbeats 0 in
private def cert122 : PLift (regionCheck [] 1000 171509 131072 3 [] [(131071, 65536), (8191, 4096), (4937, 4096), (607, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 43372258595550437795417370712564322795520 21696385691615213778371296704101794277005 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d122 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 171509 131072 3 [] [(131071, 65536), (8191, 4096), (4937, 4096), (607, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 43372258595550437795417370712564322795520 21696385691615213778371296704101794277005 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert122.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert123 : PLift (regionCheck [] 1000 1683199 1048576 3 [] [(1048573, 524288), (6143, 4096), (5503, 4096), (823, 512), (607, 512), (127, 64), (61, 32), (47, 32)] 152075662731395600852946187923979676700660203520 76072644659433991966763596437927878279036650735 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d123 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1683199 1048576 3 [] [(1048573, 524288), (6143, 4096), (5503, 4096), (823, 512), (607, 512), (127, 64), (61, 32), (47, 32)] 152075662731395600852946187923979676700660203520 76072644659433991966763596437927878279036650735 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert123.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert124 : PLift (regionCheck [(76072644659433991966763596437927878279036650735, 1683199, 152075662731395600852946187923979676700660203520, 1048576, 3, [], [(1048573, 524288), (6143, 4096), (5503, 4096), (823, 512), (607, 512), (127, 64), (61, 32), (47, 32)])] 1000 646085 524288 3 [] [(524287, 262144), (6143, 4096), (5503, 4096), (823, 512), (607, 512), (127, 64), (61, 32), (47, 32)] 145030930321937794426474610207748501012480 72548734956396924169097999317098455023195 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d124 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 646085 524288 3 [] [(524287, 262144), (6143, 4096), (5503, 4096), (823, 512), (607, 512), (127, 64), (61, 32), (47, 32)] 145030930321937794426474610207748501012480 72548734956396924169097999317098455023195 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert124.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d123 C

set_option maxHeartbeats 0 in
private def cert125 : PLift (regionCheck [] 1000 424697 262144 3 [] [(262111, 131072), (131071, 65536), (39503, 32768), (5503, 4096), (607, 512), (127, 64), (61, 32), (47, 32)] 500572924042104220786273104389223803282341421383680 250402755874975330713871612638997987280113633634635 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d125 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 424697 262144 3 [] [(262111, 131072), (131071, 65536), (39503, 32768), (5503, 4096), (607, 512), (127, 64), (61, 32), (47, 32)] 500572924042104220786273104389223803282341421383680 250402755874975330713871612638997987280113633634635 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert125.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert126 : PLift (regionCheck [] 1000 134142 131072 3 [] [(131071, 65536), (34403, 32768), (8191, 4096), (5503, 4096), (823, 512), (607, 512), (127, 64)] 1663214708931982626482810829862459809611120640 831993807066711770811027827825240186125268785 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d126 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 134142 131072 3 [] [(131071, 65536), (34403, 32768), (8191, 4096), (5503, 4096), (823, 512), (607, 512), (127, 64)] 1663214708931982626482810829862459809611120640 831993807066711770811027827825240186125268785 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert126.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert127 : PLift (regionCheck [] 1000 176400 131072 3 [] [(154723, 131072), (31231, 16384), (8191, 4096), (5503, 4096), (607, 512), (127, 64)] 1782325137306017840618949626271880759518167040 891575104662546947297616045613451387436756785 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d127 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 176400 131072 3 [] [(154723, 131072), (31231, 16384), (8191, 4096), (5503, 4096), (607, 512), (127, 64)] 1782325137306017840618949626271880759518167040 891575104662546947297616045613451387436756785 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert127.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert128 : PLift (regionCheck [] 1000 888361 524288 3 [] [(524287, 262144), (749543, 524288), (131071, 65536), (8191, 4096), (5503, 4096), (823, 512), (607, 512), (127, 64), (47, 32)] 593343547356891817013513317482835224258430018595208560640 296807800388559126379539242338289812760389397046007529245 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d128 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 888361 524288 3 [] [(524287, 262144), (749543, 524288), (131071, 65536), (8191, 4096), (5503, 4096), (823, 512), (607, 512), (127, 64), (47, 32)] 593343547356891817013513317482835224258430018595208560640 296807800388559126379539242338289812760389397046007529245 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert128.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert129 : PLift (regionCheck [] 1000 888361 524288 3 [] [(524287, 262144), (786431, 524288), (131071, 65536), (31231, 16384), (8191, 4096), (5503, 4096), (823, 512), (607, 512), (127, 64), (47, 32)] 622544310454056260122916473608835600156902912149076049920 311414895833027514522565651191917736192541046888956000165 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d129 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 888361 524288 3 [] [(524287, 262144), (786431, 524288), (131071, 65536), (31231, 16384), (8191, 4096), (5503, 4096), (823, 512), (607, 512), (127, 64), (47, 32)] 622544310454056260122916473608835600156902912149076049920 311414895833027514522565651191917736192541046888956000165 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert129.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert130 : PLift (regionCheck [] 1000 994587173 536870912 4 [] [(9943873, 8388608), (4194271, 2097152), (1048573, 524288), (770047, 524288), (31231, 16384), (5503, 4096), (823, 512), (127, 64)] 26658651526333963600867965440857985240919408482585754985651284604534243983360 13335420615959077607969305410847462107203661547307184504285837611604280503695 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d130 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 994587173 536870912 4 [] [(9943873, 8388608), (4194271, 2097152), (1048573, 524288), (770047, 524288), (31231, 16384), (5503, 4096), (823, 512), (127, 64)] 26658651526333963600867965440857985240919408482585754985651284604534243983360 13335420615959077607969305410847462107203661547307184504285837611604280503695 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert130.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert131 : PLift (regionCheck [] 1000 650634610 536870912 4 [] [(73924511, 67108864), (33554167, 16777216), (16777183, 8388608), (1048447, 524288), (31231, 16384), (5503, 4096), (823, 512), (607, 512), (127, 64)] 111553803960572670371559986757239282044634711285492940631486871878238614281826985568444088320 55802405907835850530224817475525104094477918605688448572641615308283892647320831993070674835 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d131 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 650634610 536870912 4 [] [(73924511, 67108864), (33554167, 16777216), (16777183, 8388608), (1048447, 524288), (31231, 16384), (5503, 4096), (823, 512), (607, 512), (127, 64)] 111553803960572670371559986757239282044634711285492940631486871878238614281826985568444088320 55802405907835850530224817475525104094477918605688448572641615308283892647320831993070674835 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert131.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert132 : PLift (regionCheck [(55802405907835850530224817475525104094477918605688448572641615308283892647320831993070674835, 650634610, 111553803960572670371559986757239282044634711285492940631486871878238614281826985568444088320, 536870912, 4, [], [(73924511, 67108864), (33554167, 16777216), (16777183, 8388608), (1048447, 524288), (31231, 16384), (5503, 4096), (823, 512), (607, 512), (127, 64)])] 1000 66382224 33554432 4 [] [(33554167, 16777216), (16777183, 8388608), (1048447, 524288), (770047, 524288), (31231, 16384), (5503, 4096), (823, 512), (607, 512), (127, 64)] 1509023204110872864085460405301549803191595113749184311578368916094280260948181647360 754856611873101879973542435411241395894765115263169594353375097851968106320254617485 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d132 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 66382224 33554432 4 [] [(33554167, 16777216), (16777183, 8388608), (1048447, 524288), (770047, 524288), (31231, 16384), (5503, 4096), (823, 512), (607, 512), (127, 64)] 1509023204110872864085460405301549803191595113749184311578368916094280260948181647360 754856611873101879973542435411241395894765115263169594353375097851968106320254617485 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert132.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d131 C

set_option maxHeartbeats 0 in
private def cert133 : PLift (regionCheck [(754856611873101879973542435411241395894765115263169594353375097851968106320254617485, 66382224, 1509023204110872864085460405301549803191595113749184311578368916094280260948181647360, 33554432, 4, [], [(33554167, 16777216), (16777183, 8388608), (1048447, 524288), (770047, 524288), (31231, 16384), (5503, 4096), (823, 512), (607, 512), (127, 64)])] 1000 2916370 2097152 3 [] [(1048447, 524288), (524287, 262144), (770047, 524288), (131071, 65536), (31231, 16384), (5503, 4096), (823, 512), (607, 512), (127, 64)] 639107309348456578275573374028023207577610699761106267920138240 319699879365184423069135723102993851405357435517344891243689435 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d133 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 2916370 2097152 3 [] [(1048447, 524288), (524287, 262144), (770047, 524288), (131071, 65536), (31231, 16384), (5503, 4096), (823, 512), (607, 512), (127, 64)] 639107309348456578275573374028023207577610699761106267920138240 319699879365184423069135723102993851405357435517344891243689435 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert133.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d132 C

set_option maxHeartbeats 0 in
private def cert134 : PLift (regionCheck [(13335420615959077607969305410847462107203661547307184504285837611604280503695, 994587173, 26658651526333963600867965440857985240919408482585754985651284604534243983360, 536870912, 4, [], [(9943873, 8388608), (4194271, 2097152), (1048573, 524288), (770047, 524288), (31231, 16384), (5503, 4096), (823, 512), (127, 64)]), (319699879365184423069135723102993851405357435517344891243689435, 2916370, 639107309348456578275573374028023207577610699761106267920138240, 2097152, 3, [], [(1048447, 524288), (524287, 262144), (770047, 524288), (131071, 65536), (31231, 16384), (5503, 4096), (823, 512), (607, 512), (127, 64)])] 1000 888361 524288 3 [] [(524287, 262144), (770047, 524288), (131071, 65536), (31231, 16384), (8191, 4096), (5503, 4096), (823, 512), (607, 512), (127, 64)] 609574637319596754703689047075318191820300768145970298880 304927077253484842885845181590479872998213009830105757605 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d134 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 888361 524288 3 [] [(524287, 262144), (770047, 524288), (131071, 65536), (31231, 16384), (8191, 4096), (5503, 4096), (823, 512), (607, 512), (127, 64)] 609574637319596754703689047075318191820300768145970298880 304927077253484842885845181590479872998213009830105757605 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert134.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d130 C
  · exact d133 C

set_option maxHeartbeats 0 in
private def cert135 : PLift (regionCheck [] 1000 201560004 134217728 4 [] [(33554167, 16777216), (16777183, 8388608), (1685503, 1048576), (1397761, 1048576), (1048447, 524288), (31231, 16384), (607, 512), (47, 32)] 4616800811626327670621284403430561958763702590434224730574182362911881596550907507884687360 2309455927287446986681565712749847146968659992589376352210609956495337237007287283596129165 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d135 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 201560004 134217728 4 [] [(33554167, 16777216), (16777183, 8388608), (1685503, 1048576), (1397761, 1048576), (1048447, 524288), (31231, 16384), (607, 512), (47, 32)] 4616800811626327670621284403430561958763702590434224730574182362911881596550907507884687360 2309455927287446986681565712749847146968659992589376352210609956495337237007287283596129165 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert135.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert136 : PLift (regionCheck [] 1000 1776721 1048576 3 [] [(1397761, 1048576), (1048447, 524288), (524287, 262144), (131071, 65536), (31231, 16384), (823, 512), (607, 512), (47, 32)] 1160083411591897341157462898972736471843438703716500035401154560 580307465753855991093450422454945982172781420388832775830138405 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d136 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1776721 1048576 3 [] [(1397761, 1048576), (1048447, 524288), (524287, 262144), (131071, 65536), (31231, 16384), (823, 512), (607, 512), (47, 32)] 1160083411591897341157462898972736471843438703716500035401154560 580307465753855991093450422454945982172781420388832775830138405 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert136.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert137 : PLift (regionCheck [(2309455927287446986681565712749847146968659992589376352210609956495337237007287283596129165, 201560004, 4616800811626327670621284403430561958763702590434224730574182362911881596550907507884687360, 134217728, 4, [], [(33554167, 16777216), (16777183, 8388608), (1685503, 1048576), (1397761, 1048576), (1048447, 524288), (31231, 16384), (607, 512), (47, 32)]), (580307465753855991093450422454945982172781420388832775830138405, 1776721, 1160083411591897341157462898972736471843438703716500035401154560, 1048576, 3, [], [(1397761, 1048576), (1048447, 524288), (524287, 262144), (131071, 65536), (31231, 16384), (823, 512), (607, 512), (47, 32)])] 1000 888361 524288 3 [] [(524287, 262144), (131071, 65536), (31231, 16384), (8191, 4096), (5503, 4096), (823, 512), (607, 512), (127, 64), (47, 32)] 791606026273163172560267732758630879919564453314560 395985020724040016889677099697135204731935855642715 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d137 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 888361 524288 3 [] [(524287, 262144), (131071, 65536), (31231, 16384), (8191, 4096), (5503, 4096), (823, 512), (607, 512), (127, 64), (47, 32)] 791606026273163172560267732758630879919564453314560 395985020724040016889677099697135204731935855642715 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert137.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d135 C
  · exact d136 C

set_option maxHeartbeats 0 in
private def cert138 : PLift (regionCheck [(296807800388559126379539242338289812760389397046007529245, 888361, 593343547356891817013513317482835224258430018595208560640, 524288, 3, [], [(524287, 262144), (749543, 524288), (131071, 65536), (8191, 4096), (5503, 4096), (823, 512), (607, 512), (127, 64), (47, 32)]), (311414895833027514522565651191917736192541046888956000165, 888361, 622544310454056260122916473608835600156902912149076049920, 524288, 3, [], [(524287, 262144), (786431, 524288), (131071, 65536), (31231, 16384), (8191, 4096), (5503, 4096), (823, 512), (607, 512), (127, 64), (47, 32)]), (304927077253484842885845181590479872998213009830105757605, 888361, 609574637319596754703689047075318191820300768145970298880, 524288, 3, [], [(524287, 262144), (770047, 524288), (131071, 65536), (31231, 16384), (8191, 4096), (5503, 4096), (823, 512), (607, 512), (127, 64)]), (395985020724040016889677099697135204731935855642715, 888361, 791606026273163172560267732758630879919564453314560, 524288, 3, [], [(524287, 262144), (131071, 65536), (31231, 16384), (8191, 4096), (5503, 4096), (823, 512), (607, 512), (127, 64), (47, 32)])] 1000 444181 262144 3 [] [(131071, 65536), (31231, 16384), (8191, 4096), (5503, 4096), (823, 512), (607, 512), (127, 64), (47, 32)] 1509868671938253731842551675336133727873925120 755282928480088228183565680051451218000705445 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d138 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 444181 262144 3 [] [(131071, 65536), (31231, 16384), (8191, 4096), (5503, 4096), (823, 512), (607, 512), (127, 64), (47, 32)] 1509868671938253731842551675336133727873925120 755282928480088228183565680051451218000705445 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert138.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d128 C
  · exact d129 C
  · exact d134 C
  · exact d137 C

set_option maxHeartbeats 0 in
private def cert139 : PLift (regionCheck [] 1000 329701 262144 3 [] [(262111, 131072), (31231, 16384), (5503, 4096), (823, 512), (607, 512), (127, 64), (47, 32)] 3019368723595272538457602727704656094974443520 1510387222702538361479065422282319736641842245 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d139 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 329701 262144 3 [] [(262111, 131072), (31231, 16384), (5503, 4096), (823, 512), (607, 512), (127, 64), (47, 32)] 3019368723595272538457602727704656094974443520 1510387222702538361479065422282319736641842245 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert139.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert140 : PLift (regionCheck [(891575104662546947297616045613451387436756785, 176400, 1782325137306017840618949626271880759518167040, 131072, 3, [], [(154723, 131072), (31231, 16384), (8191, 4096), (5503, 4096), (607, 512), (127, 64)]), (755282928480088228183565680051451218000705445, 444181, 1509868671938253731842551675336133727873925120, 262144, 3, [], [(131071, 65536), (31231, 16384), (8191, 4096), (5503, 4096), (823, 512), (607, 512), (127, 64), (47, 32)]), (1510387222702538361479065422282319736641842245, 329701, 3019368723595272538457602727704656094974443520, 262144, 3, [], [(262111, 131072), (31231, 16384), (5503, 4096), (823, 512), (607, 512), (127, 64), (47, 32)])] 1000 82426 65536 3 [] [(31231, 16384), (8191, 4096), (5503, 4096), (823, 512), (607, 512), (127, 64), (47, 32)] 11519383788591413359394467737855024168960 5762395407680480260191542599441914824795 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d140 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 82426 65536 3 [] [(31231, 16384), (8191, 4096), (5503, 4096), (823, 512), (607, 512), (127, 64), (47, 32)] 11519383788591413359394467737855024168960 5762395407680480260191542599441914824795 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert140.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d127 C
  · exact d138 C
  · exact d139 C

set_option maxHeartbeats 0 in
private def cert141 : PLift (regionCheck [] 1000 90597 65536 3 [] [(58271, 32768), (8191, 4096), (5503, 4096), (823, 512), (127, 64), (61, 32), (47, 32)] 21492620777689512015837423924829917020160 10751514290318890373078715981303186537595 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d141 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 90597 65536 3 [] [(58271, 32768), (8191, 4096), (5503, 4096), (823, 512), (127, 64), (61, 32), (47, 32)] 21492620777689512015837423924829917020160 10751514290318890373078715981303186537595 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert141.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert142 : PLift (regionCheck [(250402755874975330713871612638997987280113633634635, 424697, 500572924042104220786273104389223803282341421383680, 262144, 3, [], [(262111, 131072), (131071, 65536), (39503, 32768), (5503, 4096), (607, 512), (127, 64), (61, 32), (47, 32)]), (831993807066711770811027827825240186125268785, 134142, 1663214708931982626482810829862459809611120640, 131072, 3, [], [(131071, 65536), (34403, 32768), (8191, 4096), (5503, 4096), (823, 512), (607, 512), (127, 64)]), (5762395407680480260191542599441914824795, 82426, 11519383788591413359394467737855024168960, 65536, 3, [], [(31231, 16384), (8191, 4096), (5503, 4096), (823, 512), (607, 512), (127, 64), (47, 32)]), (10751514290318890373078715981303186537595, 90597, 21492620777689512015837423924829917020160, 65536, 3, [], [(58271, 32768), (8191, 4096), (5503, 4096), (823, 512), (127, 64), (61, 32), (47, 32)])] 1000 22650 16384 2 [] [(8191, 4096), (5503, 4096), (823, 512), (607, 512), (127, 64), (61, 32), (47, 32)] 368832728886764003566677373778657280 184508834417100965713283039270017445 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d142 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 22650 16384 2 [] [(8191, 4096), (5503, 4096), (823, 512), (607, 512), (127, 64), (61, 32), (47, 32)] 368832728886764003566677373778657280 184508834417100965713283039270017445 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert142.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d125 C
  · exact d126 C
  · exact d140 C
  · exact d141 C

set_option maxHeartbeats 0 in
private def cert143 : PLift (regionCheck [(72548734956396924169097999317098455023195, 646085, 145030930321937794426474610207748501012480, 524288, 3, [], [(524287, 262144), (6143, 4096), (5503, 4096), (823, 512), (607, 512), (127, 64), (61, 32), (47, 32)]), (184508834417100965713283039270017445, 22650, 368832728886764003566677373778657280, 16384, 2, [], [(8191, 4096), (5503, 4096), (823, 512), (607, 512), (127, 64), (61, 32), (47, 32)])] 1000 6016 4096 2 [] [(5503, 4096), (823, 512), (607, 512), (127, 64), (61, 32), (47, 32)] 45023526475435059029135421603840 22525800807850197254704314402395 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d143 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 6016 4096 2 [] [(5503, 4096), (823, 512), (607, 512), (127, 64), (61, 32), (47, 32)] 45023526475435059029135421603840 22525800807850197254704314402395 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert143.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d124 C
  · exact d142 C

set_option maxHeartbeats 0 in
private def cert144 : PLift (regionCheck [] 1000 2244487973 2147483648 5 [] [(2147483647, 1073741824), (127926013, 67108864), (100646911, 67108864), (16381, 8192), (823, 512), (607, 512), (127, 64), (43, 32), (47, 32)] 5960833639812401138642924347781253214956871945576520903305819730379379719536640 2981779608989562991381952863117305816561129802263183419211931213522108262357965 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d144 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 2244487973 2147483648 5 [] [(2147483647, 1073741824), (127926013, 67108864), (100646911, 67108864), (16381, 8192), (823, 512), (607, 512), (127, 64), (43, 32), (47, 32)] 5960833639812401138642924347781253214956871945576520903305819730379379719536640 2981779608989562991381952863117305816561129802263183419211931213522108262357965 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert144.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert145 : PLift (regionCheck [(2981779608989562991381952863117305816561129802263183419211931213522108262357965, 2244487973, 5960833639812401138642924347781253214956871945576520903305819730379379719536640, 2147483648, 5, [], [(2147483647, 1073741824), (127926013, 67108864), (100646911, 67108864), (16381, 8192), (823, 512), (607, 512), (127, 64), (43, 32), (47, 32)])] 1000 58312477 33554432 4 [] [(499711, 262144), (16381, 8192), (6143, 4096), (823, 512), (607, 512), (127, 64), (43, 32), (47, 32)] 3370458110059839112696858858833104478111006720 1685999679410951263420659091343873366562314095 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d145 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 58312477 33554432 4 [] [(499711, 262144), (16381, 8192), (6143, 4096), (823, 512), (607, 512), (127, 64), (43, 32), (47, 32)] 3370458110059839112696858858833104478111006720 1685999679410951263420659091343873366562314095 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert145.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d144 C

set_option maxHeartbeats 0 in
private def cert146 : PLift (regionCheck [] 1000 54156868 33554432 4 [] [(7995391, 4194304), (1685503, 1048576), (770047, 524288), (16381, 8192), (6143, 4096), (607, 512), (127, 64), (43, 32)] 69993305063528872279783322554973748651066306256590172323840 35012655305626786455494906370010060015246854887011664752495 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d146 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 54156868 33554432 4 [] [(7995391, 4194304), (1685503, 1048576), (770047, 524288), (16381, 8192), (6143, 4096), (607, 512), (127, 64), (43, 32)] 69993305063528872279783322554973748651066306256590172323840 35012655305626786455494906370010060015246854887011664752495 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert146.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert147 : PLift (regionCheck [] 1000 330017541 268435456 4 [] [(7995391, 4194304), (524287, 262144), (16381, 8192), (6143, 4096), (823, 512), (607, 512), (127, 64), (43, 32), (47, 32)] 28273451865712846859481771798078250889917815859445760 14143189956477205927290702454649783196060214420408465 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d147 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 330017541 268435456 4 [] [(7995391, 4194304), (524287, 262144), (16381, 8192), (6143, 4096), (823, 512), (607, 512), (127, 64), (43, 32), (47, 32)] 28273451865712846859481771798078250889917815859445760 14143189956477205927290702454649783196060214420408465 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert147.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert148 : PLift (regionCheck [] 1000 15612535 8388608 4 [] [(524287, 262144), (16381, 8192), (6143, 4096), (823, 512), (607, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 3536218344980814806763917491234732567198433280 1768917862363104684597751686521620167926773615 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d148 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 15612535 8388608 4 [] [(524287, 262144), (16381, 8192), (6143, 4096), (823, 512), (607, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 3536218344980814806763917491234732567198433280 1768917862363104684597751686521620167926773615 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert148.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert149 : PLift (regionCheck [(14143189956477205927290702454649783196060214420408465, 330017541, 28273451865712846859481771798078250889917815859445760, 268435456, 4, [], [(7995391, 4194304), (524287, 262144), (16381, 8192), (6143, 4096), (823, 512), (607, 512), (127, 64), (43, 32), (47, 32)]), (1768917862363104684597751686521620167926773615, 15612535, 3536218344980814806763917491234732567198433280, 8388608, 4, [], [(524287, 262144), (16381, 8192), (6143, 4096), (823, 512), (607, 512), (127, 64), (61, 32), (43, 32), (47, 32)])] 1000 7806268 4194304 3 [] [(524287, 262144), (16381, 8192), (6143, 4096), (823, 512), (607, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 3536218344980814806763917491234732567198433280 1768917862363104684597751686521620167926773615 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d149 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 7806268 4194304 3 [] [(524287, 262144), (16381, 8192), (6143, 4096), (823, 512), (607, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 3536218344980814806763917491234732567198433280 1768917862363104684597751686521620167926773615 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert149.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d147 C
  · exact d148 C

set_option maxHeartbeats 0 in
private def cert150 : PLift (regionCheck [(1685999679410951263420659091343873366562314095, 58312477, 3370458110059839112696858858833104478111006720, 33554432, 4, [], [(499711, 262144), (16381, 8192), (6143, 4096), (823, 512), (607, 512), (127, 64), (43, 32), (47, 32)]), (35012655305626786455494906370010060015246854887011664752495, 54156868, 69993305063528872279783322554973748651066306256590172323840, 33554432, 4, [], [(7995391, 4194304), (1685503, 1048576), (770047, 524288), (16381, 8192), (6143, 4096), (607, 512), (127, 64), (43, 32)]), (1768917862363104684597751686521620167926773615, 7806268, 3536218344980814806763917491234732567198433280, 4194304, 3, [], [(524287, 262144), (16381, 8192), (6143, 4096), (823, 512), (607, 512), (127, 64), (61, 32), (43, 32), (47, 32)])] 1000 491291 262144 3 [] [(16381, 8192), (6143, 4096), (823, 512), (607, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 6744801225625638593223414404363122114560 3373949501633846890343936978261181696145 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d150 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 491291 262144 3 [] [(16381, 8192), (6143, 4096), (823, 512), (607, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 6744801225625638593223414404363122114560 3373949501633846890343936978261181696145 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert150.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d145 C
  · exact d146 C
  · exact d149 C

set_option maxHeartbeats 0 in
private def cert151 : PLift (regionCheck [] 1000 62866213 33554432 4 [] [(499711, 262144), (49141, 32768), (8191, 4096), (823, 512), (607, 512), (127, 64), (43, 32), (47, 32)] 248436468115476950265555741834816151795297985495040 124275036472305317462580213856682508153433278258445 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d151 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 62866213 33554432 4 [] [(499711, 262144), (49141, 32768), (8191, 4096), (823, 512), (607, 512), (127, 64), (43, 32), (47, 32)] 248436468115476950265555741834816151795297985495040 124275036472305317462580213856682508153433278258445 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert151.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert152 : PLift (regionCheck [] 1000 24970467635 17179869184 5 [] [(2147483647, 1073741824), (7995391, 4194304), (524287, 262144), (49141, 32768), (8191, 4096), (823, 512), (607, 512), (127, 64), (43, 32), (47, 32)] 4475433540920416415335864552162294627862845731219457107136201359360 2238739960749469021638468149968687105012945611685187258611839221005 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d152 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 24970467635 17179869184 5 [] [(2147483647, 1073741824), (7995391, 4194304), (524287, 262144), (49141, 32768), (8191, 4096), (823, 512), (607, 512), (127, 64), (43, 32), (47, 32)] 4475433540920416415335864552162294627862845731219457107136201359360 2238739960749469021638468149968687105012945611685187258611839221005 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert152.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert153 : PLift (regionCheck [(2238739960749469021638468149968687105012945611685187258611839221005, 24970467635, 4475433540920416415335864552162294627862845731219457107136201359360, 17179869184, 5, [], [(2147483647, 1073741824), (7995391, 4194304), (524287, 262144), (49141, 32768), (8191, 4096), (823, 512), (607, 512), (127, 64), (43, 32), (47, 32)])] 1000 12485233818 8589934592 5 [] [(2147483647, 1073741824), (7995391, 4194304), (524287, 262144), (49141, 32768), (8191, 4096), (823, 512), (607, 512), (127, 64), (43, 32), (47, 32)] 4475433540920416415335864552162294627862845731219457107136201359360 2238739960749469021638468149968687105012945611685187258611839221005 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d153 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 12485233818 8589934592 5 [] [(2147483647, 1073741824), (7995391, 4194304), (524287, 262144), (49141, 32768), (8191, 4096), (823, 512), (607, 512), (127, 64), (43, 32), (47, 32)] 4475433540920416415335864552162294627862845731219457107136201359360 2238739960749469021638468149968687105012945611685187258611839221005 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert153.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d152 C

set_option maxHeartbeats 0 in
private def cert154 : PLift (regionCheck [(2238739960749469021638468149968687105012945611685187258611839221005, 12485233818, 4475433540920416415335864552162294627862845731219457107136201359360, 8589934592, 5, [], [(2147483647, 1073741824), (7995391, 4194304), (524287, 262144), (49141, 32768), (8191, 4096), (823, 512), (607, 512), (127, 64), (43, 32), (47, 32)])] 1000 1832320997 1073741824 4 [] [(7995391, 4194304), (524287, 262144), (49141, 32768), (8191, 4096), (823, 512), (607, 512), (127, 64), (43, 32), (47, 32)] 2084036143925234868813243020401473449479251043507576504320 1042494532555324749180019320523695287078917445039425372915 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d154 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1832320997 1073741824 4 [] [(7995391, 4194304), (524287, 262144), (49141, 32768), (8191, 4096), (823, 512), (607, 512), (127, 64), (43, 32), (47, 32)] 2084036143925234868813243020401473449479251043507576504320 1042494532555324749180019320523695287078917445039425372915 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert154.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d153 C

set_option maxHeartbeats 0 in
private def cert155 : PLift (regionCheck [] 1000 2058111 1048576 3 [] [(1685503, 1048576), (1048447, 524288), (49141, 32768), (607, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 878561668094308935759481971392351369846242734548598128640 439481907590106890559294780658551487307950458859554247795 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d155 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 2058111 1048576 3 [] [(1685503, 1048576), (1048447, 524288), (49141, 32768), (607, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 878561668094308935759481971392351369846242734548598128640 439481907590106890559294780658551487307950458859554247795 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert155.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert156 : PLift (regionCheck [(439481907590106890559294780658551487307950458859554247795, 2058111, 878561668094308935759481971392351369846242734548598128640, 1048576, 3, [], [(1685503, 1048576), (1048447, 524288), (49141, 32768), (607, 512), (127, 64), (61, 32), (43, 32), (47, 32)])] 1000 983783 524288 3 [] [(49141, 32768), (8191, 4096), (823, 512), (607, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 497159299987746842712513891671234934913105920 248693817971398103028711022684476643806986995 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d156 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 983783 524288 3 [] [(49141, 32768), (8191, 4096), (823, 512), (607, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 497159299987746842712513891671234934913105920 248693817971398103028711022684476643806986995 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert156.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d155 C

set_option maxHeartbeats 0 in
private def cert157 : PLift (regionCheck [(124275036472305317462580213856682508153433278258445, 62866213, 248436468115476950265555741834816151795297985495040, 33554432, 4, [], [(499711, 262144), (49141, 32768), (8191, 4096), (823, 512), (607, 512), (127, 64), (43, 32), (47, 32)]), (1042494532555324749180019320523695287078917445039425372915, 1832320997, 2084036143925234868813243020401473449479251043507576504320, 1073741824, 4, [], [(7995391, 4194304), (524287, 262144), (49141, 32768), (8191, 4096), (823, 512), (607, 512), (127, 64), (43, 32), (47, 32)]), (248693817971398103028711022684476643806986995, 983783, 497159299987746842712513891671234934913105920, 524288, 3, [], [(49141, 32768), (8191, 4096), (823, 512), (607, 512), (127, 64), (61, 32), (43, 32), (47, 32)])] 1000 491892 262144 3 [] [(49141, 32768), (8191, 4096), (823, 512), (607, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 497159299987746842712513891671234934913105920 248693817971398103028711022684476643806986995 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d157 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 491892 262144 3 [] [(49141, 32768), (8191, 4096), (823, 512), (607, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 497159299987746842712513891671234934913105920 248693817971398103028711022684476643806986995 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert157.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d151 C
  · exact d154 C
  · exact d156 C

set_option maxHeartbeats 0 in
private def cert158 : PLift (regionCheck [] 1000 714833 524288 3 [] [(524287, 262144), (262111, 131072), (131071, 65536), (154723, 131072), (24571, 16384), (607, 512), (127, 64), (61, 32), (43, 32)] 28194680197066089338669439374111720522196742251425142858055680 14103822278654115110892836273289666677847134942205130128418795 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d158 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 714833 524288 3 [] [(524287, 262144), (262111, 131072), (131071, 65536), (154723, 131072), (24571, 16384), (607, 512), (127, 64), (61, 32), (43, 32)] 28194680197066089338669439374111720522196742251425142858055680 14103822278654115110892836273289666677847134942205130128418795 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert158.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert159 : PLift (regionCheck [(14103822278654115110892836273289666677847134942205130128418795, 714833, 28194680197066089338669439374111720522196742251425142858055680, 524288, 3, [], [(524287, 262144), (262111, 131072), (131071, 65536), (154723, 131072), (24571, 16384), (607, 512), (127, 64), (61, 32), (43, 32)])] 1000 357417 262144 3 [] [(262111, 131072), (131071, 65536), (154723, 131072), (24571, 16384), (607, 512), (127, 64), (61, 32), (43, 32)] 53777084726459673573817137478087845844644054892397199360 26900957450125818704054909378431406229502419366120331285 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d159 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 357417 262144 3 [] [(262111, 131072), (131071, 65536), (154723, 131072), (24571, 16384), (607, 512), (127, 64), (61, 32), (43, 32)] 53777084726459673573817137478087845844644054892397199360 26900957450125818704054909378431406229502419366120331285 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert159.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d158 C

set_option maxHeartbeats 0 in
private def cert160 : PLift (regionCheck [(26900957450125818704054909378431406229502419366120331285, 357417, 53777084726459673573817137478087845844644054892397199360, 262144, 3, [], [(262111, 131072), (131071, 65536), (154723, 131072), (24571, 16384), (607, 512), (127, 64), (61, 32), (43, 32)])] 1000 178709 131072 3 [] [(131071, 65536), (154723, 131072), (24571, 16384), (8191, 4096), (607, 512), (127, 64), (61, 32), (43, 32)] 205168343023057599704771767328805418464793885409280 102631928649029680952172588630127717758897640183435 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d160 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 178709 131072 3 [] [(131071, 65536), (154723, 131072), (24571, 16384), (8191, 4096), (607, 512), (127, 64), (61, 32), (43, 32)] 205168343023057599704771767328805418464793885409280 102631928649029680952172588630127717758897640183435 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert160.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d159 C

set_option maxHeartbeats 0 in
private def cert161 : PLift (regionCheck [] 1000 714833 524288 3 [] [(524287, 262144), (499711, 262144), (524221, 262144), (283111, 262144), (131071, 65536), (24571, 16384), (607, 512), (127, 64), (47, 32)] 13514587294668482216609253954038251169558355472000282822970589692307701760 6760394147730314892754817212212897809182606492926550473409078067268190765 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d161 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 714833 524288 3 [] [(524287, 262144), (499711, 262144), (524221, 262144), (283111, 262144), (131071, 65536), (24571, 16384), (607, 512), (127, 64), (47, 32)] 13514587294668482216609253954038251169558355472000282822970589692307701760 6760394147730314892754817212212897809182606492926550473409078067268190765 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert161.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert162 : PLift (regionCheck [] 1000 357417 262144 3 [] [(183487, 131072), (262111, 131072), (131071, 65536), (24571, 16384), (823, 512), (607, 512), (127, 64), (43, 32)] 63774525750941241079034661213382427149905950880898744320 31902018314350394553821494911036131892690229779873200665 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d162 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 357417 262144 3 [] [(183487, 131072), (262111, 131072), (131071, 65536), (24571, 16384), (823, 512), (607, 512), (127, 64), (43, 32)] 63774525750941241079034661213382427149905950880898744320 31902018314350394553821494911036131892690229779873200665 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert162.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert163 : PLift (regionCheck [] 1000 357417 262144 3 [] [(183487, 131072), (131071, 65536), (24571, 16384), (8191, 4096), (823, 512), (607, 512), (127, 64), (43, 32)] 243310209952009984583058620793334250816086065807360 121711863730825469186037575344171484190630037579015 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d163 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 357417 262144 3 [] [(183487, 131072), (131071, 65536), (24571, 16384), (8191, 4096), (823, 512), (607, 512), (127, 64), (43, 32)] 243310209952009984583058620793334250816086065807360 121711863730825469186037575344171484190630037579015 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert163.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert164 : PLift (regionCheck [(6760394147730314892754817212212897809182606492926550473409078067268190765, 714833, 13514587294668482216609253954038251169558355472000282822970589692307701760, 524288, 3, [], [(524287, 262144), (499711, 262144), (524221, 262144), (283111, 262144), (131071, 65536), (24571, 16384), (607, 512), (127, 64), (47, 32)]), (31902018314350394553821494911036131892690229779873200665, 357417, 63774525750941241079034661213382427149905950880898744320, 262144, 3, [], [(183487, 131072), (262111, 131072), (131071, 65536), (24571, 16384), (823, 512), (607, 512), (127, 64), (43, 32)]), (121711863730825469186037575344171484190630037579015, 357417, 243310209952009984583058620793334250816086065807360, 262144, 3, [], [(183487, 131072), (131071, 65536), (24571, 16384), (8191, 4096), (823, 512), (607, 512), (127, 64), (43, 32)])] 1000 178709 131072 3 [] [(131071, 65536), (24571, 16384), (8191, 4096), (823, 512), (607, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 1326027914370476459403659208195272992326942720 663326904526345022732060447574877153098748345 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d164 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 178709 131072 3 [] [(131071, 65536), (24571, 16384), (8191, 4096), (823, 512), (607, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 1326027914370476459403659208195272992326942720 663326904526345022732060447574877153098748345 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert164.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d161 C
  · exact d162 C
  · exact d163 C

set_option maxHeartbeats 0 in
private def cert165 : PLift (regionCheck [(248693817971398103028711022684476643806986995, 491892, 497159299987746842712513891671234934913105920, 262144, 3, [], [(49141, 32768), (8191, 4096), (823, 512), (607, 512), (127, 64), (61, 32), (43, 32), (47, 32)]), (102631928649029680952172588630127717758897640183435, 178709, 205168343023057599704771767328805418464793885409280, 131072, 3, [], [(131071, 65536), (154723, 131072), (24571, 16384), (8191, 4096), (607, 512), (127, 64), (61, 32), (43, 32)]), (663326904526345022732060447574877153098748345, 178709, 1326027914370476459403659208195272992326942720, 131072, 3, [], [(131071, 65536), (24571, 16384), (8191, 4096), (823, 512), (607, 512), (127, 64), (61, 32), (43, 32), (47, 32)])] 1000 44678 32768 3 [] [(24571, 16384), (8191, 4096), (823, 512), (607, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 10116790118182956385831140199243720949760 5060821268826399605801897044921280474695 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d165 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 44678 32768 3 [] [(24571, 16384), (8191, 4096), (823, 512), (607, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 10116790118182956385831140199243720949760 5060821268826399605801897044921280474695 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert165.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d157 C
  · exact d160 C
  · exact d164 C

set_option maxHeartbeats 0 in
private def cert166 : PLift (regionCheck [] 1000 775161 524288 3 [] [(524287, 262144), (770047, 524288), (155383, 131072), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32)] 501689388366284539499318096758785419507229257393472798720 250959882694167076748379829451769393162020639105099512045 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d166 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 775161 524288 3 [] [(524287, 262144), (770047, 524288), (155383, 131072), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32)] 501689388366284539499318096758785419507229257393472798720 250959882694167076748379829451769393162020639105099512045 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert166.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert167 : PLift (regionCheck [] 1000 775161 524288 3 [] [(524287, 262144), (155383, 131072), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 651504046976661895751067591577129502975436930416640 325902032855354383236841166125923993161483181033235 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d167 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 775161 524288 3 [] [(524287, 262144), (155383, 131072), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 651504046976661895751067591577129502975436930416640 325902032855354383236841166125923993161483181033235 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert167.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert168 : PLift (regionCheck [(250959882694167076748379829451769393162020639105099512045, 775161, 501689388366284539499318096758785419507229257393472798720, 524288, 3, [], [(524287, 262144), (770047, 524288), (155383, 131072), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32)]), (325902032855354383236841166125923993161483181033235, 775161, 651504046976661895751067591577129502975436930416640, 524288, 3, [], [(524287, 262144), (155383, 131072), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)])] 1000 387581 262144 3 [] [(155383, 131072), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 1242645353272746840955863173631915098143457280 621609982424424758265684951421500043223431405 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d168 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 387581 262144 3 [] [(155383, 131072), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 1242645353272746840955863173631915098143457280 621609982424424758265684951421500043223431405 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert168.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d166 C
  · exact d167 C

set_option maxHeartbeats 0 in
private def cert169 : PLift (regionCheck [(621609982424424758265684951421500043223431405, 387581, 1242645353272746840955863173631915098143457280, 262144, 3, [], [(155383, 131072), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)])] 1000 193791 131072 3 [] [(155383, 131072), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 1242645353272746840955863173631915098143457280 621609982424424758265684951421500043223431405 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d169 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 193791 131072 3 [] [(155383, 131072), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 1242645353272746840955863173631915098143457280 621609982424424758265684951421500043223431405 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert169.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d168 C

set_option maxHeartbeats 0 in
private def cert170 : PLift (regionCheck [] 1000 389653 262144 3 [] [(154723, 131072), (19423, 16384), (8191, 4096), (6143, 4096), (127, 64), (61, 32), (43, 32)] 1237367165472458439865462169058747565033390080 618969651188703216395239973090934987660548305 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d170 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 389653 262144 3 [] [(154723, 131072), (19423, 16384), (8191, 4096), (6143, 4096), (127, 64), (61, 32), (43, 32)] 1237367165472458439865462169058747565033390080 618969651188703216395239973090934987660548305 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert170.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert171 : PLift (regionCheck [] 1000 176534253 134217728 4 [] [(67108351, 33554432), (7995391, 4194304), (262111, 131072), (19423, 16384), (6143, 4096), (823, 512), (127, 64), (43, 32), (47, 32)] 147419206317568496126297055820970069484647071862334621734582353920 73743307516489420941720542844650575684517958065056157752081422235 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d171 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 176534253 134217728 4 [] [(67108351, 33554432), (7995391, 4194304), (262111, 131072), (19423, 16384), (6143, 4096), (823, 512), (127, 64), (43, 32), (47, 32)] 147419206317568496126297055820970069484647071862334621734582353920 73743307516489420941720542844650575684517958065056157752081422235 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert171.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert172 : PLift (regionCheck [] 1000 76247055 67108864 4 [] [(7995391, 4194304), (262111, 131072), (131071, 65536), (19423, 16384), (6143, 4096), (823, 512), (127, 64), (43, 32), (47, 32)] 2196734116158425349594295741623487781143054621015497768960 1098869312352637318442238922614125560684957943089022672485 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d172 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 76247055 67108864 4 [] [(7995391, 4194304), (262111, 131072), (131071, 65536), (19423, 16384), (6143, 4096), (823, 512), (127, 64), (43, 32), (47, 32)] 2196734116158425349594295741623487781143054621015497768960 1098869312352637318442238922614125560684957943089022672485 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert172.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert173 : PLift (regionCheck [(73743307516489420941720542844650575684517958065056157752081422235, 176534253, 147419206317568496126297055820970069484647071862334621734582353920, 134217728, 4, [], [(67108351, 33554432), (7995391, 4194304), (262111, 131072), (19423, 16384), (6143, 4096), (823, 512), (127, 64), (43, 32), (47, 32)]), (1098869312352637318442238922614125560684957943089022672485, 76247055, 2196734116158425349594295741623487781143054621015497768960, 67108864, 4, [], [(7995391, 4194304), (262111, 131072), (131071, 65536), (19423, 16384), (6143, 4096), (823, 512), (127, 64), (43, 32), (47, 32)])] 1000 6609273 4194304 3 [] [(262111, 131072), (131071, 65536), (19423, 16384), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 274750020531629387226329333398973781541049472122880 137437845422773860395600280538390875528783763431835 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d173 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 6609273 4194304 3 [] [(262111, 131072), (131071, 65536), (19423, 16384), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 274750020531629387226329333398973781541049472122880 137437845422773860395600280538390875528783763431835 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert173.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d171 C
  · exact d172 C

set_option maxHeartbeats 0 in
private def cert174 : PLift (regionCheck [] 1000 23393341 16777216 4 [] [(9059551, 8388608), (4194271, 2097152), (19423, 16384), (8191, 4096), (6143, 4096), (127, 64), (61, 32), (47, 32)] 11276450565856871913288383795103317997549231811059325506127134720 5640803828872383130891450552341698620013142102405136824037724035 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d174 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 23393341 16777216 4 [] [(9059551, 8388608), (4194271, 2097152), (19423, 16384), (8191, 4096), (6143, 4096), (127, 64), (61, 32), (47, 32)] 11276450565856871913288383795103317997549231811059325506127134720 5640803828872383130891450552341698620013142102405136824037724035 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert174.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert175 : PLift (regionCheck [(5640803828872383130891450552341698620013142102405136824037724035, 23393341, 11276450565856871913288383795103317997549231811059325506127134720, 16777216, 4, [], [(9059551, 8388608), (4194271, 2097152), (19423, 16384), (8191, 4096), (6143, 4096), (127, 64), (61, 32), (47, 32)])] 1000 2302579 2097152 3 [] [(283111, 262144), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (127, 64), (61, 32), (47, 32)] 296762558802155792471998802943971528352954455162880 148449190821777530856998718190020179091413561616835 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d175 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 2302579 2097152 3 [] [(283111, 262144), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (127, 64), (61, 32), (47, 32)] 296762558802155792471998802943971528352954455162880 148449190821777530856998718190020179091413561616835 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert175.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d174 C

set_option maxHeartbeats 0 in
private def cert176 : PLift (regionCheck [] 1000 65891939 33554432 4 [] [(63963007, 33554432), (1572607, 1048576), (770047, 524288), (131071, 65536), (19423, 16384), (8191, 4096), (823, 512), (127, 64), (43, 32)] 40573060167150160817594642265052269003128621193177859249732536615567360 20295806354135536557244648371105871167369543286244839083417219069128005 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d176 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 65891939 33554432 4 [] [(63963007, 33554432), (1572607, 1048576), (770047, 524288), (131071, 65536), (19423, 16384), (8191, 4096), (823, 512), (127, 64), (43, 32)] 40573060167150160817594642265052269003128621193177859249732536615567360 20295806354135536557244648371105871167369543286244839083417219069128005 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert176.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert177 : PLift (regionCheck [] 1000 13623523 8388608 4 [] [(1685503, 1048576), (770047, 524288), (499711, 262144), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (127, 64), (43, 32)] 679857969251754584654577720660821651104613072451949548231720960 340084441223396109815789561703642515471830857228216597867762235 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d177 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 13623523 8388608 4 [] [(1685503, 1048576), (770047, 524288), (499711, 262144), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (127, 64), (43, 32)] 679857969251754584654577720660821651104613072451949548231720960 340084441223396109815789561703642515471830857228216597867762235 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert177.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert178 : PLift (regionCheck [] 1000 771968871 536870912 4 [] [(63963007, 33554432), (25161727, 16777216), (524287, 262144), (131071, 65536), (19423, 16384), (8191, 4096), (823, 512), (127, 64), (43, 32), (47, 32)] 441987378842146432736350145525675781480890511721426892252405505258946560 221094738777337889661941654709278108245630161966364428377733798410254405 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d178 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 771968871 536870912 4 [] [(63963007, 33554432), (25161727, 16777216), (524287, 262144), (131071, 65536), (19423, 16384), (8191, 4096), (823, 512), (127, 64), (43, 32), (47, 32)] 441987378842146432736350145525675781480890511721426892252405505258946560 221094738777337889661941654709278108245630161966364428377733798410254405 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert178.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert179 : PLift (regionCheck [(221094738777337889661941654709278108245630161966364428377733798410254405, 771968871, 441987378842146432736350145525675781480890511721426892252405505258946560, 536870912, 4, [], [(63963007, 33554432), (25161727, 16777216), (524287, 262144), (131071, 65536), (19423, 16384), (8191, 4096), (823, 512), (127, 64), (43, 32), (47, 32)])] 1000 54870243 33554432 4 [] [(25161727, 16777216), (524287, 262144), (499711, 262144), (131071, 65536), (19423, 16384), (8191, 4096), (823, 512), (127, 64), (43, 32), (47, 32)] 6910046801459781765365852486575924970271731306342361076145848320 3456603264091975689353404768935864885864890028799997291836729915 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d179 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 54870243 33554432 4 [] [(25161727, 16777216), (524287, 262144), (499711, 262144), (131071, 65536), (19423, 16384), (8191, 4096), (823, 512), (127, 64), (43, 32), (47, 32)] 6910046801459781765365852486575924970271731306342361076145848320 3456603264091975689353404768935864885864890028799997291836729915 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert179.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d178 C

set_option maxHeartbeats 0 in
private def cert180 : PLift (regionCheck [] 1000 69003925 67108864 4 [] [(67108351, 33554432), (63963007, 33554432), (524287, 262144), (19423, 16384), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (43, 32), (47, 32)] 1178815882553698825597960074967358179116103700590899076070630025634775040 589677462684612306024656093985561414157452035205120628384821134426845765 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d180 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 69003925 67108864 4 [] [(67108351, 33554432), (63963007, 33554432), (524287, 262144), (19423, 16384), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (43, 32), (47, 32)] 1178815882553698825597960074967358179116103700590899076070630025634775040 589677462684612306024656093985561414157452035205120628384821134426845765 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert180.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert181 : PLift (regionCheck [(589677462684612306024656093985561414157452035205120628384821134426845765, 69003925, 1178815882553698825597960074967358179116103700590899076070630025634775040, 67108864, 4, [], [(67108351, 33554432), (63963007, 33554432), (524287, 262144), (19423, 16384), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (43, 32), (47, 32)])] 1000 34501963 33554432 4 [] [(524287, 262144), (499711, 262144), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (43, 32), (47, 32)] 274625288114543713586199345552734890476191909647157821440 137375437866088273247436663188336193531743271389916808645 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d181 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 34501963 33554432 4 [] [(524287, 262144), (499711, 262144), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (43, 32), (47, 32)] 274625288114543713586199345552734890476191909647157821440 137375437866088273247436663188336193531743271389916808645 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert181.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d180 C

set_option maxHeartbeats 0 in
private def cert182 : PLift (regionCheck [(3456603264091975689353404768935864885864890028799997291836729915, 54870243, 6910046801459781765365852486575924970271731306342361076145848320, 33554432, 4, [], [(25161727, 16777216), (524287, 262144), (499711, 262144), (131071, 65536), (19423, 16384), (8191, 4096), (823, 512), (127, 64), (43, 32), (47, 32)]), (137375437866088273247436663188336193531743271389916808645, 34501963, 274625288114543713586199345552734890476191909647157821440, 33554432, 4, [], [(524287, 262144), (499711, 262144), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (43, 32), (47, 32)])] 1000 17250982 16777216 4 [] [(524287, 262144), (499711, 262144), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (43, 32), (47, 32)] 274625288114543713586199345552734890476191909647157821440 137375437866088273247436663188336193531743271389916808645 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d182 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 17250982 16777216 4 [] [(524287, 262144), (499711, 262144), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (43, 32), (47, 32)] 274625288114543713586199345552734890476191909647157821440 137375437866088273247436663188336193531743271389916808645 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert182.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d179 C
  · exact d181 C

set_option maxHeartbeats 0 in
private def cert183 : PLift (regionCheck [] 1000 1017645 524288 3 [] [(499711, 262144), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (43, 32), (47, 32)] 523806167821013858005903903108091145470031565946880 262023353365786817615994032253968138694538051467835 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d183 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1017645 524288 3 [] [(499711, 262144), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (43, 32), (47, 32)] 523806167821013858005903903108091145470031565946880 262023353365786817615994032253968138694538051467835 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert183.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert184 : PLift (regionCheck [] 1000 47466909 33554432 4 [] [(7995391, 4194304), (1685503, 1048576), (524287, 262144), (770047, 524288), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (127, 64), (43, 32)] 5703061999729022522870067904157133789029366056475003595893000298823680 2852834975120136061622010911532213088658613613711640458387651453423045 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d184 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 47466909 33554432 4 [] [(7995391, 4194304), (1685503, 1048576), (524287, 262144), (770047, 524288), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (127, 64), (43, 32)] 5703061999729022522870067904157133789029366056475003595893000298823680 2852834975120136061622010911532213088658613613711640458387651453423045 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert184.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert185 : PLift (regionCheck [(2852834975120136061622010911532213088658613613711640458387651453423045, 47466909, 5703061999729022522870067904157133789029366056475003595893000298823680, 33554432, 4, [], [(7995391, 4194304), (1685503, 1048576), (524287, 262144), (770047, 524288), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (127, 64), (43, 32)])] 1000 23733455 16777216 4 [] [(7995391, 4194304), (1685503, 1048576), (524287, 262144), (770047, 524288), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (127, 64), (43, 32)] 5703061999729022522870067904157133789029366056475003595893000298823680 2852834975120136061622010911532213088658613613711640458387651453423045 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d185 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 23733455 16777216 4 [] [(7995391, 4194304), (1685503, 1048576), (524287, 262144), (770047, 524288), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (127, 64), (43, 32)] 5703061999729022522870067904157133789029366056475003595893000298823680 2852834975120136061622010911532213088658613613711640458387651453423045 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert185.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d184 C

set_option maxHeartbeats 0 in
private def cert186 : PLift (regionCheck [(2852834975120136061622010911532213088658613613711640458387651453423045, 23733455, 5703061999729022522870067904157133789029366056475003595893000298823680, 16777216, 4, [], [(7995391, 4194304), (1685503, 1048576), (524287, 262144), (770047, 524288), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (127, 64), (43, 32)])] 1000 5980623 4194304 3 [] [(1685503, 1048576), (524287, 262144), (770047, 524288), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (127, 64), (61, 32), (43, 32)] 713293607083808088817917608562173535585167813720078214538199040 356809939016132677141369435407500782470627592035416461607399995 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d186 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 5980623 4194304 3 [] [(1685503, 1048576), (524287, 262144), (770047, 524288), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (127, 64), (61, 32), (43, 32)] 713293607083808088817917608562173535585167813720078214538199040 356809939016132677141369435407500782470627592035416461607399995 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert186.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d185 C

set_option maxHeartbeats 0 in
private def cert187 : PLift (regionCheck [(356809939016132677141369435407500782470627592035416461607399995, 5980623, 713293607083808088817917608562173535585167813720078214538199040, 4194304, 3, [], [(1685503, 1048576), (524287, 262144), (770047, 524288), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (127, 64), (61, 32), (43, 32)])] 1000 1314922 1048576 3 [] [(524287, 262144), (770047, 524288), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32)] 423193066930608345526274401343558683684623598472669429760 211693446416964358497949535187715941455237749227035764165 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d187 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1314922 1048576 3 [] [(524287, 262144), (770047, 524288), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32)] 423193066930608345526274401343558683684623598472669429760 211693446416964358497949535187715941455237749227035764165 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert187.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d186 C

set_option maxHeartbeats 0 in
private def cert188 : PLift (regionCheck [] 1000 2062369 1048576 3 [] [(1685503, 1048576), (1572607, 1048576), (1048447, 524288), (770047, 524288), (131071, 65536), (19423, 16384), (127, 64), (61, 32), (43, 32)] 2243188605533436802311435019889647859397220440029929369087481971998720 1122107692899498552914120489153535027504586958803063661350602049828165 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d188 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 2062369 1048576 3 [] [(1685503, 1048576), (1572607, 1048576), (1048447, 524288), (770047, 524288), (131071, 65536), (19423, 16384), (127, 64), (61, 32), (43, 32)] 2243188605533436802311435019889647859397220440029929369087481971998720 1122107692899498552914120489153535027504586958803063661350602049828165 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert188.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert189 : PLift (regionCheck [] 1000 2012218393 1073741824 4 [] [(1577046271, 1073741824), (6681511, 4194304), (1048447, 524288), (1048573, 524288), (6143, 4096), (823, 512), (127, 64), (61, 32)] 6366282646671941496143342124071122713127594315048317037946371732055761732239360 3184596810648215426058166321179987758370655402723638553088244668450354697147145 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d189 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 2012218393 1073741824 4 [] [(1577046271, 1073741824), (6681511, 4194304), (1048447, 524288), (1048573, 524288), (6143, 4096), (823, 512), (127, 64), (61, 32)] 6366282646671941496143342124071122713127594315048317037946371732055761732239360 3184596810648215426058166321179987758370655402723638553088244668450354697147145 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert189.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert190 : PLift (regionCheck [] 1000 2012218393 1073741824 4 [] [(6681511, 4194304), (1048447, 524288), (1048573, 524288), (131071, 65536), (6143, 4096), (823, 512), (127, 64), (61, 32), (47, 32)] 4036839476243308031575209306268930270885288466062406720521623180410880 2019342659254298713000898577426703644493545365812312651597680781333495 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d190 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 2012218393 1073741824 4 [] [(6681511, 4194304), (1048447, 524288), (1048573, 524288), (131071, 65536), (6143, 4096), (823, 512), (127, 64), (61, 32), (47, 32)] 4036839476243308031575209306268930270885288466062406720521623180410880 2019342659254298713000898577426703644493545365812312651597680781333495 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert190.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert191 : PLift (regionCheck [] 1000 572888562 536870912 4 [] [(100646911, 67108864), (67108351, 33554432), (7995391, 4194304), (1048447, 524288), (1048573, 524288), (19423, 16384), (823, 512), (127, 64), (43, 32), (47, 32)] 32627478877117829034647887316821652346217641794163618440482199118640924259721853009920 16321198881514870693072464155884509794098603184524691026621992657275380019029957785295 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d191 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 572888562 536870912 4 [] [(100646911, 67108864), (67108351, 33554432), (7995391, 4194304), (1048447, 524288), (1048573, 524288), (19423, 16384), (823, 512), (127, 64), (43, 32), (47, 32)] 32627478877117829034647887316821652346217641794163618440482199118640924259721853009920 16321198881514870693072464155884509794098603184524691026621992657275380019029957785295 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert191.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert192 : PLift (regionCheck [] 1000 342428669 268435456 4 [] [(255852511, 134217728), (67108351, 33554432), (1048447, 524288), (1048573, 524288), (19423, 16384), (6143, 4096), (823, 512), (127, 64), (43, 32), (47, 32)] 82941664727254979054908281791117044989621513194095301374044075349161894781745281105920 41489795115182135601388702920455723244444338747298846962728986974945196244999933317295 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d192 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 342428669 268435456 4 [] [(255852511, 134217728), (67108351, 33554432), (1048447, 524288), (1048573, 524288), (19423, 16384), (6143, 4096), (823, 512), (127, 64), (43, 32), (47, 32)] 82941664727254979054908281791117044989621513194095301374044075349161894781745281105920 41489795115182135601388702920455723244444338747298846962728986974945196244999933317295 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert192.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert193 : PLift (regionCheck [] 1000 150474709 134217728 4 [] [(106450111, 67108864), (100646911, 67108864), (7995391, 4194304), (1048447, 524288), (1048573, 524288), (131071, 65536), (19423, 16384), (127, 64)] 51755089750182319153584929122369811380257568318241492941364368926622243312291566059520 25889377502217776643449497670378271860120411153264767927684813376030490759531866884495 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d193 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 150474709 134217728 4 [] [(106450111, 67108864), (100646911, 67108864), (7995391, 4194304), (1048447, 524288), (1048573, 524288), (131071, 65536), (19423, 16384), (127, 64)] 51755089750182319153584929122369811380257568318241492941364368926622243312291566059520 25889377502217776643449497670378271860120411153264767927684813376030490759531866884495 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert193.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert194 : PLift (regionCheck [(16321198881514870693072464155884509794098603184524691026621992657275380019029957785295, 572888562, 32627478877117829034647887316821652346217641794163618440482199118640924259721853009920, 536870912, 4, [], [(100646911, 67108864), (67108351, 33554432), (7995391, 4194304), (1048447, 524288), (1048573, 524288), (19423, 16384), (823, 512), (127, 64), (43, 32), (47, 32)]), (41489795115182135601388702920455723244444338747298846962728986974945196244999933317295, 342428669, 82941664727254979054908281791117044989621513194095301374044075349161894781745281105920, 268435456, 4, [], [(255852511, 134217728), (67108351, 33554432), (1048447, 524288), (1048573, 524288), (19423, 16384), (6143, 4096), (823, 512), (127, 64), (43, 32), (47, 32)]), (25889377502217776643449497670378271860120411153264767927684813376030490759531866884495, 150474709, 51755089750182319153584929122369811380257568318241492941364368926622243312291566059520, 134217728, 4, [], [(106450111, 67108864), (100646911, 67108864), (7995391, 4194304), (1048447, 524288), (1048573, 524288), (131071, 65536), (19423, 16384), (127, 64)])] 1000 37618678 33554432 4 [] [(7995391, 4194304), (1048447, 524288), (1048573, 524288), (131071, 65536), (19423, 16384), (6143, 4096), (823, 512), (127, 64), (43, 32), (47, 32)] 4830660193926155500310734439400566059956798449100688316357857593262080 2416434564534562113455918500750843556023613846614556537251863020198095 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d194 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 37618678 33554432 4 [] [(7995391, 4194304), (1048447, 524288), (1048573, 524288), (131071, 65536), (19423, 16384), (6143, 4096), (823, 512), (127, 64), (43, 32), (47, 32)] 4830660193926155500310734439400566059956798449100688316357857593262080 2416434564534562113455918500750843556023613846614556537251863020198095 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert194.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d191 C
  · exact d192 C
  · exact d193 C

set_option maxHeartbeats 0 in
private def cert195 : PLift (regionCheck [(3184596810648215426058166321179987758370655402723638553088244668450354697147145, 2012218393, 6366282646671941496143342124071122713127594315048317037946371732055761732239360, 1073741824, 4, [], [(1577046271, 1073741824), (6681511, 4194304), (1048447, 524288), (1048573, 524288), (6143, 4096), (823, 512), (127, 64), (61, 32)]), (2019342659254298713000898577426703644493545365812312651597680781333495, 2012218393, 4036839476243308031575209306268930270885288466062406720521623180410880, 1073741824, 4, [], [(6681511, 4194304), (1048447, 524288), (1048573, 524288), (131071, 65536), (6143, 4096), (823, 512), (127, 64), (61, 32), (47, 32)]), (2416434564534562113455918500750843556023613846614556537251863020198095, 37618678, 4830660193926155500310734439400566059956798449100688316357857593262080, 33554432, 4, [], [(7995391, 4194304), (1048447, 524288), (1048573, 524288), (131071, 65536), (19423, 16384), (6143, 4096), (823, 512), (127, 64), (43, 32), (47, 32)])] 1000 6593932 4194304 3 [] [(1048447, 524288), (1048573, 524288), (131071, 65536), (19423, 16384), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 604180532227332380990292213239896938130963240964381523302154240 302228441927925990543291566447575053680753554968675895556810545 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d195 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 6593932 4194304 3 [] [(1048447, 524288), (1048573, 524288), (131071, 65536), (19423, 16384), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 604180532227332380990292213239896938130963240964381523302154240 302228441927925990543291566447575053680753554968675895556810545 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert195.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d189 C
  · exact d190 C
  · exact d194 C

set_option maxHeartbeats 0 in
private def cert196 : PLift (regionCheck [] 1000 157875202 134217728 4 [] [(135244201, 134217728), (33554167, 16777216), (15990781, 8388608), (1048573, 524288), (19423, 16384), (8191, 4096), (823, 512), (127, 64), (47, 32)] 2205319400105412563412750012456312340813019966290200643695663190134213964584391460188128655882321920 1103163895289042113615516473441234574436911230568034079376683296958952606054617386748874233613429315 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d196 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 157875202 134217728 4 [] [(135244201, 134217728), (33554167, 16777216), (15990781, 8388608), (1048573, 524288), (19423, 16384), (8191, 4096), (823, 512), (127, 64), (47, 32)] 2205319400105412563412750012456312340813019966290200643695663190134213964584391460188128655882321920 1103163895289042113615516473441234574436911230568034079376683296958952606054617386748874233613429315 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert196.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert197 : PLift (regionCheck [(1103163895289042113615516473441234574436911230568034079376683296958952606054617386748874233613429315, 157875202, 2205319400105412563412750012456312340813019966290200643695663190134213964584391460188128655882321920, 134217728, 4, [], [(135244201, 134217728), (33554167, 16777216), (15990781, 8388608), (1048573, 524288), (19423, 16384), (8191, 4096), (823, 512), (127, 64), (47, 32)])] 1000 22972290 16777216 4 [] [(15990781, 8388608), (4194271, 2097152), (1572607, 1048576), (1048573, 524288), (19423, 16384), (8191, 4096), (823, 512), (127, 64), (43, 32), (47, 32)] 485966539513192200599649744234174710973977684683768232988906226031144624859088158720 243094383799917482376327174905976881893089260947929026071289507023361262112739106445 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d197 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 22972290 16777216 4 [] [(15990781, 8388608), (4194271, 2097152), (1572607, 1048576), (1048573, 524288), (19423, 16384), (8191, 4096), (823, 512), (127, 64), (43, 32), (47, 32)] 485966539513192200599649744234174710973977684683768232988906226031144624859088158720 243094383799917482376327174905976881893089260947929026071289507023361262112739106445 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert197.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d196 C

set_option maxHeartbeats 0 in
private def cert198 : PLift (regionCheck [(243094383799917482376327174905976881893089260947929026071289507023361262112739106445, 22972290, 485966539513192200599649744234174710973977684683768232988906226031144624859088158720, 16777216, 4, [], [(15990781, 8388608), (4194271, 2097152), (1572607, 1048576), (1048573, 524288), (19423, 16384), (8191, 4096), (823, 512), (127, 64), (43, 32), (47, 32)])] 1000 2129657 2097152 3 [] [(1572607, 1048576), (1048573, 524288), (131071, 65536), (19423, 16384), (8191, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 906233917585765551562291555593379780475767840127993089401815040 453324358193547130384572725599311803499584438525385159272628145 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d198 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 2129657 2097152 3 [] [(1572607, 1048576), (1048573, 524288), (131071, 65536), (19423, 16384), (8191, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 906233917585765551562291555593379780475767840127993089401815040 453324358193547130384572725599311803499584438525385159272628145 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert198.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d197 C

set_option maxHeartbeats 0 in
private def cert199 : PLift (regionCheck [] 1000 10274261 8388608 4 [] [(7995391, 4194304), (1132447, 1048576), (1048573, 524288), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (127, 64), (47, 32)] 5217685069065215388856567607006062516658867669247474631534251689902080 2610035674958744945330392989268690293823410653811890068779118564538095 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d199 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 10274261 8388608 4 [] [(7995391, 4194304), (1132447, 1048576), (1048573, 524288), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (127, 64), (47, 32)] 5217685069065215388856567607006062516658867669247474631534251689902080 2610035674958744945330392989268690293823410653811890068779118564538095 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert199.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert200 : PLift (regionCheck [] 1000 34549980 33554432 4 [] [(2069503, 1048576), (1685503, 1048576), (1048573, 524288), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (127, 64), (61, 32)] 2010091788902173141608677684666269985925957216841240226902539585454080 1005505478146809973752407676390751855669254026284456269107527293025615 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d200 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 34549980 33554432 4 [] [(2069503, 1048576), (1685503, 1048576), (1048573, 524288), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (127, 64), (61, 32)] 2010091788902173141608677684666269985925957216841240226902539585454080 1005505478146809973752407676390751855669254026284456269107527293025615 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert200.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert201 : PLift (regionCheck [] 1000 94159775 67108864 4 [] [(33554167, 16777216), (9239071, 8388608), (7995391, 4194304), (1685503, 1048576), (1048573, 524288), (19423, 16384), (8191, 4096), (127, 64), (43, 32)] 10097661270794534341123703589950742374670344276267296191413775997868149291926279700957102080 5051139253575399213454652211757176927868969893766875502498992405558798490373954933890985785 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d201 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 94159775 67108864 4 [] [(33554167, 16777216), (9239071, 8388608), (7995391, 4194304), (1685503, 1048576), (1048573, 524288), (19423, 16384), (8191, 4096), (127, 64), (43, 32)] 10097661270794534341123703589950742374670344276267296191413775997868149291926279700957102080 5051139253575399213454652211757176927868969893766875502498992405558798490373954933890985785 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert201.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert202 : PLift (regionCheck [(5051139253575399213454652211757176927868969893766875502498992405558798490373954933890985785, 94159775, 10097661270794534341123703589950742374670344276267296191413775997868149291926279700957102080, 67108864, 4, [], [(33554167, 16777216), (9239071, 8388608), (7995391, 4194304), (1685503, 1048576), (1048573, 524288), (19423, 16384), (8191, 4096), (127, 64), (43, 32)])] 1000 8067585 4194304 3 [] [(7995391, 4194304), (4194271, 2097152), (1685503, 1048576), (1048573, 524288), (19423, 16384), (8191, 4096), (6143, 4096), (127, 64), (43, 32), (47, 32)] 32572115929299793978716596882117256697855735392491079319448452322097081876480 16293507144008226109420283306733662968156962020019548330571998761391871159505 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d202 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 8067585 4194304 3 [] [(7995391, 4194304), (4194271, 2097152), (1685503, 1048576), (1048573, 524288), (19423, 16384), (8191, 4096), (6143, 4096), (127, 64), (43, 32), (47, 32)] 32572115929299793978716596882117256697855735392491079319448452322097081876480 16293507144008226109420283306733662968156962020019548330571998761391871159505 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert202.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d201 C

set_option maxHeartbeats 0 in
private def cert203 : PLift (regionCheck [(16293507144008226109420283306733662968156962020019548330571998761391871159505, 8067585, 32572115929299793978716596882117256697855735392491079319448452322097081876480, 4194304, 3, [], [(7995391, 4194304), (4194271, 2097152), (1685503, 1048576), (1048573, 524288), (19423, 16384), (8191, 4096), (6143, 4096), (127, 64), (43, 32), (47, 32)])] 1000 4033793 2097152 3 [] [(1685503, 1048576), (1048573, 524288), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (127, 64), (61, 32), (43, 32), (47, 32)] 971291569816812695993183721638745315750033446101694042100203520 485868094004603991273464052185839718845178782676061000688342705 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d203 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 4033793 2097152 3 [] [(1685503, 1048576), (1048573, 524288), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (127, 64), (61, 32), (43, 32), (47, 32)] 971291569816812695993183721638745315750033446101694042100203520 485868094004603991273464052185839718845178782676061000688342705 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert203.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d202 C

set_option maxHeartbeats 0 in
private def cert204 : PLift (regionCheck [] 1000 967070689 536870912 4 [] [(511705021, 268435456), (135244201, 134217728), (33554167, 16777216), (16777183, 8388608), (1048447, 524288), (19423, 16384), (823, 512), (127, 64), (47, 32)] 302885189795970979915854606202133284159886171600502509026609342691871253537937011679524751838222637061473312041861120 151511842124508469254438687227086050029475462680138747164748470861920660451403906999809231024850615109078273815459905 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d204 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 967070689 536870912 4 [] [(511705021, 268435456), (135244201, 134217728), (33554167, 16777216), (16777183, 8388608), (1048447, 524288), (19423, 16384), (823, 512), (127, 64), (47, 32)] 302885189795970979915854606202133284159886171600502509026609342691871253537937011679524751838222637061473312041861120 151511842124508469254438687227086050029475462680138747164748470861920660451403906999809231024850615109078273815459905 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert204.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert205 : PLift (regionCheck [(151511842124508469254438687227086050029475462680138747164748470861920660451403906999809231024850615109078273815459905, 967070689, 302885189795970979915854606202133284159886171600502509026609342691871253537937011679524751838222637061473312041861120, 536870912, 4, [], [(511705021, 268435456), (135244201, 134217728), (33554167, 16777216), (16777183, 8388608), (1048447, 524288), (19423, 16384), (823, 512), (127, 64), (47, 32)])] 1000 241767673 134217728 4 [] [(135244201, 134217728), (33554167, 16777216), (16777183, 8388608), (7995391, 4194304), (1048447, 524288), (19423, 16384), (823, 512), (127, 64), (47, 32)] 2313495577041042361815671979078742501624477559751139909962057570787806487753332946595180261230510080 1157276718995513564205825917872097898014792791224359759340658216041786661115006916573769775033783755 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d205 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 241767673 134217728 4 [] [(135244201, 134217728), (33554167, 16777216), (16777183, 8388608), (7995391, 4194304), (1048447, 524288), (19423, 16384), (823, 512), (127, 64), (47, 32)] 2313495577041042361815671979078742501624477559751139909962057570787806487753332946595180261230510080 1157276718995513564205825917872097898014792791224359759340658216041786661115006916573769775033783755 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert205.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d204 C

set_option maxHeartbeats 0 in
private def cert206 : PLift (regionCheck [(1157276718995513564205825917872097898014792791224359759340658216041786661115006916573769775033783755, 241767673, 2313495577041042361815671979078742501624477559751139909962057570787806487753332946595180261230510080, 134217728, 4, [], [(135244201, 134217728), (33554167, 16777216), (16777183, 8388608), (7995391, 4194304), (1048447, 524288), (19423, 16384), (823, 512), (127, 64), (47, 32)])] 1000 60441919 33554432 4 [] [(33554167, 16777216), (16777183, 8388608), (7995391, 4194304), (1572607, 1048576), (1048447, 524288), (19423, 16384), (823, 512), (127, 64), (43, 32), (47, 32)] 17106061057175984237872703623026608575977826833206054259997464222442648504468479518221271040 8556941520882759063405801169043084501750968170711879612055663784370219770938695675194012755 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d206 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 60441919 33554432 4 [] [(33554167, 16777216), (16777183, 8388608), (7995391, 4194304), (1572607, 1048576), (1048447, 524288), (19423, 16384), (823, 512), (127, 64), (43, 32), (47, 32)] 17106061057175984237872703623026608575977826833206054259997464222442648504468479518221271040 8556941520882759063405801169043084501750968170711879612055663784370219770938695675194012755 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert206.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d205 C

set_option maxHeartbeats 0 in
private def cert207 : PLift (regionCheck [(8556941520882759063405801169043084501750968170711879612055663784370219770938695675194012755, 60441919, 17106061057175984237872703623026608575977826833206054259997464222442648504468479518221271040, 33554432, 4, [], [(33554167, 16777216), (16777183, 8388608), (7995391, 4194304), (1572607, 1048576), (1048447, 524288), (19423, 16384), (823, 512), (127, 64), (43, 32), (47, 32)])] 1000 4328551 4194304 3 [] [(4194271, 2097152), (1572607, 1048576), (1048447, 524288), (524287, 262144), (19423, 16384), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 3800534806699323894363668202631214738231342006348890570766853875957760 1901136734832209609115609896723442929161365839202123243136922045036005 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d207 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 4328551 4194304 3 [] [(4194271, 2097152), (1572607, 1048576), (1048447, 524288), (524287, 262144), (19423, 16384), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 3800534806699323894363668202631214738231342006348890570766853875957760 1901136734832209609115609896723442929161365839202123243136922045036005 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert207.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d206 C

set_option maxHeartbeats 0 in
private def cert208 : PLift (regionCheck [] 1000 26587806 16777216 4 [] [(16777183, 8388608), (7995391, 4194304), (1132447, 1048576), (1048447, 524288), (131071, 65536), (19423, 16384), (6143, 4096), (127, 64), (47, 32)] 87527543604660591104254249510884675735455303841394820519725169852391295549440 43783784318686206771229421345132247907607013231384709495995889673044835123515 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d208 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 26587806 16777216 4 [] [(16777183, 8388608), (7995391, 4194304), (1132447, 1048576), (1048447, 524288), (131071, 65536), (19423, 16384), (6143, 4096), (127, 64), (47, 32)] 87527543604660591104254249510884675735455303841394820519725169852391295549440 43783784318686206771229421345132247907607013231384709495995889673044835123515 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert208.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert209 : PLift (regionCheck [] 1000 56914043 33554432 4 [] [(2096893, 1048576), (1685503, 1048576), (524287, 262144), (131071, 65536), (19423, 16384), (6143, 4096), (127, 64), (61, 32), (43, 32), (47, 32)] 2036450729169089895671787913156855259265378668929571590940443551989760 1018690981252936783818925604872096245442326748013978812159563435267535 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d209 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 56914043 33554432 4 [] [(2096893, 1048576), (1685503, 1048576), (524287, 262144), (131071, 65536), (19423, 16384), (6143, 4096), (127, 64), (61, 32), (43, 32), (47, 32)] 2036450729169089895671787913156855259265378668929571590940443551989760 1018690981252936783818925604872096245442326748013978812159563435267535 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert209.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert210 : PLift (regionCheck [(1018690981252936783818925604872096245442326748013978812159563435267535, 56914043, 2036450729169089895671787913156855259265378668929571590940443551989760, 33554432, 4, [], [(2096893, 1048576), (1685503, 1048576), (524287, 262144), (131071, 65536), (19423, 16384), (6143, 4096), (127, 64), (61, 32), (43, 32), (47, 32)])] 1000 28457022 16777216 4 [] [(2096893, 1048576), (1685503, 1048576), (524287, 262144), (131071, 65536), (19423, 16384), (6143, 4096), (127, 64), (61, 32), (43, 32), (47, 32)] 2036450729169089895671787913156855259265378668929571590940443551989760 1018690981252936783818925604872096245442326748013978812159563435267535 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d210 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 28457022 16777216 4 [] [(2096893, 1048576), (1685503, 1048576), (524287, 262144), (131071, 65536), (19423, 16384), (6143, 4096), (127, 64), (61, 32), (43, 32), (47, 32)] 2036450729169089895671787913156855259265378668929571590940443551989760 1018690981252936783818925604872096245442326748013978812159563435267535 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert210.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d209 C

set_option maxHeartbeats 0 in
private def cert211 : PLift (regionCheck [] 1000 8067585 4194304 3 [] [(7995391, 4194304), (4194271, 2097152), (1685503, 1048576), (1048447, 524288), (524287, 262144), (19423, 16384), (6143, 4096), (127, 64), (43, 32), (47, 32)] 32568201959844999396702053043335113735752984587436353686356032993568447528960 16291549262296466378347876373027904340446742724639519984343694130389608679195 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d211 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 8067585 4194304 3 [] [(7995391, 4194304), (4194271, 2097152), (1685503, 1048576), (1048447, 524288), (524287, 262144), (19423, 16384), (6143, 4096), (127, 64), (43, 32), (47, 32)] 32568201959844999396702053043335113735752984587436353686356032993568447528960 16291549262296466378347876373027904340446742724639519984343694130389608679195 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert211.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert212 : PLift (regionCheck [] 1000 8067585 4194304 3 [] [(4194271, 2097152), (1685503, 1048576), (1048447, 524288), (524287, 262144), (19423, 16384), (6143, 4096), (127, 64), (61, 32), (43, 32), (47, 32)] 4073371506968638860571445783188005508141812757577909086428286817402880 2037617580215459929145163303836911082953509431200990668792019568572645 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d212 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 8067585 4194304 3 [] [(4194271, 2097152), (1685503, 1048576), (1048447, 524288), (524287, 262144), (19423, 16384), (6143, 4096), (127, 64), (61, 32), (43, 32), (47, 32)] 4073371506968638860571445783188005508141812757577909086428286817402880 2037617580215459929145163303836911082953509431200990668792019568572645 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert212.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert213 : PLift (regionCheck [(1018690981252936783818925604872096245442326748013978812159563435267535, 28457022, 2036450729169089895671787913156855259265378668929571590940443551989760, 16777216, 4, [], [(2096893, 1048576), (1685503, 1048576), (524287, 262144), (131071, 65536), (19423, 16384), (6143, 4096), (127, 64), (61, 32), (43, 32), (47, 32)]), (16291549262296466378347876373027904340446742724639519984343694130389608679195, 8067585, 32568201959844999396702053043335113735752984587436353686356032993568447528960, 4194304, 3, [], [(7995391, 4194304), (4194271, 2097152), (1685503, 1048576), (1048447, 524288), (524287, 262144), (19423, 16384), (6143, 4096), (127, 64), (43, 32), (47, 32)]), (2037617580215459929145163303836911082953509431200990668792019568572645, 8067585, 4073371506968638860571445783188005508141812757577909086428286817402880, 4194304, 3, [], [(4194271, 2097152), (1685503, 1048576), (1048447, 524288), (524287, 262144), (19423, 16384), (6143, 4096), (127, 64), (61, 32), (43, 32), (47, 32)])] 1000 2016897 1048576 3 [] [(1685503, 1048576), (1048447, 524288), (524287, 262144), (131071, 65536), (19423, 16384), (6143, 4096), (127, 64), (61, 32), (43, 32), (47, 32)] 971174856320390966673464616311962006312850658607240800412631040 485809710487343314045554830347612513105020975325864892562263995 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d213 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 2016897 1048576 3 [] [(1685503, 1048576), (1048447, 524288), (524287, 262144), (131071, 65536), (19423, 16384), (6143, 4096), (127, 64), (61, 32), (43, 32), (47, 32)] 971174856320390966673464616311962006312850658607240800412631040 485809710487343314045554830347612513105020975325864892562263995 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert213.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d210 C
  · exact d211 C
  · exact d212 C

set_option maxHeartbeats 0 in
private def cert214 : PLift (regionCheck [] 1000 4033793 2097152 3 [] [(2096893, 1048576), (524287, 262144), (131071, 65536), (19423, 16384), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 1208214711545680043281883586842188009797294262683192440326717440 604383962089024335061358896941800901833059180561517132962423345 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d214 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 4033793 2097152 3 [] [(2096893, 1048576), (524287, 262144), (131071, 65536), (19423, 16384), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 1208214711545680043281883586842188009797294262683192440326717440 604383962089024335061358896941800901833059180561517132962423345 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert214.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert215 : PLift (regionCheck [(604383962089024335061358896941800901833059180561517132962423345, 4033793, 1208214711545680043281883586842188009797294262683192440326717440, 2097152, 3, [], [(2096893, 1048576), (524287, 262144), (131071, 65536), (19423, 16384), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)])] 1000 2016897 1048576 3 [] [(1048447, 524288), (524287, 262144), (131071, 65536), (19423, 16384), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 576192555057947632680471014196324663906374982561442037760 288228327382000099700537365016622642086677374840546052165 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d215 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 2016897 1048576 3 [] [(1048447, 524288), (524287, 262144), (131071, 65536), (19423, 16384), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 576192555057947632680471014196324663906374982561442037760 288228327382000099700537365016622642086677374840546052165 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert215.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d214 C

set_option maxHeartbeats 0 in
private def cert216 : PLift (regionCheck [(302228441927925990543291566447575053680753554968675895556810545, 6593932, 604180532227332380990292213239896938130963240964381523302154240, 4194304, 3, [], [(1048447, 524288), (1048573, 524288), (131071, 65536), (19423, 16384), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)]), (453324358193547130384572725599311803499584438525385159272628145, 2129657, 906233917585765551562291555593379780475767840127993089401815040, 2097152, 3, [], [(1572607, 1048576), (1048573, 524288), (131071, 65536), (19423, 16384), (8191, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)]), (2610035674958744945330392989268690293823410653811890068779118564538095, 10274261, 5217685069065215388856567607006062516658867669247474631534251689902080, 8388608, 4, [], [(7995391, 4194304), (1132447, 1048576), (1048573, 524288), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (127, 64), (47, 32)]), (1005505478146809973752407676390751855669254026284456269107527293025615, 34549980, 2010091788902173141608677684666269985925957216841240226902539585454080, 33554432, 4, [], [(2069503, 1048576), (1685503, 1048576), (1048573, 524288), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (127, 64), (61, 32)]), (485868094004603991273464052185839718845178782676061000688342705, 4033793, 971291569816812695993183721638745315750033446101694042100203520, 2097152, 3, [], [(1685503, 1048576), (1048573, 524288), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (127, 64), (61, 32), (43, 32), (47, 32)]), (1901136734832209609115609896723442929161365839202123243136922045036005, 4328551, 3800534806699323894363668202631214738231342006348890570766853875957760, 4194304, 3, [], [(4194271, 2097152), (1572607, 1048576), (1048447, 524288), (524287, 262144), (19423, 16384), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)]), (43783784318686206771229421345132247907607013231384709495995889673044835123515, 26587806, 87527543604660591104254249510884675735455303841394820519725169852391295549440, 16777216, 4, [], [(16777183, 8388608), (7995391, 4194304), (1132447, 1048576), (1048447, 524288), (131071, 65536), (19423, 16384), (6143, 4096), (127, 64), (47, 32)]), (485809710487343314045554830347612513105020975325864892562263995, 2016897, 971174856320390966673464616311962006312850658607240800412631040, 1048576, 3, [], [(1685503, 1048576), (1048447, 524288), (524287, 262144), (131071, 65536), (19423, 16384), (6143, 4096), (127, 64), (61, 32), (43, 32), (47, 32)]), (288228327382000099700537365016622642086677374840546052165, 2016897, 576192555057947632680471014196324663906374982561442037760, 1048576, 3, [], [(1048447, 524288), (524287, 262144), (131071, 65536), (19423, 16384), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)])] 1000 1008449 524288 3 [] [(524287, 262144), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 549567126894178473973407373752751365739049511813120 274909773581306541675962032431417746520975666715195 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d216 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1008449 524288 3 [] [(524287, 262144), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 549567126894178473973407373752751365739049511813120 274909773581306541675962032431417746520975666715195 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert216.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d195 C
  · exact d198 C
  · exact d199 C
  · exact d200 C
  · exact d203 C
  · exact d207 C
  · exact d208 C
  · exact d213 C
  · exact d215 C

set_option maxHeartbeats 0 in
private def cert217 : PLift (regionCheck [(211693446416964358497949535187715941455237749227035764165, 1314922, 423193066930608345526274401343558683684623598472669429760, 1048576, 3, [], [(524287, 262144), (770047, 524288), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32)]), (1122107692899498552914120489153535027504586958803063661350602049828165, 2062369, 2243188605533436802311435019889647859397220440029929369087481971998720, 1048576, 3, [], [(1685503, 1048576), (1572607, 1048576), (1048447, 524288), (770047, 524288), (131071, 65536), (19423, 16384), (127, 64), (61, 32), (43, 32)]), (274909773581306541675962032431417746520975666715195, 1008449, 549567126894178473973407373752751365739049511813120, 524288, 3, [], [(524287, 262144), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)])] 1000 504225 262144 3 [] [(131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 1048216108120305011698546168809416514852618240 524349780904936688638020840553776360125228485 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d217 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 504225 262144 3 [] [(131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 1048216108120305011698546168809416514852618240 524349780904936688638020840553776360125228485 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert217.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d187 C
  · exact d188 C
  · exact d216 C

set_option maxHeartbeats 0 in
private def cert218 : PLift (regionCheck [(137437845422773860395600280538390875528783763431835, 6609273, 274750020531629387226329333398973781541049472122880, 4194304, 3, [], [(262111, 131072), (131071, 65536), (19423, 16384), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)]), (148449190821777530856998718190020179091413561616835, 2302579, 296762558802155792471998802943971528352954455162880, 2097152, 3, [], [(283111, 262144), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (127, 64), (61, 32), (47, 32)]), (20295806354135536557244648371105871167369543286244839083417219069128005, 65891939, 40573060167150160817594642265052269003128621193177859249732536615567360, 33554432, 4, [], [(63963007, 33554432), (1572607, 1048576), (770047, 524288), (131071, 65536), (19423, 16384), (8191, 4096), (823, 512), (127, 64), (43, 32)]), (340084441223396109815789561703642515471830857228216597867762235, 13623523, 679857969251754584654577720660821651104613072451949548231720960, 8388608, 4, [], [(1685503, 1048576), (770047, 524288), (499711, 262144), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (127, 64), (43, 32)]), (137375437866088273247436663188336193531743271389916808645, 17250982, 274625288114543713586199345552734890476191909647157821440, 16777216, 4, [], [(524287, 262144), (499711, 262144), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (43, 32), (47, 32)]), (262023353365786817615994032253968138694538051467835, 1017645, 523806167821013858005903903108091145470031565946880, 524288, 3, [], [(499711, 262144), (131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (43, 32), (47, 32)]), (524349780904936688638020840553776360125228485, 504225, 1048216108120305011698546168809416514852618240, 262144, 3, [], [(131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)])] 1000 252113 131072 3 [] [(131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 1048216108120305011698546168809416514852618240 524349780904936688638020840553776360125228485 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d218 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 252113 131072 3 [] [(131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 1048216108120305011698546168809416514852618240 524349780904936688638020840553776360125228485 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert218.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d173 C
  · exact d175 C
  · exact d176 C
  · exact d177 C
  · exact d182 C
  · exact d183 C
  · exact d217 C

set_option maxHeartbeats 0 in
private def cert219 : PLift (regionCheck [] 1000 689889 524288 3 [] [(524287, 262144), (499711, 262144), (524221, 262144), (19423, 16384), (6143, 4096), (823, 512), (127, 64), (43, 32), (47, 32)] 287894087960200513403755225566337002901593594884496567859937280 144013146319840075624114049884556472746065789414212383941651345 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d219 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 689889 524288 3 [] [(524287, 262144), (499711, 262144), (524221, 262144), (19423, 16384), (6143, 4096), (823, 512), (127, 64), (43, 32), (47, 32)] 287894087960200513403755225566337002901593594884496567859937280 144013146319840075624114049884556472746065789414212383941651345 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert219.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert220 : PLift (regionCheck [(144013146319840075624114049884556472746065789414212383941651345, 689889, 287894087960200513403755225566337002901593594884496567859937280, 524288, 3, [], [(524287, 262144), (499711, 262144), (524221, 262144), (19423, 16384), (6143, 4096), (823, 512), (127, 64), (43, 32), (47, 32)])] 1000 344945 262144 3 [] [(262111, 131072), (19423, 16384), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 2096176304104838464556345622245588543251415040 1048575546251831910915460174549601937337654885 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d220 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 344945 262144 3 [] [(262111, 131072), (19423, 16384), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 2096176304104838464556345622245588543251415040 1048575546251831910915460174549601937337654885 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert220.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d219 C

set_option maxHeartbeats 0 in
private def cert221 : PLift (regionCheck [(1048575546251831910915460174549601937337654885, 344945, 2096176304104838464556345622245588543251415040, 262144, 3, [], [(262111, 131072), (19423, 16384), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)])] 1000 172473 131072 3 [] [(19423, 16384), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 7997254242861213773334855413890201681920 4000501872305366470371179288734932671035 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d221 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 172473 131072 3 [] [(19423, 16384), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 7997254242861213773334855413890201681920 4000501872305366470371179288734932671035 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert221.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d220 C

set_option maxHeartbeats 0 in
private def cert222 : PLift (regionCheck [] 1000 129671 65536 3 [] [(20983, 16384), (8191, 4096), (6143, 4096), (823, 512), (607, 512), (127, 64), (47, 32)] 8639537841443560019545850803391268126720 4321810780342043178077457396670189581235 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d222 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 129671 65536 3 [] [(20983, 16384), (8191, 4096), (6143, 4096), (823, 512), (607, 512), (127, 64), (47, 32)] 8639537841443560019545850803391268126720 4321810780342043178077457396670189581235 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert222.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert223 : PLift (regionCheck [] 1000 467835 262144 3 [] [(131071, 65536), (52201, 32768), (31231, 16384), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (47, 32)] 87983067251185921461929171225187184590669364592640 44011836789192395572810748139451052208711828016045 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d223 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 467835 262144 3 [] [(131071, 65536), (52201, 32768), (31231, 16384), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (47, 32)] 87983067251185921461929171225187184590669364592640 44011836789192395572810748139451052208711828016045 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert223.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert224 : PLift (regionCheck [] 1000 11493 8192 2 [] [(8191, 4096), (11467, 8192), (823, 512), (607, 512), (127, 64), (43, 32)] 768490867527872382431441882720501760 384474432902216386304600510868488105 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d224 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 11493 8192 2 [] [(8191, 4096), (11467, 8192), (823, 512), (607, 512), (127, 64), (43, 32)] 768490867527872382431441882720501760 384474432902216386304600510868488105 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert224.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert225 : PLift (regionCheck [] 1000 11493 8192 2 [] [(8191, 4096), (823, 512), (607, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 67011760335531250648015511224320 33528772381810097349315471428315 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d225 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 11493 8192 2 [] [(8191, 4096), (823, 512), (607, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 67011760335531250648015511224320 33528772381810097349315471428315 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert225.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert226 : PLift (regionCheck [(3373949501633846890343936978261181696145, 491291, 6744801225625638593223414404363122114560, 262144, 3, [], [(16381, 8192), (6143, 4096), (823, 512), (607, 512), (127, 64), (61, 32), (43, 32), (47, 32)]), (5060821268826399605801897044921280474695, 44678, 10116790118182956385831140199243720949760, 32768, 3, [], [(24571, 16384), (8191, 4096), (823, 512), (607, 512), (127, 64), (61, 32), (43, 32), (47, 32)]), (621609982424424758265684951421500043223431405, 193791, 1242645353272746840955863173631915098143457280, 131072, 3, [], [(155383, 131072), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)]), (618969651188703216395239973090934987660548305, 389653, 1237367165472458439865462169058747565033390080, 262144, 3, [], [(154723, 131072), (19423, 16384), (8191, 4096), (6143, 4096), (127, 64), (61, 32), (43, 32)]), (524349780904936688638020840553776360125228485, 252113, 1048216108120305011698546168809416514852618240, 131072, 3, [], [(131071, 65536), (19423, 16384), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)]), (4000501872305366470371179288734932671035, 172473, 7997254242861213773334855413890201681920, 131072, 3, [], [(19423, 16384), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (61, 32), (43, 32), (47, 32)]), (4321810780342043178077457396670189581235, 129671, 8639537841443560019545850803391268126720, 65536, 3, [], [(20983, 16384), (8191, 4096), (6143, 4096), (823, 512), (607, 512), (127, 64), (47, 32)]), (44011836789192395572810748139451052208711828016045, 467835, 87983067251185921461929171225187184590669364592640, 262144, 3, [], [(131071, 65536), (52201, 32768), (31231, 16384), (8191, 4096), (6143, 4096), (823, 512), (127, 64), (47, 32)]), (384474432902216386304600510868488105, 11493, 768490867527872382431441882720501760, 8192, 2, [], [(8191, 4096), (11467, 8192), (823, 512), (607, 512), (127, 64), (43, 32)]), (33528772381810097349315471428315, 11493, 67011760335531250648015511224320, 8192, 2, [], [(8191, 4096), (823, 512), (607, 512), (127, 64), (61, 32), (43, 32), (47, 32)])] 1000 5747 4096 2 [] [(823, 512), (607, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 8180146525333404620119080960 4093367401026748547102364965 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d226 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 5747 4096 2 [] [(823, 512), (607, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 8180146525333404620119080960 4093367401026748547102364965 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert226.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d150 C
  · exact d165 C
  · exact d169 C
  · exact d170 C
  · exact d218 C
  · exact d221 C
  · exact d222 C
  · exact d223 C
  · exact d224 C
  · exact d225 C

set_option maxHeartbeats 0 in
private def cert227 : PLift (regionCheck [(21696385691615213778371296704101794277005, 171509, 43372258595550437795417370712564322795520, 131072, 3, [], [(131071, 65536), (8191, 4096), (4937, 4096), (607, 512), (127, 64), (61, 32), (43, 32), (47, 32)]), (22525800807850197254704314402395, 6016, 45023526475435059029135421603840, 4096, 2, [], [(5503, 4096), (823, 512), (607, 512), (127, 64), (61, 32), (47, 32)]), (4093367401026748547102364965, 5747, 8180146525333404620119080960, 4096, 2, [], [(823, 512), (607, 512), (127, 64), (61, 32), (43, 32), (47, 32)])] 1000 2874 2048 2 [] [(823, 512), (607, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 8180146525333404620119080960 4093367401026748547102364965 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d227 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 2874 2048 2 [] [(823, 512), (607, 512), (127, 64), (61, 32), (43, 32), (47, 32)] 8180146525333404620119080960 4093367401026748547102364965 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert227.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d122 C
  · exact d143 C
  · exact d226 C

set_option maxHeartbeats 0 in
private def cert228 : PLift (regionCheck [] 1000 81960 65536 3 [] [(52201, 32768), (13183, 8192), (8191, 4096), (6091, 4096), (1951, 1024), (47, 32)] 1014338305639721877282130851003344680709353635840 507407245425009189330153627875380949628763479445 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d228 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 81960 65536 3 [] [(52201, 32768), (13183, 8192), (8191, 4096), (6091, 4096), (1951, 1024), (47, 32)] 1014338305639721877282130851003344680709353635840 507407245425009189330153627875380949628763479445 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert228.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert229 : PLift (regionCheck [(507407245425009189330153627875380949628763479445, 81960, 1014338305639721877282130851003344680709353635840, 65536, 3, [], [(52201, 32768), (13183, 8192), (8191, 4096), (6091, 4096), (1951, 1024), (47, 32)])] 1000 10225 8192 2 [] [(8191, 4096), (6091, 4096), (1951, 1024), (607, 512), (103, 64), (43, 32), (47, 32)] 1473833724484448047087182850462454906880 737332860714188094600677970464249236915 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d229 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 10225 8192 2 [] [(8191, 4096), (6091, 4096), (1951, 1024), (607, 512), (103, 64), (43, 32), (47, 32)] 1473833724484448047087182850462454906880 737332860714188094600677970464249236915 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert229.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d228 C

set_option maxHeartbeats 0 in
private def cert230 : PLift (regionCheck [] 1000 421305 262144 3 [] [(262111, 131072), (131071, 65536), (13183, 8192), (5503, 4096), (1951, 1024), (1523, 1024), (607, 512), (47, 32)] 603130158744757252732929514801973937929067157845442560 301703685328913333403363371152014805280705435693664985 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d230 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 421305 262144 3 [] [(262111, 131072), (131071, 65536), (13183, 8192), (5503, 4096), (1951, 1024), (1523, 1024), (607, 512), (47, 32)] 603130158744757252732929514801973937929067157845442560 301703685328913333403363371152014805280705435693664985 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert230.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert231 : PLift (regionCheck [] 1000 113486084 67108864 4 [] [(33554167, 16777216), (524287, 262144), (249727, 131072), (13183, 8192), (8191, 4096), (5503, 4096), (1523, 1024), (607, 512), (47, 32)] 42399854238339345387189611331853711875166159566040605324922184648066334720 21209620916998470095105032324164516203133508151479972628108242552628217055 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d231 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 113486084 67108864 4 [] [(33554167, 16777216), (524287, 262144), (249727, 131072), (13183, 8192), (8191, 4096), (5503, 4096), (1523, 1024), (607, 512), (47, 32)] 42399854238339345387189611331853711875166159566040605324922184648066334720 21209620916998470095105032324164516203133508151479972628108242552628217055 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert231.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert232 : PLift (regionCheck [(301703685328913333403363371152014805280705435693664985, 421305, 603130158744757252732929514801973937929067157845442560, 262144, 3, [], [(262111, 131072), (131071, 65536), (13183, 8192), (5503, 4096), (1951, 1024), (1523, 1024), (607, 512), (47, 32)]), (21209620916998470095105032324164516203133508151479972628108242552628217055, 113486084, 42399854238339345387189611331853711875166159566040605324922184648066334720, 67108864, 4, [], [(33554167, 16777216), (524287, 262144), (249727, 131072), (13183, 8192), (8191, 4096), (5503, 4096), (1523, 1024), (607, 512), (47, 32)])] 1000 11152 8192 2 [] [(8191, 4096), (5503, 4096), (1951, 1024), (1523, 1024), (607, 512), (103, 64), (47, 32)] 1331579254688509857381460014600353218560 666153789609288636445170065911141610695 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d232 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 11152 8192 2 [] [(8191, 4096), (5503, 4096), (1951, 1024), (1523, 1024), (607, 512), (103, 64), (47, 32)] 1331579254688509857381460014600353218560 666153789609288636445170065911141610695 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert232.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d230 C
  · exact d231 C

set_option maxHeartbeats 0 in
private def cert233 : PLift (regionCheck [(737332860714188094600677970464249236915, 10225, 1473833724484448047087182850462454906880, 8192, 2, [], [(8191, 4096), (6091, 4096), (1951, 1024), (607, 512), (103, 64), (43, 32), (47, 32)]), (666153789609288636445170065911141610695, 11152, 1331579254688509857381460014600353218560, 8192, 2, [], [(8191, 4096), (5503, 4096), (1951, 1024), (1523, 1024), (607, 512), (103, 64), (47, 32)])] 1000 1279 1024 2 [] [(607, 512), (127, 64), (103, 64), (61, 32), (43, 32), (47, 32)] 9927362288025976480727040 4973714946569560810573955 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d233 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 1279 1024 2 [] [(607, 512), (127, 64), (103, 64), (61, 32), (43, 32), (47, 32)] 9927362288025976480727040 4973714946569560810573955 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert233.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d229 C
  · exact d232 C

set_option maxHeartbeats 0 in
private def cert234 : PLift (regionCheck [(404558537956446420598603602507051595, 125973, 808734438632577848271150411499438080, 65536, 3, [], [(19423, 16384), (5503, 4096), (761, 512), (103, 64), (61, 32), (47, 32)]), (31002911035914318448151972973205, 16057, 61969613319993705089548324700160, 8192, 2, [], [(8191, 4096), (761, 512), (607, 512), (103, 64), (61, 32), (43, 32), (47, 32)]), (10004533114440686748814109577355, 12442, 19998313944185960685271315906560, 8192, 2, [], [(1951, 1024), (1031, 1024), (607, 512), (127, 64), (103, 64), (47, 32)]), (101947797150567244226946139363514695, 15769, 203775606584586544446274119432929280, 8192, 2, [], [(8191, 4096), (2063, 2048), (1213, 1024), (127, 64), (103, 64), (61, 32), (47, 32)]), (11770609765098499540554330666665, 4429, 23525148380079221193720327045120, 4096, 2, [], [(1951, 1024), (1213, 1024), (127, 64), (103, 64), (43, 32), (47, 32)]), (6033116230188877263226207415, 2709, 12051817817663535447602626560, 2048, 2, [], [(1213, 1024), (127, 64), (103, 64), (61, 32), (43, 32), (47, 32)]), (4093367401026748547102364965, 2874, 8180146525333404620119080960, 2048, 2, [], [(823, 512), (607, 512), (127, 64), (61, 32), (43, 32), (47, 32)]), (4973714946569560810573955, 1279, 9927362288025976480727040, 1024, 2, [], [(607, 512), (127, 64), (103, 64), (61, 32), (43, 32), (47, 32)])] 1000 640 512 2 [] [(607, 512), (127, 64), (103, 64), (61, 32), (43, 32), (47, 32)] 9927362288025976480727040 4973714946569560810573955 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d234 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 640 512 2 [] [(607, 512), (127, 64), (103, 64), (61, 32), (43, 32), (47, 32)] 9927362288025976480727040 4973714946569560810573955 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert234.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d79 C
  · exact d84 C
  · exact d86 C
  · exact d89 C
  · exact d119 C
  · exact d121 C
  · exact d227 C
  · exact d233 C

set_option maxHeartbeats 0 in
private def cert235 : PLift (regionCheck [] 1000 480441 262144 3 [] [(262111, 131072), (131071, 65536), (15607, 8192), (5503, 4096), (823, 512), (911, 512), (127, 64), (47, 32)] 579088060881408169331666084339887378395477374486446080 289677931868934633207188966675569587243674982038465245 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d235 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 480441 262144 3 [] [(262111, 131072), (131071, 65536), (15607, 8192), (5503, 4096), (823, 512), (911, 512), (127, 64), (47, 32)] 579088060881408169331666084339887378395477374486446080 289677931868934633207188966675569587243674982038465245 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert235.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert236 : PLift (regionCheck [(289677931868934633207188966675569587243674982038465245, 480441, 579088060881408169331666084339887378395477374486446080, 262144, 3, [], [(262111, 131072), (131071, 65536), (15607, 8192), (5503, 4096), (823, 512), (911, 512), (127, 64), (47, 32)])] 1000 120111 65536 3 [] [(15607, 8192), (8191, 4096), (5503, 4096), (823, 512), (911, 512), (127, 64), (47, 32)] 16855738328656385598133954917416364115230720 8431863183262572532876804939320725879587645 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d236 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 120111 65536 3 [] [(15607, 8192), (8191, 4096), (5503, 4096), (823, 512), (911, 512), (127, 64), (47, 32)] 16855738328656385598133954917416364115230720 8431863183262572532876804939320725879587645 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert236.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d235 C

set_option maxHeartbeats 0 in
private def cert237 : PLift (regionCheck [] 1000 12941 8192 2 [] [(8191, 4096), (5503, 4096), (6091, 4096), (3571, 2048), (1951, 1024), (823, 512)] 39270099147501588329703583193704448099950264320 19645545692725423838118757605710958709186980655 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d237 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 12941 8192 2 [] [(8191, 4096), (5503, 4096), (6091, 4096), (3571, 2048), (1951, 1024), (823, 512)] 39270099147501588329703583193704448099950264320 19645545692725423838118757605710958709186980655 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert237.down
  exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

set_option maxHeartbeats 0 in
private def cert238 : PLift (regionCheck [(8431863183262572532876804939320725879587645, 120111, 16855738328656385598133954917416364115230720, 65536, 3, [], [(15607, 8192), (8191, 4096), (5503, 4096), (823, 512), (911, 512), (127, 64), (47, 32)]), (19645545692725423838118757605710958709186980655, 12941, 39270099147501588329703583193704448099950264320, 8192, 2, [], [(8191, 4096), (5503, 4096), (6091, 4096), (3571, 2048), (1951, 1024), (823, 512)])] 1000 623 512 2 [] [(127, 64), (103, 64), (61, 32), (43, 32), (47, 32), (19, 16)] 16327898500042724474880 8193929071778518633565 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d238 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 623 512 2 [] [(127, 64), (103, 64), (61, 32), (43, 32), (47, 32), (19, 16)] 16327898500042724474880 8193929071778518633565 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert238.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d236 C
  · exact d237 C

set_option maxHeartbeats 0 in
private def cert239 : PLift (regionCheck [(3796648841479504830343709185, 4558, 7588162237315855601557831680, 4096, 2, [], [(823, 512), (563, 512), (127, 64), (61, 32), (43, 32), (19, 16)]), (913208191120140719531962745578284652435, 11137, 1825265160501070210120742511725028311040, 8192, 2, [], [(8191, 4096), (5503, 4096), (1951, 1024), (2251, 2048), (127, 64), (103, 64), (19, 16)]), (95558136972054179844887742791515, 82337, 191024286438711428626508383518720, 65536, 3, [], [(15607, 8192), (383, 256), (127, 64), (103, 64), (43, 32), (47, 32), (19, 16)]), (80716532306182498423473769028035, 79940, 161357265018450248270879454658560, 65536, 3, [], [(13183, 8192), (1951, 1024), (383, 256), (127, 64), (43, 32), (47, 32), (19, 16)]), (3138274834491172636655395, 3327, 6269913024016406198353920, 2048, 2, [], [(383, 256), (127, 64), (103, 64), (61, 32), (43, 32), (47, 32), (19, 16)]), (3990443457956138574546155, 864, 7968014468020849543741440, 512, 2, [], [(487, 256), (127, 64), (103, 64), (43, 32), (47, 32), (19, 16)]), (4973714946569560810573955, 640, 9927362288025976480727040, 512, 2, [], [(607, 512), (127, 64), (103, 64), (61, 32), (43, 32), (47, 32)]), (8193929071778518633565, 623, 16327898500042724474880, 512, 2, [], [(127, 64), (103, 64), (61, 32), (43, 32), (47, 32), (19, 16)])] 1000 312 256 2 [547] [(127, 64), (103, 64), (61, 32), (43, 32), (47, 32), (19, 16)] 16327898500042724474880 8193929071778518633565 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d239 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 312 256 2 [547] [(127, 64), (103, 64), (61, 32), (43, 32), (47, 32), (19, 16)] 16327898500042724474880 8193929071778518633565 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert239.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d40 C
  · exact d42 C
  · exact d45 C
  · exact d53 C
  · exact d74 C
  · exact d78 C
  · exact d234 C
  · exact d238 C

set_option maxHeartbeats 0 in
private def cert240 : PLift (regionCheck [(29082571867286744962552391995, 14806, 58134633558680118271137546240, 8192, 2, [], [(8191, 4096), (487, 256), (103, 64), (113, 64), (43, 32), (47, 32)]), (9742388108965010343845, 225, 19389379468800735313920, 128, 2, [547], [(151, 128), (103, 64), (61, 32), (43, 32), (47, 32)]), (8193929071778518633565, 312, 16327898500042724474880, 256, 2, [547], [(127, 64), (103, 64), (61, 32), (43, 32), (47, 32), (19, 16)])] 1000 25 16 1 [137, 547] [(13, 8), (19, 16), (11, 8)] 292719329280 163905456715 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d240 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 25 16 1 [137, 547] [(13, 8), (19, 16), (11, 8)] 292719329280 163905456715 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert240.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact d0 C
  · exact d37 C
  · exact d239 C

set_option maxHeartbeats 0 in
private def cert241 : PLift (regionCheck [(163905456715, 25, 292719329280, 16, 1, [137, 547], [(13, 8), (19, 16), (11, 8)])] 1000 13 8 1 [23, 137, 547] [(5, 4), (7, 4), (11, 8)] 1045426176 663584845 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
private theorem d241 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 13 8 1 [23, 137, 547] [(5, 4), (7, 4), (11, 8)] 1045426176 663584845 → False := by
  refine chunk_sound C _ ?_ 1000 _ _ _ _ _ _ _ (by decide) cert241.down
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact d240 C

set_option maxHeartbeats 0 in
theorem root_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 13 (2 ^ Nat.log2 13) 1 (keepGe 13 x0) (mkOQ x0) (succProd x0) x0.prod → False := by
  exact d241 C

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

theorem result : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  refine ⟨255, ?_⟩
  intro R hR ho hv hw he h_47 h_37 h_103 h_751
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
      have hne751 : p ≠ 751 := fun h => h_751 (h ▸ hpR)
      unfold isBad
      rw [beq_false_iff.mpr hne17]
      rw [beq_false_iff.mpr hne37]
      rw [beq_false_iff.mpr hne751]
      rfl
  have hmust : ∀ y, isMust y = true → y ∈ P := by
    intro y hy
    unfold isMust at hy
    simp only [Bool.or_eq_true] at hy
    rcases hy with h0 | h1
    · rw [Nat.eq_of_beq_eq_true h0]; exact Finset.mem_union_right _ h_47
    · rw [Nat.eq_of_beq_eq_true h1]; exact Finset.mem_union_right _ h_103
  have hmust_kill : ∀ (N Pi : ℕ) (X : List ℕ), Pi = X.prod → (∀ p ∈ P, p < N → p ∈ X) → mustKill N Pi = true → False := by
    intro N Pi X hPi hcl hm
    unfold mustKill at hm
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_false_iff, Nat.blt_eq] at hm
    rcases hm with h0 | h1
    · have hmem : 47 ∈ X := hcl 47 (Finset.mem_union_right _ h_47) h0.1
      exact h0.2 (Nat.mod_eq_zero_of_dvd (hPi ▸ List.dvd_prod hmem))
    · have hmem : 103 ∈ X := hcl 103 (Finset.mem_union_right _ h_103) h1.1
      exact h1.2 (Nat.mod_eq_zero_of_dvd (hPi ▸ List.dvd_prod hmem))
  exact excluded hp h3P hbad hmust hmust_kill E ho (by omega)
    (Finset.mem_union_left _ (by decide)) (Finset.mem_union_left _ (by decide)) (Finset.mem_union_left _ (by decide))

end OMA.H3H2_H2_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := OMA.H3H2_H2_H2.result
