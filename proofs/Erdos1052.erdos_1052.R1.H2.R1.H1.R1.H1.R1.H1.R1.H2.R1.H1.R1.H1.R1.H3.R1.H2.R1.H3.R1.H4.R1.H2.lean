import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1
open Bool renaming and_eq_true → 𝒬,or_eq_true → 𝒳,not_eq_true' → 𝒶,and_eq_false_iff → 𝓈,not_eq_false' → 𝓛,or_eq_false_iff → 𝓬,or_true → 𝔂,false_or → 𝕁
open Finset renaming mem_filter → 𝒜,mem_singleton → 𝒢,mem_insert → 𝒲,prod_filter_mul_prod_filter_not → 𝒷,prod_nonneg → 𝒹,prod_le_prod → 𝓊,prod_sdiff → 𝓍,prod_singleton → 𝓑,singleton_subset_iff → 𝓚,mem_union → 𝓢,min'_mem → 𝓥,mem_union_left → 𝓦,mem_coe → 𝓩,disjoint_left → 𝓪,prod_union → 𝓰,prod_empty → 𝓱,prod_const → 𝓲,prod_pos → 𝓸,mem_union_right → 𝓿,mem_insert_self → 𝔀,mul_prod_erase → 𝔁,mem_sdiff → 𝔏,union_subset → 𝔣,prod_insert → 𝔤,prod_dvd_prod_of_subset → 𝔥,prod_dvd_prod_of_dvd → 𝔦,prod_div_distrib → 𝔧,prod_congr → 𝔨,not_nonempty_iff_eq_empty → 𝔩,notMem_empty → 𝔪,min'_le → 𝔫,mem_insert_of_mem → 𝔬,induction_on → 𝔭,dvd_prod_of_mem → 𝔮,card_le_card_of_injOn → 𝔯
open List renaming mem_cons_of_mem → 𝒥,mem_cons → 𝒦,mem_cons_self → 𝒩,mem_map → 𝒸,pairwise_cons → 𝒿,mem_toFinset → 𝓂,map_cons → 𝓅,not_mem_nil → 𝓉,prod_cons → 𝓏,prod_pos → 𝓔,nodup_cons → 𝓘,mem_append → 𝓙,prod_toFinset → 𝓯,length → 𝓹,dvd_prod → 𝔖,toFinset_card_le → 𝔰,suffix_refl → 𝔱,suffix_cons_iff → 𝔲,suffix_cons → 𝔳,prod_nil → 𝔴,pairwise_singleton → 𝔵,nodup_nil → 𝔶,mem_filter → 𝔷,map_nil → 𝔸,map_id' → 𝔹,length_map → 𝔾,all_eq_true → 𝕀
open List.Sublist renaming refl → 𝓖,cons → 𝓾
open Nat renaming succ → 𝒞,le_of_ble_eq_true → 𝒪,pow_le_pow_right → 𝒯,eq_of_beq_eq_true → 𝒰,mul_le_mul_right → 𝒱,mul_le_mul_left → 𝒴,blt_eq → 𝒵,le_mul_of_pos_left → 𝒻,dvd_of_mod_eq_zero → 𝒽,prime_dvd_prime_iff_eq → 𝒾,prime_three → 𝓀,one_le_pow → 𝓁,mul_pos → 𝓃,cast_succ → 𝓇,cast_sub → 𝓋,cast_nonneg → 𝓌,le_mul_of_pos_right → 𝓎,mod_eq_zero_of_dvd → 𝓐,mul_dvd_mul_right → 𝓒,ble_eq → 𝓓,prime_of_mem_primeFactors → 𝓗,not_prime_one → 𝓜,le_of_dvd → 𝓣,beq_eq → 𝓧,succ_pos → 𝓨,ble_eq_true_of_le → 𝓫,log2 → 𝓭,pow_lt_pow_right → 𝓮,eq_zero_or_pos → 𝓳,coprime_primes → 𝓴,exists_eq_pow_mul_and_not_dvd → 𝓵,succ_le_of_lt → 𝓶,gcd_dvd_right → 𝓷,mul_lt_mul_of_pos_right → 𝓺,dvd_of_mul_dvd_mul_left → 𝓻,dvd_of_mem_primeFactors → 𝓼,mul_lt_mul_of_pos_left → 𝓽,mul_div_cancel_left → 𝔃,cast_pow → 𝔄,cast_one → 𝔅,cast_mul → 𝔇,cast_add → 𝔈,odd_iff → 𝔉,mem_primeFactors → 𝔊,coprime_two_left → 𝔍,succ_eq_add_one → 𝔎,sub_add_cancel → 𝔐,add_sub_cancel → 𝔑,lt_log2_self → 𝔒,log2_self_le → 𝔓,gcd_dvd_left → 𝔔,beq_refl → 𝔗,zero_le → 𝔚,mul_mod → 𝔛,le_succ → 𝔜
open Nat.Prime renaming coprime_iff_not_dvd → 𝓆,prime → 𝓠


/- Adapted from the merged proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H3.R1.H4.lean
   by @PastaPastaPasta, Apache-2.0. The exclusion of 191 prunes the search tree. -/

/-! Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H3.R1.H4 (5, 7, 11 peeled, 17 not in R, 3-weight 2).
Uses an accelerated dyadic search with exact Mersenne tail bounds up to 2^89 - 1,
gap teleportation, ordered-parent modular/trial-division bounds, and sharp child bounds,
building on the framework of @aroth01, @Raimo33, and @Saevarl. -/

namespace OMA.H3H2_H3_H4_No191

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
  | 𝒞        _, _, 0 => Nat.mod 1 v
  | 𝒞        f, b, 𝒞        e0 =>
    Nat.mod (Nat.mul (Nat.pow (powMod v f b (Nat.div (𝒞        e0) 256)) 256)
      (Nat.pow b (Nat.mod (𝒞        e0) 256))) v

def comp (fu v : ℕ) : Bool :=
  and (Nat.blt 3 v) (not (Nat.beq (powMod v fu 3 (Nat.sub v 1)) 1))

def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => or (Nat.beq v x) (memB v t)

def isBad (v : ℕ) : Bool := or (Nat.beq v 17) (or (Nat.beq v 47) (or (Nat.beq v 43) (Nat.beq v 191)))
def isMust (v : ℕ) : Bool := Nat.beq v 61
def mustKill (N Pi : ℕ) : Bool := and (Nat.blt 61 N) (not (Nat.beq (Nat.mod Pi 61) 0))

def stepP (N cw pc pw : ℕ) : ℕ :=
  cond (Nat.ble (Nat.mul (Nat.div pw pc) cw) (Nat.mul 2 N)) (Nat.div pw pc) (Nat.div (Nat.div pw pc) 2)

def genLeaf (N : ℕ) (acc : List ℕ) : ℕ → List ℕ
  | 0 => acc
  | 𝒞        y =>
    cond (and (Nat.blt N (𝒞        y)) (Nat.blt (𝒞        y) (Nat.mul 2 N)))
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
  | 𝒞        k, w, pw, acc =>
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
    cond (and (not (Nat.beq v y)) (and (Nat.beq (Nat.gcd (𝒞        v) D) 1)
        (not (Nat.beq (Nat.mod (Nat.mul (𝒞        v) S2) (Nat.pow 3 7)) 0))))
      (v :: keepR y D S2 t) (keepR y D S2 t)

def keepGe (N : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: t => cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t)

def upOkA (Pi S : ℕ) : Bool := Nat.ble (Nat.mul 4374 Pi) (Nat.mul 2188 S)

def ledgerGo (S : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | 𝒞        k, r =>
    cond (Nat.beq (Nat.mod (Nat.mul (Nat.pow 3 (𝒞        r)) S) (Nat.pow 3 7)) 0) r (ledgerGo S k (𝒞        r))

def ledgerLeftA (S : ℕ) : ℕ := ledgerGo S 6 0

def mPair (N : ℕ) : ℕ × ℕ :=
  cond (Nat.ble N 524287)
    (cond (Nat.ble N 127)
      (cond (Nat.ble N 31) (MN0, MD0) (MN1, MD1))
      (cond (Nat.ble N 8191) (MN2, MD2)
        (cond (Nat.ble N 131071) (MN3, MD3) (MN4, MD4))))
    (cond (Nat.ble N 2305843009213693951)
      (cond (Nat.ble N 2147483647) (MN5, MD5) (MN6, MD6))
      (cond (Nat.ble N 618970019642690137449562111) (MN7, MD7) (𝒞        N, Nat.sub N 3)))

def minNat (a b : ℕ) : ℕ := cond (Nat.ble a b) a b
def maxNat (a b : ℕ) : ℕ := cond (Nat.ble a b) b a

def ngap (Pi S : ℕ) : ℕ :=
  minNat (𝒞        (Nat.div (Nat.mul 2188 S) (Nat.sub (Nat.mul 4374 Pi) (Nat.mul 2188 S)))) NGAP_CAP

def pow2Go (n : ℕ) : List ℕ → ℕ → ℕ
  | [], p => p
  | s :: rest, p =>
    cond (Nat.ble (Nat.mul p s) n) (pow2Go n rest (Nat.mul p s)) (pow2Go n rest p)

def pow2Of (n : ℕ) : ℕ :=
  pow2Go n [18446744073709551616, 4294967296, 65536, 256, 16, 4, 2] 1

def fuGo (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, fu, _ => fu
  | 𝒞        k, fu, p256 =>
    cond (Nat.ble (Nat.mul 2 n) p256) fu (fuGo n k (𝒞        fu) (Nat.mul 256 p256))

def fuOf (n : ℕ) : ℕ := fuGo n 16 1 256

def liftQAux (N v1 : ℕ) : ℕ := cond (Nat.blt N v1) v1 (Nat.mul 2 v1)

def liftQ (N PN q pq : ℕ) : ℕ :=
  cond (Nat.blt N (Nat.mul 2 q)) (Nat.mul 2 q) (liftQAux N (Nat.mul (Nat.div PN pq) q))

def mod3Pair (Ljoint v : ℕ) : ℕ × ℕ :=
  cond (Nat.beq (Nat.mod (Nat.sub v 1) 3) 0)
    (cond (and (not (Nat.beq Ljoint 0)) (Nat.ble Ljoint (Nat.sub (Nat.mul 2 v) 1)))
      (𝒞        Ljoint, Nat.sub Ljoint 1)
      (Nat.mul 2 v, Nat.sub (Nat.mul 2 v) 2))
    (cond (and (not (Nat.beq Ljoint 0)) (Nat.ble Ljoint (Nat.sub v 1)))
      (𝒞        Ljoint, Nat.sub Ljoint 1)
      (v, Nat.sub v 2))

def lowMod3Loop (N PN : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], num, den => Nat.blt num den
  | [(q, pq)], num, den =>
    match mod3Pair 0 (liftQ N PN q pq) with
    | (fn, fd) => Nat.blt (Nat.mul num fn) (Nat.mul den fd)
  | (q, pq) :: (q2, pq2) :: rest, num, den =>
    cond (Nat.ble (Nat.sub (Nat.mul 2 (Nat.mul q q2)) 1) N)
      (lowMod3Loop N PN ((q2, pq2) :: rest) (Nat.mul num (𝒞        N)) (Nat.mul den (Nat.sub N 1)))
      (match mod3Pair (Nat.sub (Nat.mul 2 (Nat.mul q q2)) 1) (liftQ N PN q pq) with
       | (fn, fd) => lowMod3Loop N PN ((q2, pq2) :: rest) (Nat.mul num fn) (Nat.mul den fd))

def badSolo (F : List ℕ) (y : ℕ) : Bool :=
  or (Nat.beq (Nat.mod y 3) 0) (or (isBad y) (or (memB y F) (smallComp y)))

def gcd3Pair (F : List ℕ) (Ljoint : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, v =>
    cond (and (not (Nat.beq Ljoint 0)) (Nat.ble Ljoint (Nat.sub v 1)))
      (𝒞        Ljoint, Nat.sub Ljoint 1)
      (v, Nat.sub v 2)
  | 𝒞        k, v =>
    cond (and (not (Nat.beq Ljoint 0)) (Nat.ble Ljoint (Nat.sub v 1)))
      (𝒞        Ljoint, Nat.sub Ljoint 1)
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
      (lowGcd3Loop N PN F ((q2, pq2) :: rest) (Nat.mul num (𝒞        N)) (Nat.mul den (Nat.sub N 1)))
      (match gcd3Pair F (Nat.sub (Nat.mul 2 (Nat.mul q q2)) 1) 3 (liftQ N PN q pq) with
       | (fn, fd) => lowGcd3Loop N PN F ((q2, pq2) :: rest) (Nat.mul num fn) (Nat.mul den fd))

def lowOkFast (OQ : List (ℕ × ℕ)) (S Pi L : ℕ) : Bool :=
  and (Nat.ble 8 L)
    (match mPair L with
    | (mn, md) =>
      Nat.blt
        (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.add (Nat.pow 2 256) 1) 2188) S) mn)
          (Nat.pow (𝒞        L) (Nat.add (𝓹           OQ) (ledgerLeftA S))))
        (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 (Nat.pow 2 256)) 2187) Pi) md)
          (Nat.pow (Nat.sub L 1) (Nat.add (𝓹           OQ) (ledgerLeftA S)))))

def lowOkBoundary (OQ : List (ℕ × ℕ)) (F : List ℕ) (S Pi N PN ng : ℕ) : Bool :=
  and (Nat.ble 8 N)
    (match mPair N with
    | (mn, md) =>
      or
        (Nat.blt
          (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.add (Nat.pow 2 256) 1) 2188) S) mn)
            (Nat.pow (𝒞        N) (Nat.add (𝓹           OQ) (ledgerLeftA S))))
          (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 (Nat.pow 2 256)) 2187) Pi) md)
            (Nat.pow (Nat.sub N 1) (Nat.add (𝓹           OQ) (ledgerLeftA S)))))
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
def advFu (fu N' : ℕ) : ℕ := cond (Nat.ble (Nat.mul 2 N') (Nat.pow 256 fu)) fu (𝒞        fu)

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
  | 𝒞        f, N, PN, fu, F, OQ, S, Pi, l =>
    or (upOkA Pi S)
      (match ngap Pi S with
      | 0 => false
      | 𝒞        ng0 =>
        cond (Nat.ble (advN N) (𝒞        ng0))
          (match pow2Of (𝒞        ng0), fuOf (𝒞        ng0) with
          | 0, _ => false
          | _, 0 => false
          | 𝒞        pn0, 𝒞        fu0 =>
            or (mustKill (𝒞        ng0) Pi)
              (or (lowOkBoundary OQ (keepGe (𝒞        ng0) F) S Pi (𝒞        ng0) (𝒞        pn0) (𝒞        ng0))
                (or (isHole holes Pi (𝒞        ng0) S (𝒞        pn0) (𝒞        fu0) (keepGe (𝒞        ng0) F) OQ)
                  (search holes f (𝒞        ng0) (𝒞        pn0) (𝒞        fu0) (keepGe (𝒞        ng0) F) OQ S Pi
                    (genZ (𝒞        ng0) OQ S 7 1 (Nat.mul 2 (𝒞        pn0)) [])))))
          (or (lowOkFast OQ S Pi (maxNat N (𝒞        ng0)))
            (match firstLive fu (𝒞        ng0) F l with
            | none =>
              match advN N with
              | 0 => false
              | 𝒞        n20 =>
                match advP PN (𝒞        n20), advFu fu (𝒞        n20) with
                | 0, _ => false
                | _, 0 => false
                | 𝒞        pn0, 𝒞        fu0 =>
                  or (mustKill (𝒞        n20) Pi)
                    (or (lowOkBoundary OQ (keepGe (𝒞        n20) F) S Pi (𝒞        n20) (𝒞        pn0) (𝒞        ng0))
                      (or (isHole holes Pi (𝒞        n20) S (𝒞        pn0) (𝒞        fu0) (keepGe (𝒞        n20) F) OQ)
                        (search holes f (𝒞        n20) (𝒞        pn0) (𝒞        fu0) (keepGe (𝒞        n20) F) OQ S Pi
                          (genZ (𝒞        n20) OQ S 7 1 (Nat.mul 2 (𝒞        pn0)) []))))
            | some (y, r) =>
              and (search holes f N PN fu F (consO y PN (keepO (𝒞        y) OQ)) (Nat.mul (𝒞        y) S) (Nat.mul y Pi)
                    (keepR y (Nat.gcd (𝒞        y) Pi) (Nat.mul (𝒞        y) S) r))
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
  · intro h he; rw [he, 𝔗           ] at h; exact absurd h (by simp)
  · intro h
    cases hb : Nat.beq a b
    · rfl
    · exact absurd (𝒰                     hb) h

theorem ble_false {a b : ℕ} : Nat.ble a b = false ↔ b < a := by
  constructor
  · intro h; by_contra hlt; rw [𝓫                     (not_lt.mp hlt)] at h; exact absurd h (by simp)
  · intro h
    cases hb : Nat.ble a b
    · rfl
    · exact absurd (𝒪                     hb) (not_le.mpr h)

theorem blt_false {a b : ℕ} : Nat.blt a b = false ↔ b ≤ a := by
  constructor
  · intro h; by_contra hlt
    have h2 : Nat.blt a b = true := by rw [𝒵         ]; exact not_le.mp hlt
    rw [h2] at h; exact absurd h (by simp)
  · intro h
    cases hb : Nat.blt a b
    · rfl
    · rw [𝒵         ] at hb; exact absurd hb (not_lt.mpr h)

theorem minNat_eq (a b : ℕ) : minNat a b = min a b := by
  unfold minNat
  cases hb : Nat.ble a b
  · rw [cond_false]; have := ble_false.mp hb; omega
  · rw [cond_true]; have := 𝒪                     hb; omega

theorem maxNat_eq (a b : ℕ) : maxNat a b = max a b := by
  unfold maxNat
  cases hb : Nat.ble a b
  · rw [cond_false]; have := ble_false.mp hb; omega
  · rw [cond_true]; have := 𝒪                     hb; omega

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
    rw [𝔛          , ← Nat.pow_mod, ← 𝔛          ]

theorem prim105_coprime {p : ℕ} (hp : p.Prime) (h7 : 7 < p) : Nat.gcd p 105 = 1 := by
  have hP : (105 : ℕ) = ([3, 5, 7] : List ℕ).prod := by decide
  have hsm : ∀ a ∈ ([3, 5, 7] : List ℕ), 0 < a ∧ a ≤ 7 := by decide
  refine (𝓆                             hp).mpr fun hd => ?_
  rw [hP] at hd
  obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff (𝓠               hp)).mp hd
  have h1 := 𝓣             (hsm a ha).1 hpa
  have h2 := (hsm a ha).2
  omega

theorem prim47_coprime {p : ℕ} (hp : p.Prime) (h47 : 47 < p) : Nat.gcd p P47 = 1 := by
  have hP : P47 = ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ).prod := by decide
  have hsm : ∀ a ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ), 0 < a ∧ a ≤ 47 := by decide
  refine (𝓆                             hp).mpr fun hd => ?_
  rw [hP] at hd
  obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff (𝓠               hp)).mp hd
  have h1 := 𝓣             (hsm a ha).1 hpa
  have h2 := (hsm a ha).2
  omega

theorem prim97_coprime {p : ℕ} (hp : p.Prime) (h97 : 97 < p) : Nat.gcd p P97 = 1 := by
  have hP : P97 = ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] : List ℕ).prod := by decide
  have hsm : ∀ a ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] : List ℕ), 0 < a ∧ a ≤ 97 := by decide
  refine (𝓆                             hp).mpr fun hd => ?_
  rw [hP] at hd
  obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff (𝓠               hp)).mp hd
  have h1 := 𝓣             (hsm a ha).1 hpa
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
      · rw [cond_true, prim105_coprime hp (𝒵.mp          h7)]; rfl
    · rw [cond_true, prim47_coprime hp (𝒵.mp          h47)]; rfl
  · rw [cond_true, prim97_coprime hp (𝒵.mp          h97)]; rfl

theorem not_comp {p fu : ℕ} (hp : p.Prime) (hfu : p - 1 < 256 ^ fu) : comp fu p = false := by
  rw [comp_eq, 𝓈                    ]
  by_cases h3 : 3 < p
  · right
    have hcop : Nat.Coprime 3 p := (𝓴                  𝓀               hp).mpr (by omega)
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
    rw [memB_cons, 𝒳              , memB_iff v t, 𝒦            ]
    constructor
    · rintro (h | h)
      · exact Or.inl (𝒰                     h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ 𝔗            v)
      · exact Or.inr h

theorem firstLive_none (fu ng : ℕ) (F : List ℕ) :
    ∀ l : List ℕ, firstLive fu ng F l = none → ∀ v ∈ l, dead fu ng F v = true
  | [], _, v, hv => absurd hv 𝓉               
  | u :: r, h, v, hv => by
    rw [firstLive_cons] at h
    cases hd : dead fu ng F u
    · rw [hd, cond_false] at h; exact absurd h (by simp)
    · rw [hd, cond_true] at h
      rcases 𝒦.mp             hv with rfl | hv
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
      exact ⟨[], rfl, fun v hv => absurd hv 𝓉               , hd⟩
    · rw [hd, cond_true] at h
      obtain ⟨pre, hl, hpre, hy⟩ := firstLive_some fu ng F t y r h
      refine ⟨u :: pre, by rw [hl]; rfl, fun v hv => ?_, hy⟩
      rcases 𝒦.mp             hv with rfl | hv
      · exact hd
      · exact hpre v hv

theorem mem_keepO (y1 : ℕ) : ∀ (t : List (ℕ × ℕ)) (e : ℕ × ℕ), e ∈ keepO y1 t ↔ e ∈ t ∧ ¬ e.1 ∣ y1
  | [], e => by
    have h0 : keepO y1 [] = [] := rfl
    rw [h0]; simp
  | a :: t, e => by
    rw [keepO_cons]
    cases hd : Nat.beq (y1 % a.1) 0
    · have hna : ¬ a.1 ∣ y1 := fun hdv => beq_false_iff.mp hd (𝓐                      hdv)
      rw [cond_false, 𝒦            , 𝒦            , mem_keepO y1 t e]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, hna⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩
    · have ha : a.1 ∣ y1 := 𝒽                      (𝒰                     hd)
      rw [cond_true, 𝒦            , mem_keepO y1 t e]
      constructor
      · rintro ⟨h, h2⟩; exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd ha h2
        · exact ⟨h, h2⟩

theorem nodup_keepO (y1 : ℕ) : ∀ {t : List (ℕ × ℕ)},
    (t.map Prod.fst).Nodup → ((keepO y1 t).map Prod.fst).Nodup
  | [], _ => 𝔶             
  | a :: t, h => by
    rw [𝓅            , 𝓘              ] at h
    rw [keepO_cons]
    cases Nat.beq (y1 % a.1) 0
    · rw [cond_false, 𝓅            , 𝓘              ]
      refine ⟨fun hm => h.1 ?_, nodup_keepO y1 h.2⟩
      obtain ⟨e, he, hea⟩ := 𝒸.mp            hm
      exact 𝒸.mpr            ⟨e, ((mem_keepO y1 t e).mp he).1, hea⟩
    · rw [cond_true]; exact nodup_keepO y1 h.2

theorem mem_insOQ (e : ℕ × ℕ) : ∀ (t : List (ℕ × ℕ)) (x : ℕ × ℕ), x ∈ insOQ e t ↔ x = e ∨ x ∈ t
  | [], x => by simp [insOQ_nil]
  | a :: t, x => by
    rw [insOQ_cons]
    cases Nat.blt e.1 a.1
    · rw [cond_false, 𝒦            , 𝒦            , mem_insOQ e t x]; tauto
    · rw [cond_true, 𝒦            , 𝒦            ]

theorem pairwise_insOQ {e : ℕ × ℕ} : ∀ {t : List (ℕ × ℕ)},
    t.Pairwise (fun a b => a.1 < b.1) → (∀ a ∈ t, e.1 ≠ a.1) →
    (insOQ e t).Pairwise (fun a b => a.1 < b.1)
  | [], _, _ => 𝔵                       _ _
  | a :: t, h, hne => by
    rw [𝒿                 ] at h
    rw [insOQ_cons]
    cases hb : Nat.blt e.1 a.1
    · have hle : a.1 ≤ e.1 := blt_false.mp hb
      have hlt : a.1 < e.1 := lt_of_le_of_ne hle (Ne.symm (hne a 𝒩                 ))
      rw [cond_false, 𝒿                 ]
      refine ⟨fun b hb' => ?_, pairwise_insOQ h.2 (fun b hb' => hne b (𝒥                    _ hb'))⟩
      rcases (mem_insOQ e t b).mp hb' with rfl | hb'
      · exact hlt
      · exact h.1 b hb'
    · have hlt : e.1 < a.1 := 𝒵.mp          hb
      rw [cond_true, 𝒿                 ]
      refine ⟨fun b hb' => ?_, 𝒿.mpr                  h⟩
      rcases 𝒦.mp             hb' with rfl | hb'
      · exact hlt
      · exact lt_trans hlt (h.1 b hb')

theorem mem_sortOQ : ∀ (t : List (ℕ × ℕ)) (x : ℕ × ℕ), x ∈ sortOQ t ↔ x ∈ t
  | [], x => by simp [sortOQ_nil]
  | a :: t, x => by rw [sortOQ_cons, mem_insOQ, mem_sortOQ t x, 𝒦            ]

theorem pairwise_sortOQ : ∀ (t : List (ℕ × ℕ)),
    (t.map Prod.fst).Nodup → (sortOQ t).Pairwise (fun a b => a.1 < b.1)
  | [], _ => List.Pairwise.nil
  | a :: t, h => by
    rw [𝓅            , 𝓘              ] at h
    rw [sortOQ_cons]
    refine pairwise_insOQ (pairwise_sortOQ t h.2) fun b hb heq => ?_
    exact h.1 (𝒸.mpr            ⟨b, (mem_sortOQ t b).mp hb, heq.symm⟩)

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
          rw [𝒬               , 𝒬               , 𝒶                , 𝒶                , beq_false_iff, beq_false_iff]
          exact ⟨h1, by rw [h2]; rfl, fun h0 => h3 (𝒽                      h0)⟩
        rw [hb] at hd; exact absurd hd (by simp)
      rw [cond_false, 𝒦            , mem_keepR y D S2 t v]
      constructor
      · rintro ⟨h, h2⟩; exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd h2 hna
        · exact ⟨h, h2⟩
    · rw [𝒬               , 𝒬               , 𝒶                , 𝒶                , beq_false_iff, beq_false_iff] at hd
      have ha : a ≠ y ∧ Nat.gcd (a + 1) D = 1 ∧ ¬ 3 ^ 7 ∣ (a + 1) * S2 :=
        ⟨hd.1, 𝒰                     hd.2.1, fun h0 => hd.2.2 (𝓐                      h0)⟩
      rw [cond_true, 𝒦            , 𝒦            , mem_keepR y D S2 t v]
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
      rw [cond_false, 𝒦            , mem_keepGe N t x]
      constructor
      · rintro ⟨h, h2⟩; exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd h2 hna
        · exact ⟨h, h2⟩
    · have ha : N ≤ a := 𝒪                     hd
      rw [cond_true, 𝒦            , 𝒦            , mem_keepGe N t x]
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
    rw [h0, 𝒬               ] at h
    rw [𝒰                     h.1, eqL_eq s t h.2]

theorem eqP_eq : ∀ (s t : List (ℕ × ℕ)), eqP s t = true → s = t
  | [], [], _ => rfl
  | [], b :: t, h => by have h0 : eqP [] (b :: t) = false := rfl; rw [h0] at h; exact absurd h (by simp)
  | a :: s, [], h => by have h0 : eqP (a :: s) [] = false := rfl; rw [h0] at h; exact absurd h (by simp)
  | (a1, a2) :: s, (b1, b2) :: t, h => by
    have h0 : eqP ((a1, a2) :: s) ((b1, b2) :: t) = (Nat.beq a1 b1 && (Nat.beq a2 b2 && eqP s t)) := rfl
    rw [h0, 𝒬               , 𝒬               ] at h
    rw [𝒰                     h.1, 𝒰                     h.2.1, eqP_eq s t h.2.2]

theorem isHole_mem : ∀ (hs : List Hole) (Pi N S PN fu : ℕ) (F : List ℕ)
    (OQ : List (ℕ × ℕ)), isHole hs Pi N S PN fu F OQ = true → (Pi, N, S, PN, fu, F, OQ) ∈ hs
  | [], Pi, N, S, PN, fu, F, OQ, h => by
    have h0 : isHole [] Pi N S PN fu F OQ = false := rfl
    rw [h0] at h; exact absurd h (by simp)
  | (a1, a2, a3, a4, a5, a6, a7) :: t, Pi, N, S, PN, fu, F, OQ, h => by
    have h0 : isHole ((a1, a2, a3, a4, a5, a6, a7) :: t) Pi N S PN fu F OQ =
        ((Nat.beq a1 Pi && (Nat.beq a2 N && (Nat.beq a3 S && (Nat.beq a4 PN && (Nat.beq a5 fu &&
          (eqL a6 F && eqP a7 OQ)))))) || isHole t Pi N S PN fu F OQ) := rfl
    rw [h0, 𝒳              ] at h
    rcases h with h | h
    · simp only [𝒬               ] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      rw [𝒰                     h1, 𝒰                     h2, 𝒰                     h3,
        𝒰                     h4, 𝒰                     h5, eqL_eq _ _ h6, eqP_eq _ _ h7]
      exact 𝒩                 
    · exact 𝒥                    _ (isHole_mem t _ _ _ _ _ _ _ h)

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
  rw [𝔷              , 𝒬               , 𝒶                , 𝕀               ]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx hd => ?_⟩
    have h4 := h3 x hx; rw [bne_iff_ne] at h4
    exact h4 (𝓐                      hd)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx => ?_⟩
    rw [bne_iff_ne]; exact fun h0 => h3 x hx (𝒽                      h0)

theorem succProd_cons (y : ℕ) (X : List ℕ) : succProd (y :: X) = (y + 1) * succProd X := by
  unfold succProd; rw [𝓅            , 𝓏             ]

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  𝓯                  _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [𝓯                  _ hn, 𝔹           ]

theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    𝓪.mpr                    fun q hq hqX => hTX q hq (𝓂.mp                 hqX)
  rw [← succProd_eq hn, ← 𝓰                 hdisj]
  exact 𝔥                              _ _ _
    (𝔣                   hT fun x hx => hXP x (𝓂.mp                 hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 7 ∣ 3 ^ a * s) :
    3 ^ 7 ∣ 3 ^ b * s :=
  h.trans (𝓒                     (pow_dvd_pow 3 hab) s)

theorem ledgerGo_spec (S : ℕ) : ∀ (k r c : ℕ), ¬ 3 ^ 7 ∣ 3 ^ c * S → c ≤ r + k → c ≤ ledgerGo S k r
  | 0, r, c, _, hc => by have h0 : ledgerGo S 0 r = r := rfl; rw [h0]; omega
  | k + 1, r, c, h, hc => by
    rw [ledgerGo_succ]
    cases hb : Nat.beq (3 ^ (r + 1) * S % 3 ^ 7) 0
    · rw [cond_false]; exact ledgerGo_spec S k (r + 1) c h (by omega)
    · rw [cond_true]; by_contra hlt
      exact h (pow_mul_dvd (by omega) (𝒽                      (𝒰                     hb)))

theorem ledger_spec {S c : ℕ} (h : ¬ 3 ^ 7 ∣ 3 ^ c * S) : c ≤ ledgerLeftA S := by
  refine ledgerGo_spec S 6 0 c h ?_
  by_contra hlt
  exact h (Dvd.dvd.mul_right (pow_dvd_pow 3 (by omega)) S)

-- Section 5. Candidates.

theorem pow_unique {N w a i : ℕ} (h1 : N < 2 ^ a * w) (h2 : 2 ^ a * w ≤ 2 * N)
    (h3 : N < 2 ^ i * w) (h4 : 2 ^ i * w < 2 * N) : 2 ^ a * w = 2 ^ i * w := by
  rcases Nat.lt_trichotomy a i with h | h | h
  · have h5 := 𝒱                    w (𝒯                    (by norm_num : 0 < 2) (𝓶                 h))
    have e : 2 ^ (a + 1) * w = 2 * (2 ^ a * w) := by rw [pow_succ]; ring
    rw [𝔎                  , e] at h5; omega
  · rw [h]
  · have h5 := 𝒱                    w (𝒯                    (by norm_num : 0 < 2) (𝓶                 h))
    have e : 2 ^ (i + 1) * w = 2 * (2 ^ i * w) := by rw [pow_succ]; ring
    rw [𝔎                  , e] at h5; omega

theorem stepP_inv {N c pc w pw k : ℕ} (hpw : ∃ a, pw = 2 ^ a) (h1 : N < pw * w) (h2 : pw * w ≤ 2 * N)
    (hk : pc = 2 ^ k) (hk1 : pc ≤ c) (hk2 : c < 2 * pc) (hcw : c * w ≤ N) :
    (∃ a', stepP N (c * w) pc pw = 2 ^ a') ∧ N < stepP N (c * w) pc pw * (c * w) ∧
      stepP N (c * w) pc pw * (c * w) ≤ 2 * N := by
  obtain ⟨a, rfl⟩ := hpw; subst hk
  have hka : k < a := by
    by_contra hge
    have h3 : 2 ^ a ≤ 2 ^ k := 𝒯                    (by norm_num) (not_lt.mp hge)
    have h4 : 2 ^ a * w ≤ c * w := 𝒱                    w (h3.trans hk1)
    omega
  obtain ⟨b, rfl⟩ : ∃ b, a = k + (b + 1) := ⟨a - k - 1, by omega⟩
  have hdiv : 2 ^ (k + (b + 1)) / 2 ^ k = 2 ^ (b + 1) := by
    rw [pow_add]; exact 𝔃                       _ (by positivity)
  have hlow : 2 ^ (k + (b + 1)) * w ≤ 2 ^ (b + 1) * (c * w) := by
    have e : 2 ^ (k + (b + 1)) * w = 2 ^ (b + 1) * (2 ^ k * w) := by rw [pow_add]; ring
    rw [e]; exact 𝒴                   _ (𝒱                    w hk1)
  rw [stepP_eq, hdiv]
  cases hg : Nat.ble (2 ^ (b + 1) * (c * w)) (2 * N)
  · have hgt : 2 * N < 2 ^ (b + 1) * (c * w) := ble_false.mp hg
    have hhalf : 2 ^ (b + 1) / 2 = 2 ^ b := by rw [pow_succ]; exact Nat.mul_div_cancel _ (by norm_num)
    rw [cond_false, hhalf]
    refine ⟨⟨b, rfl⟩, ?_, ?_⟩
    · have e : 2 ^ (b + 1) * (c * w) = 2 * (2 ^ b * (c * w)) := by rw [pow_succ]; ring
      rw [e] at hgt; omega
    · have h5 : 2 ^ b * (c * w) ≤ 2 ^ b * (2 * 2 ^ k * w) :=
        𝒴                   _ (𝒱                    w (Nat.le_of_lt hk2))
      have e : 2 ^ b * (2 * 2 ^ k * w) = 2 ^ (k + (b + 1)) * w := by rw [pow_add, pow_succ]; ring
      rw [e] at h5; exact h5.trans h2
  · rw [cond_true]
    exact ⟨⟨b + 1, rfl⟩, lt_of_lt_of_le h1 hlow, 𝒪                     hg⟩

theorem acc_sub_genLeaf (N : ℕ) (acc : List ℕ) (v : ℕ) : ∀ m : ℕ, v ∈ acc → v ∈ genLeaf N acc m
  | 0, h => h
  | y + 1, h => by
    rw [genLeaf_succ]
    cases (Nat.blt N (y + 1) && Nat.blt (y + 1) (2 * N))
    · rw [cond_false]; exact h
    · rw [cond_true]
      cases smallComp y
      · rw [cond_false]; exact 𝒥                    _ h
      · rw [cond_true]; exact h

theorem genLeaf_bounds (N : ℕ) (acc : List ℕ) (v : ℕ) : ∀ m : ℕ,
    v ∈ genLeaf N acc m → v ∈ acc ∨ (N ≤ v ∧ v + 1 < 2 * N)
  | 0, h => Or.inl h
  | y + 1, h => by
    rw [genLeaf_succ] at h
    cases hb : (Nat.blt N (y + 1) && Nat.blt (y + 1) (2 * N))
    · rw [hb, cond_false] at h; exact Or.inl h
    · rw [hb, cond_true] at h
      rw [𝒬               , 𝒵         , 𝒵         ] at hb
      cases hs : smallComp y
      · rw [hs, cond_false] at h
        rcases 𝒦.mp             h with rfl | h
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
    rw [𝔸           , 𝔴            , Nat.dvd_one] at hd; subst hd; rw [one_mul] at hT
    have hEq : pw * w = T := by
      rw [ha, hT]; rw [ha] at h1 h2; rw [hT] at hNT hT2; exact pow_unique h1 h2 hNT hT2
    obtain ⟨y, rfl⟩ : ∃ y, T = y + 1 := ⟨T - 1, by omega⟩
    have hg : (Nat.blt N (y + 1) && Nat.blt (y + 1) (2 * N)) = true := by
      rw [𝒬               , 𝒵         , 𝒵         ]; exact ⟨hNT, hT2⟩
    rw [𝔑                 ] at hTp ⊢
    rw [gen_nil, hEq, genLeaf_succ, hg, cond_true, not_smallComp hTp, cond_false]
    exact 𝒩                 
  | e :: t, hl, w, pw, acc, hpw, h1, h2, d, hd, hle, T, i, hT, hNT, hT2, hTp => by
    have he := hl e 𝒩                 
    have ht : ∀ x ∈ t, x.1.Prime ∧ ∃ k, x.2 = 2 ^ k ∧ x.2 ≤ x.1 ∧ x.1 < 2 * x.2 :=
      fun x hx => hl x (𝒥                    _ hx)
    rw [𝓅            , 𝓏             ] at hd; rw [gen_cons]
    by_cases hcd : e.1 ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd' : d' ∣ (t.map Prod.fst).prod := 𝓻                           he.1.pos hd
      have hd'0 : 0 < d' := by
        rcases 𝓳                  d' with h0 | h0
        · rw [h0, mul_zero, zero_mul, mul_zero] at hT; omega
        · exact h0
      have hcw : e.1 * w ≤ N := (𝒱                    w (𝓎                       e.1 hd'0)).trans hle
      have hg : Nat.ble (e.1 * w) N = true := 𝓫                     hcw
      obtain ⟨k, hk, hk1, hk2⟩ := he.2
      obtain ⟨hpw', h1', h2'⟩ := stepP_inv hpw h1 h2 hk hk1 hk2 hcw
      rw [hg, cond_true]
      refine mem_gen N t ht (e.1 * w) (stepP N (e.1 * w) e.2 pw) _ hpw' h1' h2' d' hd' ?_ T i ?_ hNT hT2 hTp
      · have e2 : d' * (e.1 * w) = e.1 * d' * w := by ring
        rw [e2]; exact hle
      · rw [hT]; ring
    · have hcop : Nat.Coprime d e.1 := ((𝓆                             he.1).mpr hcd).symm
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
      rcases 𝓳                  d with h0 | h0
      · rw [h0, mul_zero, mul_zero] at hT; omega
      · exact h0
    have hw0 : 0 < w := by
      rcases 𝓳                  w with h0 | h0
      · rw [h0, mul_zero, zero_mul, mul_zero] at hT; omega
      · exact h0
    have hzj : 0 < 3 ^ j := by positivity
    have hwN : w ≤ N := by
      have h3 : w ≤ 3 ^ j * w := 𝒻                      w hzj
      exact (h3.trans (𝓎                       _ hd0)).trans hle
    have hguard : (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 7) 0)) = true := by
      rw [𝒬               , 𝒶                , beq_false_iff]
      refine ⟨𝓫                     hwN, fun h0 => hled ?_⟩
      have e : 3 ^ j * w * S = 3 ^ j * (w * S) := by ring
      rw [e]; exact Dvd.dvd.mul_left (𝒽                      h0) _
    rw [genZ_succ, hguard, cond_true]
    rcases j with _ | j
    · apply acc_sub_genZ
      rw [pow_zero, one_mul] at hT hle
      refine mem_gen N OQ hOQ w pw acc hpw h1 h2 d hd ?_ T i ?_ hNT hT2 hTp
      · rw [mul_comm]; exact hle
      · rw [hT, mul_comm d w]
    · have hZw : 3 * w ≤ N := by
        have h3 : 3 * w ≤ 3 ^ (j + 1) * w :=
          𝒱                    w (Nat.le_self_pow (by omega) 3)
        exact (h3.trans (𝓎                       _ hd0)).trans hle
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
  obtain ⟨i, u, hu, hiu⟩ := 𝓵                                 (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hiu; omega
  obtain ⟨j, d, hd, hjd⟩ := 𝓵                                 (n := u) hu0 3 (by norm_num)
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
      exact hec ▸ 𝔖             (𝒸.mpr            ⟨e, he, rfl⟩))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 7 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 7 ≤ j)).trans hjdvd).trans
      (𝔮                      (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hpw : p + 1 = 2 ^ i * (3 ^ j * 1 * d) := by rw [hiu, hjd]; ring
  have hwN : 3 ^ j * 1 * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * 1 * d) ≤ 2 ^ i * (3 ^ j * 1 * d) :=
      𝒱                    _ (𝒯                    (by norm_num) hi1)
    omega
  have hled : ¬ 3 ^ 7 ∣ 3 ^ j * 1 * S := fun h2 => by
    rw [mul_one, b.hS] at h2
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := 𝓒                     hjdvd _
    have h4 := prod_mul_dvd b.xP b.nd (T := {p}) (𝓚.mpr                           hp)
      (fun q hq => (𝒢.mp                    hq) ▸ hpX)
    rw [𝓑                    ] at h4
    exact C.led (h2.trans (h3.trans h4))
  obtain ⟨kp, hkp⟩ := b.pn
  have hmem := mem_genZ N OQ S
    (fun e he => ⟨(C.hP _ (b.xP _ (b.oq e he).1)).1, (b.oq e he).2⟩) 7 1 (2 * PN) []
    ⟨kp + 1, by rw [hkp, pow_succ]; ring⟩ (by have := b.pn2; omega) (by have := b.pn1; omega)
    j d hjL hdD hwN hled (p + 1) i hpw (by omega) hpN' (by simpa using hpp)
  rwa [𝔑                 ] at hmem

theorem live_of_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N fu ng : ℕ} {F : List ℕ}
    (hfu : 2 * N ≤ 256 ^ fu) (hng : ∀ q ∈ P, q ∉ X → ng ≤ q) (hfX : ∀ x ∈ F, x ∈ X)
    {p : ℕ} (hp : p ∈ P) (hpb : p + 1 < 2 * N) (hd : dead fu ng F p = true) : p ∈ X := by
  rw [dead_eq, 𝒳              , 𝒳              , 𝒳              ] at hd
  rcases hd with hlt | hd | hd | hd
  · by_contra hpX
    have := hng p hp hpX
    rw [𝒵         ] at hlt; omega
  · rw [not_comp (C.hP p hp).1 (by omega)] at hd; exact absurd hd (by simp)
  · rw [C.hbad p hp] at hd; exact absurd hd (by simp)
  · exact hfX p ((memB_iff p F).mp hd)

-- Section 6. Upper bound, gap teleportation, and Mersenne tail.

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hchk : upOkA Pi S = true) : False := by
  have hXP := b.xP; have hXn := b.nd
  rw [upOkA_eq, b.hS, b.hPi, 𝓓         ] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (𝓂.mp                 hx)
  have h1 := 𝓍                 hF (f := fun p => p + 1)
  have h2 := 𝓍                 hF (f := fun p => p)
  rw [succProd_eq hXn] at h1; rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    𝓊                   (fun _ _ => 𝔚           _) (fun i _ => 𝔜           i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := 𝓸               fun p _ => 𝓨            p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact 𝓔             (fun a ha => by obtain ⟨x, -, rfl⟩ := 𝒸.mp            ha; exact 𝓨            x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (4374 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          𝒴                   _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          𝓺                           (Nat.lt_succ_self _) (𝓃           hpos (𝓃           (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem ngap_bounds (Pi S : ℕ) : 1 ≤ ngap Pi S ∧ ngap Pi S ≤ NGAP_CAP := by
  rw [ngap_eq, minNat_eq]
  exact ⟨le_min (𝓨            _) (by decide), min_le_right _ _⟩

theorem ngap_le {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hup : upOkA Pi S = false)
    {q : ℕ} (hqP : q ∈ P) (hqX : q ∉ X) : ngap Pi S ≤ q := by
  have hlt : 2188 * S < 4374 * Pi := by
    rw [upOkA_eq] at hup; exact ble_false.mp hup
  have hF : X.toFinset ⊆ P := fun x hx => b.xP x (𝓂.mp                 hx)
  have h1 := 𝓍                 hF (f := fun p => p + 1)
  have h2 := 𝓍                 hF (f := fun p => p)
  rw [succProd_eq b.nd, ← b.hS] at h1
  rw [prod_eq b.nd, ← b.hPi] at h2
  have hqS : q ∈ P \ X.toFinset := 𝔏.mpr                ⟨hqP, fun h => hqX (𝓂.mp                 h)⟩
  have hrest_le : ∏ p ∈ (P \ X.toFinset).erase q, p ≤ ∏ p ∈ (P \ X.toFinset).erase q, (p + 1) :=
    𝓊                   (fun _ _ => 𝔚           _) (fun i _ => 𝔜           i)
  have hq_ineq : (∏ p ∈ P \ X.toFinset, p) * (q + 1) ≤ q * ∏ p ∈ P \ X.toFinset, (p + 1) := by
    rw [← 𝔁                     _ _ hqS, ← 𝔁                     _ _ hqS]
    calc q * (∏ p ∈ (P \ X.toFinset).erase q, p) * (q + 1)
        = q * (q + 1) * (∏ p ∈ (P \ X.toFinset).erase q, p) := by ring
      _ ≤ q * (q + 1) * (∏ p ∈ (P \ X.toFinset).erase q, (p + 1)) :=
          𝒴                   _ hrest_le
      _ = q * ((q + 1) * ∏ p ∈ (P \ X.toFinset).erase q, (p + 1)) := by ring
  have hSpos : 0 < S := by
    rw [b.hS]; unfold succProd
    exact 𝓔             (fun a ha => by obtain ⟨x, -, rfl⟩ := 𝒸.mp            ha; exact 𝓨            x)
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
      𝓃           (𝓃           (by norm_num) hSpos) (𝓸               fun p _ => 𝓨            p)
    rw [h1', h2'] at hE; omega
  have hgt2 : 2188 * S * ∏ p ∈ P \ X.toFinset, (p + 1) < 4374 * Pi * ∏ p ∈ P \ X.toFinset, p :=
    Nat.lt_of_mul_lt_mul_left hgt
  have hqpos : 0 < q := (C.hP q hqP).1.pos
  have hmul : 2188 * S * (q + 1) * ∏ p ∈ P \ X.toFinset, p <
      4374 * Pi * q * ∏ p ∈ P \ X.toFinset, p :=
    calc 2188 * S * (q + 1) * ∏ p ∈ P \ X.toFinset, p
        = 2188 * S * ((∏ p ∈ P \ X.toFinset, p) * (q + 1)) := by ring
      _ ≤ 2188 * S * (q * ∏ p ∈ P \ X.toFinset, (p + 1)) := 𝒴                   _ hq_ineq
      _ = q * (2188 * S * ∏ p ∈ P \ X.toFinset, (p + 1)) := by ring
      _ < q * (4374 * Pi * ∏ p ∈ P \ X.toFinset, p) := 𝓽                          hgt2 hqpos
      _ = 4374 * Pi * q * ∏ p ∈ P \ X.toFinset, p := by ring
  have hq_strict : 2188 * S * (q + 1) < 4374 * Pi * q :=
    Nat.lt_of_mul_lt_mul_right hmul
  have hdiv_lt : 2188 * S / (4374 * Pi - 2188 * S) < q := by
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 4374 * Pi - 2188 * S)]
    have hsub : q * (4374 * Pi - 2188 * S) + q * (2188 * S) = q * (4374 * Pi) := by
      rw [Nat.mul_sub_left_distrib, 𝔐                  (𝒴                   q (by omega))]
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
    have hle := 𝒪                     hb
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
    · rw [cond_true]; exact 𝒪                     hb

theorem fuOf_spec {n : ℕ} (hn : n ≤ NGAP_CAP) : 2 * n ≤ 256 ^ fuOf n := by
  unfold fuOf
  have h : 2 * n ≤ 256 ^ (1 + 16) := by unfold NGAP_CAP at hn; omega
  simpa using fuGo_spec n 16 1 h

-- Mersenne prime tail bound up to 2^89 - 1.

theorem mersenne_dvd {a : ℕ} (ha : 1 ≤ a) : ∀ b : ℕ, 2 ^ a - 1 ∣ 2 ^ (a * b) - 1
  | 0 => by simp
  | b + 1 => by
    have ih := mersenne_dvd ha b
    have h1 : 1 ≤ 2 ^ (a * b) := 𝓁              _ _ (by norm_num)
    have h2 : 1 ≤ 2 ^ a := 𝓁              _ _ (by norm_num)
    have h12 : 1 ≤ 2 ^ a * 2 ^ (a * b) := 𝓃           h2 h1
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
  have ha_lt : a < k := lt_of_le_of_ne (𝓣             (by omega) ha_dvd) fun he =>
    hnp (he ▸ ha_prime)
  obtain ⟨b, hb⟩ := ha_dvd
  have hdvd : 2 ^ a - 1 ∣ 2 ^ k - 1 := hb ▸ mersenne_dvd (by omega) b
  have hd1 : 1 < 2 ^ a - 1 := by
    have : 4 ≤ 2 ^ a := le_trans (by norm_num) (𝒯                    (by norm_num) ha2)
    omega
  have hdlt : 2 ^ a - 1 < 2 ^ k - 1 := by
    have : 2 ^ a < 2 ^ k := 𝓮                    (by norm_num) ha_lt
    have : 1 ≤ 2 ^ a := 𝓁              _ _ (by norm_num)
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
  induction s using 𝔭                   with
  | empty => simp
  | insert a s ha ih =>
    rw [𝔤                  ha]
    have ha1 := h1 a (𝔀                      a s)
    have hs1 := ih fun x hx => h1 x (𝔬                        hx)
    nlinarith

theorem prod_le_of_subset_one_le {s t : Finset ℕ} {f : ℕ → ℚ} (hst : s ⊆ t)
    (h1 : ∀ x ∈ t, 1 ≤ f x) : ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  have hs0 : 0 ≤ ∏ x ∈ s, f x := 𝒹                  fun x hx => le_trans zero_le_one (h1 x (hst hx))
  have hd1 : 1 ≤ ∏ x ∈ t \ s, f x := one_le_prod_rat fun x hx => h1 x (𝔏.mp                hx).1
  rw [← 𝓍                 hst]
  calc ∏ x ∈ s, f x = 1 * ∏ x ∈ s, f x := (one_mul _).symm
    _ ≤ (∏ x ∈ t \ s, f x) * ∏ x ∈ s, f x := mul_le_mul_of_nonneg_right hd1 hs0

theorem mPair_bound {N : ℕ} (hN : 8 ≤ N) {C : Finset ℕ} (hCp : ∀ q ∈ C, q.Prime)
    (hCN : ∀ q ∈ C, N ≤ q) (hCpow : ∀ q ∈ C, ∃ k, q + 1 = 2 ^ k) :
    ∏ q ∈ C, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((mPair N).1 : ℚ) / ((mPair N).2 : ℚ) ∧ 0 < (mPair N).2 := by
  have hsplit := 𝒷                                      C (fun q => q < 618970019642690137449562111)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsub : C.filter (fun q => q < 618970019642690137449562111) ⊆ MSET.filter (fun p => N ≤ p) := by
    intro q hq
    obtain ⟨hqC, hq89⟩ := 𝒜.mp                 hq
    obtain ⟨k, hk⟩ := hCpow q hqC
    have hq_eq : q = 2 ^ k - 1 := by omega
    have hqN := hCN q hqC
    have hk3 : 3 < k := by
      by_contra hle
      have : 2 ^ k ≤ 2 ^ 3 := 𝒯                    (by norm_num) (show k ≤ 3 by omega)
      omega
    have hk89 : k < 89 := by
      by_contra hge
      have h1 : 2 ^ 89 ≤ 2 ^ k := 𝒯                    (by norm_num) (show 89 ≤ k by omega)
      have h2 : (2 ^ 89 : ℕ) = 618970019642690137449562112 := by norm_num
      omega
    have hkm := mersenne_lt_89 (hq_eq ▸ hCp q hqC) hk3 hk89
    refine 𝒜.mpr                 ⟨?_, hqN⟩
    simp only [𝒲                , 𝒢                   ] at hkm
    rcases hkm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [hq_eq]; decide)
  have hlo : ∏ q ∈ C.filter (fun q => q < 618970019642690137449562111), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      ∏ p ∈ MSET.filter (fun p => N ≤ p), (((p : ℚ) + 1) / ((p : ℚ) - 1)) := by
    refine prod_le_of_subset_one_le hsub fun p hp => ?_
    have hpM := (𝒜.mp                 hp).1
    have hp2 : (2 : ℚ) ≤ p := by
      have : 31 ≤ p := by
        simp only [MSET, 𝒲                , 𝒢                   ] at hpM
        rcases hpM with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      exact_mod_cast (by omega : 2 ≤ p)
    rw [le_div_iff₀ (by linarith)]; linarith
  have hhi_bound : ∀ M : ℕ, 4 ≤ M → (∀ q ∈ C.filter (fun q => ¬ q < 618970019642690137449562111), M ≤ q) →
      ∏ q ∈ C.filter (fun q => ¬ q < 618970019642690137449562111), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        ((M : ℚ) + 1) / ((M : ℚ) - 3) := by
    intro M hM4 hM
    refine tail_bound _ _ M rfl hM4 hM fun q hq q' hq' hlt => ?_
    obtain ⟨k, hk⟩ := hCpow q (𝒜.mp                 hq).1
    obtain ⟨k', hk'⟩ := hCpow q' (𝒜.mp                 hq').1
    have hkk : k < k' := by
      by_contra hge
      have := 𝒯                    (by norm_num : 0 < 2) (not_lt.mp hge); omega
    have := 𝒯                    (by norm_num : 0 < 2) (𝓶                 hkk)
    rw [pow_succ] at this; omega
  have hhi0 : 0 ≤ ∏ q ∈ C.filter (fun q => ¬ q < 618970019642690137449562111), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
    𝒹                  fun q hq => B_nonneg (hCp q (𝒜.mp                 hq).1).pos
  have hlo0 : 0 ≤ ∏ p ∈ MSET.filter (fun p => N ≤ p), (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
    𝒹                  fun p hp => by
      have hpM := (𝒜.mp                 hp).1
      have : 2 ≤ p := by
        simp only [MSET, 𝒲                , 𝒢                   ] at hpM
        rcases hpM with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      exact B_nonneg (by omega)
  have hcomb : ∀ M : ℕ, 4 ≤ M → (∀ q ∈ C.filter (fun q => ¬ q < 618970019642690137449562111), M ≤ q) →
      ∏ q ∈ C, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        (∏ p ∈ MSET.filter (fun p => N ≤ p), (((p : ℚ) + 1) / ((p : ℚ) - 1))) * (((M : ℚ) + 1) / ((M : ℚ) - 3)) := by
    intro M hM4 hM
    rw [← hsplit]
    exact mul_le_mul hlo (hhi_bound M hM4 hM) hhi0 hlo0
  have hhi89 : ∀ q ∈ C.filter (fun q => ¬ q < 618970019642690137449562111), 618970019642690137449562111 ≤ q :=
    fun q hq => not_lt.mp (𝒜.mp                 hq).2
  unfold mPair
  cases h524 : Nat.ble N 524287
  · rw [cond_false]
    have hgt524 := ble_false.mp h524
    cases h61 : Nat.ble N 2305843009213693951
    · rw [cond_false]
      have hgt61 := ble_false.mp h61
      have hfil : MSET.filter (fun p => N ≤ p) = ∅ := by
        ext p; simp only [MSET, 𝒜                , 𝒲                , 𝒢                   , 𝔪                  , iff_false, not_and]
        rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> omega
      cases h89 : Nat.ble N 618970019642690137449562111
      · rw [cond_false]
        have hgt89 := ble_false.mp h89
        refine ⟨?_, by change 0 < N - 3; omega⟩
        have hc := hcomb N (by omega) (fun q hq => hCN q (𝒜.mp                 hq).1)
        rw [hfil, 𝓱                , one_mul] at hc
        change ∏ q ∈ C, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N + 1 : ℕ) : ℚ) / ((N - 3 : ℕ) : ℚ)
        have e : ((N + 1 : ℕ) : ℚ) / ((N - 3 : ℕ) : ℚ) = ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
          rw [𝔈           , 𝔅           , 𝓋            (by omega : 3 ≤ N)]; norm_num
        rw [e]; exact hc
      · rw [cond_true]
        refine ⟨?_, by unfold MD7; omega⟩
        have hc := hcomb 618970019642690137449562111 (by omega) hhi89
        rw [hfil, 𝓱                , one_mul] at hc
        exact hc.trans (by unfold MN7 MD7; norm_num)
    · rw [cond_true]
      have hle61 := 𝒪                     h61
      cases h31 : Nat.ble N 2147483647
      · rw [cond_false]
        have hgt31 := ble_false.mp h31
        have hfil : MSET.filter (fun p => N ≤ p) = {2305843009213693951} := by
          ext p; simp only [MSET, 𝒜                , 𝒲                , 𝒢                   ]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h⟩ <;> first | rfl | omega
          · rintro rfl; exact ⟨by decide, hle61⟩
        refine ⟨?_, by unfold MD6; omega⟩
        have hc := hcomb 618970019642690137449562111 (by omega) hhi89
        rw [hfil] at hc
        exact hc.trans (by unfold MN6 MD6; norm_num)
      · rw [cond_true]
        have hle31 := 𝒪                     h31
        have hfil : MSET.filter (fun p => N ≤ p) = {2147483647, 2305843009213693951} := by
          ext p; simp only [MSET, 𝒜                , 𝒲                , 𝒢                   ]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h⟩ <;> first | tauto | omega
          · rintro (rfl | rfl) <;> exact ⟨by decide, by omega⟩
        refine ⟨?_, by unfold MD5; omega⟩
        have hc := hcomb 618970019642690137449562111 (by omega) hhi89
        rw [hfil] at hc
        exact hc.trans (by unfold MN5 MD5; norm_num)
  · rw [cond_true]
    have hle524 := 𝒪                     h524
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
            ext p; simp only [MSET, 𝒜                , 𝒲                , 𝒢                   ]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h⟩ <;> first | tauto | omega
            · rintro (rfl | rfl | rfl) <;> exact ⟨by decide, by omega⟩
          refine ⟨?_, by unfold MD4; omega⟩
          have hc := hcomb 618970019642690137449562111 (by omega) hhi89
          rw [hfil] at hc
          exact hc.trans (by unfold MN4 MD4; norm_num)
        · rw [cond_true]
          have hle131 := 𝒪                     h131
          have hfil : MSET.filter (fun p => N ≤ p) = {131071, 524287, 2147483647, 2305843009213693951} := by
            ext p; simp only [MSET, 𝒜                , 𝒲                , 𝒢                   ]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h⟩ <;> first | tauto | omega
            · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨by decide, by omega⟩
          refine ⟨?_, by unfold MD3; omega⟩
          have hc := hcomb 618970019642690137449562111 (by omega) hhi89
          rw [hfil] at hc
          exact hc.trans (by unfold MN3 MD3; norm_num)
      · rw [cond_true]
        have hle8191 := 𝒪                     h8191
        have hfil : MSET.filter (fun p => N ≤ p) = {8191, 131071, 524287, 2147483647, 2305843009213693951} := by
          ext p; simp only [MSET, 𝒜                , 𝒲                , 𝒢                   ]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h⟩ <;> first | tauto | omega
          · rintro (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨by decide, by omega⟩
        refine ⟨?_, by unfold MD2; omega⟩
        have hc := hcomb 618970019642690137449562111 (by omega) hhi89
        rw [hfil] at hc
        exact hc.trans (by unfold MN2 MD2; norm_num)
    · rw [cond_true]
      have hle127 := 𝒪                     h127
      cases h31 : Nat.ble N 31
      · rw [cond_false]
        have hgt31 := ble_false.mp h31
        have hfil : MSET.filter (fun p => N ≤ p) = {127, 8191, 131071, 524287, 2147483647, 2305843009213693951} := by
          ext p; simp only [MSET, 𝒜                , 𝒲                , 𝒢                   ]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h⟩ <;> first | tauto | omega
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact ⟨by decide, by omega⟩
        refine ⟨?_, by unfold MD1; omega⟩
        have hc := hcomb 618970019642690137449562111 (by omega) hhi89
        rw [hfil] at hc
        exact hc.trans (by unfold MN1 MD1; norm_num)
      · rw [cond_true]
        have hle31 := 𝒪                     h31
        have hfil : MSET.filter (fun p => N ≤ p) = MSET := by
          ext p; simp only [MSET, 𝒜                , 𝒲                , 𝒢                   ]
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
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := 𝓸               fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 2188 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E; push_cast at h; exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← 𝔧                      ]
    refine 𝔨                 rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]; field_simp; rw [pow_succ] at hcast; linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x 𝒩                 
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast 𝓔             (fun a ha => h a (𝒥                    _ ha))
    have ih := weight_list t (fun a ha => h a (𝒥                    _ ha))
    unfold succProd at ih ⊢
    rw [𝓅            , 𝓏             , ih, 𝓅            , 𝓏             , 𝓏             ]
    push_cast; field_simp

theorem base_ratio_eq {S Pi mn md : ℕ} (hPi : 0 < Pi) (hmd : 0 < md) :
    (((2 ^ 256 + 1) * 2188 * S * mn : ℕ) : ℚ) / (((2 * 2 ^ 256 * 2187 * Pi * md : ℕ) : ℚ)) =
      (1 + 1 / (2 : ℚ) ^ 256) * (2188 / 2187) * ((S : ℚ) / Pi) * ((mn : ℚ) / md) / 2 := by
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hmdq : (0 : ℚ) < md := by exact_mod_cast hmd
  simp only [𝔇           , 𝔈           , 𝔄           , Nat.cast_ofNat, 𝔅           ]
  field_simp

theorem contra_from_bound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi mn md : ℕ} (b : Base P X N PN fu F OQ S Pi) (hmd : 0 < md)
    {B : ℚ} (hQle : ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤ ((mn : ℚ) / md) * B)
    (_hB0 : 0 ≤ B)
    (hlt : (((2 ^ 256 + 1) * 2188 * S * mn : ℕ) : ℚ) / (((2 * 2 ^ 256 * 2187 * Pi * md : ℕ) : ℚ)) * B < 1) :
    False := by
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (b.xP x hx)).1.pos
  have hPipos : 0 < Pi := b.hPi ▸ 𝓔             hXpos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x; rw [𝒜                , 𝓂                ]; exact ⟨fun h => h.2, fun h => ⟨b.xP x h, h⟩⟩
  have hsplitP := 𝒷                                      P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, 𝓯                  _ b.nd, weight_list X hXpos, ← b.hS, ← b.hPi] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 256 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (S : ℚ) / Pi := div_nonneg (𝓌               _) (𝓌               _)
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    𝒹                  fun p _ => by positivity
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
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (𝒢.mpr                    h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (𝒜.mp                 hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (𝒜.mp                 hq).2
  have hQL : ∀ q ∈ P.filter (fun p => p ∉ X), L ≤ q := fun q hq => by
    by_contra hlt; exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1; rw [h1] at this; exact 𝓜                 this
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
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by rw [← hRdef] at hq; exact (𝒜.mp                 hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by rw [← hRdef] at hq; exact (𝒜.mp                 hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ OQ.map Prod.fst := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by by_contra hcX; exact hRg q hq (𝒜.mpr                 ⟨hcP, hcX⟩)
    have hop : g q ∈ opens X := mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr (fun e => C.hc547 q hqP (e ▸ (hg q).1)),
      fun x hx hcx => hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (b.xP x hx) (hg q).1 hcx) ▸ hx)⟩
    obtain ⟨e, he, hec⟩ := b.op _ hop
    exact 𝒸.mpr            ⟨e, he, hec⟩
  have hβL : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((L : ℚ) + 1) / ((L : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQL q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hL2 : (2 : ℚ) ≤ L := by exact_mod_cast (by omega : 2 ≤ L)
  have hBL1 : (1 : ℚ) ≤ ((L : ℚ) + 1) / ((L : ℚ) - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ OQ.length := by
    have hlen : (OQ.map Prod.fst).toFinset.card ≤ OQ.length :=
      (𝔰                     _).trans (le_of_eq (𝔾               _))
    refine (𝔯                            g (t := (OQ.map Prod.fst).toFinset) ?_ ?_).trans hlen
    · intro q hq; obtain ⟨hqR, h1⟩ := 𝒜.mp                 (𝓩.mp              hq)
      exact 𝓩.mpr              (𝓂.mpr                 (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := 𝒜.mp                 (𝓩.mp              hq)
      obtain ⟨hqR', -⟩ := 𝒜.mp                 (𝓩.mp              hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 7 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * S := fun hd => by
    rw [b.hS] at hd
    have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
      (𝒜.mp                 (𝒜.mp                 hq).1).1
    have h1 := prod_mul_dvd b.xP b.nd (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
      (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
    have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
        ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
      rw [← 𝓲                ]
      exact 𝔦                           _ _ fun q hq => (𝒜.mp                 hq).2
    exact C.led (hd.trans ((𝓒                     h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeftA S :=
    ledger_spec hledB
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k := fun q hq => by
    obtain ⟨hq1, hzq⟩ := 𝒜.mp                 hq
    obtain ⟨-, hg1'⟩ := 𝒜.mp                 hq1
    refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
    have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
    rw [𝒢                   ] at this
    exact hzq (this ▸ hcd)
  obtain ⟨hprodC, hmd⟩ := mPair_bound hL8
    (fun q hq => (C.hP q (hRP q (𝒜.mp                 (𝒜.mp                 hq).1).1)).1)
    (fun q hq => hQL q (hRQ q (𝒜.mp                 (𝒜.mp                 hq).1).1)) hpow
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((L : ℚ) + 1) / ((L : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← 𝓲                ]
    exact 𝓊                   (fun q hq => hβ0 q (𝒜.mp                 hq).1)
      (fun q hq => hβL q (𝒜.mp                 hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((L : ℚ) + 1) / ((L : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← 𝓲                ]
    exact 𝓊                   (fun q hq => hβ0 q (𝒜.mp                 (𝒜.mp                 hq).1).1)
      (fun q hq => hβL q (𝒜.mp                 (𝒜.mp                 hq).1).1)
  have hsplit1 := 𝒷                                      R (fun q => g q ≠ 1) (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := 𝒷                                      (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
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
    · exact 𝒹                  fun q hq => hβ0 q (𝒜.mp                 (𝒜.mp                 hq).1).1
    · exact 𝒹                  fun q hq => hβ0 q (𝒜.mp                 (𝒜.mp                 hq).1).1
  refine contra_from_bound C b hmd (hpath.trans hRbound) (pow_nonneg hB0 _) ?_
  have hPipos : 0 < Pi := b.hPi ▸ 𝓔             (fun x hx => (C.hP x (b.xP x hx)).1.pos)
  have hLm1 : (0 : ℚ) < (L : ℚ) - 1 := by linarith
  have hden_pos : (0 : ℚ) < (((2 * 2 ^ 256 * 2187 * Pi * (mPair L).2 : ℕ) : ℚ)) * ((L : ℚ) - 1) ^ (OQ.length + ledgerLeftA S) :=
    mul_pos (by exact_mod_cast (show 0 < 2 * 2 ^ 256 * 2187 * Pi * (mPair L).2 by positivity)) (pow_pos hLm1 _)
  rw [div_pow, div_mul_div_comm, div_lt_one hden_pos]
  have hq := (Nat.cast_lt (α := ℚ)).mpr hnum
  have hLsub : ((L - 1 : ℕ) : ℚ) = (L : ℚ) - 1 := by rw [𝓋            (by omega)]; norm_num
  have hLadd : ((L + 1 : ℕ) : ℚ) = (L : ℚ) + 1 := by rw [𝔈           , 𝔅           ]
  rw [𝔇            (m := (2 ^ 256 + 1) * 2188 * S * (mPair L).1),
      𝔇            (m := 2 * 2 ^ 256 * 2187 * Pi * (mPair L).2),
      𝔄           , 𝔄           , hLadd, hLsub] at hq
  exact hq

theorem lowOkFast_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi L : ℕ} (b : Base P X N PN fu F OQ S Pi) (hcl : ∀ p ∈ P, p < L → p ∈ X)
    (hchk : lowOkFast OQ S Pi L = true) : False := by
  rw [lowOkFast_eq, 𝒬               , 𝓓         , 𝒵         ] at hchk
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
      (𝔍.mpr                    (𝔉.mpr           hqodd)).mul_dvd_of_dvd_of_dvd h2dvd hdvd
    obtain ⟨k, hk⟩ := h2q_dvd
    have hk4 : 4 ≤ k := by
      by_contra hlt
      have hqmod : q % 3 = 1 := by
        have h3nd : ¬ 3 ∣ q := fun hd => hq3 ((𝒾                          𝓀               hq).mp hd).symm
        omega
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl
      · omega
      · have heq : p = 2 * q - 1 := by omega
        rw [← heq, not_smallComp hp] at hsc; exact absurd hsc (by simp)
      · have h3p : 3 ∣ p := by omega
        exact hp3 ((𝒾                          𝓀               hp).mp h3p).symm
      · exact hpno3 ⟨2 * q, by omega⟩
    have h8q : 8 * q - 1 ≤ p := by
      have : 2 * q * 4 ≤ 2 * q * k := 𝒴                   _ hk4
      omega
    have hB8 : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ (((8 * q - 1 : ℕ) : ℚ) + 1) / (((8 * q - 1 : ℕ) : ℚ) - 1) :=
      B_anti (by omega) h8q
    have hqq : (8 : ℚ) ≤ q := by exact_mod_cast hq8
    have he8 : (1 + 1 / (q : ℚ)) * ((((8 * q - 1 : ℕ) : ℚ) + 1) / (((8 * q - 1 : ℕ) : ℚ) - 1)) =
        4 * ((q : ℚ) + 1) / (4 * (q : ℚ) - 1) := by
      have hsub : ((8 * q - 1 : ℕ) : ℚ) = 8 * (q : ℚ) - 1 := by rw [𝓋            (by omega)]; push_cast; ring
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
      have : 2 ^ m ≤ 2 ^ k := 𝒯                    (by norm_num) (not_lt.mp hge)
      omega
    obtain ⟨d, rfl⟩ : ∃ d, m = k + (d + 1) := ⟨m - k - 1, by omega⟩
    have hdiv : 2 ^ (k + (d + 1)) / 2 ^ k = 2 ^ (d + 1) := by
      rw [pow_add]; exact 𝔃                       _ (by positivity)
    rw [hdiv]
    cases hv1 : Nat.blt N (2 ^ (d + 1) * q)
    · rw [cond_false]
      have hv1le : 2 ^ (d + 1) * q ≤ N := blt_false.mp hv1
      have hgt2 : N < 2 * (2 ^ (d + 1) * q) := by
        have h1 : 2 ^ (k + (d + 1)) * 2 = 2 * (2 ^ (d + 1) * 2 ^ k) := by rw [pow_add]; ring
        have h2 : 2 * (2 ^ (d + 1) * 2 ^ k) ≤ 2 * (2 ^ (d + 1) * q) :=
          𝒴                   _ (𝒴                   _ hpq1)
        omega
      have ha2 : d + 2 ≤ a := by
        by_contra hlt
        have : 2 ^ a ≤ 2 ^ (d + 1) := 𝒯                    (by norm_num) (show a ≤ d + 1 by omega)
        have : 2 ^ a * q ≤ 2 ^ (d + 1) * q := 𝒱                    q this
        omega
      have heq : 2 * (2 ^ (d + 1) * q) = 2 ^ (d + 2) * q := by rw [pow_succ]; ring
      refine ⟨⟨d + 2, by omega, heq⟩, hgt2, ?_⟩
      rw [heq]; exact 𝒱                    q (𝒯                    (by norm_num) ha2)
    · rw [cond_true]
      have hv1gt : N < 2 ^ (d + 1) * q := 𝒵.mp          hv1
      have ha1 : d + 1 ≤ a := by
        by_contra hlt
        have h1 : 2 ^ a ≤ 2 ^ d := 𝒯                    (by norm_num) (show a ≤ d by omega)
        have h2 : 2 ^ a * q < 2 ^ d * (2 * 2 ^ k) :=
          lt_of_le_of_lt (𝒱                    q h1) (𝓽                          hpq2 (by positivity))
        have e : 2 ^ d * (2 * 2 ^ k) = 2 ^ (k + (d + 1)) := by rw [pow_add, pow_succ]; ring
        rw [e] at h2; omega
      exact ⟨⟨d + 1, by omega, rfl⟩, hv1gt, 𝒱                    q (𝒯                    (by norm_num) ha1)⟩
  · rw [cond_true]
    have h2qgt : N < 2 * q := 𝒵.mp          h2q
    refine ⟨⟨1, le_refl 1, by ring⟩, h2qgt, ?_⟩
    have : 2 ^ 1 ≤ 2 ^ a := 𝒯                    (by norm_num) ha
    exact 𝒱                    q (by omega)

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
    have hsub : ((L - 1 : ℕ) : ℚ) = (L : ℚ) - 1 := by rw [𝓋            (by omega)]; norm_num
    have hLq : (3 : ℚ) ≤ L := by exact_mod_cast hL
    refine ⟨by omega, ?_, fun q hq => ?_⟩
    · rw [𝓇            , hsub, le_div_iff₀ (by linarith)]; linarith
    · rw [𝓇            , hsub]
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
      · have h2k : 1 ≤ 2 ^ k := 𝓁              _ _ (by norm_num)
        have : v ≤ 2 ^ k * v := 𝒻                      _ h2k
        omega
      · rw [𝓈                    , 𝓛                 , 𝓧         ] at hb
        rcases hb with rfl | hgt
        · exact absurd rfl hn0
        · have := ble_false.mp hgt; omega
    · rw [cond_true]
      rw [𝒬               , 𝒶                , beq_false_iff, 𝓓         ] at hb
      have hLj4 : 4 ≤ Ljoint := hLj.resolve_left hb.1
      have hL := hB Ljoint (by omega)
      refine ⟨hL.1, hL.2.1, fun q _ _ hq => hL.2.2 q ?_⟩
      rcases hq with ⟨k, hk⟩ | ⟨_, hle⟩
      · have h2k : 1 ≤ 2 ^ k := 𝓁              _ _ (by norm_num)
        have : v ≤ 2 ^ k * v := 𝒻                      _ h2k
        omega
      · exact hle
  · rw [cond_true]
    have hv03 : 3 ∣ v - 1 := 𝒽                      (𝒰                     hm3)
    have hsolo_ge : ∀ q : ℕ, q.Prime → q ≠ 3 → (∃ k, q + 1 = 2 ^ k * v) → 2 * v - 1 ≤ q := by
      intro q hqp hq3 ⟨k, hk⟩
      rcases k with _ | k
      · rw [pow_zero, one_mul] at hk
        have hqeq : q = v - 1 := by omega
        exact absurd ((𝒾                          𝓀               hqp).mp (hqeq ▸ hv03)).symm hq3
      · have h2k : 2 ^ 1 ≤ 2 ^ (k + 1) := 𝒯                    (by norm_num) (show 1 ≤ k + 1 by omega)
        have : 2 * v ≤ 2 ^ (k + 1) * v := 𝒱                    _ (by omega)
        omega
    cases hb : (!(Nat.beq Ljoint 0) && Nat.ble Ljoint (2 * v - 1))
    · rw [cond_false]
      have hL := hB (2 * v - 1) (by omega)
      have ep : (2 * v, 2 * v - 2) = ((2 * v - 1) + 1, (2 * v - 1) - 1) := Prod.ext (by omega) (by omega)
      rw [ep]
      refine ⟨hL.1, hL.2.1, fun q hqp hq3 hq => hL.2.2 q ?_⟩
      rcases hq with hs | ⟨hn0, hle⟩
      · exact hsolo_ge q hqp hq3 hs
      · rw [𝓈                    , 𝓛                 , 𝓧         ] at hb
        rcases hb with rfl | hgt
        · exact absurd rfl hn0
        · have := ble_false.mp hgt; omega
    · rw [cond_true]
      rw [𝒬               , 𝒶                , beq_false_iff, 𝓓         ] at hb
      have hLj4 : 4 ≤ Ljoint := hLj.resolve_left hb.1
      have hL := hB Ljoint (by omega)
      refine ⟨hL.1, hL.2.1, fun q hqp hq3 hq => hL.2.2 q ?_⟩
      rcases hq with hs | ⟨_, hle⟩
      · exact hb.2.trans (hsolo_ge q hqp hq3 hs)
      · exact hle

theorem badSolo_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {F : List ℕ}
    (hfX : ∀ x ∈ F, x ∈ X) {q : ℕ} (hqP : q ∈ P) (hqX : q ∉ X) : badSolo F q = false := by
  unfold badSolo
  rw [𝓬                   , 𝓬                   , 𝓬                   ]
  refine ⟨?_, C.hbad q hqP, ?_, not_smallComp (C.hP q hqP).1⟩
  · rw [beq_false_iff]
    intro h0
    have h3 : 3 ∣ q := 𝒽                      h0
    have := (𝒾                          𝓀               (C.hP q hqP).1).mp h3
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
    have hsub : ((L - 1 : ℕ) : ℚ) = (L : ℚ) - 1 := by rw [𝓋            (by omega)]; norm_num
    have hLq : (3 : ℚ) ≤ L := by exact_mod_cast hL
    refine ⟨by omega, ?_, fun q hq => ?_⟩
    · rw [𝓇            , hsub, le_div_iff₀ (by linarith)]; linarith
    · rw [𝓇            , hsub]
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
      · have : v ≤ 2 ^ a * v := 𝒻                      _ (𝓁              _ _ (by norm_num))
        omega
      · rw [𝓈                    , 𝓛                 , 𝓧         ] at hb
        rcases hb with rfl | hgt
        · exact absurd rfl hn0
        · have := ble_false.mp hgt; omega
    · rw [cond_true]
      rw [𝒬               , 𝒶                , beq_false_iff, 𝓓         ] at hb
      have hLj4 : 4 ≤ Ljoint := hLj.resolve_left hb.1
      have hL := hB Ljoint (by omega)
      refine ⟨hL.1, hL.2.1, fun q _ _ hq => hL.2.2 q ?_⟩
      rcases hq with ⟨a, ha⟩ | ⟨_, hle⟩
      · have : v ≤ 2 ^ a * v := 𝒻                      _ (𝓁              _ _ (by norm_num))
        omega
      · exact hle
  | succ k ih =>
    intro v hv
    rw [gcd3Pair_succ]
    cases hb : (!(Nat.beq Ljoint 0) && Nat.ble Ljoint (v - 1))
    · rw [cond_false]
      have hLj_gt : Ljoint ≠ 0 → v - 1 < Ljoint := by
        intro hn0
        rw [𝓈                    , 𝓛                 , 𝓧         ] at hb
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
          · have : v ≤ 2 ^ a * v := 𝒻                      _ (𝓁              _ _ (by norm_num))
            omega
          · have := hLj_gt hn0; omega
        · rw [cond_true]
          simp only [𝒬               , 𝒳              , 𝓓         , 𝓧         ] at hsh
          obtain ⟨hv8, hLj2, hsc⟩ := hsh
          set v0 := v - 1
          have hv_eq : v = v0 + 1 := by omega
          have hvq : (8 : ℚ) ≤ v0 := by exact_mod_cast hv8
          have he : ((4 * v : ℕ) : ℚ) / ((4 * v0 - 1 : ℕ) : ℚ) =
              4 * ((v0 : ℚ) + 1) / (4 * (v0 : ℚ) - 1) := by
            rw [hv_eq, 𝓋            (by omega)]; push_cast; ring
          refine ⟨by omega, ?_, fun q _ _ hq => ?_⟩
          · rw [he, le_div_iff₀ (by linarith)]; linarith
          · rw [he]
            rcases hq with ⟨a, ha⟩ | ⟨hn0, hle⟩
            · rcases a with _ | a
              · rw [pow_zero, one_mul] at ha
                have hqv : q = v0 := by omega
                rw [hqv]; unfold β_sharp; rw [if_pos ⟨hsc, hv8⟩]
              · have h2a : 2 ^ 1 ≤ 2 ^ (a + 1) := 𝒯                    (by norm_num) (show 1 ≤ a + 1 by omega)
                have : 2 * v ≤ 2 ^ (a + 1) * v := 𝒱                    _ (by omega)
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
      rw [𝒬               , 𝒶                , beq_false_iff, 𝓓         ] at hb
      have hLj4 : 4 ≤ Ljoint := hLj.resolve_left hb.1
      have hL := hB Ljoint (by omega)
      refine ⟨hL.1, hL.2.1, fun q _ _ hq => hL.2.2 q ?_⟩
      rcases hq with ⟨a, ha⟩ | ⟨_, hle⟩
      · have : v ≤ 2 ^ a * v := 𝒻                      _ (𝓁              _ _ (by norm_num))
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
  have hQP : ∀ q ∈ Q, q ∈ P := fun q hq => (𝒜.mp                 hq).1
  have hQX : ∀ q ∈ Q, q ∉ X := fun q hq => (𝒜.mp                 hq).2
  have hQN : ∀ q ∈ Q, N ≤ q := fun q hq => by by_contra hlt; exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hno3 : ∀ q ∈ Q, ¬ 3 ∣ q + 1 := fun q hq h3 => by
    have h1 := prod_mul_dvd b.xP b.nd (T := {q}) (𝓚.mpr                           (hQP q hq))
      (fun r hr => (𝒢.mp                    hr) ▸ hQX q hq)
    rw [𝓑                    , ← b.hS] at h1
    have h2 : ¬ 3 ^ 7 ∣ 3 ^ 1 * S := fun hd => by
      have h3' : 3 ^ 1 * S ∣ (q + 1) * S := 𝓒                     (by simpa using h3) S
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
      · have hm := 𝒜.mp                 (𝓥               (SQ q) h1); exact ⟨hm.1, hm.2.1, hm.2.2.1⟩
      · have hm := 𝒜.mp                 (𝓥               (SX q) h2); exact ⟨hm.1, hm.2.1, hm.2.2.1⟩
      · exact absurd rfl hg1
    have hc := 𝓗                             hmem.1
    have hcd := 𝓼                           hmem.1
    have hcP := C.s1 _ hc hmem.2.1 hmem.2.2 q (hQP q hq) hcd
    exact ⟨hc, hmem.2.1, hmem.2.2, hcd, hcP, two_mul_le hc hmem.2.1 (C.hP q (hQP q hq)).1 (C.hP q (hQP q hq)).2 hcd⟩
  have hgQ1 : ∀ q ∈ Q, g q ∈ Q → g q ≠ 1 := fun q _ hgq h1 => by
    have := (C.hP _ (hQP _ hgq)).1; rw [h1] at this; exact 𝓜                 this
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
  have hRQ : ∀ q ∈ R, q ∈ Q := fun q hq => (𝒜.mp                 hq).1
  have hRg : ∀ q ∈ R, g q ∉ Q := fun q hq => (𝒜.mp                 hq).2
  have hSQ_empty : ∀ q ∈ R, ¬ (SQ q).Nonempty := fun q hq hne => by
    have hgq : g q = (SQ q).min' hne := by dsimp only [g]; rw [dif_pos hne]
    have hm := 𝒜.mp                 (𝓥               (SQ q) hne)
    have hc := 𝓗                             hm.1
    have hcd := 𝓼                           hm.1
    have hcP := C.s1 _ hc hm.2.1 hm.2.2.1 q (hQP q (hRQ q hq)) hcd
    exact hRg q hq (hgq ▸ 𝒜.mpr                 ⟨hcP, hm.2.2.2⟩)
  refine ⟨g, R, hpath, fun q hq => ⟨hQP q (hRQ q hq), hQX q (hRQ q hq), hQN q (hRQ q hq)⟩, ?_, ?_, ?_, ?_⟩
  · intro q hq hg1
    refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
    by_cases hc3 : c = 3
    · exact hno3 q (hRQ q hq) (hc3 ▸ hcd)
    · have hpf : c ∈ (q + 1).primeFactors := 𝔊.mpr                    ⟨hc, hcd, by omega⟩
      by_cases hcX : c ∈ X
      · have hne : (SX q).Nonempty := ⟨c, 𝒜.mpr                 ⟨hpf, hc2, hc3, hcX⟩⟩
        have hgq : g q = (SX q).min' hne := by dsimp only [g]; rw [dif_neg (hSQ_empty q hq), dif_pos hne]
        have hm := 𝒜.mp                 (𝓥               (SX q) hne)
        have hcp := 𝓗                             hm.1
        rw [hgq] at hg1; rw [hg1] at hcp; exact 𝓜                 hcp
      · exact hSQ_empty q hq ⟨c, 𝒜.mpr                 ⟨hpf, hc2, hc3, hcX⟩⟩
  · intro q hq hg1
    obtain ⟨hc, hc2, hc3, hcd, hcP, -⟩ := hgdvd q (hRQ q hq) hg1
    have hcX : g q ∈ X := by by_contra hcX; exact hRg q hq (𝒜.mpr                 ⟨hcP, hcX⟩)
    have hop : g q ∈ opens X := mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr (fun e => C.hc547 q (hQP q (hRQ q hq)) (e ▸ hcd)),
      fun x hx hcx => hQX q (hRQ q hq) ((C.s3 _ hc hc2 hc3 q (hQP q (hRQ q hq)) x (b.xP x hx) hcd hcx) ▸ hx)⟩
    obtain ⟨e, he, hec⟩ := b.op _ hop
    exact 𝒸.mpr            ⟨e, he, hec⟩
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
      have hpf : c ∈ (q + 1).primeFactors := 𝔊.mpr                    ⟨hcp, hcd', by omega⟩
      have hcX : c ∈ X := by
        by_contra hcX
        exact hSQ_empty q hq ⟨c, 𝒜.mpr                 ⟨hpf, hc2', hc3', hcX⟩⟩
      have hcSX : c ∈ SX q := 𝒜.mpr                 ⟨hpf, hc2', hc3', hcX⟩
      have he_le_c : e.1 ≤ c := by rw [← hge, hgq_min]; exact 𝔫              (SX q) c hcSX
      have he_lt_c : e.1 < c := lt_of_le_of_ne he_le_c (Ne.symm hce)
      have hop : c ∈ opens X := mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr (fun heq => C.hc547 q (hQP q (hRQ q hq)) (heq ▸ hcd')),
        fun x hx hcx => hQX q (hRQ q hq) ((C.s3 _ hcp hc2' hc3' q (hQP q (hRQ q hq)) x (b.xP x hx) hcd' hcx) ▸ hx)⟩
      obtain ⟨e', he', he'c⟩ := b.op c hop
      refine ⟨e', he', he'c ▸ he_lt_c, ?_⟩
      have hqodd : q % 2 = 1 := (C.hP q (hQP q (hRQ q hq))).1.eq_two_or_odd.resolve_left (C.hP q (hQP q (hRQ q hq))).2
      have h2dvd : 2 ∣ q + 1 := ⟨(q + 1) / 2, by omega⟩
      have he_dvd : e.1 ∣ q + 1 := hge ▸ hcd
      have hcop1 : Nat.Coprime 2 e.1 := 𝔍.mpr                    (𝔉.mpr           ((hge ▸ hc).eq_two_or_odd.resolve_left (hge ▸ hc2)))
      have h2e : 2 * e.1 ∣ q + 1 := hcop1.mul_dvd_of_dvd_of_dvd h2dvd he_dvd
      have hcop2 : Nat.Coprime (2 * e.1) c := Nat.Coprime.mul_left
        ((𝓴                  Nat.prime_two hcp).mpr (Ne.symm hc2'))
        ((𝓴                  (hge ▸ hc) hcp).mpr (Ne.symm hce))
      have h2ec : 2 * e.1 * c ∣ q + 1 := hcop2.mul_dvd_of_dvd_of_dvd h2e hcd'
      have hle : 2 * e.1 * c ≤ q + 1 := 𝓣             (by omega) h2ec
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
    exact_mod_cast 𝒵.mp          h
  | [(q, pq)], num, den, hden, hpos, h => by
    have h0 : lowMod3Loop N PN [(q, pq)] num den =
        Nat.blt (num * (mod3Pair 0 (liftQ N PN q pq)).1) (den * (mod3Pair 0 (liftQ N PN q pq)).2) := by
      unfold lowMod3Loop; rcases mod3Pair 0 (liftQ N PN q pq) with ⟨fn, fd⟩; rfl
    rw [h0] at h
    have hfd : 0 < (mod3Pair 0 (liftQ N PN q pq)).2 := hpos (q, pq) [] (𝓖                 _)
    have hlt := 𝒵.mp          h
    have hsp : stepProd (mod3Step N PN) [(q, pq)] =
        ((mod3Pair 0 (liftQ N PN q pq)).1 : ℚ) / ((mod3Pair 0 (liftQ N PN q pq)).2 : ℚ) := by
      simp [stepProd, mod3Step]
    rw [hsp, div_mul_div_comm, div_lt_one (by exact_mod_cast 𝓃           hden hfd)]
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
    have hstep_pos : 0 < (mod3Step N PN ((q, pq) :: (q2, pq2) :: rest)).2 := hpos _ _ (𝓖                 _)
    have htail_pos : ∀ (e : ℕ × ℕ) (r : List (ℕ × ℕ)), (e :: r).Sublist ((q2, pq2) :: rest) →
        0 < (mod3Step N PN (e :: r)).2 := fun e r hs => hpos e r (𝓾                 _ hs)
    have hstep_def : mod3Step N PN ((q, pq) :: (q2, pq2) :: rest) =
        cond (Nat.ble (2 * (q * q2) - 1) N) (N + 1, N - 1) (mod3Pair (2 * (q * q2) - 1) (liftQ N PN q pq)) := rfl
    rw [stepProd, hstep_def]; rw [hstep_def] at hstep_pos
    cases hb : Nat.ble (2 * (q * q2) - 1) N
    · rw [hb, cond_false] at h hstep_pos; rw [cond_false]
      have ih := lowMod3Loop_lt N PN ((q2, pq2) :: rest) _ _ (𝓃           hden hstep_pos) htail_pos h
      have e : (num : ℚ) / (den : ℚ) *
          ((((mod3Pair (2 * (q * q2) - 1) (liftQ N PN q pq)).1 : ℚ) /
            ((mod3Pair (2 * (q * q2) - 1) (liftQ N PN q pq)).2 : ℚ)) *
            stepProd (mod3Step N PN) ((q2, pq2) :: rest)) =
          ((num * (mod3Pair (2 * (q * q2) - 1) (liftQ N PN q pq)).1 : ℕ) : ℚ) /
            ((den * (mod3Pair (2 * (q * q2) - 1) (liftQ N PN q pq)).2 : ℕ) : ℚ) *
            stepProd (mod3Step N PN) ((q2, pq2) :: rest) := by push_cast; ring
      rw [e]; exact ih
    · rw [hb, cond_true] at h hstep_pos; rw [cond_true]
      have ih := lowMod3Loop_lt N PN ((q2, pq2) :: rest) _ _ (𝓃           hden hstep_pos) htail_pos h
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
    exact_mod_cast 𝒵.mp          h
  | [(q, pq)], num, den, hden, hpos, h => by
    have h0 : lowGcd3Loop N PN F [(q, pq)] num den =
        Nat.blt (num * (gcd3Pair F 0 3 (liftQ N PN q pq)).1) (den * (gcd3Pair F 0 3 (liftQ N PN q pq)).2) := by
      unfold lowGcd3Loop; rcases gcd3Pair F 0 3 (liftQ N PN q pq) with ⟨fn, fd⟩; rfl
    rw [h0] at h
    have hfd : 0 < (gcd3Pair F 0 3 (liftQ N PN q pq)).2 := hpos (q, pq) [] (𝓖                 _)
    have hlt := 𝒵.mp          h
    have hsp : stepProd (gcd3Step N PN F) [(q, pq)] =
        ((gcd3Pair F 0 3 (liftQ N PN q pq)).1 : ℚ) / ((gcd3Pair F 0 3 (liftQ N PN q pq)).2 : ℚ) := by
      simp [stepProd, gcd3Step]
    rw [hsp, div_mul_div_comm, div_lt_one (by exact_mod_cast 𝓃           hden hfd)]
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
    have hstep_pos : 0 < (gcd3Step N PN F ((q, pq) :: (q2, pq2) :: rest)).2 := hpos _ _ (𝓖                 _)
    have htail_pos : ∀ (e : ℕ × ℕ) (r : List (ℕ × ℕ)), (e :: r).Sublist ((q2, pq2) :: rest) →
        0 < (gcd3Step N PN F (e :: r)).2 := fun e r hs => hpos e r (𝓾                 _ hs)
    have hstep_def : gcd3Step N PN F ((q, pq) :: (q2, pq2) :: rest) =
        cond (Nat.ble (2 * (q * q2) - 1) N) (N + 1, N - 1) (gcd3Pair F (2 * (q * q2) - 1) 3 (liftQ N PN q pq)) := rfl
    rw [stepProd, hstep_def]; rw [hstep_def] at hstep_pos
    cases hb : Nat.ble (2 * (q * q2) - 1) N
    · rw [hb, cond_false] at h hstep_pos; rw [cond_false]
      have ih := lowGcd3Loop_lt N PN F ((q2, pq2) :: rest) _ _ (𝓃           hden hstep_pos) htail_pos h
      have e : (num : ℚ) / (den : ℚ) *
          ((((gcd3Pair F (2 * (q * q2) - 1) 3 (liftQ N PN q pq)).1 : ℚ) /
            ((gcd3Pair F (2 * (q * q2) - 1) 3 (liftQ N PN q pq)).2 : ℚ)) *
            stepProd (gcd3Step N PN F) ((q2, pq2) :: rest)) =
          ((num * (gcd3Pair F (2 * (q * q2) - 1) 3 (liftQ N PN q pq)).1 : ℕ) : ℚ) /
            ((den * (gcd3Pair F (2 * (q * q2) - 1) 3 (liftQ N PN q pq)).2 : ℕ) : ℚ) *
            stepProd (gcd3Step N PN F) ((q2, pq2) :: rest) := by push_cast; ring
      rw [e]; exact ih
    · rw [hb, cond_true] at h hstep_pos; rw [cond_true]
      have ih := lowGcd3Loop_lt N PN F ((q2, pq2) :: rest) _ _ (𝓃           hden hstep_pos) htail_pos h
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
    rw [𝒿                 ] at hsort
    rcases 𝔲.mp                    hs with heq | hs'
    · injection heq with h1 h2; subst h1; subst h2
      rcases 𝒦.mp             he' with rfl | he'
      · omega
      · exact he'
    · rcases 𝒦.mp             he' with rfl | he'
      · have hem : e ∈ t := hs'.subset 𝒩                 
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
    rw [𝒿                 ] at hsort
    have hs := hstep e rest (𝔱                _)
    have hnotmem : e.1 ∉ rest.map Prod.fst := by
      intro hm; obtain ⟨b, hb, hbe⟩ := 𝒸.mp            hm
      have := hsort.1 b hb; omega
    have hpart : R.filter (fun q => g q ∈ (e :: rest).map Prod.fst) =
        R.filter (fun q => g q = e.1) ∪ R.filter (fun q => g q ∈ rest.map Prod.fst) := by
      ext q; simp only [𝓅            , 𝒦            , 𝒜                , 𝓢               ]; tauto
    have hdisj : Disjoint (R.filter (fun q => g q = e.1)) (R.filter (fun q => g q ∈ rest.map Prod.fst)) := by
      refine 𝓪.mpr                    fun q h1 h2 => ?_
      exact hnotmem ((𝒜.mp                 h1).2 ▸ (𝒜.mp                 h2).2)
    rw [hpart, 𝓰                 hdisj, stepProd]
    have hhead : ∏ q ∈ R.filter (fun q => g q = e.1), β_sharp q ≤
        ((step (e :: rest)).1 : ℚ) / ((step (e :: rest)).2 : ℚ) := by
      by_cases hne : (R.filter (fun q => g q = e.1)).Nonempty
      · obtain ⟨q, hq⟩ := hne
        have hsing : R.filter (fun q => g q = e.1) = {q} := by
          ext q'; simp only [𝒜                , 𝒢                   ]
          constructor
          · intro ⟨hq'R, hq'g⟩
            have ⟨hqR, hqg⟩ := 𝒜.mp                 hq
            exact hinj q' hq'R q hqR (hq'g ▸ hne1 e 𝒩                 ) (hq'g.trans hqg.symm)
          · rintro rfl; exact 𝒜.mp                 hq
        rw [hsing, 𝓑                    ]
        exact hs.2.2 q (𝒜.mp                 hq).1 (𝒜.mp                 hq).2
      · rw [𝔩.mp                                hne, 𝓱                ]
        exact hs.2.1
    obtain ⟨htail, htail_nn⟩ := ih hsort.2 (fun x hx => hne1 x (𝒥                    _ hx))
      (fun x r hsuf => hstep x r (hsuf.trans (𝔳                e rest)))
    have htail0 : 0 ≤ ∏ q ∈ R.filter (fun q => g q ∈ rest.map Prod.fst), β_sharp q :=
      𝒹                  fun q hq => hβ0 q (𝒜.mp                 hq).1
    have hs0 : (0 : ℚ) ≤ ((step (e :: rest)).1 : ℚ) / ((step (e :: rest)).2 : ℚ) := le_trans zero_le_one hs.2.1
    exact ⟨mul_le_mul hhead htail htail0 hs0, mul_nonneg hs0 htail_nn⟩

theorem lowOkBoundary_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu ng : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hcl : ∀ p ∈ P, p < N → p ∈ X)
    (hchk : lowOkBoundary OQ F S Pi N PN ng = true) : False := by
  rw [lowOkBoundary_eq, 𝒬               , 𝓓         , 𝒳              ] at hchk
  obtain ⟨hN8, hfast | hrest⟩ := hchk
  · exact lowOkFast_kill C b hcl hN8 (𝒵.mp          hfast)
  · rw [𝒬               , 𝓧         , 𝒳              ] at hrest
    obtain ⟨hled0, hmod_or_gcd⟩ := hrest
    obtain ⟨g, R, hpath, hRinfo, hR0pow, hR1oq, hinj, hR1dich⟩ := led0_setup C b hcl hled0
    set SOQ := sortOQ OQ
    have hSOQ_sort : SOQ.Pairwise (fun a b => a.1 < b.1) := pairwise_sortOQ OQ b.oq_nd
    have hSOQ_mem : ∀ e, e ∈ SOQ ↔ e ∈ OQ := mem_sortOQ OQ
    have hβ0 : ∀ q ∈ R, 0 ≤ β_sharp q := fun q hq => β_sharp_nonneg (C.hP q (hRinfo q hq).1).1.pos
    have hsplitR := 𝒷                                      R (fun q => g q = 1) β_sharp
    obtain ⟨hR0m, hmd⟩ := mPair_bound hN8
      (fun q hq => (C.hP q (hRinfo q (𝒜.mp                 hq).1).1).1)
      (fun q hq => (hRinfo q (𝒜.mp                 hq).1).2.2)
      (fun q hq => hR0pow q (𝒜.mp                 hq).1 (𝒜.mp                 hq).2)
    have hR0le : ∏ q ∈ R.filter (fun q => g q = 1), β_sharp q ≤ (((mPair N).1 : ℚ) / ((mPair N).2 : ℚ)) := by
      have h1 : ∏ q ∈ R.filter (fun q => g q = 1), β_sharp q ≤
          ∏ q ∈ R.filter (fun q => g q = 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
        𝓊                   (fun q hq => hβ0 q (𝒜.mp                 hq).1)
          (fun q hq => β_sharp_le_B (C.hP q (hRinfo q (𝒜.mp                 hq).1).1).1.two_le)
      exact h1.trans hR0m
    have hR1eq : R.filter (fun q => ¬ g q = 1) = R.filter (fun q => g q ∈ SOQ.map Prod.fst) := by
      ext q; simp only [𝒜                ]
      constructor
      · rintro ⟨hqR, hne⟩
        obtain ⟨e, he, heq⟩ := 𝒸.mp            (hR1oq q hqR hne)
        exact ⟨hqR, 𝒸.mpr            ⟨e, (hSOQ_mem e).mpr he, heq⟩⟩
      · rintro ⟨hqR, hm⟩
        refine ⟨hqR, fun h1 => ?_⟩
        obtain ⟨e, he, he1⟩ := 𝒸.mp            hm
        have hp := (C.hP _ (b.xP _ (b.oq e ((hSOQ_mem e).mp he)).1)).1
        rw [he1, h1] at hp; exact 𝓜                 hp
    have hne1 : ∀ e ∈ SOQ, e.1 ≠ 1 := fun e he => (C.hP _ (b.xP _ (b.oq e ((hSOQ_mem e).mp he)).1)).1.ne_one
    have hge2 : ∀ e ∈ SOQ, 2 ≤ e.1 := fun e he => (C.hP _ (b.xP _ (b.oq e ((hSOQ_mem e).mp he)).1)).1.two_le
    have hPipos : 0 < Pi := b.hPi ▸ 𝓔             (fun x hx => (C.hP x (b.xP x hx)).1.pos)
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
          (by have h1 : N < 2 ^ (N + 1) := lt_trans Nat.lt_two_pow_self (𝓮                    (by norm_num) (by omega))
              have h2 : 2 ^ (N + 1) ≤ 2 ^ (N + 1) * e.1 := 𝓎                       _ hep.pos
              omega)
        omega
      refine ⟨hlift4, fun q hq hge ⟨a, ha1, haeq⟩ => ?_⟩
      have hqN := (hRinfo q hq).2.2
      obtain ⟨⟨b0, hb1, hbeq⟩, -, hble⟩ := liftQ_spec b.pn b.pn1 b.pn2 ⟨k, hk⟩ hk1 hk2 ha1 (by omega)
      have hb_le_a : b0 ≤ a := by
        by_contra hgt
        have : 2 ^ a < 2 ^ b0 := 𝓮                    (by norm_num) (by omega)
        have : 2 ^ a * e.1 < 2 ^ b0 * e.1 := 𝓺                           this hep.pos
        omega
      refine ⟨a - b0, ?_⟩
      rw [hbeq, haeq, ← mul_assoc, ← pow_add, 𝔐                  hb_le_a]
    have hjoint_ok : ∀ (e : ℕ × ℕ) (rest : List (ℕ × ℕ)), (e :: rest) <:+ SOQ →
        ∀ q ∈ R, g q = e.1 →
          (∃ a', q + 1 = 2 ^ a' * liftQ N PN e.1 e.2) ∨
          match rest with
          | [] => False
          | e2 :: _ => 2 * (e.1 * e2.1) - 1 ≤ q := by
      intro e rest hsuf q hq hge
      have he : e ∈ SOQ := hsuf.subset 𝒩                 
      rcases hR1dich q hq e ((hSOQ_mem e).mp he) hge with hsolo | ⟨e', he', hlt, hle⟩
      · exact Or.inl ((hlq_ok e he).2 q hq hge hsolo)
      · right
        have he'r := suffix_mem_gt hSOQ_sort hsuf e' ((hSOQ_mem e').mpr he') hlt
        cases rest with
        | nil => exact absurd he'r 𝓉               
        | cons e2 t =>
          have hsort_suf : (e :: e2 :: t).Pairwise (fun a b => a.1 < b.1) := hSOQ_sort.sublist hsuf.sublist
          have hsort_r := (𝒿.mp                  hsort_suf).2
          have he2le : e2.1 ≤ e'.1 := by
            rcases 𝒦.mp             he'r with rfl | hm
            · exact le_refl _
            · exact le_of_lt ((𝒿.mp                  hsort_r).1 e' hm)
          have hmul : 2 * (e.1 * e2.1) ≤ 2 * e.1 * e'.1 := by
            rw [← mul_assoc]; exact 𝒴                   _ he2le
          omega
    rcases hmod_or_gcd with hmod | hgcd
    · have hstep_ok : ∀ (e : ℕ × ℕ) (rest : List (ℕ × ℕ)), (e :: rest) <:+ SOQ →
          0 < (mod3Step N PN (e :: rest)).2 ∧
          (1 : ℚ) ≤ ((mod3Step N PN (e :: rest)).1 : ℚ) / ((mod3Step N PN (e :: rest)).2 : ℚ) ∧
          (∀ q ∈ R, g q = e.1 → β_sharp q ≤ ((mod3Step N PN (e :: rest)).1 : ℚ) / ((mod3Step N PN (e :: rest)).2 : ℚ)) := by
        intro e rest hsuf
        have he : e ∈ SOQ := hsuf.subset 𝒩                 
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
          have he2 : e2 ∈ SOQ := hsuf.subset (𝒥                    _ 𝒩                 )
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
            have hsub : ((N - 1 : ℕ) : ℚ) = (N : ℚ) - 1 := by rw [𝓋            (by omega)]; norm_num
            have hNq : (8 : ℚ) ≤ N := by exact_mod_cast hN8
            refine ⟨by omega, ?_, fun q' hq' _ => ?_⟩
            · rw [𝓇            , hsub, le_div_iff₀ (by linarith)]; linarith
            · rw [𝓇            , hsub]
              exact (β_sharp_le_B (C.hP q' (hRinfo q' hq').1).1.two_le).trans (B_anti (by omega) (hRinfo q' hq').2.2)
      obtain ⟨hR1le, hsp0⟩ := list_prod_bound_suffix hinj hβ0 (mod3Step N PN) SOQ hSOQ_sort hne1 hstep_ok
      have hstep_pos_sub : ∀ (e : ℕ × ℕ) (r : List (ℕ × ℕ)), (e :: r).Sublist SOQ → 0 < (mod3Step N PN (e :: r)).2 := by
        intro e r hs
        have he : e ∈ SOQ := hs.subset 𝒩                 
        have hlv4 := (hlq_ok e he).1
        cases r with
        | nil => exact (mod3Pair_spec (Ljoint := 0) hlv4 (Or.inl rfl)).1
        | cons e2 t =>
          have he2 : e2 ∈ SOQ := hs.subset (𝒥                    _ 𝒩                 )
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
        exact mul_le_mul hR0le hR1le (𝒹                  fun q hq => hβ0 q (𝒜.mp                 hq).1)
          (div_nonneg (𝓌               _) (𝓌               _))
      exact contra_from_bound C b hmd (hpath.trans hRle) hsp0 hlt
    · rw [𝒬               ] at hgcd
      have hstep_ok : ∀ (e : ℕ × ℕ) (rest : List (ℕ × ℕ)), (e :: rest) <:+ SOQ →
          0 < (gcd3Step N PN F (e :: rest)).2 ∧
          (1 : ℚ) ≤ ((gcd3Step N PN F (e :: rest)).1 : ℚ) / ((gcd3Step N PN F (e :: rest)).2 : ℚ) ∧
          (∀ q ∈ R, g q = e.1 → β_sharp q ≤ ((gcd3Step N PN F (e :: rest)).1 : ℚ) / ((gcd3Step N PN F (e :: rest)).2 : ℚ)) := by
        intro e rest hsuf
        have he : e ∈ SOQ := hsuf.subset 𝒩                 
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
          have he2 : e2 ∈ SOQ := hsuf.subset (𝒥                    _ 𝒩                 )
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
            have hsub : ((N - 1 : ℕ) : ℚ) = (N : ℚ) - 1 := by rw [𝓋            (by omega)]; norm_num
            have hNq : (8 : ℚ) ≤ N := by exact_mod_cast hN8
            refine ⟨by omega, ?_, fun q' hq' _ => ?_⟩
            · rw [𝓇            , hsub, le_div_iff₀ (by linarith)]; linarith
            · rw [𝓇            , hsub]
              exact (β_sharp_le_B (C.hP q' (hRinfo q' hq').1).1.two_le).trans (B_anti (by omega) (hRinfo q' hq').2.2)
      obtain ⟨hR1le, hsp0⟩ := list_prod_bound_suffix hinj hβ0 (gcd3Step N PN F) SOQ hSOQ_sort hne1 hstep_ok
      have hstep_pos_sub : ∀ (e : ℕ × ℕ) (r : List (ℕ × ℕ)), (e :: r).Sublist SOQ → 0 < (gcd3Step N PN F (e :: r)).2 := by
        intro e r hs
        have he : e ∈ SOQ := hs.subset 𝒩                 
        have hlv4 := (hlq_ok e he).1
        cases r with
        | nil => exact (gcd3Pair_spec C b.fX 0 (Or.inl rfl) 3 _ hlv4).1
        | cons e2 t =>
          have he2 : e2 ∈ SOQ := hs.subset (𝒥                    _ 𝒩                 )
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
        exact mul_le_mul hR0le hR1le (𝒹                  fun q hq => hβ0 q (𝒜.mp                 hq).1)
          (div_nonneg (𝓌               _) (𝓌               _))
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
    · exact absurd h 𝓉               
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
    · rw [cond_true]; exact 𝒪                     hb
  · rw [advP_eq]; cases hb : Nat.ble (2 * PN) (2 * N - 1)
    · rw [cond_false]; exact ble_false.mp hb
    · rw [cond_true]; omega
  · rw [advFu_eq]; cases hb : Nat.ble (2 * (2 * N - 1)) (256 ^ fu)
    · rw [cond_false, pow_succ]; omega
    · rw [cond_true]; exact 𝒪                     hb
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
  have hyl : y ∈ pre ++ y :: r := 𝓙.mpr               (Or.inr 𝒩                 )
  have hrl : ∀ v ∈ r, v ∈ pre ++ y :: r := fun v hv => 𝓙.mpr               (Or.inr (𝒥                    _ hv))
  obtain ⟨hyN, hy2⟩ := w.lb y hyl
  have hyX : y ∉ X := fun hm => by
    have hF := w.lX y hyl hm
    rw [dead_eq, (memB_iff y F).mpr hF, 𝔂           , 𝔂           , 𝔂           ] at hy
    exact absurd hy (by simp)
  obtain ⟨kp, hkp⟩ := b.pn
  have hp1 := b.pn1; have hp2 := b.pn2
  have hXP' : ∀ x ∈ y :: X, x ∈ P := fun x hx => by
    rcases 𝒦.mp             hx with rfl | hx
    · exact hyP
    · exact b.xP x hx
  have hnd' : (y :: X).Nodup := 𝓘.mpr               ⟨hyX, b.nd⟩
  have hS' : (y + 1) * S = succProd (y :: X) := by rw [succProd_cons, b.hS]
  refine ⟨⟨hXP', hnd', hS', by rw [𝓏             , b.hPi], fun e he => ?_, ?_, fun c hc => ?_,
    fun x hx => 𝒥                    _ (b.fX x hx), b.pn, b.pn1, b.pn2, b.hfu⟩, fun p hp hpb => ?_,
    fun x hx => ?_, fun v hv hvX => ?_, fun v hv => w.lb v (hrl v ((mem_keepR _ _ _ r v).mp hv).1)⟩
  · rw [consO_eq] at he
    cases hcl : isClosed y
    · rw [hcl, cond_false] at he
      rcases 𝒦.mp             he with rfl | he
      · refine ⟨𝒩                 , ?_⟩
        cases hb : Nat.ble (2 * PN) y
        · rw [cond_false]; exact ⟨kp, hkp, by omega, by have := ble_false.mp hb; omega⟩
        · rw [cond_true]; have := 𝒪                     hb
          exact ⟨kp + 1, by rw [hkp, pow_succ]; ring, this, by omega⟩
      · have h1 := ((mem_keepO _ OQ e).mp he).1
        exact ⟨𝒥                    _ (b.oq e h1).1, (b.oq e h1).2⟩
    · rw [hcl, cond_true] at he
      have h1 := ((mem_keepO _ OQ e).mp he).1
      exact ⟨𝒥                    _ (b.oq e h1).1, (b.oq e h1).2⟩
  · rw [consO_eq]
    cases isClosed y
    · rw [cond_false, 𝓅            , 𝓘              ]
      refine ⟨fun hm => ?_, nodup_keepO (y + 1) b.oq_nd⟩
      obtain ⟨e, he, hey⟩ := 𝒸.mp            hm
      dsimp only at hey
      exact hyX (hey ▸ (b.oq e ((mem_keepO _ OQ e).mp he).1).1)
    · rw [cond_true]; exact nodup_keepO (y + 1) b.oq_nd
  · obtain ⟨hcm, hcc, hcd⟩ := mem_opens_iff.mp hc
    rw [consO_eq]
    rcases 𝒦.mp             hcm with rfl | hcX
    · rw [hcc, cond_false]; exact ⟨_, 𝒩                 , rfl⟩
    · have hop : c ∈ opens X :=
        mem_opens_iff.mpr ⟨hcX, hcc, fun x hx => hcd x (𝒥                    _ hx)⟩
      obtain ⟨e, he, hec⟩ := b.op c hop
      have hk : e ∈ keepO (y + 1) OQ :=
        (mem_keepO _ OQ e).mpr ⟨he, by rw [hec]; exact hcd y 𝒩                 ⟩
      cases isClosed y
      · rw [cond_false]; exact ⟨e, 𝒥                    _ hk, hec⟩
      · rw [cond_true]; exact ⟨e, hk, hec⟩
  · rcases w.cov p hp hpb with h | h
    · exact Or.inl (𝒥                    _ h)
    · rcases 𝓙.mp               h with h | h
      · exact Or.inl (𝒥                    _ (live_of_mem C b.hfu hng b.fX hp hpb (hpre p h)))
      · rcases 𝒦.mp             h with rfl | h
        · exact Or.inl 𝒩                 
        · by_cases hpy : p = y
          · exact Or.inl (hpy ▸ 𝒩                 )
          · by_cases hpX : p ∈ X
            · exact Or.inl (𝒥                    _ hpX)
            · right
              refine (mem_keepR _ _ _ r p).mpr ⟨h, hpy, ?_, fun hd => ?_⟩
              · by_contra hg
                obtain ⟨c, hc, hcg⟩ := Nat.exists_prime_and_dvd hg
                have hcp : c ∣ p + 1 := hcg.trans (𝔔                _ _)
                have hcy : c ∣ y + 1 := (hcg.trans (𝓷                 _ _)).trans (𝔔                _ _)
                have hcPi : c ∣ X.prod := by
                  rw [← b.hPi]; exact (hcg.trans (𝓷                 _ _)).trans (𝓷                 _ _)
                obtain ⟨x, hx, hcx⟩ := (Prime.dvd_prod_iff (𝓠               hc)).mp hcPi
                have hxP := b.xP x hx
                have hcx' : c = x := (𝒾                          hc (C.hP x hxP).1).mp hcx
                have hcP : c ∈ P := hcx' ▸ hxP
                exact hpy (C.s3 c hc (C.hP c hcP).2 (fun hz => C.hz (hz ▸ hcP)) p hp y hyP hcp hcy)
              · have h4 := prod_mul_dvd hXP' hnd' (T := {p}) (𝓚.mpr                           hp)
                  (fun q hq => by rw [𝒢.mp                    hq]; exact fun hm => (𝒦.mp             hm).elim hpy hpX)
                rw [𝓑                    , ← hS'] at h4
                exact C.led (hd.trans h4)
  · rcases 𝒦.mp             hx with rfl | hx
    · exact Or.inr hy2
    · exact w.xb x hx
  · obtain ⟨hvr, hvy, -, -⟩ := (mem_keepR _ _ _ r v).mp hv
    rcases 𝒦.mp             hvX with h | h
    · exact absurd h hvy
    · exact w.lX v (hrl v hvr) h

theorem excl_win {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu ng : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {pre r : List ℕ} {y : ℕ}
    (w : Win P X N PN fu F OQ S Pi (pre ++ y :: r))
    (hng : ∀ q ∈ P, q ∉ X → ng ≤ q) (hpre : ∀ v ∈ pre, dead fu ng F v = true) (hyP : y ∉ P) :
    Win P X N PN fu F OQ S Pi r := by
  have b := w.base
  have hrl : ∀ v ∈ r, v ∈ pre ++ y :: r := fun v hv => 𝓙.mpr               (Or.inr (𝒥                    _ hv))
  refine ⟨b, fun p hp hpb => ?_, w.xb, fun v hv hvX => w.lX v (hrl v hv) hvX, fun v hv => w.lb v (hrl v hv)⟩
  rcases w.cov p hp hpb with h | h
  · exact Or.inl h
  · rcases 𝓙.mp               h with h | h
    · exact Or.inl (live_of_mem C b.hfu hng b.fX hp hpb (hpre p h))
    · rcases 𝒦.mp             h with rfl | h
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
  rw [𝒳              , 𝒳              , 𝒳              ] at h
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
    · rw [hup, 𝕁            ] at h
      have hng_le : ∀ q ∈ P, q ∉ X → ngap Pi S ≤ q := fun q hqP hqX => ngap_le C w.base hup hqP hqX
      cases hng : ngap Pi S with
      | zero => rw [hng] at h; simp at h
      | succ ng0 =>
        rw [hng] at h
        dsimp only at h
        cases htele : Nat.ble (advN N) (ng0 + 1)
        · rw [htele, cond_false, 𝒳              ] at h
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
              rw [𝒬               , 𝒳              ] at hfl
              by_cases hyP : y ∈ P
              · exact sound C holes hh f _ _ _ _ _ _ _ _ (y :: X) hN
                  (incl_win C w (hng ▸ hng_le) hpre hy hyP) hfl.1
              · rcases hfl.2 with hmust | hexcl
                · exact absurd (C.hmust y hmust) hyP
                · exact sound C holes hh f _ _ _ _ _ _ _ _ X hN
                    (excl_win C w (hng ▸ hng_le) hpre hyP) hexcl
        · rw [htele, cond_true] at h
          have hle_tele : advN N ≤ ngap Pi S := hng.symm ▸ 𝒪                     htele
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

def mkOQ (X : List ℕ) : List (ℕ × ℕ) := (opens X).map (fun c => (c, 2 ^ 𝓭        c))

theorem inv_root {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N fu : ℕ} (hXP : ∀ x ∈ X, x ∈ P)
    (hn : X.Nodup) (hoq_nd : ((mkOQ X).map Prod.fst).Nodup)
    (hcl : ∀ p ∈ P, p < N → p ∈ X) (hN : 1 ≤ N) (hfu : 2 * N ≤ 256 ^ fu) :
    Inv P X N (2 ^ 𝓭        N) fu (keepGe N X) (mkOQ X) (succProd X) X.prod := by
  have hN0 : N ≠ 0 := by omega
  refine ⟨⟨hXP, hn, rfl, rfl, fun e he => ?_, hoq_nd, fun c hc => ⟨(c, 2 ^ 𝓭        c), ?_, rfl⟩,
    fun x hx => ((mem_keepGe N X x).mp hx).1, ⟨_, rfl⟩, 𝔓                hN0, ?_, hfu⟩, hcl,
    fun x hx hxN => (mem_keepGe N X x).mpr ⟨hx, hxN⟩⟩
  · obtain ⟨c, hc, rfl⟩ := 𝒸.mp            he
    have hcX := (mem_opens_iff.mp hc).1
    have hc0 : c ≠ 0 := (C.hP c (hXP c hcX)).1.ne_zero
    refine ⟨hcX, 𝓭        c, rfl, 𝔓                hc0, ?_⟩
    have h1 : c < 2 ^ (𝓭        c + 1) := 𝔒               
    rw [pow_succ] at h1; omega
  · exact 𝒸.mpr            ⟨c, hc, rfl⟩
  · have h1 : N < 2 ^ (𝓭        N + 1) := 𝔒               
    rw [pow_succ] at h1; omega

def x0 : List ℕ := [5, 7, 11, 23, 137, 547]

-- Each checkpoint records the product and the remaining candidates at a search boundary.
private def ClosedState (t : Hole) : Prop :=
  ∀ {m : ℕ} {P : Finset ℕ}, Ctx P m →
    ∀ X, Inv P X t.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2 t.2.2.1 t.1 → False

private def checkState (t : Hole) (hs : List Hole) : Bool :=
  let (pi, n, s, pn, fu, f, oq) := t
  search hs 1000 n pn fu f oq s pi (genZ n oq s 7 1 (2 * pn) [])

private theorem closeState (t : Hole) (hs : List Hole)
    (children : ∀ k ∈ hs, ClosedState k) (hn : 8 ≤ t.2.1) (ok : checkState t hs = true) :
    ClosedState t := by
  obtain ⟨pi, n, s, pn, fu, f, oq⟩ := t
  intro m P C
  exact chunk_sound C hs (fun a b c d e g j h => children (a, b, c, d, e, g, j) h C)
    1000 n pn fu f oq s pi hn ok

private theorem noChildren : ∀ t ∈ ([] : List Hole), ClosedState t :=
  fun _ h => absurd h 𝓉               

private theorem addChild {t : Hole} {ts : List Hole} (ht : ClosedState t)
    (hs : ∀ k ∈ ts, ClosedState k) : ∀ k ∈ t :: ts, ClosedState k := by
  intro k hk
  rcases 𝒦.mp             hk with rfl | h
  · exact ht
  · exact hs k h

private def state0 : Hole :=
  (11944345799884280866678595, 6213, 23870088796954505238282240, 4096, 2, [], [(1951, 1024), (103, 64), (73, 64), (71, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass0 := (show checkState state0 [] = true from by decide +kernel)

private theorem closed0 : ClosedState state0 :=
  closeState state0 [] noChildren (by decide) pass0

private def state1 : Hole :=
  (99399226871146903581944419140785, 13381, 198672467703445727822600239841280, 8192, 2, [], [(8191, 4096), (3301, 2048), (487, 256), (73, 64), (71, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass1 := (show checkState state1 [] = true from by decide +kernel)

private theorem closed1 : ClosedState state1 :=
  closeState state1 [] noChildren (by decide) pass1

private def state2 : Hole :=
  (3676212066388871464089635, 1662, 7344642706755232381009920, 1024, 2, [], [(487, 256), (127, 64), (73, 64), (71, 64), (13, 8), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass2 := (show checkState state2 [state1] = true from by decide +kernel)

private theorem closed2 : ClosedState state2 :=
  closeState state2 [state1] (addChild closed1 noChildren) (by decide) pass2

private def state3 : Hole :=
  (439067407535567634593065537717594566260196209966827754684902285, 265761, 877726861264732982807687810293891146389521524065216306369003520, 262144, 3, [], [(131071, 65536), (66943, 65536), (8191, 4096), (9343, 8192), (12241, 8192), (823, 512), (61, 32)])

set_option maxHeartbeats 2000000 in
private def pass3 := (show checkState state3 [] = true from by decide +kernel)

private theorem closed3 : ClosedState state3 :=
  closeState state3 [] noChildren (by decide) pass3

private def state4 : Hole :=
  (53416969243733722524399090289090148723965, 6145, 106748715035210995269714959465459000279040, 4096, 2, [], [(6121, 4096), (823, 512), (523, 512), (73, 64), (61, 32)])

set_option maxHeartbeats 2000000 in
private def pass4 := (show checkState state4 [state3] = true from by decide +kernel)

private theorem closed4 : ClosedState state4 :=
  closeState state4 [state3] (addChild closed3 noChildren) (by decide) pass4

private def state5 : Hole :=
  (425671014607626657688544048897871726591857695, 12557, 850876895532512817776657266962531837605314560, 8192, 2, [], [(8191, 4096), (9343, 8192), (1951, 1024), (823, 512), (1531, 1024), (523, 512)])

set_option maxHeartbeats 2000000 in
private def pass5 := (show checkState state5 [] = true from by decide +kernel)

private theorem closed5 : ClosedState state5 :=
  closeState state5 [] noChildren (by decide) pass5

private def state6 : Hole :=
  (436284932607541283655916184345779751144132079989662933212385, 671785, 872167537708823963392256280546504036090725168502110253219840, 524288, 3, [], [(524287, 262144), (131071, 65536), (15583, 8192), (8191, 4096), (6121, 4096), (823, 512), (131, 128), (73, 64)])

set_option maxHeartbeats 2000000 in
private def pass6 := (show checkState state6 [] = true from by decide +kernel)

private theorem closed6 : ClosedState state6 :=
  closeState state6 [] noChildren (by decide) pass6

private def state7 : Hole :=
  (832149056924053588313111300386581683589583720347181855, 167947, 1663527560632369925293457566349990913564157807354183680, 131072, 3, [], [(131071, 65536), (15583, 8192), (8191, 4096), (6121, 4096), (823, 512), (131, 128), (73, 64)])

set_option maxHeartbeats 2000000 in
private def pass7 := (show checkState state7 [state6] = true from by decide +kernel)

private theorem closed7 : ClosedState state7 :=
  closeState state7 [state6] (addChild closed6 noChildren) (by decide) pass7

private def state8 : Hole :=
  (407421029448816372128319093590278236696796735, 12861, 814406318895806975087325218693182411411292160, 8192, 2, [], [(8191, 4096), (6121, 4096), (823, 512), (487, 256), (131, 128), (73, 64)])

set_option maxHeartbeats 2000000 in
private def pass8 := (show checkState state8 [state7] = true from by decide +kernel)

private theorem closed8 : ClosedState state8 :=
  closeState state8 [state7] (addChild closed7 noChildren) (by decide) pass8

private def state9 : Hole :=
  (8126136933753848962863438493499919385, 3073, 16238947051549462984088452178210979840, 2048, 2, [], [(3061, 2048), (823, 512), (487, 256), (131, 128), (73, 64)])

set_option maxHeartbeats 2000000 in
private def pass9 := (show checkState state9 [state8] = true from by decide +kernel)

private theorem closed9 : ClosedState state9 :=
  closeState state9 [state8] (addChild closed8 noChildren) (by decide) pass9

private def state10 : Hole :=
  (27132238427325432742380468540346235, 102751, 54239148033180080906025161541550080, 65536, 3, [], [(8191, 4096), (1951, 1024), (787, 512), (127, 64), (103, 64), (73, 64)])

set_option maxHeartbeats 2000000 in
private def pass10 := (show checkState state10 [] = true from by decide +kernel)

private theorem closed10 : ClosedState state10 :=
  closeState state10 [] noChildren (by decide) pass10

private def state11 : Hole :=
  (36150939115123842585231248466920480343198774439955, 563498, 72268705245901864586896042818910875944847755182080, 524288, 3, [], [(524287, 262144), (131071, 65536), (18541, 16384), (8191, 4096), (1951, 1024), (823, 512), (197, 128)])

set_option maxHeartbeats 2000000 in
private def pass11 := (show checkState state11 [] = true from by decide +kernel)

private theorem closed11 : ClosedState state11 :=
  closeState state11 [] noChildren (by decide) pass11

private def state12 : Hole :=
  (2157330567692298084791705, 522, 4304442242073763239690240, 512, 2, [547], [(197, 128), (127, 64), (103, 64), (73, 64), (61, 32)])

set_option maxHeartbeats 2000000 in
private def pass12 := (show checkState state12 [state10, state11] = true from by decide +kernel)

private theorem closed12 : ClosedState state12 :=
  closeState state12 [state10, state11] (addChild closed10 (addChild closed11 noChildren)) (by decide) pass12

private def state13 : Hole :=
  (19913148975560400007237730484645855610361239735, 21924720, 39808093988304995354614640647923760774344867840, 16777216, 4, [], [(1048573, 524288), (16831, 16384), (1951, 1024), (383, 256), (127, 64), (103, 64), (73, 64)])

set_option maxHeartbeats 2000000 in
private def pass13 := (show checkState state13 [] = true from by decide +kernel)

private theorem closed13 : ClosedState state13 :=
  closeState state13 [] noChildren (by decide) pass13

private def state14 : Hole :=
  (2152099084869310611018279730435, 16046, 4301962883342328752064178421760, 8192, 2, [], [(1951, 1024), (383, 256), (263, 256), (127, 64), (103, 64), (73, 64)])

set_option maxHeartbeats 2000000 in
private def pass14 := (show checkState state14 [state13] = true from by decide +kernel)

private theorem closed14 : ClosedState state14 :=
  closeState state14 [state13] (addChild closed13 noChildren) (by decide) pass14

private def state15 : Hole :=
  (28826034811537998389113985105057663485, 98629, 57624551912449026463489554365483581440, 65536, 3, [], [(8191, 4096), (1951, 1024), (823, 512), (761, 512), (263, 256), (73, 64)])

set_option maxHeartbeats 2000000 in
private def pass15 := (show checkState state15 [] = true from by decide +kernel)

private theorem closed15 : ClosedState state15 :=
  closeState state15 [] noChildren (by decide) pass15

private def state16 : Hole :=
  (618216490320545011710052977550941104680705, 42622, 1235838887582074768248150546752475066531840, 32768, 3, [], [(16381, 8192), (2467, 2048), (1051, 1024), (127, 64), (73, 64), (61, 32)])

set_option maxHeartbeats 2000000 in
private def pass16 := (show checkState state16 [] = true from by decide +kernel)

private theorem closed16 : ClosedState state16 :=
  closeState state16 [] noChildren (by decide) pass16

private def state17 : Hole :=
  (2136166421111825293453138571695, 4213, 4268353798316216808688677027840, 4096, 2, [], [(1523, 1024), (487, 256), (263, 256), (103, 64), (73, 64)])

set_option maxHeartbeats 2000000 in
private def pass17 := (show checkState state17 [] = true from by decide +kernel)

private theorem closed17 : ClosedState state17 :=
  closeState state17 [] noChildren (by decide) pass17

private def state18 : Hole :=
  (93034498660564018923322533009409183264325693519095, 995649, 185983769849250085578569557790368911230590538219520, 524288, 3, [], [(524287, 262144), (131071, 65536), (149503, 131072), (6143, 4096), (1051, 1024), (487, 256), (127, 64), (103, 64)])

set_option maxHeartbeats 2000000 in
private def pass18 := (show checkState state18 [] = true from by decide +kernel)

private theorem closed18 : ClosedState state18 :=
  closeState state18 [] noChildren (by decide) pass18

private def state19 : Hole :=
  (315885116227364784042958780816395809465, 101513, 631469048040587248329073033255090913280, 65536, 3, [], [(26161, 16384), (8191, 4096), (1051, 1024), (487, 256), (73, 64)])

set_option maxHeartbeats 2000000 in
private def pass19 := (show checkState state19 [] = true from by decide +kernel)

private theorem closed19 : ClosedState state19 :=
  closeState state19 [] noChildren (by decide) pass19

private def state20 : Hole :=
  (117375394732230219114525869455445852398765355, 1001805, 234643010008879113877597787374028083943178240, 524288, 3, [], [(524287, 262144), (18541, 16384), (8191, 4096), (1051, 1024), (487, 256), (103, 64)])

set_option maxHeartbeats 2000000 in
private def pass20 := (show checkState state20 [] = true from by decide +kernel)

private theorem closed20 : ClosedState state20 :=
  closeState state20 [] noChildren (by decide) pass20

private def state21 : Hole :=
  (12074657552362860136958020749069065, 34525, 24136879750806025851581417065021440, 32768, 3, [], [(8191, 4096), (1051, 1024), (487, 256), (127, 64), (103, 64), (73, 64)])

set_option maxHeartbeats 2000000 in
private def pass21 := (show checkState state21 [] = true from by decide +kernel)

private theorem closed21 : ClosedState state21 :=
  closeState state21 [] noChildren (by decide) pass21

private def state22 : Hole :=
  (12074657552362860136958020749069065, 17263, 24136879750806025851581417065021440, 16384, 2, [], [(8191, 4096), (1051, 1024), (487, 256), (127, 64), (103, 64), (73, 64)])

set_option maxHeartbeats 2000000 in
private def pass22 := (show checkState state22 [state19, state20, state21] = true from by decide +kernel)

private theorem closed22 : ClosedState state22 :=
  closeState state22 [state19, state20, state21] (addChild closed19 (addChild closed20 (addChild closed21 noChildren))) (by decide) pass22

private def state23 : Hole :=
  (1474137169132323298371141588215, 5555, 2946396453955813702585622200320, 4096, 2, [], [(1051, 1024), (487, 256), (127, 64), (103, 64), (73, 64)])

set_option maxHeartbeats 2000000 in
private def pass23 := (show checkState state23 [state18, state22] = true from by decide +kernel)

private theorem closed23 : ClosedState state23 :=
  closeState state23 [state18, state22] (addChild closed18 (addChild closed22 noChildren)) (by decide) pass23

private def state24 : Hole :=
  (406425756389710923231551501264614360971133993690555, 176711, 812475410649123793062991130302335647690568593571840, 131072, 3, [], [(131071, 65536), (16381, 8192), (6091, 4096), (823, 512), (1051, 1024), (73, 64), (61, 32)])

set_option maxHeartbeats 2000000 in
private def pass24 := (show checkState state24 [] = true from by decide +kernel)

private theorem closed24 : ClosedState state24 :=
  closeState state24 [] noChildren (by decide) pass24

private def state25 : Hole :=
  (66268546533296077592877667552602589236775777254588899394352623838792165, 2377427, 132476462804157204785140035896375302085974297966110008146905838481571840, 2097152, 3, [], [(1048573, 524288), (131071, 65536), (24571, 16384), (16381, 8192), (9343, 8192), (1951, 1024), (823, 512), (1051, 1024), (127, 64)])

set_option maxHeartbeats 2000000 in
private def pass25 := (show checkState state25 [] = true from by decide +kernel)

private theorem closed25 : ClosedState state25 :=
  closeState state25 [] noChildren (by decide) pass25

private def state26 : Hole :=
  (63198791627570114424916212369193741624832774880326786398612804105, 727643, 126339641078414308179623026983670491625745343643948837322788700160, 524288, 3, [], [(524287, 262144), (131071, 65536), (24571, 16384), (16381, 8192), (9343, 8192), (1951, 1024), (823, 512), (1051, 1024), (127, 64)])

set_option maxHeartbeats 2000000 in
private def pass26 := (show checkState state26 [state25] = true from by decide +kernel)

private theorem closed26 : ClosedState state26 :=
  closeState state26 [state25] (addChild closed25 noChildren) (by decide) pass26

private def state27 : Hole :=
  (4860333163803295580011264943272985, 3073, 9711322712238361963722210772254720, 2048, 2, [], [(1951, 1024), (823, 512), (1051, 1024), (127, 64), (73, 64)])

set_option maxHeartbeats 2000000 in
private def pass27 := (show checkState state27 [state26] = true from by decide +kernel)

private theorem closed27 : ClosedState state27 :=
  closeState state27 [state26] (addChild closed26 noChildren) (by decide) pass27

private def state28 : Hole :=
  (2880091062452154295940195, 385, 5739256322765017652920320, 256, 2, [547], [(263, 256), (127, 64), (103, 64), (73, 64), (61, 32)])

set_option maxHeartbeats 2000000 in
private def pass28 := (show checkState state28 [state15, state16, state17, state23, state24, state27] = true from by decide +kernel)

private theorem closed28 : ClosedState state28 :=
  closeState state28 [state15, state16, state17, state23, state24, state27] (addChild closed15 (addChild closed16 (addChild closed17 (addChild closed23 (addChild closed24 (addChild closed27 noChildren)))))) (by decide) pass28

private def state29 : Hole :=
  (2379786812790110316738466173267415, 5675, 4755722195651232109753493241200640, 4096, 2, [], [(1531, 1024), (487, 256), (761, 512), (103, 64), (73, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass29 := (show checkState state29 [] = true from by decide +kernel)

private theorem closed29 : ClosedState state29 :=
  closeState state29 [] noChildren (by decide) pass29

private def state30 : Hole :=
  (202169347488756499581513753489298283607407305, 6145, 404021884764716741547227745211070961911070720, 4096, 2, [], [(6121, 4096), (2683, 2048), (823, 512), (761, 512), (73, 64)])

set_option maxHeartbeats 2000000 in
private def pass30 := (show checkState state30 [] = true from by decide +kernel)

private theorem closed30 : ClosedState state30 :=
  closeState state30 [] noChildren (by decide) pass30

private def state31 : Hole :=
  (10341852315278882010812529058405203911868789022384246124545, 531122, 20674212457907004563760269256357423904681098921991754219520, 524288, 3, [], [(524287, 262144), (16381, 8192), (6121, 4096), (1951, 1024), (823, 512), (761, 512), (73, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass31 := (show checkState state31 [] = true from by decide +kernel)

private theorem closed31 : ClosedState state31 :=
  closeState state31 [] noChildren (by decide) pass31

private def state32 : Hole :=
  (147011702180605266747496583323749888676128085, 6145, 293834098010703084761620178335324335935324160, 4096, 2, [], [(6121, 4096), (1951, 1024), (823, 512), (761, 512), (73, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass32 := (show checkState state32 [state31] = true from by decide +kernel)

private theorem closed32 : ClosedState state32 :=
  closeState state32 [state31] (addChild closed31 noChildren) (by decide) pass32

private def state33 : Hole :=
  (2142712804000757420429997166301053468378846577842214038105, 1216527, 4283463482916396833476055154901801354801159996609690337280, 1048576, 3, [], [(1048573, 524288), (16381, 8192), (9343, 8192), (2467, 2048), (487, 256), (383, 256), (127, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass33 := (show checkState state33 [] = true from by decide +kernel)

private theorem closed33 : ClosedState state33 :=
  closeState state33 [] noChildren (by decide) pass33

private def state34 : Hole :=
  (3109084457294345014603985579247535, 6805, 6213500981802007602782513701847040, 4096, 2, [], [(2467, 2048), (487, 256), (383, 256), (127, 64), (73, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass34 := (show checkState state34 [state33] = true from by decide +kernel)

private theorem closed34 : ClosedState state34 :=
  closeState state34 [state33] (addChild closed33 noChildren) (by decide) pass34

private def state35 : Hole :=
  (1260269338181736933361972265605, 1430, 2517626005592385576492104417280, 1024, 2, [], [(487, 256), (617, 512), (383, 256), (127, 64), (73, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass35 := (show checkState state35 [state34] = true from by decide +kernel)

private theorem closed35 : ClosedState state35 :=
  closeState state35 [state34] (addChild closed34 noChildren) (by decide) pass35

private def state36 : Hole :=
  (1354467607755481165806774623157066534252917769557889264811901735869256730306865, 376599, 2707689938258107771825329784536144954994279490057779045159087737361313908654080, 262144, 3, [], [(131071, 65536), (15607, 8192), (24481, 16384), (16381, 8192), (9343, 8192), (4933, 4096), (127, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass36 := (show checkState state36 [] = true from by decide +kernel)

private theorem closed36 : ClosedState state36 :=
  closeState state36 [] noChildren (by decide) pass36

private def state37 : Hole :=
  (12465133537192201137545610264632072507034895028813556060923635, 294468, 24918788362051756240780244048750092915962066138161877803335680, 262144, 3, [], [(24481, 16384), (8191, 4096), (9343, 8192), (6091, 4096), (487, 256), (103, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass37 := (show checkState state37 [] = true from by decide +kernel)

private theorem closed37 : ClosedState state37 :=
  closeState state37 [] noChildren (by decide) pass37

private def state38 : Hole :=
  (18246829563932869467786772441688367818609113892176459677293163944051954827518424015, 850668, 36476937244234512592674222953725570146461639067273800343831654054018169710921646080, 524288, 3, [], [(524287, 262144), (194911, 131072), (131071, 65536), (97927, 65536), (15583, 8192), (16381, 8192), (103, 64), (73, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass38 := (show checkState state38 [] = true from by decide +kernel)

private theorem closed38 : ClosedState state38 :=
  closeState state38 [] noChildren (by decide) pass38

private def state39 : Hole :=
  (515221757062332575024132031154221983403880879685620172592459797399252244990189612302210185112456387635, 33018751, 1029972530685157251371769014882118371045830725525373217653928601464651300812775181590855292548315873280, 16777216, 4, [], [(12474367, 8388608), (1994623, 1048576), (1048573, 524288), (210943, 131072), (131071, 65536), (97927, 65536), (16381, 8192), (73, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass39 := (show checkState state39 [] = true from by decide +kernel)

private theorem closed39 : ClosedState state39 :=
  closeState state39 [] noChildren (by decide) pass39

private def state40 : Hole :=
  (20706888968183346521684460305533455953763387786355670540165584433445310507562591456877235, 1634527, 41394824924647159259572540815513229166157063444454976493197092946397441192635694883799040, 1048576, 3, [], [(1048573, 524288), (210943, 131072), (131071, 65536), (97927, 65536), (15583, 8192), (16381, 8192), (6091, 4096), (73, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass40 := (show checkState state40 [state39] = true from by decide +kernel)

private theorem closed40 : ClosedState state40 :=
  closeState state40 [state39] (addChild closed39 noChildren) (by decide) pass40

private def state41 : Hole :=
  (17051267667730738585141461586163713961940826316466862908123361731638822919174015121800409070094657355, 2719776, 34086936634580104016255141123327586834218479988497081590858984529872388637484395449232815669735587840, 2097152, 3, [], [(1994623, 1048576), (783421, 524288), (524287, 262144), (194911, 131072), (131071, 65536), (149503, 131072), (16381, 8192), (103, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass41 := (show checkState state41 [] = true from by decide +kernel)

private theorem closed41 : ClosedState state41 :=
  closeState state41 [] noChildren (by decide) pass41

private def state42 : Hole :=
  (272602248705688576954791338929908656590736964026937431790097188752079655, 153521, 544948922324984266028766367966938899883780643964308820855621557671690240, 131072, 3, [], [(131071, 65536), (149503, 131072), (15583, 8192), (16381, 8192), (12241, 8192), (6091, 4096), (103, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass42 := (show checkState state42 [state41] = true from by decide +kernel)

private theorem closed42 : ClosedState state42 :=
  closeState state42 [state41] (addChild closed41 noChildren) (by decide) pass42

private def state43 : Hole :=
  (13911466479883014856324041341255787884200199698440823541936935, 76761, 27809492239651219997338969411861146347764657170616846626324480, 65536, 3, [], [(15583, 8192), (16381, 8192), (12241, 8192), (6091, 4096), (103, 64), (73, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass43 := (show checkState state43 [state38, state40, state42] = true from by decide +kernel)

private theorem closed43 : ClosedState state43 :=
  closeState state43 [state38, state40, state42] (addChild closed38 (addChild closed40 (addChild closed42 noChildren))) (by decide) pass43

private def state44 : Hole :=
  (260238438462056400162536874819257058487700553414712550303271223981820425893340354910897185, 18963066, 520238971575284375023306581602460937817779436566058242335944766270735629074965370849198080, 16777216, 4, [], [(783421, 524288), (1048573, 524288), (131071, 65536), (13183, 8192), (16381, 8192), (6091, 4096), (487, 256), (73, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass44 := (show checkState state44 [] = true from by decide +kernel)

private theorem closed44 : ClosedState state44 :=
  closeState state44 [] noChildren (by decide) pass44

private def state45 : Hole :=
  (1542562281743432904973042030139232355670279642644663227648010179385, 148299, 3083693749355754947610636386623415276646435662428832904012953026560, 131072, 3, [], [(131071, 65536), (13183, 8192), (16381, 8192), (12241, 8192), (6091, 4096), (487, 256), (73, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass45 := (show checkState state45 [state44] = true from by decide +kernel)

private theorem closed45 : ClosedState state45 :=
  closeState state45 [state44] (addChild closed44 noChildren) (by decide) pass45

private def state46 : Hole :=
  (1609095983801718479666680537449852406420010503452668600215707004031198015183548735015, 3925080, 3216720310793875359152886502150178110152906719001083720435140687795407629652968079360, 2097152, 3, [], [(1994623, 1048576), (1048573, 524288), (131071, 65536), (13183, 8192), (8191, 4096), (12241, 8192), (6091, 4096), (73, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass46 := (show checkState state46 [] = true from by decide +kernel)

private theorem closed46 : ClosedState state46 :=
  closeState state46 [] noChildren (by decide) pass46

private def state47 : Hole :=
  (7094171715705405155730573702044526366276677996178528893711978849137990705826891547844616185, 24576869, 14181858236713883465706076509721374394374786999696275830688120374458742334480734990934999040, 16777216, 4, [], [(4194271, 2097152), (2096893, 1048576), (524287, 262144), (13183, 8192), (15583, 8192), (12241, 8192), (6091, 4096), (73, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass47 := (show checkState state47 [] = true from by decide +kernel)

private theorem closed47 : ClosedState state47 :=
  closeState state47 [] noChildren (by decide) pass47

private def state48 : Hole :=
  (1608902629505966999771205447258021526354236426375121270422142627414111812363227091085, 3926846, 3216333779410148480272375194699038827239274236938211537309510233743845964609455390720, 2097152, 3, [], [(1994623, 1048576), (1048447, 524288), (524287, 262144), (131071, 65536), (13183, 8192), (12241, 8192), (6091, 4096), (73, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass48 := (show checkState state48 [] = true from by decide +kernel)

private theorem closed48 : ClosedState state48 :=
  closeState state48 [] noChildren (by decide) pass48

private def state49 : Hole :=
  (769347341722983731743308519203402417932663861821593837430251139260134285, 584865, 1537988811253533945719536380215745772384113190192471990227406075314831360, 524288, 3, [], [(524287, 262144), (131071, 65536), (13183, 8192), (15583, 8192), (8191, 4096), (12241, 8192), (6091, 4096), (73, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass49 := (show checkState state49 [state46, state47, state48] = true from by decide +kernel)

private theorem closed49 : ClosedState state49 :=
  closeState state49 [state46, state47, state48] (addChild closed46 (addChild closed47 (addChild closed48 noChildren))) (by decide) pass49

private def state50 : Hole :=
  (11195584067169146257915868201072892477712669105948683032376205, 177831, 22380682803538132367532473002440321905074425597449182390517760, 131072, 3, [], [(13183, 8192), (15583, 8192), (8191, 4096), (12241, 8192), (6091, 4096), (73, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass50 := (show checkState state50 [] = true from by decide +kernel)

private theorem closed50 : ClosedState state50 :=
  closeState state50 [] noChildren (by decide) pass50

private def state51 : Hole :=
  (11195584067169146257915868201072892477712669105948683032376205, 88916, 22380682803538132367532473002440321905074425597449182390517760, 65536, 3, [], [(13183, 8192), (15583, 8192), (8191, 4096), (12241, 8192), (6091, 4096), (73, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass51 := (show checkState state51 [state49, state50] = true from by decide +kernel)

private theorem closed51 : ClosedState state51 :=
  closeState state51 [state49, state50] (addChild closed49 (addChild closed50 noChildren)) (by decide) pass51

private def state52 : Hole :=
  (54498108932347232004444419699497247354861712535796845, 12289, 108929923398308483633542147616901710793366578355240960, 8192, 2, [], [(8191, 4096), (12241, 8192), (6091, 4096), (487, 256), (103, 64), (73, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass52 := (show checkState state52 [state43, state45, state51] = true from by decide +kernel)

private theorem closed52 : ClosedState state52 :=
  closeState state52 [state43, state45, state51] (addChild closed43 (addChild closed45 (addChild closed51 noChildren))) (by decide) pass52

private def state53 : Hole :=
  (41595934299070352799405621538469306595578219117878435, 12289, 83143375611321227828117777106055349261004517901598720, 8192, 2, [], [(8191, 4096), (9343, 8192), (6091, 4096), (6121, 4096), (487, 256), (103, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass53 := (show checkState state53 [] = true from by decide +kernel)

private theorem closed53 : ClosedState state53 :=
  closeState state53 [] noChildren (by decide) pass53

private def state54 : Hole :=
  (14578627177275497576785815595997216545, 3073, 29124042726168145440130392609112719360, 2048, 2, [], [(3061, 2048), (1523, 1024), (487, 256), (103, 64), (73, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass54 := (show checkState state54 [state37, state52, state53] = true from by decide +kernel)

private theorem closed54 : ClosedState state54 :=
  closeState state54 [state37, state52, state53] (addChild closed37 (addChild closed52 (addChild closed53 noChildren))) (by decide) pass54

private def state55 : Hole :=
  (122763039416130923704688718928355526409235, 16545, 245399031128578745351790970904475064074240, 16384, 2, [], [(15583, 8192), (3061, 2048), (823, 512), (127, 64), (73, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass55 := (show checkState state55 [] = true from by decide +kernel)

private theorem closed55 : ClosedState state55 :=
  closeState state55 [] noChildren (by decide) pass55

private def state56 : Hole :=
  (681226280887430735269416044473870058684876977476879551585, 1601061, 1361829018068620579389859438738338352041045031242600284160, 1048576, 3, [], [(524287, 262144), (131071, 65536), (134683, 131072), (9343, 8192), (823, 512), (487, 256), (127, 64)])

set_option maxHeartbeats 2000000 in
private def pass56 := (show checkState state56 [] = true from by decide +kernel)

private theorem closed56 : ClosedState state56 :=
  closeState state56 [] noChildren (by decide) pass56

private def state57 : Hole :=
  (73604253177495425795604614063250059888435, 113725, 147138638787566722058979391178863898787840, 65536, 3, [], [(9343, 8192), (3061, 2048), (823, 512), (487, 256), (127, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass57 := (show checkState state57 [state56] = true from by decide +kernel)

private theorem closed57 : ClosedState state57 :=
  closeState state57 [state56] (addChild closed56 noChildren) (by decide) pass57

private def state58 : Hole :=
  (2859448961773883809952377150781335715831420769684694726597295, 141857387, 5716284087049227004631920746828652135996655340782937943572480, 134217728, 4, [], [(50145301, 33554432), (1685503, 1048576), (524287, 262144), (487, 256), (127, 64), (73, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass58 := (show checkState state58 [] = true from by decide +kernel)

private theorem closed58 : ClosedState state58 :=
  closeState state58 [] noChildren (by decide) pass58

private def state59 : Hole :=
  (57023268476818671602995805145956461919162091971183795, 29376587, 113994409427412103423605281045643161865824546051850240, 16777216, 4, [], [(1685503, 1048576), (524287, 262144), (8191, 4096), (3061, 2048), (487, 256), (127, 64), (73, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass59 := (show checkState state59 [state58] = true from by decide +kernel)

private theorem closed59 : ClosedState state59 :=
  closeState state59 [state58] (addChild closed58 noChildren) (by decide) pass59

private def state60 : Hole :=
  (33831603074464223203990621877241667276274258765, 1594044, 67632239037944794805355122886473815467554242560, 1048576, 3, [], [(524287, 262144), (8191, 4096), (3061, 2048), (823, 512), (487, 256), (127, 64), (73, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass60 := (show checkState state60 [state59] = true from by decide +kernel)

private theorem closed60 : ClosedState state60 :=
  closeState state60 [state59] (addChild closed59 noChildren) (by decide) pass60

private def state61 : Hole :=
  (64528784948824256950850625472769050684595, 394526, 128998258663072194681844945691058760581120, 262144, 3, [], [(8191, 4096), (3061, 2048), (823, 512), (487, 256), (127, 64), (73, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass61 := (show checkState state61 [state60] = true from by decide +kernel)

private theorem closed61 : ClosedState state61 :=
  closeState state61 [state60] (addChild closed60 noChildren) (by decide) pass61

private def state62 : Hole :=
  (4143176763336810253887185801860773567295042531514401465, 247933, 8282532938583462514025673064922837682886840202129571840, 131072, 3, [], [(131071, 65536), (18541, 16384), (16381, 8192), (4937, 4096), (1531, 1024), (487, 256), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass62 := (show checkState state62 [] = true from by decide +kernel)

private theorem closed62 : ClosedState state62 :=
  closeState state62 [] noChildren (by decide) pass62

private def state63 : Hole :=
  (30070282612286814967577481262380751719661413656845, 234279, 60112565505903521269213261867443323839825198448640, 131072, 3, [], [(18541, 16384), (15583, 8192), (8191, 4096), (4937, 4096), (1531, 1024), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass63 := (show checkState state63 [] = true from by decide +kernel)

private theorem closed63 : ClosedState state63 :=
  closeState state63 [] noChildren (by decide) pass63

private def state64 : Hole :=
  (385754417465542075038542601664905315524396806447241072572321367415962398803006678368761716355, 24106390, 771156193784650273744101863630889705469076700951914305723556351491531440633567996045196001280, 16777216, 4, [], [(10110943, 8388608), (4194271, 2097152), (2096893, 1048576), (524287, 262144), (195967, 131072), (9343, 8192), (487, 256), (127, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass64 := (show checkState state64 [] = true from by decide +kernel)

private theorem closed64 : ClosedState state64 :=
  closeState state64 [] noChildren (by decide) pass64

private def state65 : Hole :=
  (24976362622531831289520180450378052978074084544045668865, 203933, 49929551329206501299539113097991704897231151170710405120, 131072, 3, [], [(131071, 65536), (195967, 131072), (9343, 8192), (8191, 4096), (4937, 4096), (487, 256), (127, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass65 := (show checkState state65 [state64] = true from by decide +kernel)

private theorem closed65 : ClosedState state65 :=
  closeState state65 [state64] (addChild closed64 noChildren) (by decide) pass65

private def state66 : Hole :=
  (127451880278474596689851763053871585410166428756095, 203933, 254784206243909726585662521932109859248607686819840, 131072, 3, [], [(131071, 65536), (9343, 8192), (8191, 4096), (4937, 4096), (1531, 1024), (487, 256), (127, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass66 := (show checkState state66 [] = true from by decide +kernel)

private theorem closed66 : ClosedState state66 :=
  closeState state66 [] noChildren (by decide) pass66

private def state67 : Hole :=
  (104076645309488845660355941835694479983615, 8861, 208031809692439744395476924174542181498880, 8192, 2, [], [(8191, 4096), (4937, 4096), (1531, 1024), (487, 256), (127, 64), (73, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass67 := (show checkState state67 [state62, state63, state65, state66] = true from by decide +kernel)

private theorem closed67 : ClosedState state67 :=
  closeState state67 [state62, state63, state65, state66] (addChild closed62 (addChild closed63 (addChild closed65 (addChild closed66 noChildren)))) (by decide) pass67

private def state68 : Hole :=
  (1555622640633225619158240036449150316489561755011431742469001901537848669745, 85946765, 3109823286545261491610398362196224538246196051870429521026314641920774635520, 67108864, 4, [], [(33554167, 16777216), (3135487, 2097152), (23371, 16384), (9343, 8192), (8191, 4096), (823, 512), (127, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass68 := (show checkState state68 [] = true from by decide +kernel)

private theorem closed68 : ClosedState state68 :=
  closeState state68 [] noChildren (by decide) pass68

private def state69 : Hole :=
  (3525301789461864840378915295515914073845351569888224055, 1670041, 7047376962522489694272590214544037142125320687834890240, 1048576, 3, [], [(131071, 65536), (23371, 16384), (9343, 8192), (8191, 4096), (823, 512), (1531, 1024), (127, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass69 := (show checkState state69 [state68] = true from by decide +kernel)

private theorem closed69 : ClosedState state69 :=
  closeState state69 [state68] (addChild closed68 noChildren) (by decide) pass69

private def state70 : Hole :=
  (26896123394662929560153773874586400300946445589705, 121533, 53767219257526319078617784229614541184427800657920, 65536, 3, [], [(23371, 16384), (9343, 8192), (8191, 4096), (823, 512), (1531, 1024), (127, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass70 := (show checkState state70 [state69] = true from by decide +kernel)

private theorem closed70 : ClosedState state70 :=
  closeState state70 [state69] (addChild closed69 noChildren) (by decide) pass70

private def state71 : Hole :=
  (11796178660884033846267636905808087072072445474177995000855463002771145, 962277, 23581521663325532446109198986639457215530658464106331715506202916945920, 524288, 3, [], [(524287, 262144), (131071, 65536), (135151, 131072), (48991, 32768), (9343, 8192), (15583, 8192), (8191, 4096), (823, 512), (127, 64)])

set_option maxHeartbeats 2000000 in
private def pass71 := (show checkState state71 [] = true from by decide +kernel)

private theorem closed71 : ClosedState state71 :=
  closeState state71 [] noChildren (by decide) pass71

private def state72 : Hole :=
  (178070776368088369311935718186370523075065, 8861, 355903752183420607665651894578074594836480, 8192, 2, [], [(8191, 4096), (8447, 8192), (823, 512), (1531, 1024), (487, 256), (127, 64), (73, 64)])

set_option maxHeartbeats 2000000 in
private def pass72 := (show checkState state72 [state71] = true from by decide +kernel)

private theorem closed72 : ClosedState state72 :=
  closeState state72 [state71] (addChild closed71 noChildren) (by decide) pass72

private def state73 : Hole :=
  (33056902305937388639482102334671158019765613582155, 24282, 66080866575055216739077386405429405606205949214720, 16384, 2, [], [(15583, 8192), (16381, 8192), (6143, 4096), (823, 512), (1531, 1024), (127, 64), (73, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass73 := (show checkState state73 [] = true from by decide +kernel)

private theorem closed73 : ClosedState state73 :=
  closeState state73 [] noChildren (by decide) pass73

private def state74 : Hole :=
  (66411420800597928541787152749642728328339771652333628681652536395, 842869, 132761978951243310667236511741978836483924111220733568013691781120, 524288, 3, [], [(524287, 262144), (131071, 65536), (18541, 16384), (24571, 16384), (16381, 8192), (823, 512), (1531, 1024), (487, 256), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass74 := (show checkState state74 [] = true from by decide +kernel)

private theorem closed74 : ClosedState state74 :=
  closeState state74 [] noChildren (by decide) pass74

private def state75 : Hole :=
  (966422582195591147497267017185482021721720887255106635, 93256, 1931941063248716973863142073125037662742020783781969920, 65536, 3, [], [(18541, 16384), (24571, 16384), (16381, 8192), (823, 512), (1531, 1024), (487, 256), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass75 := (show checkState state75 [state74] = true from by decide +kernel)

private theorem closed75 : ClosedState state75 :=
  closeState state75 [state74] (addChild closed74 noChildren) (by decide) pass75

private def state76 : Hole :=
  (6780536292743916264323146478252007352574189449731326404288796277816612137992101839593915, 8122188, 13554872985820243386746188890827572334242483268998925157393537787283686851951093602058240, 4194304, 3, [], [(6290047, 4194304), (1685503, 1048576), (524287, 262144), (131071, 65536), (74167, 65536), (48991, 32768), (16381, 8192), (487, 256), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass76 := (show checkState state76 [] = true from by decide +kernel)

private theorem closed76 : ClosedState state76 :=
  closeState state76 [] noChildren (by decide) pass76

private def state77 : Hole :=
  (639559014230078126986830674862720223838120804322064011434252377407793792315, 1142341, 1278532303192483855509900086591646722201187964069865146620474412600362270720, 1048576, 3, [], [(524287, 262144), (131071, 65536), (74167, 65536), (48991, 32768), (49141, 32768), (16381, 8192), (823, 512), (487, 256), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass77 := (show checkState state77 [state76] = true from by decide +kernel)

private theorem closed77 : ClosedState state77 :=
  closeState state77 [state76] (addChild closed76 noChildren) (by decide) pass77

private def state78 : Hole :=
  (293645274495395334694464536023400366205325537945388790875252374120859539060381316722195, 15402943, 587022058441034162418142038579146833372705968342473136737515415984726595950637911900160, 8388608, 4, [], [(1572511, 1048576), (524287, 262144), (149503, 131072), (144847, 131072), (131071, 65536), (48991, 32768), (16381, 8192), (487, 256), (127, 64)])

set_option maxHeartbeats 2000000 in
private def pass78 := (show checkState state78 [] = true from by decide +kernel)

private theorem closed78 : ClosedState state78 :=
  closeState state78 [] noChildren (by decide) pass78

private def state79 : Hole :=
  (240969999723621162177546417530679136433704133359275641650855, 264406, 481717912474688085130931297081289390978746430311331507732480, 262144, 3, [], [(262111, 131072), (18541, 16384), (24571, 16384), (15583, 8192), (823, 512), (1531, 1024), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass79 := (show checkState state79 [] = true from by decide +kernel)

private theorem closed79 : ClosedState state79 :=
  closeState state79 [] noChildren (by decide) pass79

private def state80 : Hole :=
  (1083614483268173832571631015274987277149487934204948540665222469426410503030536495141545, 1660649, 2166236287943009637721045456330749360497259977404252413648610251485393778452461183303680, 1048576, 3, [], [(1048447, 524288), (1048573, 524288), (131071, 65536), (120157, 65536), (48991, 32768), (49141, 32768), (15583, 8192), (127, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass80 := (show checkState state80 [] = true from by decide +kernel)

private theorem closed80 : ClosedState state80 :=
  closeState state80 [] noChildren (by decide) pass80

private def state81 : Hole :=
  (28507780257726598100653727775138978917810531120094904520004504333318831634904521932008751628945436251675735, 9649410, 56989496309391635135957366842739966219475713489434904942496000564924077256570204777664991454217223672954880, 8388608, 4, [], [(4194271, 2097152), (1994623, 1048576), (2096893, 1048576), (1572511, 1048576), (524287, 262144), (120157, 65536), (48991, 32768), (127, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass81 := (show checkState state81 [] = true from by decide +kernel)

private theorem closed81 : ClosedState state81 :=
  closeState state81 [] noChildren (by decide) pass81

private def state82 : Hole :=
  (985665711487600607841946311022090891475378664693313699567516455470082916195, 830325, 1970424714861234182599966987411836105519918009442535914223630372281610403840, 524288, 3, [], [(524287, 262144), (131071, 65536), (120157, 65536), (48991, 32768), (49141, 32768), (15583, 8192), (8191, 4096), (127, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass82 := (show checkState state82 [state80, state81] = true from by decide +kernel)

private theorem closed82 : ClosedState state82 :=
  closeState state82 [state80, state81] (addChild closed80 (addChild closed81 noChildren)) (by decide) pass82

private def state83 : Hole :=
  (594027068327176685447712786095376177828965966609254855422644237409462896785, 413088, 1187508275589362566128261621981979378099917945799322616167215058947890216960, 262144, 3, [], [(144847, 131072), (262111, 131072), (131071, 65536), (48991, 32768), (49141, 32768), (15583, 8192), (127, 64), (73, 64)])

set_option maxHeartbeats 2000000 in
private def pass83 := (show checkState state83 [] = true from by decide +kernel)

private theorem closed83 : ClosedState state83 :=
  closeState state83 [] noChildren (by decide) pass83

private def state84 : Hole :=
  (321411234201120627706265509123896914071943975701212582590343840510460910035204765, 1373236, 642528205961635673857116103612423057162993727186236607157967225144301422651637760, 1048576, 3, [], [(524221, 262144), (149503, 131072), (131071, 65536), (48991, 32768), (49141, 32768), (15583, 8192), (823, 512), (127, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass84 := (show checkState state84 [] = true from by decide +kernel)

private theorem closed84 : ClosedState state84 :=
  closeState state84 [] noChildren (by decide) pass84

private def state85 : Hole :=
  (505486334578374025274855801021579741709401013702348826171193040196077736079391370029505, 10808253, 1010510522340116689177546175766864492574864664823716045832038025263004448392217079316480, 8388608, 4, [], [(1572511, 1048576), (524287, 262144), (149503, 131072), (262111, 131072), (131071, 65536), (48991, 32768), (15583, 8192), (823, 512), (127, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass85 := (show checkState state85 [] = true from by decide +kernel)

private theorem closed85 : ClosedState state85 :=
  closeState state85 [] noChildren (by decide) pass85

private def state86 : Hole :=
  (321451700228725920057065293038700359939867519974326937090546927936324601913367455, 1372783, 642609100814567195148619645361602641235720086602656161499586664688730164470743040, 1048576, 3, [], [(524287, 262144), (149503, 131072), (262111, 131072), (131071, 65536), (48991, 32768), (49141, 32768), (15583, 8192), (823, 512), (127, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass86 := (show checkState state86 [state85] = true from by decide +kernel)

private theorem closed86 : ClosedState state86 :=
  closeState state86 [state85] (addChild closed85 noChildren) (by decide) pass86

private def state87 : Hole :=
  (119372659660004835616640993243478031479191135997550401592255, 70881, 238631247312202312581324375977040995559646672974874599751680, 65536, 3, [], [(48991, 32768), (49141, 32768), (15583, 8192), (8191, 4096), (823, 512), (127, 64), (73, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass87 := (show checkState state87 [state82, state83, state84, state86] = true from by decide +kernel)

private theorem closed87 : ClosedState state87 :=
  closeState state87 [state82, state83, state84, state86] (addChild closed82 (addChild closed83 (addChild closed84 (addChild closed86 noChildren)))) (by decide) pass87

private def state88 : Hole :=
  (2018002704715059437121183220479284416077505255, 17721, 4033748417473764908990195727348883262495784960, 16384, 2, [], [(15583, 8192), (8191, 4096), (6143, 4096), (823, 512), (1531, 1024), (127, 64), (73, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass88 := (show checkState state88 [state79, state87] = true from by decide +kernel)

private theorem closed88 : ClosedState state88 :=
  closeState state88 [state79, state87] (addChild closed79 (addChild closed87 noChildren)) (by decide) pass88

private def state89 : Hole :=
  (243969754743210136152473817159460591666267271393896167721958947543266772553785, 119409647, 487716498313591744379687270682519698069683597442911904225632215447926766305280, 67108864, 4, [], [(1048573, 524288), (786271, 524288), (131071, 65536), (144847, 131072), (9343, 8192), (8191, 4096), (1531, 1024), (487, 256), (127, 64)])

set_option maxHeartbeats 2000000 in
private def pass89 := (show checkState state89 [] = true from by decide +kernel)

private theorem closed89 : ClosedState state89 :=
  closeState state89 [] noChildren (by decide) pass89

private def state90 : Hole :=
  (295913692286799190353160806962018282036195138158075448115748409395, 965893, 591555575274331356609849273871426788019451029108408890792093941760, 524288, 3, [], [(524287, 262144), (131071, 65536), (144847, 131072), (24571, 16384), (9343, 8192), (8191, 4096), (1531, 1024), (487, 256), (127, 64)])

set_option maxHeartbeats 2000000 in
private def pass90 := (show checkState state90 [] = true from by decide +kernel)

private theorem closed90 : ClosedState state90 :=
  closeState state90 [] noChildren (by decide) pass90

private def state91 : Hole :=
  (763606138838793720132614659444489980823601160496438419006685, 428385, 1526505212281327389466160011097089459149937033881284058808320, 262144, 3, [], [(131071, 65536), (195967, 131072), (24571, 16384), (9343, 8192), (8191, 4096), (823, 512), (487, 256), (127, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass91 := (show checkState state91 [] = true from by decide +kernel)

private theorem closed91 : ClosedState state91 :=
  closeState state91 [] noChildren (by decide) pass91

private def state92 : Hole :=
  (763606138838793720132614659444489980823601160496438419006685, 214193, 1526505212281327389466160011097089459149937033881284058808320, 131072, 3, [], [(131071, 65536), (195967, 131072), (24571, 16384), (9343, 8192), (8191, 4096), (823, 512), (487, 256), (127, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass92 := (show checkState state92 [state91] = true from by decide +kernel)

private theorem closed92 : ClosedState state92 :=
  closeState state92 [state91] (addChild closed91 noChildren) (by decide) pass92

private def state93 : Hole :=
  (172132798885069086402648158358394922352324199643648196417519239927418282043483256670405975323742979061863769485, 111369353, 344108252085386191144366838705780870355505736249406541397791379712316233295104460403611163135408442535764295680, 67108864, 4, [], [(33554167, 16777216), (3135487, 2097152), (1685503, 1048576), (1048573, 524288), (786271, 524288), (524221, 262144), (9343, 8192), (487, 256), (127, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass93 := (show checkState state93 [] = true from by decide +kernel)

private theorem closed93 : ClosedState state93 :=
  closeState state93 [] noChildren (by decide) pass93

private def state94 : Hole :=
  (1021343229508922730754054310172910303079880407307771055556605, 428385, 2041738111331866859424774110205137126044600627779490157690880, 262144, 3, [], [(262111, 131072), (131071, 65536), (24571, 16384), (9343, 8192), (823, 512), (1531, 1024), (487, 256), (127, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass94 := (show checkState state94 [state93] = true from by decide +kernel)

private theorem closed94 : ClosedState state94 :=
  closeState state94 [state93] (addChild closed93 noChildren) (by decide) pass94

private def state95 : Hole :=
  (29728969406848774734509491854061122703642141146205, 107097, 59429654425741853372407536156931609407814285393920, 65536, 3, [], [(24571, 16384), (9343, 8192), (8191, 4096), (823, 512), (1531, 1024), (487, 256), (127, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass95 := (show checkState state95 [state89, state90, state92, state94] = true from by decide +kernel)

private theorem closed95 : ClosedState state95 :=
  closeState state95 [state89, state90, state92, state94] (addChild closed89 (addChild closed90 (addChild closed92 (addChild closed94 noChildren)))) (by decide) pass95

private def state96 : Hole :=
  (129500269827058938402180788069003684532985, 8861, 258839092497033169211383196056781523517440, 8192, 2, [], [(8191, 4096), (6143, 4096), (823, 512), (1531, 1024), (487, 256), (127, 64), (73, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass96 := (show checkState state96 [state73, state75, state77, state78, state88, state95] = true from by decide +kernel)

private theorem closed96 : ClosedState state96 :=
  closeState state96 [state73, state75, state77, state78, state88, state95] (addChild closed73 (addChild closed75 (addChild closed77 (addChild closed78 (addChild closed88 (addChild closed95 noChildren)))))) (by decide) pass96

private def state97 : Hole :=
  (2573672203582471472635686807620345, 4431, 5142670720756712937581205289697280, 4096, 2, [], [(823, 512), (1531, 1024), (487, 256), (127, 64), (73, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass97 := (show checkState state97 [state67, state70, state72, state96] = true from by decide +kernel)

private theorem closed97 : ClosedState state97 :=
  closeState state97 [state67, state70, state72, state96] (addChild closed67 (addChild closed70 (addChild closed72 (addChild closed96 noChildren)))) (by decide) pass97

private def state98 : Hole :=
  (2042575912774290005448901565, 769, 4073828488013568894000168960, 512, 2, [], [(487, 256), (383, 256), (127, 64), (103, 64), (73, 64), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass98 := (show checkState state98 [state54, state55, state57, state61, state97] = true from by decide +kernel)

private theorem closed98 : ClosedState state98 :=
  closeState state98 [state54, state55, state57, state61, state97] (addChild closed54 (addChild closed55 (addChild closed57 (addChild closed61 (addChild closed97 noChildren))))) (by decide) pass98

private def state99 : Hole :=
  (4194201052924620134391995, 385, 8348009196749116586065920, 256, 2, [547], [(383, 256), (127, 64), (103, 64), (73, 64), (61, 32), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass99 := (show checkState state99 [state29, state30, state32, state35, state36, state98] = true from by decide +kernel)

private theorem closed99 : ClosedState state99 :=
  closeState state99 [state29, state30, state32, state35, state36, state98] (addChild closed29 (addChild closed30 (addChild closed32 (addChild closed35 (addChild closed36 (addChild closed98 noChildren)))))) (by decide) pass99

private def state100 : Hole :=
  (187999558852105, 49, 355946704404480, 32, 1, [137, 547], [(31, 16), (37, 32), (13, 8), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass100 := (show checkState state100 [state0, state2, state4, state5, state9, state12, state14, state28, state99] = true from by decide +kernel)

private theorem closed100 : ClosedState state100 :=
  closeState state100 [state0, state2, state4, state5, state9, state12, state14, state28, state99] (addChild closed0 (addChild closed2 (addChild closed4 (addChild closed5 (addChild closed9 (addChild closed12 (addChild closed14 (addChild closed28 (addChild closed99 noChildren))))))))) (by decide) pass100

private def state101 : Hole :=
  (663584845, 13, 1045426176, 8, 1, [23, 137, 547], [(5, 4), (7, 4), (11, 8)])

set_option maxHeartbeats 2000000 in
private def pass101 := (show checkState state101 [state100] = true from by decide +kernel)

private theorem closed101 : ClosedState state101 :=
  closeState state101 [state100] (addChild closed100 noChildren) (by decide) pass101

theorem root_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 13 (2 ^ 𝓭        13) 1 (keepGe 13 x0) (mkOQ x0) (succProd x0) x0.prod → False :=
  closed101 C

theorem excluded {m : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h3P : 3 ∉ P) (hbad : ∀ p ∈ P, isBad p = false)
    (hmust : ∀ y, isMust y = true → y ∈ P)
    (hmust_kill : ∀ (N Pi : ℕ) (X : List ℕ), Pi = X.prod → (∀ p ∈ P, p < N → p ∈ X) → mustKill N Pi = true → False)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * (∏ p ∈ P, (p + 1)) = 2 ^ (m + 1) * 3 ^ 7 * (∏ p ∈ P, p))
    (hodd : Odd m) (hm256 : 256 ≤ m)
    (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h11 : 11 ∈ P) : False := by
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (𝒢.mp                    h')
  obtain ⟨S1, _, S3, _, _, S6, S7, S8⟩ := facts hp (prime_dvd_prime_pow (z := 3) (e := 7) (by norm_num)) E
  have hdiv : 547 ∣ 1 + 3 ^ 7 := by decide
  have h547 := S7 547 (by norm_num) (by decide) (hn3 (by decide)) hdiv
  have h137 := S1 137 (by norm_num) (by decide) (hn3 (by decide)) 547 h547 (by decide)
  have h23 := S1 23 (by norm_num) (by decide) (hn3 (by decide)) 137 h137 (by decide)
  have closed := S8 547 (by norm_num) (by decide) (hn3 (by decide)) hdiv
  have hj := three_dvd_two_pow_add_one (𝔉.mp           hodd)
  have hled : ¬ 3 ^ 7 ∣ ∏ p ∈ P, (p + 1) := by
    intro h
    have hprod := Nat.mul_dvd_mul hj h
    have h8 : 3 ^ 7 * 3 ∣ (2 ^ m + 1) * (1 + 3 ^ 7) * (∏ p ∈ P, (p + 1)) := by
      convert Nat.dvd_mul_right_of_dvd hprod (1 + 3 ^ 7) using 1 <;> ring
    rw [E, show 2 ^ (m + 1) * 3 ^ 7 * (∏ p ∈ P, p) = 3 ^ 7 * (2 ^ (m + 1) * (∏ p ∈ P, p)) by ring] at h8
    have hh := 𝓻                           (by decide : 0 < 3 ^ 7) h8
    rcases 𝓀.dvd_mul.mp               hh with htwo | hsup
    · exact (by decide : ¬ 3 ∣ 2) (𝓀.dvd_of_dvd_pow               htwo)
    obtain ⟨p, hpP, hd⟩ := (Prime.dvd_finsetProd_iff 𝓀.prime               _).mp hsup
    exact h3P (((𝒾                          𝓀               (hp p hpP).1).mp hd).symm ▸ hpP)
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
    simp only [x0, 𝒦            , 𝓉               , or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro p hpP hlt
    have hpr := (hp p hpP).1
    have hn2 := (hp p hpP).2
    interval_cases p <;> first | decide | exact absurd hpr (by decide) | exact False.elim (h3P hpP) | exact False.elim (hn2 rfl)

theorem result : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1.H2 := by
  refine ⟨255, ?_⟩
  intro R hR ho hv hw he h_47 h_61 h_43 h_191
  let b := ∑ x ∈ R, (x + 1).factorization 2
  change Odd (b + 13) at ho
  change (2 ^ (b + 13) + 1) * (∏ x ∈ R, (x + 1)) = 2 ^ b * 10395 * (∏ x ∈ R, x) at he
  change b + 13 ≤ 255
  by_contra! hbig
  let D : Finset ℕ := {5, 7, 11, 23, 137, 547}
  let P := D ∪ R
  have dis : Disjoint D R := by
    refine 𝓪.mpr                    fun x hx h => (hR x h).2 ?_
    simp only [D, 𝒲                , 𝒢                   ] at hx ⊢
    tauto
  have hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := by
    intro p h
    rcases 𝓢.mp                h with hd | hr
    · simp only [D, 𝒲                , 𝒢                   ] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · exact ⟨(hR p hr).1, fun e => (hR p hr).2 (e.symm ▸ 𝔀                      2 _)⟩
  have h3P : 3 ∉ P := fun h => (𝓢.mp                h).elim (by decide) fun hr => (hR 3 hr).2 (by decide)
  have E : (2 ^ (b + 13) + 1) * (1 + 3 ^ 7) * (∏ p ∈ P, (p + 1)) = 2 ^ (b + 13 + 1) * 3 ^ 7 * (∏ p ∈ P, p) := by
    simp only [P, 𝓰                 dis]
    calc
      _ = ((2 ^ (b + 13) + 1) * (∏ p ∈ R, (p + 1))) * ((1 + 3 ^ 7) * ∏ p ∈ D, (p + 1)) := by ring
      _ = _ := by
        rw [he]
        simp only [show (∏ p ∈ D, (p + 1)) = 1045426176 from by dsimp [D]; decide +kernel,
          show (∏ p ∈ D, p) = 663584845 from by dsimp [D]; decide +kernel, pow_add]
        ring
  have hbad : ∀ p ∈ P, isBad p = false := by
    intro p hpP
    rcases 𝓢.mp                hpP with hpD | hpR
    · simp only [D, 𝒲                , 𝒢                   ] at hpD
      rcases hpD with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · have hne17 : p ≠ 17 := fun h => (hR p hpR).2 (by rw [h]; decide)
      have hne47 : p ≠ 47 := fun h => h_47 (h ▸ hpR)
      have hne43 : p ≠ 43 := fun h => h_43 (h ▸ hpR)
      have hne191 : p ≠ 191 := fun h => h_191 (h ▸ hpR)
      unfold isBad
      rw [beq_false_iff.mpr hne17]
      rw [beq_false_iff.mpr hne47]
      rw [beq_false_iff.mpr hne43, beq_false_iff.mpr hne191]
      rfl
  have hmust : ∀ y, isMust y = true → y ∈ P := by
    intro y hy
    unfold isMust at hy
    rw [𝒰                     hy]; exact 𝓿                      _ h_61
  have hmust_kill : ∀ (N Pi : ℕ) (X : List ℕ), Pi = X.prod → (∀ p ∈ P, p < N → p ∈ X) → mustKill N Pi = true → False := by
    intro N Pi X hPi hcl hm
    unfold mustKill at hm
    simp only [𝒬               , 𝒶                , beq_false_iff, 𝒵         ] at hm
    have hmem : 61 ∈ X := hcl 61 (𝓿                      _ h_61) hm.1
    exact hm.2 (𝓐                      (hPi ▸ 𝔖             hmem))
  exact excluded hp h3P hbad hmust hmust_kill E ho (by omega)
    (𝓦                     _ (by decide)) (𝓦                     _ (by decide)) (𝓦                     _ (by decide))

end OMA.H3H2_H3_H4_No191

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1.H2 :=
  OMA.H3H2_H3_H4_No191.result
