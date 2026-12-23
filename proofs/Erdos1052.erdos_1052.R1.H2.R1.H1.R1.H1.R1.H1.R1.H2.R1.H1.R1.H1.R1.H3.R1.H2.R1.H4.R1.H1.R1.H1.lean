import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
open Bool renaming and_eq_true → 𝒯,or_eq_true → 𝒴,not_eq_true' → 𝒷,and_eq_false_iff → 𝓋,not_eq_false' → 𝓢,or_eq_false_iff → 𝓰,or_true → 𝔇,false_or → 𝕌
open Finset renaming mem_filter → 𝒞,mem_singleton → 𝒦,mem_insert → 𝒳,prod_filter_mul_prod_filter_not → 𝒸,prod_nonneg → 𝒻,mem_union_right → 𝒽,prod_le_prod → 𝓌,prod_sdiff → 𝓏,prod_singleton → 𝓒,singleton_subset_iff → 𝓛,mem_union → 𝓧,min'_mem → 𝓩,mem_union_left → 𝓪,mem_coe → 𝓭,disjoint_left → 𝓮,prod_union → 𝓴,prod_empty → 𝓵,prod_const → 𝓶,prod_pos → 𝓼,mem_insert_self → 𝔄,mul_prod_erase → 𝔅,mem_sdiff → 𝔓,union_subset → 𝔧,prod_insert → 𝔨,prod_dvd_prod_of_subset → 𝔩,prod_dvd_prod_of_dvd → 𝔪,prod_div_distrib → 𝔫,prod_congr → 𝔬,not_nonempty_iff_eq_empty → 𝔭,notMem_empty → 𝔮,min'_le → 𝔯,mem_insert_of_mem → 𝔰,induction_on → 𝔱,dvd_prod_of_mem → 𝔲,card_le_card_of_injOn → 𝔳
open List renaming not_mem_nil → 𝒜,mem_cons → 𝒢,mem_cons_of_mem → 𝒩,mem_cons_self → 𝒪,mem_map → 𝒹,pairwise_cons → 𝓁,mem_toFinset → 𝓅,map_cons → 𝓇,prod_cons → 𝓑,prod_pos → 𝓖,nodup_cons → 𝓙,mem_append → 𝓚,prod_toFinset → 𝓳,length → 𝓽,dvd_prod → 𝔃,toFinset_card_le → 𝔴,suffix_refl → 𝔵,suffix_cons_iff → 𝔶,suffix_cons → 𝔷,prod_nil → 𝔸,pairwise_singleton → 𝔹,nodup_nil → 𝔾,mem_filter → 𝕀,map_nil → 𝕁,map_id' → 𝕂,length_map → 𝕃,all_eq_true → 𝕄
open List.Sublist renaming refl → 𝓗,cons → 𝔂
open Nat renaming succ → 𝒥,le_of_ble_eq_true → 𝒬,pow_le_pow_right → 𝒰,eq_of_beq_eq_true → 𝒱,mul_le_mul_right → 𝒲,mul_le_mul_left → 𝒵,blt_eq → 𝒶,le_mul_of_pos_left → 𝒾,dvd_of_mod_eq_zero → 𝒿,prime_dvd_prime_iff_eq → 𝓀,prime_three → 𝓂,one_le_pow → 𝓃,mul_pos → 𝓆,mod_eq_zero_of_dvd → 𝓉,cast_succ → 𝓊,cast_sub → 𝓍,cast_nonneg → 𝓎,le_mul_of_pos_right → 𝓐,mul_dvd_mul_right → 𝓓,ble_eq → 𝓔,prime_of_mem_primeFactors → 𝓘,Coprime → 𝓣,not_prime_one → 𝓥,le_of_dvd → 𝓨,beq_eq → 𝓫,succ_pos → 𝓬,ble_eq_true_of_le → 𝓯,log2 → 𝓱,pow_lt_pow_right → 𝓲,eq_zero_or_pos → 𝓷,coprime_primes → 𝓸,exists_eq_pow_mul_and_not_dvd → 𝓹,succ_le_of_lt → 𝓺,gcd_dvd_right → 𝓻,mul_lt_mul_of_pos_right → 𝓾,dvd_of_mul_dvd_mul_left → 𝓿,dvd_of_mem_primeFactors → 𝔀,mul_lt_mul_of_pos_left → 𝔁,mul_div_cancel_left → 𝔈,cast_pow → 𝔉,cast_one → 𝔊,cast_mul → 𝔍,cast_add → 𝔎,odd_iff → 𝔏,mem_primeFactors → 𝔐,coprime_two_left → 𝔑,succ_eq_add_one → 𝔒,sub_add_cancel → 𝔔,add_sub_cancel → 𝔖,lt_log2_self → 𝔗,log2_self_le → 𝔘,gcd_dvd_left → 𝔙,beq_refl → 𝔚,zero_le → 𝔞,mul_mod → 𝔟,le_succ → 𝔡
open Nat.Prime renaming coprime_iff_not_dvd → 𝓈,prime → 𝓦


/-! Adapted from the merged parent proof in proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.H1.lean
   (Apache-2.0, @PastaPastaPasta, building on @aroth01, @Raimo33 and @Saevarl).
   Start the search with the primes forced in this branch and their odd prime divisors of p+1. -/

namespace OMA.E1052Branch1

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
  | 𝒥        _, _, 0 => Nat.mod 1 v
  | 𝒥        f, b, 𝒥        e0 =>
    Nat.mod (Nat.mul (Nat.pow (powMod v f b (Nat.div (𝒥        e0) 256)) 256)
      (Nat.pow b (Nat.mod (𝒥        e0) 256))) v

def comp (fu v : ℕ) : Bool :=
  and (Nat.blt 3 v) (not (Nat.beq (powMod v fu 3 (Nat.sub v 1)) 1))

def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => or (Nat.beq v x) (memB v t)

def isBad (v : ℕ) : Bool := or (Nat.beq v 17) (or (Nat.beq v 47) (Nat.beq v 61))
def isMust (v : ℕ) : Bool := or (Nat.beq v 191) (Nat.beq v 1663)
def mustKill (N Pi : ℕ) : Bool := or (and (Nat.blt 191 N) (not (Nat.beq (Nat.mod Pi 191) 0))) (and (Nat.blt 1663 N) (not (Nat.beq (Nat.mod Pi 1663) 0)))

def stepP (N cw pc pw : ℕ) : ℕ :=
  cond (Nat.ble (Nat.mul (Nat.div pw pc) cw) (Nat.mul 2 N)) (Nat.div pw pc) (Nat.div (Nat.div pw pc) 2)

def genLeaf (N : ℕ) (acc : List ℕ) : ℕ → List ℕ
  | 0 => acc
  | 𝒥        y =>
    cond (and (Nat.blt N (𝒥        y)) (Nat.blt (𝒥        y) (Nat.mul 2 N)))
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
  | 𝒥        k, w, pw, acc =>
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
    cond (and (not (Nat.beq v y)) (and (Nat.beq (Nat.gcd (𝒥        v) D) 1)
        (not (Nat.beq (Nat.mod (Nat.mul (𝒥        v) S2) (Nat.pow 3 7)) 0))))
      (v :: keepR y D S2 t) (keepR y D S2 t)

def keepGe (N : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: t => cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t)

def upOkA (Pi S : ℕ) : Bool := Nat.ble (Nat.mul 4374 Pi) (Nat.mul 2188 S)

def ledgerGo (S : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | 𝒥        k, r =>
    cond (Nat.beq (Nat.mod (Nat.mul (Nat.pow 3 (𝒥        r)) S) (Nat.pow 3 7)) 0) r (ledgerGo S k (𝒥        r))

def ledgerLeftA (S : ℕ) : ℕ := ledgerGo S 6 0

def mPair (N : ℕ) : ℕ × ℕ :=
  cond (Nat.ble N 524287)
    (cond (Nat.ble N 127)
      (cond (Nat.ble N 31) (MN0, MD0) (MN1, MD1))
      (cond (Nat.ble N 8191) (MN2, MD2)
        (cond (Nat.ble N 131071) (MN3, MD3) (MN4, MD4))))
    (cond (Nat.ble N 2305843009213693951)
      (cond (Nat.ble N 2147483647) (MN5, MD5) (MN6, MD6))
      (cond (Nat.ble N 618970019642690137449562111) (MN7, MD7) (𝒥        N, Nat.sub N 3)))

def minNat (a b : ℕ) : ℕ := cond (Nat.ble a b) a b
def maxNat (a b : ℕ) : ℕ := cond (Nat.ble a b) b a

def ngap (Pi S : ℕ) : ℕ :=
  minNat (𝒥        (Nat.div (Nat.mul 2188 S) (Nat.sub (Nat.mul 4374 Pi) (Nat.mul 2188 S)))) NGAP_CAP

def pow2Go (n : ℕ) : List ℕ → ℕ → ℕ
  | [], p => p
  | s :: rest, p =>
    cond (Nat.ble (Nat.mul p s) n) (pow2Go n rest (Nat.mul p s)) (pow2Go n rest p)

def pow2Of (n : ℕ) : ℕ :=
  pow2Go n [18446744073709551616, 4294967296, 65536, 256, 16, 4, 2] 1

def fuGo (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, fu, _ => fu
  | 𝒥        k, fu, p256 =>
    cond (Nat.ble (Nat.mul 2 n) p256) fu (fuGo n k (𝒥        fu) (Nat.mul 256 p256))

def fuOf (n : ℕ) : ℕ := fuGo n 16 1 256

def liftQAux (N v1 : ℕ) : ℕ := cond (Nat.blt N v1) v1 (Nat.mul 2 v1)

def liftQ (N PN q pq : ℕ) : ℕ :=
  cond (Nat.blt N (Nat.mul 2 q)) (Nat.mul 2 q) (liftQAux N (Nat.mul (Nat.div PN pq) q))

def mod3Pair (Ljoint v : ℕ) : ℕ × ℕ :=
  cond (Nat.beq (Nat.mod (Nat.sub v 1) 3) 0)
    (cond (and (not (Nat.beq Ljoint 0)) (Nat.ble Ljoint (Nat.sub (Nat.mul 2 v) 1)))
      (𝒥        Ljoint, Nat.sub Ljoint 1)
      (Nat.mul 2 v, Nat.sub (Nat.mul 2 v) 2))
    (cond (and (not (Nat.beq Ljoint 0)) (Nat.ble Ljoint (Nat.sub v 1)))
      (𝒥        Ljoint, Nat.sub Ljoint 1)
      (v, Nat.sub v 2))

def lowMod3Loop (N PN : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], num, den => Nat.blt num den
  | [(q, pq)], num, den =>
    match mod3Pair 0 (liftQ N PN q pq) with
    | (fn, fd) => Nat.blt (Nat.mul num fn) (Nat.mul den fd)
  | (q, pq) :: (q2, pq2) :: rest, num, den =>
    cond (Nat.ble (Nat.sub (Nat.mul 2 (Nat.mul q q2)) 1) N)
      (lowMod3Loop N PN ((q2, pq2) :: rest) (Nat.mul num (𝒥        N)) (Nat.mul den (Nat.sub N 1)))
      (match mod3Pair (Nat.sub (Nat.mul 2 (Nat.mul q q2)) 1) (liftQ N PN q pq) with
       | (fn, fd) => lowMod3Loop N PN ((q2, pq2) :: rest) (Nat.mul num fn) (Nat.mul den fd))

def badSolo (F : List ℕ) (y : ℕ) : Bool :=
  or (Nat.beq (Nat.mod y 3) 0) (or (isBad y) (or (memB y F) (smallComp y)))

def gcd3Pair (F : List ℕ) (Ljoint : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, v =>
    cond (and (not (Nat.beq Ljoint 0)) (Nat.ble Ljoint (Nat.sub v 1)))
      (𝒥        Ljoint, Nat.sub Ljoint 1)
      (v, Nat.sub v 2)
  | 𝒥        k, v =>
    cond (and (not (Nat.beq Ljoint 0)) (Nat.ble Ljoint (Nat.sub v 1)))
      (𝒥        Ljoint, Nat.sub Ljoint 1)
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
      (lowGcd3Loop N PN F ((q2, pq2) :: rest) (Nat.mul num (𝒥        N)) (Nat.mul den (Nat.sub N 1)))
      (match gcd3Pair F (Nat.sub (Nat.mul 2 (Nat.mul q q2)) 1) 3 (liftQ N PN q pq) with
       | (fn, fd) => lowGcd3Loop N PN F ((q2, pq2) :: rest) (Nat.mul num fn) (Nat.mul den fd))

def lowOkFast (OQ : List (ℕ × ℕ)) (S Pi L : ℕ) : Bool :=
  and (Nat.ble 8 L)
    (match mPair L with
    | (mn, md) =>
      Nat.blt
        (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.add (Nat.pow 2 256) 1) 2188) S) mn)
          (Nat.pow (𝒥        L) (Nat.add (𝓽           OQ) (ledgerLeftA S))))
        (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 (Nat.pow 2 256)) 2187) Pi) md)
          (Nat.pow (Nat.sub L 1) (Nat.add (𝓽           OQ) (ledgerLeftA S)))))

def lowOkBoundary (OQ : List (ℕ × ℕ)) (F : List ℕ) (S Pi N PN ng : ℕ) : Bool :=
  and (Nat.ble 8 N)
    (match mPair N with
    | (mn, md) =>
      or
        (Nat.blt
          (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.add (Nat.pow 2 256) 1) 2188) S) mn)
            (Nat.pow (𝒥        N) (Nat.add (𝓽           OQ) (ledgerLeftA S))))
          (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 (Nat.pow 2 256)) 2187) Pi) md)
            (Nat.pow (Nat.sub N 1) (Nat.add (𝓽           OQ) (ledgerLeftA S)))))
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
def advFu (fu N' : ℕ) : ℕ := cond (Nat.ble (Nat.mul 2 N') (Nat.pow 256 fu)) fu (𝒥        fu)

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
  | 𝒥        f, N, PN, fu, F, OQ, S, Pi, l =>
    or (upOkA Pi S)
      (match ngap Pi S with
      | 0 => false
      | 𝒥        ng0 =>
        cond (Nat.ble (advN N) (𝒥        ng0))
          (match pow2Of (𝒥        ng0), fuOf (𝒥        ng0) with
          | 0, _ => false
          | _, 0 => false
          | 𝒥        pn0, 𝒥        fu0 =>
            or (mustKill (𝒥        ng0) Pi)
              (or (lowOkBoundary OQ (keepGe (𝒥        ng0) F) S Pi (𝒥        ng0) (𝒥        pn0) (𝒥        ng0))
                (or (isHole holes Pi (𝒥        ng0) S (𝒥        pn0) (𝒥        fu0) (keepGe (𝒥        ng0) F) OQ)
                  (search holes f (𝒥        ng0) (𝒥        pn0) (𝒥        fu0) (keepGe (𝒥        ng0) F) OQ S Pi
                    (genZ (𝒥        ng0) OQ S 7 1 (Nat.mul 2 (𝒥        pn0)) [])))))
          (or (lowOkFast OQ S Pi (maxNat N (𝒥        ng0)))
            (match firstLive fu (𝒥        ng0) F l with
            | none =>
              match advN N with
              | 0 => false
              | 𝒥        n20 =>
                match advP PN (𝒥        n20), advFu fu (𝒥        n20) with
                | 0, _ => false
                | _, 0 => false
                | 𝒥        pn0, 𝒥        fu0 =>
                  or (mustKill (𝒥        n20) Pi)
                    (or (lowOkBoundary OQ (keepGe (𝒥        n20) F) S Pi (𝒥        n20) (𝒥        pn0) (𝒥        ng0))
                      (or (isHole holes Pi (𝒥        n20) S (𝒥        pn0) (𝒥        fu0) (keepGe (𝒥        n20) F) OQ)
                        (search holes f (𝒥        n20) (𝒥        pn0) (𝒥        fu0) (keepGe (𝒥        n20) F) OQ S Pi
                          (genZ (𝒥        n20) OQ S 7 1 (Nat.mul 2 (𝒥        pn0)) []))))
            | some (y, r) =>
              and (search holes f N PN fu F (consO y PN (keepO (𝒥        y) OQ)) (Nat.mul (𝒥        y) S) (Nat.mul y Pi)
                    (keepR y (Nat.gcd (𝒥        y) Pi) (Nat.mul (𝒥        y) S) r))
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
  · intro h he; rw [he, 𝔚           ] at h; exact absurd h (by simp)
  · intro h
    cases hb : Nat.beq a b
    · rfl
    · exact absurd (𝒱                     hb) h

theorem ble_false {a b : ℕ} : Nat.ble a b = false ↔ b < a := by
  constructor
  · intro h; by_contra hlt; rw [𝓯                     (not_lt.mp hlt)] at h; exact absurd h (by simp)
  · intro h
    cases hb : Nat.ble a b
    · rfl
    · exact absurd (𝒬                     hb) (not_le.mpr h)

theorem blt_false {a b : ℕ} : Nat.blt a b = false ↔ b ≤ a := by
  constructor
  · intro h; by_contra hlt
    have h2 : Nat.blt a b = true := by rw [𝒶         ]; exact not_le.mp hlt
    rw [h2] at h; exact absurd h (by simp)
  · intro h
    cases hb : Nat.blt a b
    · rfl
    · rw [𝒶         ] at hb; exact absurd hb (not_lt.mpr h)

theorem minNat_eq (a b : ℕ) : minNat a b = min a b := by
  unfold minNat
  cases hb : Nat.ble a b
  · rw [cond_false]; have := ble_false.mp hb; omega
  · rw [cond_true]; have := 𝒬                     hb; omega

theorem maxNat_eq (a b : ℕ) : maxNat a b = max a b := by
  unfold maxNat
  cases hb : Nat.ble a b
  · rw [cond_false]; have := ble_false.mp hb; omega
  · rw [cond_true]; have := 𝒬                     hb; omega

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
    rw [𝔟          , ← Nat.pow_mod, ← 𝔟          ]

theorem prim105_coprime {p : ℕ} (hp : p.Prime) (h7 : 7 < p) : Nat.gcd p 105 = 1 := by
  have hP : (105 : ℕ) = ([3, 5, 7] : List ℕ).prod := by decide
  have hsm : ∀ a ∈ ([3, 5, 7] : List ℕ), 0 < a ∧ a ≤ 7 := by decide
  refine (𝓈                             hp).mpr fun hd => ?_
  rw [hP] at hd
  obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff (𝓦               hp)).mp hd
  have h1 := 𝓨             (hsm a ha).1 hpa
  have h2 := (hsm a ha).2
  omega

theorem prim47_coprime {p : ℕ} (hp : p.Prime) (h47 : 47 < p) : Nat.gcd p P47 = 1 := by
  have hP : P47 = ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ).prod := by decide
  have hsm : ∀ a ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ), 0 < a ∧ a ≤ 47 := by decide
  refine (𝓈                             hp).mpr fun hd => ?_
  rw [hP] at hd
  obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff (𝓦               hp)).mp hd
  have h1 := 𝓨             (hsm a ha).1 hpa
  have h2 := (hsm a ha).2
  omega

theorem prim97_coprime {p : ℕ} (hp : p.Prime) (h97 : 97 < p) : Nat.gcd p P97 = 1 := by
  have hP : P97 = ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] : List ℕ).prod := by decide
  have hsm : ∀ a ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] : List ℕ), 0 < a ∧ a ≤ 97 := by decide
  refine (𝓈                             hp).mpr fun hd => ?_
  rw [hP] at hd
  obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff (𝓦               hp)).mp hd
  have h1 := 𝓨             (hsm a ha).1 hpa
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
      · rw [cond_true, prim105_coprime hp (𝒶.mp          h7)]; rfl
    · rw [cond_true, prim47_coprime hp (𝒶.mp          h47)]; rfl
  · rw [cond_true, prim97_coprime hp (𝒶.mp          h97)]; rfl

theorem not_comp {p fu : ℕ} (hp : p.Prime) (hfu : p - 1 < 256 ^ fu) : comp fu p = false := by
  rw [comp_eq, 𝓋                    ]
  by_cases h3 : 3 < p
  · right
    have hcop : 𝓣           3 p := (𝓸                  𝓂               hp).mpr (by omega)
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
    rw [memB_cons, 𝒴              , memB_iff v t, 𝒢            ]
    constructor
    · rintro (h | h)
      · exact Or.inl (𝒱                     h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ 𝔚            v)
      · exact Or.inr h

theorem firstLive_none (fu ng : ℕ) (F : List ℕ) :
    ∀ l : List ℕ, firstLive fu ng F l = none → ∀ v ∈ l, dead fu ng F v = true
  | [], _, v, hv => absurd hv 𝒜               
  | u :: r, h, v, hv => by
    rw [firstLive_cons] at h
    cases hd : dead fu ng F u
    · rw [hd, cond_false] at h; exact absurd h (by simp)
    · rw [hd, cond_true] at h
      rcases 𝒢.mp             hv with rfl | hv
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
      exact ⟨[], rfl, fun v hv => absurd hv 𝒜               , hd⟩
    · rw [hd, cond_true] at h
      obtain ⟨pre, hl, hpre, hy⟩ := firstLive_some fu ng F t y r h
      refine ⟨u :: pre, by rw [hl]; rfl, fun v hv => ?_, hy⟩
      rcases 𝒢.mp             hv with rfl | hv
      · exact hd
      · exact hpre v hv

theorem mem_keepO (y1 : ℕ) : ∀ (t : List (ℕ × ℕ)) (e : ℕ × ℕ), e ∈ keepO y1 t ↔ e ∈ t ∧ ¬ e.1 ∣ y1
  | [], e => by
    have h0 : keepO y1 [] = [] := rfl
    rw [h0]; simp
  | a :: t, e => by
    rw [keepO_cons]
    cases hd : Nat.beq (y1 % a.1) 0
    · have hna : ¬ a.1 ∣ y1 := fun hdv => beq_false_iff.mp hd (𝓉                      hdv)
      rw [cond_false, 𝒢            , 𝒢            , mem_keepO y1 t e]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, hna⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩
    · have ha : a.1 ∣ y1 := 𝒿                      (𝒱                     hd)
      rw [cond_true, 𝒢            , mem_keepO y1 t e]
      constructor
      · rintro ⟨h, h2⟩; exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd ha h2
        · exact ⟨h, h2⟩

theorem nodup_keepO (y1 : ℕ) : ∀ {t : List (ℕ × ℕ)},
    (t.map Prod.fst).Nodup → ((keepO y1 t).map Prod.fst).Nodup
  | [], _ => 𝔾             
  | a :: t, h => by
    rw [𝓇            , 𝓙              ] at h
    rw [keepO_cons]
    cases Nat.beq (y1 % a.1) 0
    · rw [cond_false, 𝓇            , 𝓙              ]
      refine ⟨fun hm => h.1 ?_, nodup_keepO y1 h.2⟩
      obtain ⟨e, he, hea⟩ := 𝒹.mp            hm
      exact 𝒹.mpr            ⟨e, ((mem_keepO y1 t e).mp he).1, hea⟩
    · rw [cond_true]; exact nodup_keepO y1 h.2

theorem mem_insOQ (e : ℕ × ℕ) : ∀ (t : List (ℕ × ℕ)) (x : ℕ × ℕ), x ∈ insOQ e t ↔ x = e ∨ x ∈ t
  | [], x => by simp [insOQ_nil]
  | a :: t, x => by
    rw [insOQ_cons]
    cases Nat.blt e.1 a.1
    · rw [cond_false, 𝒢            , 𝒢            , mem_insOQ e t x]; tauto
    · rw [cond_true, 𝒢            , 𝒢            ]

theorem pairwise_insOQ {e : ℕ × ℕ} : ∀ {t : List (ℕ × ℕ)},
    t.Pairwise (fun a b => a.1 < b.1) → (∀ a ∈ t, e.1 ≠ a.1) →
    (insOQ e t).Pairwise (fun a b => a.1 < b.1)
  | [], _, _ => 𝔹                       _ _
  | a :: t, h, hne => by
    rw [𝓁                 ] at h
    rw [insOQ_cons]
    cases hb : Nat.blt e.1 a.1
    · have hle : a.1 ≤ e.1 := blt_false.mp hb
      have hlt : a.1 < e.1 := lt_of_le_of_ne hle (Ne.symm (hne a 𝒪                 ))
      rw [cond_false, 𝓁                 ]
      refine ⟨fun b hb' => ?_, pairwise_insOQ h.2 (fun b hb' => hne b (𝒩                    _ hb'))⟩
      rcases (mem_insOQ e t b).mp hb' with rfl | hb'
      · exact hlt
      · exact h.1 b hb'
    · have hlt : e.1 < a.1 := 𝒶.mp          hb
      rw [cond_true, 𝓁                 ]
      refine ⟨fun b hb' => ?_, 𝓁.mpr                  h⟩
      rcases 𝒢.mp             hb' with rfl | hb'
      · exact hlt
      · exact lt_trans hlt (h.1 b hb')

theorem mem_sortOQ : ∀ (t : List (ℕ × ℕ)) (x : ℕ × ℕ), x ∈ sortOQ t ↔ x ∈ t
  | [], x => by simp [sortOQ_nil]
  | a :: t, x => by rw [sortOQ_cons, mem_insOQ, mem_sortOQ t x, 𝒢            ]

theorem pairwise_sortOQ : ∀ (t : List (ℕ × ℕ)),
    (t.map Prod.fst).Nodup → (sortOQ t).Pairwise (fun a b => a.1 < b.1)
  | [], _ => List.Pairwise.nil
  | a :: t, h => by
    rw [𝓇            , 𝓙              ] at h
    rw [sortOQ_cons]
    refine pairwise_insOQ (pairwise_sortOQ t h.2) fun b hb heq => ?_
    exact h.1 (𝒹.mpr            ⟨b, (mem_sortOQ t b).mp hb, heq.symm⟩)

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
          rw [𝒯               , 𝒯               , 𝒷                , 𝒷                , beq_false_iff, beq_false_iff]
          exact ⟨h1, by rw [h2]; rfl, fun h0 => h3 (𝒿                      h0)⟩
        rw [hb] at hd; exact absurd hd (by simp)
      rw [cond_false, 𝒢            , mem_keepR y D S2 t v]
      constructor
      · rintro ⟨h, h2⟩; exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd h2 hna
        · exact ⟨h, h2⟩
    · rw [𝒯               , 𝒯               , 𝒷                , 𝒷                , beq_false_iff, beq_false_iff] at hd
      have ha : a ≠ y ∧ Nat.gcd (a + 1) D = 1 ∧ ¬ 3 ^ 7 ∣ (a + 1) * S2 :=
        ⟨hd.1, 𝒱                     hd.2.1, fun h0 => hd.2.2 (𝓉                      h0)⟩
      rw [cond_true, 𝒢            , 𝒢            , mem_keepR y D S2 t v]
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
      rw [cond_false, 𝒢            , mem_keepGe N t x]
      constructor
      · rintro ⟨h, h2⟩; exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd h2 hna
        · exact ⟨h, h2⟩
    · have ha : N ≤ a := 𝒬                     hd
      rw [cond_true, 𝒢            , 𝒢            , mem_keepGe N t x]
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
    rw [h0, 𝒯               ] at h
    rw [𝒱                     h.1, eqL_eq s t h.2]

theorem eqP_eq : ∀ (s t : List (ℕ × ℕ)), eqP s t = true → s = t
  | [], [], _ => rfl
  | [], b :: t, h => by have h0 : eqP [] (b :: t) = false := rfl; rw [h0] at h; exact absurd h (by simp)
  | a :: s, [], h => by have h0 : eqP (a :: s) [] = false := rfl; rw [h0] at h; exact absurd h (by simp)
  | (a1, a2) :: s, (b1, b2) :: t, h => by
    have h0 : eqP ((a1, a2) :: s) ((b1, b2) :: t) = (Nat.beq a1 b1 && (Nat.beq a2 b2 && eqP s t)) := rfl
    rw [h0, 𝒯               , 𝒯               ] at h
    rw [𝒱                     h.1, 𝒱                     h.2.1, eqP_eq s t h.2.2]

theorem isHole_mem : ∀ (hs : List Hole) (Pi N S PN fu : ℕ) (F : List ℕ)
    (OQ : List (ℕ × ℕ)), isHole hs Pi N S PN fu F OQ = true → (Pi, N, S, PN, fu, F, OQ) ∈ hs
  | [], Pi, N, S, PN, fu, F, OQ, h => by
    have h0 : isHole [] Pi N S PN fu F OQ = false := rfl
    rw [h0] at h; exact absurd h (by simp)
  | (a1, a2, a3, a4, a5, a6, a7) :: t, Pi, N, S, PN, fu, F, OQ, h => by
    have h0 : isHole ((a1, a2, a3, a4, a5, a6, a7) :: t) Pi N S PN fu F OQ =
        ((Nat.beq a1 Pi && (Nat.beq a2 N && (Nat.beq a3 S && (Nat.beq a4 PN && (Nat.beq a5 fu &&
          (eqL a6 F && eqP a7 OQ)))))) || isHole t Pi N S PN fu F OQ) := rfl
    rw [h0, 𝒴              ] at h
    rcases h with h | h
    · simp only [𝒯               ] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      rw [𝒱                     h1, 𝒱                     h2, 𝒱                     h3,
        𝒱                     h4, 𝒱                     h5, eqL_eq _ _ h6, eqP_eq _ _ h7]
      exact 𝒪                 
    · exact 𝒩                    _ (isHole_mem t _ _ _ _ _ _ _ h)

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
  rw [𝕀              , 𝒯               , 𝒷                , 𝕄               ]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx hd => ?_⟩
    have h4 := h3 x hx; rw [bne_iff_ne] at h4
    exact h4 (𝓉                      hd)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx => ?_⟩
    rw [bne_iff_ne]; exact fun h0 => h3 x hx (𝒿                      h0)

theorem succProd_cons (y : ℕ) (X : List ℕ) : succProd (y :: X) = (y + 1) * succProd X := by
  unfold succProd; rw [𝓇            , 𝓑             ]

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  𝓳                  _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [𝓳                  _ hn, 𝕂           ]

theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    𝓮.mpr                    fun q hq hqX => hTX q hq (𝓅.mp                 hqX)
  rw [← succProd_eq hn, ← 𝓴                 hdisj]
  exact 𝔩                              _ _ _
    (𝔧                   hT fun x hx => hXP x (𝓅.mp                 hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 7 ∣ 3 ^ a * s) :
    3 ^ 7 ∣ 3 ^ b * s :=
  h.trans (𝓓                     (pow_dvd_pow 3 hab) s)

theorem ledgerGo_spec (S : ℕ) : ∀ (k r c : ℕ), ¬ 3 ^ 7 ∣ 3 ^ c * S → c ≤ r + k → c ≤ ledgerGo S k r
  | 0, r, c, _, hc => by have h0 : ledgerGo S 0 r = r := rfl; rw [h0]; omega
  | k + 1, r, c, h, hc => by
    rw [ledgerGo_succ]
    cases hb : Nat.beq (3 ^ (r + 1) * S % 3 ^ 7) 0
    · rw [cond_false]; exact ledgerGo_spec S k (r + 1) c h (by omega)
    · rw [cond_true]; by_contra hlt
      exact h (pow_mul_dvd (by omega) (𝒿                      (𝒱                     hb)))

theorem ledger_spec {S c : ℕ} (h : ¬ 3 ^ 7 ∣ 3 ^ c * S) : c ≤ ledgerLeftA S := by
  refine ledgerGo_spec S 6 0 c h ?_
  by_contra hlt
  exact h (Dvd.dvd.mul_right (pow_dvd_pow 3 (by omega)) S)

-- Section 5. Candidates.

theorem pow_unique {N w a i : ℕ} (h1 : N < 2 ^ a * w) (h2 : 2 ^ a * w ≤ 2 * N)
    (h3 : N < 2 ^ i * w) (h4 : 2 ^ i * w < 2 * N) : 2 ^ a * w = 2 ^ i * w := by
  rcases Nat.lt_trichotomy a i with h | h | h
  · have h5 := 𝒲                    w (𝒰                    (by norm_num : 0 < 2) (𝓺                 h))
    have e : 2 ^ (a + 1) * w = 2 * (2 ^ a * w) := by rw [pow_succ]; ring
    rw [𝔒                  , e] at h5; omega
  · rw [h]
  · have h5 := 𝒲                    w (𝒰                    (by norm_num : 0 < 2) (𝓺                 h))
    have e : 2 ^ (i + 1) * w = 2 * (2 ^ i * w) := by rw [pow_succ]; ring
    rw [𝔒                  , e] at h5; omega

theorem stepP_inv {N c pc w pw k : ℕ} (hpw : ∃ a, pw = 2 ^ a) (h1 : N < pw * w) (h2 : pw * w ≤ 2 * N)
    (hk : pc = 2 ^ k) (hk1 : pc ≤ c) (hk2 : c < 2 * pc) (hcw : c * w ≤ N) :
    (∃ a', stepP N (c * w) pc pw = 2 ^ a') ∧ N < stepP N (c * w) pc pw * (c * w) ∧
      stepP N (c * w) pc pw * (c * w) ≤ 2 * N := by
  obtain ⟨a, rfl⟩ := hpw; subst hk
  have hka : k < a := by
    by_contra hge
    have h3 : 2 ^ a ≤ 2 ^ k := 𝒰                    (by norm_num) (not_lt.mp hge)
    have h4 : 2 ^ a * w ≤ c * w := 𝒲                    w (h3.trans hk1)
    omega
  obtain ⟨b, rfl⟩ : ∃ b, a = k + (b + 1) := ⟨a - k - 1, by omega⟩
  have hdiv : 2 ^ (k + (b + 1)) / 2 ^ k = 2 ^ (b + 1) := by
    rw [pow_add]; exact 𝔈                       _ (by positivity)
  have hlow : 2 ^ (k + (b + 1)) * w ≤ 2 ^ (b + 1) * (c * w) := by
    have e : 2 ^ (k + (b + 1)) * w = 2 ^ (b + 1) * (2 ^ k * w) := by rw [pow_add]; ring
    rw [e]; exact 𝒵                   _ (𝒲                    w hk1)
  rw [stepP_eq, hdiv]
  cases hg : Nat.ble (2 ^ (b + 1) * (c * w)) (2 * N)
  · have hgt : 2 * N < 2 ^ (b + 1) * (c * w) := ble_false.mp hg
    have hhalf : 2 ^ (b + 1) / 2 = 2 ^ b := by rw [pow_succ]; exact Nat.mul_div_cancel _ (by norm_num)
    rw [cond_false, hhalf]
    refine ⟨⟨b, rfl⟩, ?_, ?_⟩
    · have e : 2 ^ (b + 1) * (c * w) = 2 * (2 ^ b * (c * w)) := by rw [pow_succ]; ring
      rw [e] at hgt; omega
    · have h5 : 2 ^ b * (c * w) ≤ 2 ^ b * (2 * 2 ^ k * w) :=
        𝒵                   _ (𝒲                    w (Nat.le_of_lt hk2))
      have e : 2 ^ b * (2 * 2 ^ k * w) = 2 ^ (k + (b + 1)) * w := by rw [pow_add, pow_succ]; ring
      rw [e] at h5; exact h5.trans h2
  · rw [cond_true]
    exact ⟨⟨b + 1, rfl⟩, lt_of_lt_of_le h1 hlow, 𝒬                     hg⟩

theorem acc_sub_genLeaf (N : ℕ) (acc : List ℕ) (v : ℕ) : ∀ m : ℕ, v ∈ acc → v ∈ genLeaf N acc m
  | 0, h => h
  | y + 1, h => by
    rw [genLeaf_succ]
    cases (Nat.blt N (y + 1) && Nat.blt (y + 1) (2 * N))
    · rw [cond_false]; exact h
    · rw [cond_true]
      cases smallComp y
      · rw [cond_false]; exact 𝒩                    _ h
      · rw [cond_true]; exact h

theorem genLeaf_bounds (N : ℕ) (acc : List ℕ) (v : ℕ) : ∀ m : ℕ,
    v ∈ genLeaf N acc m → v ∈ acc ∨ (N ≤ v ∧ v + 1 < 2 * N)
  | 0, h => Or.inl h
  | y + 1, h => by
    rw [genLeaf_succ] at h
    cases hb : (Nat.blt N (y + 1) && Nat.blt (y + 1) (2 * N))
    · rw [hb, cond_false] at h; exact Or.inl h
    · rw [hb, cond_true] at h
      rw [𝒯               , 𝒶         , 𝒶         ] at hb
      cases hs : smallComp y
      · rw [hs, cond_false] at h
        rcases 𝒢.mp             h with rfl | h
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
    rw [𝕁           , 𝔸            , Nat.dvd_one] at hd; subst hd; rw [one_mul] at hT
    have hEq : pw * w = T := by
      rw [ha, hT]; rw [ha] at h1 h2; rw [hT] at hNT hT2; exact pow_unique h1 h2 hNT hT2
    obtain ⟨y, rfl⟩ : ∃ y, T = y + 1 := ⟨T - 1, by omega⟩
    have hg : (Nat.blt N (y + 1) && Nat.blt (y + 1) (2 * N)) = true := by
      rw [𝒯               , 𝒶         , 𝒶         ]; exact ⟨hNT, hT2⟩
    rw [𝔖                 ] at hTp ⊢
    rw [gen_nil, hEq, genLeaf_succ, hg, cond_true, not_smallComp hTp, cond_false]
    exact 𝒪                 
  | e :: t, hl, w, pw, acc, hpw, h1, h2, d, hd, hle, T, i, hT, hNT, hT2, hTp => by
    have he := hl e 𝒪                 
    have ht : ∀ x ∈ t, x.1.Prime ∧ ∃ k, x.2 = 2 ^ k ∧ x.2 ≤ x.1 ∧ x.1 < 2 * x.2 :=
      fun x hx => hl x (𝒩                    _ hx)
    rw [𝓇            , 𝓑             ] at hd; rw [gen_cons]
    by_cases hcd : e.1 ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd' : d' ∣ (t.map Prod.fst).prod := 𝓿                           he.1.pos hd
      have hd'0 : 0 < d' := by
        rcases 𝓷                  d' with h0 | h0
        · rw [h0, mul_zero, zero_mul, mul_zero] at hT; omega
        · exact h0
      have hcw : e.1 * w ≤ N := (𝒲                    w (𝓐                       e.1 hd'0)).trans hle
      have hg : Nat.ble (e.1 * w) N = true := 𝓯                     hcw
      obtain ⟨k, hk, hk1, hk2⟩ := he.2
      obtain ⟨hpw', h1', h2'⟩ := stepP_inv hpw h1 h2 hk hk1 hk2 hcw
      rw [hg, cond_true]
      refine mem_gen N t ht (e.1 * w) (stepP N (e.1 * w) e.2 pw) _ hpw' h1' h2' d' hd' ?_ T i ?_ hNT hT2 hTp
      · have e2 : d' * (e.1 * w) = e.1 * d' * w := by ring
        rw [e2]; exact hle
      · rw [hT]; ring
    · have hcop : 𝓣           d e.1 := ((𝓈                             he.1).mpr hcd).symm
      rw [mul_comm] at hd
      have hd' : d ∣ (t.map Prod.fst).prod := 𝓣.dvd_of_dvd_mul_right           hcop hd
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
      rcases 𝓷                  d with h0 | h0
      · rw [h0, mul_zero, mul_zero] at hT; omega
      · exact h0
    have hw0 : 0 < w := by
      rcases 𝓷                  w with h0 | h0
      · rw [h0, mul_zero, zero_mul, mul_zero] at hT; omega
      · exact h0
    have hzj : 0 < 3 ^ j := by positivity
    have hwN : w ≤ N := by
      have h3 : w ≤ 3 ^ j * w := 𝒾                      w hzj
      exact (h3.trans (𝓐                       _ hd0)).trans hle
    have hguard : (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 7) 0)) = true := by
      rw [𝒯               , 𝒷                , beq_false_iff]
      refine ⟨𝓯                     hwN, fun h0 => hled ?_⟩
      have e : 3 ^ j * w * S = 3 ^ j * (w * S) := by ring
      rw [e]; exact Dvd.dvd.mul_left (𝒿                      h0) _
    rw [genZ_succ, hguard, cond_true]
    rcases j with _ | j
    · apply acc_sub_genZ
      rw [pow_zero, one_mul] at hT hle
      refine mem_gen N OQ hOQ w pw acc hpw h1 h2 d hd ?_ T i ?_ hNT hT2 hTp
      · rw [mul_comm]; exact hle
      · rw [hT, mul_comm d w]
    · have hZw : 3 * w ≤ N := by
        have h3 : 3 * w ≤ 3 ^ (j + 1) * w :=
          𝒲                    w (Nat.le_self_pow (by omega) 3)
        exact (h3.trans (𝓐                       _ hd0)).trans hle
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
  obtain ⟨i, u, hu, hiu⟩ := 𝓹                                 (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hiu; omega
  obtain ⟨j, d, hd, hjd⟩ := 𝓹                                 (n := u) hu0 3 (by norm_num)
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
      exact hec ▸ 𝔃             (𝒹.mpr            ⟨e, he, rfl⟩))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 7 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 7 ≤ j)).trans hjdvd).trans
      (𝔲                      (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hpw : p + 1 = 2 ^ i * (3 ^ j * 1 * d) := by rw [hiu, hjd]; ring
  have hwN : 3 ^ j * 1 * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * 1 * d) ≤ 2 ^ i * (3 ^ j * 1 * d) :=
      𝒲                    _ (𝒰                    (by norm_num) hi1)
    omega
  have hled : ¬ 3 ^ 7 ∣ 3 ^ j * 1 * S := fun h2 => by
    rw [mul_one, b.hS] at h2
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := 𝓓                     hjdvd _
    have h4 := prod_mul_dvd b.xP b.nd (T := {p}) (𝓛.mpr                           hp)
      (fun q hq => (𝒦.mp                    hq) ▸ hpX)
    rw [𝓒                    ] at h4
    exact C.led (h2.trans (h3.trans h4))
  obtain ⟨kp, hkp⟩ := b.pn
  have hmem := mem_genZ N OQ S
    (fun e he => ⟨(C.hP _ (b.xP _ (b.oq e he).1)).1, (b.oq e he).2⟩) 7 1 (2 * PN) []
    ⟨kp + 1, by rw [hkp, pow_succ]; ring⟩ (by have := b.pn2; omega) (by have := b.pn1; omega)
    j d hjL hdD hwN hled (p + 1) i hpw (by omega) hpN' (by simpa using hpp)
  rwa [𝔖                 ] at hmem

theorem live_of_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N fu ng : ℕ} {F : List ℕ}
    (hfu : 2 * N ≤ 256 ^ fu) (hng : ∀ q ∈ P, q ∉ X → ng ≤ q) (hfX : ∀ x ∈ F, x ∈ X)
    {p : ℕ} (hp : p ∈ P) (hpb : p + 1 < 2 * N) (hd : dead fu ng F p = true) : p ∈ X := by
  rw [dead_eq, 𝒴              , 𝒴              , 𝒴              ] at hd
  rcases hd with hlt | hd | hd | hd
  · by_contra hpX
    have := hng p hp hpX
    rw [𝒶         ] at hlt; omega
  · rw [not_comp (C.hP p hp).1 (by omega)] at hd; exact absurd hd (by simp)
  · rw [C.hbad p hp] at hd; exact absurd hd (by simp)
  · exact hfX p ((memB_iff p F).mp hd)

-- Section 6. Upper bound, gap teleportation, and Mersenne tail.

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hchk : upOkA Pi S = true) : False := by
  have hXP := b.xP; have hXn := b.nd
  rw [upOkA_eq, b.hS, b.hPi, 𝓔         ] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (𝓅.mp                 hx)
  have h1 := 𝓏                 hF (f := fun p => p + 1)
  have h2 := 𝓏                 hF (f := fun p => p)
  rw [succProd_eq hXn] at h1; rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    𝓌                   (fun _ _ => 𝔞           _) (fun i _ => 𝔡           i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := 𝓼               fun p _ => 𝓬            p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact 𝓖             (fun a ha => by obtain ⟨x, -, rfl⟩ := 𝒹.mp            ha; exact 𝓬            x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (4374 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          𝒵                   _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          𝓾                           (Nat.lt_succ_self _) (𝓆           hpos (𝓆           (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem ngap_bounds (Pi S : ℕ) : 1 ≤ ngap Pi S ∧ ngap Pi S ≤ NGAP_CAP := by
  rw [ngap_eq, minNat_eq]
  exact ⟨le_min (𝓬            _) (by decide), min_le_right _ _⟩

theorem ngap_le {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hup : upOkA Pi S = false)
    {q : ℕ} (hqP : q ∈ P) (hqX : q ∉ X) : ngap Pi S ≤ q := by
  have hlt : 2188 * S < 4374 * Pi := by
    rw [upOkA_eq] at hup; exact ble_false.mp hup
  have hF : X.toFinset ⊆ P := fun x hx => b.xP x (𝓅.mp                 hx)
  have h1 := 𝓏                 hF (f := fun p => p + 1)
  have h2 := 𝓏                 hF (f := fun p => p)
  rw [succProd_eq b.nd, ← b.hS] at h1
  rw [prod_eq b.nd, ← b.hPi] at h2
  have hqS : q ∈ P \ X.toFinset := 𝔓.mpr                ⟨hqP, fun h => hqX (𝓅.mp                 h)⟩
  have hrest_le : ∏ p ∈ (P \ X.toFinset).erase q, p ≤ ∏ p ∈ (P \ X.toFinset).erase q, (p + 1) :=
    𝓌                   (fun _ _ => 𝔞           _) (fun i _ => 𝔡           i)
  have hq_ineq : (∏ p ∈ P \ X.toFinset, p) * (q + 1) ≤ q * ∏ p ∈ P \ X.toFinset, (p + 1) := by
    rw [← 𝔅                     _ _ hqS, ← 𝔅                     _ _ hqS]
    calc q * (∏ p ∈ (P \ X.toFinset).erase q, p) * (q + 1)
        = q * (q + 1) * (∏ p ∈ (P \ X.toFinset).erase q, p) := by ring
      _ ≤ q * (q + 1) * (∏ p ∈ (P \ X.toFinset).erase q, (p + 1)) :=
          𝒵                   _ hrest_le
      _ = q * ((q + 1) * ∏ p ∈ (P \ X.toFinset).erase q, (p + 1)) := by ring
  have hSpos : 0 < S := by
    rw [b.hS]; unfold succProd
    exact 𝓖             (fun a ha => by obtain ⟨x, -, rfl⟩ := 𝒹.mp            ha; exact 𝓬            x)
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
      𝓆           (𝓆           (by norm_num) hSpos) (𝓼               fun p _ => 𝓬            p)
    rw [h1', h2'] at hE; omega
  have hgt2 : 2188 * S * ∏ p ∈ P \ X.toFinset, (p + 1) < 4374 * Pi * ∏ p ∈ P \ X.toFinset, p :=
    Nat.lt_of_mul_lt_mul_left hgt
  have hqpos : 0 < q := (C.hP q hqP).1.pos
  have hmul : 2188 * S * (q + 1) * ∏ p ∈ P \ X.toFinset, p <
      4374 * Pi * q * ∏ p ∈ P \ X.toFinset, p :=
    calc 2188 * S * (q + 1) * ∏ p ∈ P \ X.toFinset, p
        = 2188 * S * ((∏ p ∈ P \ X.toFinset, p) * (q + 1)) := by ring
      _ ≤ 2188 * S * (q * ∏ p ∈ P \ X.toFinset, (p + 1)) := 𝒵                   _ hq_ineq
      _ = q * (2188 * S * ∏ p ∈ P \ X.toFinset, (p + 1)) := by ring
      _ < q * (4374 * Pi * ∏ p ∈ P \ X.toFinset, p) := 𝔁                          hgt2 hqpos
      _ = 4374 * Pi * q * ∏ p ∈ P \ X.toFinset, p := by ring
  have hq_strict : 2188 * S * (q + 1) < 4374 * Pi * q :=
    Nat.lt_of_mul_lt_mul_right hmul
  have hdiv_lt : 2188 * S / (4374 * Pi - 2188 * S) < q := by
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 4374 * Pi - 2188 * S)]
    have hsub : q * (4374 * Pi - 2188 * S) + q * (2188 * S) = q * (4374 * Pi) := by
      rw [Nat.mul_sub_left_distrib, 𝔔                  (𝒵                   q (by omega))]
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
    have hle := 𝒬                     hb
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
    · rw [cond_true]; exact 𝒬                     hb

theorem fuOf_spec {n : ℕ} (hn : n ≤ NGAP_CAP) : 2 * n ≤ 256 ^ fuOf n := by
  unfold fuOf
  have h : 2 * n ≤ 256 ^ (1 + 16) := by unfold NGAP_CAP at hn; omega
  simpa using fuGo_spec n 16 1 h

-- Mersenne prime tail bound up to 2^89 - 1.

theorem mersenne_dvd {a : ℕ} (ha : 1 ≤ a) : ∀ b : ℕ, 2 ^ a - 1 ∣ 2 ^ (a * b) - 1
  | 0 => by simp
  | b + 1 => by
    have ih := mersenne_dvd ha b
    have h1 : 1 ≤ 2 ^ (a * b) := 𝓃              _ _ (by norm_num)
    have h2 : 1 ≤ 2 ^ a := 𝓃              _ _ (by norm_num)
    have h12 : 1 ≤ 2 ^ a * 2 ^ (a * b) := 𝓆           h2 h1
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
  have ha_lt : a < k := lt_of_le_of_ne (𝓨             (by omega) ha_dvd) fun he =>
    hnp (he ▸ ha_prime)
  obtain ⟨b, hb⟩ := ha_dvd
  have hdvd : 2 ^ a - 1 ∣ 2 ^ k - 1 := hb ▸ mersenne_dvd (by omega) b
  have hd1 : 1 < 2 ^ a - 1 := by
    have : 4 ≤ 2 ^ a := le_trans (by norm_num) (𝒰                    (by norm_num) ha2)
    omega
  have hdlt : 2 ^ a - 1 < 2 ^ k - 1 := by
    have : 2 ^ a < 2 ^ k := 𝓲                    (by norm_num) ha_lt
    have : 1 ≤ 2 ^ a := 𝓃              _ _ (by norm_num)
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
  induction s using 𝔱                   with
  | empty => simp
  | insert a s ha ih =>
    rw [𝔨                  ha]
    have ha1 := h1 a (𝔄                      a s)
    have hs1 := ih fun x hx => h1 x (𝔰                        hx)
    nlinarith

theorem prod_le_of_subset_one_le {s t : Finset ℕ} {f : ℕ → ℚ} (hst : s ⊆ t)
    (h1 : ∀ x ∈ t, 1 ≤ f x) : ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  have hs0 : 0 ≤ ∏ x ∈ s, f x := 𝒻                  fun x hx => le_trans zero_le_one (h1 x (hst hx))
  have hd1 : 1 ≤ ∏ x ∈ t \ s, f x := one_le_prod_rat fun x hx => h1 x (𝔓.mp                hx).1
  rw [← 𝓏                 hst]
  calc ∏ x ∈ s, f x = 1 * ∏ x ∈ s, f x := (one_mul _).symm
    _ ≤ (∏ x ∈ t \ s, f x) * ∏ x ∈ s, f x := mul_le_mul_of_nonneg_right hd1 hs0

theorem mPair_bound {N : ℕ} (hN : 8 ≤ N) {C : Finset ℕ} (hCp : ∀ q ∈ C, q.Prime)
    (hCN : ∀ q ∈ C, N ≤ q) (hCpow : ∀ q ∈ C, ∃ k, q + 1 = 2 ^ k) :
    ∏ q ∈ C, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((mPair N).1 : ℚ) / ((mPair N).2 : ℚ) ∧ 0 < (mPair N).2 := by
  have hsplit := 𝒸                                      C (fun q => q < 618970019642690137449562111)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsub : C.filter (fun q => q < 618970019642690137449562111) ⊆ MSET.filter (fun p => N ≤ p) := by
    intro q hq
    obtain ⟨hqC, hq89⟩ := 𝒞.mp                 hq
    obtain ⟨k, hk⟩ := hCpow q hqC
    have hq_eq : q = 2 ^ k - 1 := by omega
    have hqN := hCN q hqC
    have hk3 : 3 < k := by
      by_contra hle
      have : 2 ^ k ≤ 2 ^ 3 := 𝒰                    (by norm_num) (show k ≤ 3 by omega)
      omega
    have hk89 : k < 89 := by
      by_contra hge
      have h1 : 2 ^ 89 ≤ 2 ^ k := 𝒰                    (by norm_num) (show 89 ≤ k by omega)
      have h2 : (2 ^ 89 : ℕ) = 618970019642690137449562112 := by norm_num
      omega
    have hkm := mersenne_lt_89 (hq_eq ▸ hCp q hqC) hk3 hk89
    refine 𝒞.mpr                 ⟨?_, hqN⟩
    simp only [𝒳                , 𝒦                   ] at hkm
    rcases hkm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [hq_eq]; decide)
  have hlo : ∏ q ∈ C.filter (fun q => q < 618970019642690137449562111), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      ∏ p ∈ MSET.filter (fun p => N ≤ p), (((p : ℚ) + 1) / ((p : ℚ) - 1)) := by
    refine prod_le_of_subset_one_le hsub fun p hp => ?_
    have hpM := (𝒞.mp                 hp).1
    have hp2 : (2 : ℚ) ≤ p := by
      have : 31 ≤ p := by
        simp only [MSET, 𝒳                , 𝒦                   ] at hpM
        rcases hpM with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      exact_mod_cast (by omega : 2 ≤ p)
    rw [le_div_iff₀ (by linarith)]; linarith
  have hhi_bound : ∀ M : ℕ, 4 ≤ M → (∀ q ∈ C.filter (fun q => ¬ q < 618970019642690137449562111), M ≤ q) →
      ∏ q ∈ C.filter (fun q => ¬ q < 618970019642690137449562111), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        ((M : ℚ) + 1) / ((M : ℚ) - 3) := by
    intro M hM4 hM
    refine tail_bound _ _ M rfl hM4 hM fun q hq q' hq' hlt => ?_
    obtain ⟨k, hk⟩ := hCpow q (𝒞.mp                 hq).1
    obtain ⟨k', hk'⟩ := hCpow q' (𝒞.mp                 hq').1
    have hkk : k < k' := by
      by_contra hge
      have := 𝒰                    (by norm_num : 0 < 2) (not_lt.mp hge); omega
    have := 𝒰                    (by norm_num : 0 < 2) (𝓺                 hkk)
    rw [pow_succ] at this; omega
  have hhi0 : 0 ≤ ∏ q ∈ C.filter (fun q => ¬ q < 618970019642690137449562111), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
    𝒻                  fun q hq => B_nonneg (hCp q (𝒞.mp                 hq).1).pos
  have hlo0 : 0 ≤ ∏ p ∈ MSET.filter (fun p => N ≤ p), (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
    𝒻                  fun p hp => by
      have hpM := (𝒞.mp                 hp).1
      have : 2 ≤ p := by
        simp only [MSET, 𝒳                , 𝒦                   ] at hpM
        rcases hpM with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      exact B_nonneg (by omega)
  have hcomb : ∀ M : ℕ, 4 ≤ M → (∀ q ∈ C.filter (fun q => ¬ q < 618970019642690137449562111), M ≤ q) →
      ∏ q ∈ C, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        (∏ p ∈ MSET.filter (fun p => N ≤ p), (((p : ℚ) + 1) / ((p : ℚ) - 1))) * (((M : ℚ) + 1) / ((M : ℚ) - 3)) := by
    intro M hM4 hM
    rw [← hsplit]
    exact mul_le_mul hlo (hhi_bound M hM4 hM) hhi0 hlo0
  have hhi89 : ∀ q ∈ C.filter (fun q => ¬ q < 618970019642690137449562111), 618970019642690137449562111 ≤ q :=
    fun q hq => not_lt.mp (𝒞.mp                 hq).2
  unfold mPair
  cases h524 : Nat.ble N 524287
  · rw [cond_false]
    have hgt524 := ble_false.mp h524
    cases h61 : Nat.ble N 2305843009213693951
    · rw [cond_false]
      have hgt61 := ble_false.mp h61
      have hfil : MSET.filter (fun p => N ≤ p) = ∅ := by
        ext p; simp only [MSET, 𝒞                , 𝒳                , 𝒦                   , 𝔮                  , iff_false, not_and]
        rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> omega
      cases h89 : Nat.ble N 618970019642690137449562111
      · rw [cond_false]
        have hgt89 := ble_false.mp h89
        refine ⟨?_, by change 0 < N - 3; omega⟩
        have hc := hcomb N (by omega) (fun q hq => hCN q (𝒞.mp                 hq).1)
        rw [hfil, 𝓵                , one_mul] at hc
        change ∏ q ∈ C, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N + 1 : ℕ) : ℚ) / ((N - 3 : ℕ) : ℚ)
        have e : ((N + 1 : ℕ) : ℚ) / ((N - 3 : ℕ) : ℚ) = ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
          rw [𝔎           , 𝔊           , 𝓍            (by omega : 3 ≤ N)]; norm_num
        rw [e]; exact hc
      · rw [cond_true]
        refine ⟨?_, by unfold MD7; omega⟩
        have hc := hcomb 618970019642690137449562111 (by omega) hhi89
        rw [hfil, 𝓵                , one_mul] at hc
        exact hc.trans (by unfold MN7 MD7; norm_num)
    · rw [cond_true]
      have hle61 := 𝒬                     h61
      cases h31 : Nat.ble N 2147483647
      · rw [cond_false]
        have hgt31 := ble_false.mp h31
        have hfil : MSET.filter (fun p => N ≤ p) = {2305843009213693951} := by
          ext p; simp only [MSET, 𝒞                , 𝒳                , 𝒦                   ]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h⟩ <;> first | rfl | omega
          · rintro rfl; exact ⟨by decide, hle61⟩
        refine ⟨?_, by unfold MD6; omega⟩
        have hc := hcomb 618970019642690137449562111 (by omega) hhi89
        rw [hfil] at hc
        exact hc.trans (by unfold MN6 MD6; norm_num)
      · rw [cond_true]
        have hle31 := 𝒬                     h31
        have hfil : MSET.filter (fun p => N ≤ p) = {2147483647, 2305843009213693951} := by
          ext p; simp only [MSET, 𝒞                , 𝒳                , 𝒦                   ]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h⟩ <;> first | tauto | omega
          · rintro (rfl | rfl) <;> exact ⟨by decide, by omega⟩
        refine ⟨?_, by unfold MD5; omega⟩
        have hc := hcomb 618970019642690137449562111 (by omega) hhi89
        rw [hfil] at hc
        exact hc.trans (by unfold MN5 MD5; norm_num)
  · rw [cond_true]
    have hle524 := 𝒬                     h524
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
            ext p; simp only [MSET, 𝒞                , 𝒳                , 𝒦                   ]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h⟩ <;> first | tauto | omega
            · rintro (rfl | rfl | rfl) <;> exact ⟨by decide, by omega⟩
          refine ⟨?_, by unfold MD4; omega⟩
          have hc := hcomb 618970019642690137449562111 (by omega) hhi89
          rw [hfil] at hc
          exact hc.trans (by unfold MN4 MD4; norm_num)
        · rw [cond_true]
          have hle131 := 𝒬                     h131
          have hfil : MSET.filter (fun p => N ≤ p) = {131071, 524287, 2147483647, 2305843009213693951} := by
            ext p; simp only [MSET, 𝒞                , 𝒳                , 𝒦                   ]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h⟩ <;> first | tauto | omega
            · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨by decide, by omega⟩
          refine ⟨?_, by unfold MD3; omega⟩
          have hc := hcomb 618970019642690137449562111 (by omega) hhi89
          rw [hfil] at hc
          exact hc.trans (by unfold MN3 MD3; norm_num)
      · rw [cond_true]
        have hle8191 := 𝒬                     h8191
        have hfil : MSET.filter (fun p => N ≤ p) = {8191, 131071, 524287, 2147483647, 2305843009213693951} := by
          ext p; simp only [MSET, 𝒞                , 𝒳                , 𝒦                   ]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h⟩ <;> first | tauto | omega
          · rintro (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨by decide, by omega⟩
        refine ⟨?_, by unfold MD2; omega⟩
        have hc := hcomb 618970019642690137449562111 (by omega) hhi89
        rw [hfil] at hc
        exact hc.trans (by unfold MN2 MD2; norm_num)
    · rw [cond_true]
      have hle127 := 𝒬                     h127
      cases h31 : Nat.ble N 31
      · rw [cond_false]
        have hgt31 := ble_false.mp h31
        have hfil : MSET.filter (fun p => N ≤ p) = {127, 8191, 131071, 524287, 2147483647, 2305843009213693951} := by
          ext p; simp only [MSET, 𝒞                , 𝒳                , 𝒦                   ]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h⟩ <;> first | tauto | omega
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact ⟨by decide, by omega⟩
        refine ⟨?_, by unfold MD1; omega⟩
        have hc := hcomb 618970019642690137449562111 (by omega) hhi89
        rw [hfil] at hc
        exact hc.trans (by unfold MN1 MD1; norm_num)
      · rw [cond_true]
        have hle31 := 𝒬                     h31
        have hfil : MSET.filter (fun p => N ≤ p) = MSET := by
          ext p; simp only [MSET, 𝒞                , 𝒳                , 𝒦                   ]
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
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := 𝓼               fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 2188 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E; push_cast at h; exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← 𝔫                      ]
    refine 𝔬                 rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]; field_simp; rw [pow_succ] at hcast; linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x 𝒪                 
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast 𝓖             (fun a ha => h a (𝒩                    _ ha))
    have ih := weight_list t (fun a ha => h a (𝒩                    _ ha))
    unfold succProd at ih ⊢
    rw [𝓇            , 𝓑             , ih, 𝓇            , 𝓑             , 𝓑             ]
    push_cast; field_simp

theorem base_ratio_eq {S Pi mn md : ℕ} (hPi : 0 < Pi) (hmd : 0 < md) :
    (((2 ^ 256 + 1) * 2188 * S * mn : ℕ) : ℚ) / (((2 * 2 ^ 256 * 2187 * Pi * md : ℕ) : ℚ)) =
      (1 + 1 / (2 : ℚ) ^ 256) * (2188 / 2187) * ((S : ℚ) / Pi) * ((mn : ℚ) / md) / 2 := by
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hmdq : (0 : ℚ) < md := by exact_mod_cast hmd
  simp only [𝔍           , 𝔎           , 𝔉           , Nat.cast_ofNat, 𝔊           ]
  field_simp

theorem contra_from_bound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi mn md : ℕ} (b : Base P X N PN fu F OQ S Pi) (hmd : 0 < md)
    {B : ℚ} (hQle : ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤ ((mn : ℚ) / md) * B)
    (_hB0 : 0 ≤ B)
    (hlt : (((2 ^ 256 + 1) * 2188 * S * mn : ℕ) : ℚ) / (((2 * 2 ^ 256 * 2187 * Pi * md : ℕ) : ℚ)) * B < 1) :
    False := by
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (b.xP x hx)).1.pos
  have hPipos : 0 < Pi := b.hPi ▸ 𝓖             hXpos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x; rw [𝒞                , 𝓅                ]; exact ⟨fun h => h.2, fun h => ⟨b.xP x h, h⟩⟩
  have hsplitP := 𝒸                                      P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, 𝓳                  _ b.nd, weight_list X hXpos, ← b.hS, ← b.hPi] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 256 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (S : ℚ) / Pi := div_nonneg (𝓎               _) (𝓎               _)
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    𝒻                  fun p _ => by positivity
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
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (𝒦.mpr                    h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (𝒞.mp                 hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (𝒞.mp                 hq).2
  have hQL : ∀ q ∈ P.filter (fun p => p ∉ X), L ≤ q := fun q hq => by
    by_contra hlt; exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1; rw [h1] at this; exact 𝓥                 this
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
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by rw [← hRdef] at hq; exact (𝒞.mp                 hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by rw [← hRdef] at hq; exact (𝒞.mp                 hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ OQ.map Prod.fst := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by by_contra hcX; exact hRg q hq (𝒞.mpr                 ⟨hcP, hcX⟩)
    have hop : g q ∈ opens X := mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr (fun e => C.hc547 q hqP (e ▸ (hg q).1)),
      fun x hx hcx => hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (b.xP x hx) (hg q).1 hcx) ▸ hx)⟩
    obtain ⟨e, he, hec⟩ := b.op _ hop
    exact 𝒹.mpr            ⟨e, he, hec⟩
  have hβL : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((L : ℚ) + 1) / ((L : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQL q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hL2 : (2 : ℚ) ≤ L := by exact_mod_cast (by omega : 2 ≤ L)
  have hBL1 : (1 : ℚ) ≤ ((L : ℚ) + 1) / ((L : ℚ) - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ OQ.length := by
    have hlen : (OQ.map Prod.fst).toFinset.card ≤ OQ.length :=
      (𝔴                     _).trans (le_of_eq (𝕃               _))
    refine (𝔳                            g (t := (OQ.map Prod.fst).toFinset) ?_ ?_).trans hlen
    · intro q hq; obtain ⟨hqR, h1⟩ := 𝒞.mp                 (𝓭.mp              hq)
      exact 𝓭.mpr              (𝓅.mpr                 (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := 𝒞.mp                 (𝓭.mp              hq)
      obtain ⟨hqR', -⟩ := 𝒞.mp                 (𝓭.mp              hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 7 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * S := fun hd => by
    rw [b.hS] at hd
    have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
      (𝒞.mp                 (𝒞.mp                 hq).1).1
    have h1 := prod_mul_dvd b.xP b.nd (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
      (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
    have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
        ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
      rw [← 𝓶                ]
      exact 𝔪                           _ _ fun q hq => (𝒞.mp                 hq).2
    exact C.led (hd.trans ((𝓓                     h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeftA S :=
    ledger_spec hledB
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k := fun q hq => by
    obtain ⟨hq1, hzq⟩ := 𝒞.mp                 hq
    obtain ⟨-, hg1'⟩ := 𝒞.mp                 hq1
    refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
    have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
    rw [𝒦                   ] at this
    exact hzq (this ▸ hcd)
  obtain ⟨hprodC, hmd⟩ := mPair_bound hL8
    (fun q hq => (C.hP q (hRP q (𝒞.mp                 (𝒞.mp                 hq).1).1)).1)
    (fun q hq => hQL q (hRQ q (𝒞.mp                 (𝒞.mp                 hq).1).1)) hpow
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((L : ℚ) + 1) / ((L : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← 𝓶                ]
    exact 𝓌                   (fun q hq => hβ0 q (𝒞.mp                 hq).1)
      (fun q hq => hβL q (𝒞.mp                 hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((L : ℚ) + 1) / ((L : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← 𝓶                ]
    exact 𝓌                   (fun q hq => hβ0 q (𝒞.mp                 (𝒞.mp                 hq).1).1)
      (fun q hq => hβL q (𝒞.mp                 (𝒞.mp                 hq).1).1)
  have hsplit1 := 𝒸                                      R (fun q => g q ≠ 1) (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := 𝒸                                      (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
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
    · exact 𝒻                  fun q hq => hβ0 q (𝒞.mp                 (𝒞.mp                 hq).1).1
    · exact 𝒻                  fun q hq => hβ0 q (𝒞.mp                 (𝒞.mp                 hq).1).1
  refine contra_from_bound C b hmd (hpath.trans hRbound) (pow_nonneg hB0 _) ?_
  have hPipos : 0 < Pi := b.hPi ▸ 𝓖             (fun x hx => (C.hP x (b.xP x hx)).1.pos)
  have hLm1 : (0 : ℚ) < (L : ℚ) - 1 := by linarith
  have hden_pos : (0 : ℚ) < (((2 * 2 ^ 256 * 2187 * Pi * (mPair L).2 : ℕ) : ℚ)) * ((L : ℚ) - 1) ^ (OQ.length + ledgerLeftA S) :=
    mul_pos (by exact_mod_cast (show 0 < 2 * 2 ^ 256 * 2187 * Pi * (mPair L).2 by positivity)) (pow_pos hLm1 _)
  rw [div_pow, div_mul_div_comm, div_lt_one hden_pos]
  have hq := (Nat.cast_lt (α := ℚ)).mpr hnum
  have hLsub : ((L - 1 : ℕ) : ℚ) = (L : ℚ) - 1 := by rw [𝓍            (by omega)]; norm_num
  have hLadd : ((L + 1 : ℕ) : ℚ) = (L : ℚ) + 1 := by rw [𝔎           , 𝔊           ]
  rw [𝔍            (m := (2 ^ 256 + 1) * 2188 * S * (mPair L).1),
      𝔍            (m := 2 * 2 ^ 256 * 2187 * Pi * (mPair L).2),
      𝔉           , 𝔉           , hLadd, hLsub] at hq
  exact hq

theorem lowOkFast_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi L : ℕ} (b : Base P X N PN fu F OQ S Pi) (hcl : ∀ p ∈ P, p < L → p ∈ X)
    (hchk : lowOkFast OQ S Pi L = true) : False := by
  rw [lowOkFast_eq, 𝒯               , 𝓔         , 𝒶         ] at hchk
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
      (𝔑.mpr                    (𝔏.mpr           hqodd)).mul_dvd_of_dvd_of_dvd h2dvd hdvd
    obtain ⟨k, hk⟩ := h2q_dvd
    have hk4 : 4 ≤ k := by
      by_contra hlt
      have hqmod : q % 3 = 1 := by
        have h3nd : ¬ 3 ∣ q := fun hd => hq3 ((𝓀                          𝓂               hq).mp hd).symm
        omega
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl
      · omega
      · have heq : p = 2 * q - 1 := by omega
        rw [← heq, not_smallComp hp] at hsc; exact absurd hsc (by simp)
      · have h3p : 3 ∣ p := by omega
        exact hp3 ((𝓀                          𝓂               hp).mp h3p).symm
      · exact hpno3 ⟨2 * q, by omega⟩
    have h8q : 8 * q - 1 ≤ p := by
      have : 2 * q * 4 ≤ 2 * q * k := 𝒵                   _ hk4
      omega
    have hB8 : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ (((8 * q - 1 : ℕ) : ℚ) + 1) / (((8 * q - 1 : ℕ) : ℚ) - 1) :=
      B_anti (by omega) h8q
    have hqq : (8 : ℚ) ≤ q := by exact_mod_cast hq8
    have he8 : (1 + 1 / (q : ℚ)) * ((((8 * q - 1 : ℕ) : ℚ) + 1) / (((8 * q - 1 : ℕ) : ℚ) - 1)) =
        4 * ((q : ℚ) + 1) / (4 * (q : ℚ) - 1) := by
      have hsub : ((8 * q - 1 : ℕ) : ℚ) = 8 * (q : ℚ) - 1 := by rw [𝓍            (by omega)]; push_cast; ring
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
      have : 2 ^ m ≤ 2 ^ k := 𝒰                    (by norm_num) (not_lt.mp hge)
      omega
    obtain ⟨d, rfl⟩ : ∃ d, m = k + (d + 1) := ⟨m - k - 1, by omega⟩
    have hdiv : 2 ^ (k + (d + 1)) / 2 ^ k = 2 ^ (d + 1) := by
      rw [pow_add]; exact 𝔈                       _ (by positivity)
    rw [hdiv]
    cases hv1 : Nat.blt N (2 ^ (d + 1) * q)
    · rw [cond_false]
      have hv1le : 2 ^ (d + 1) * q ≤ N := blt_false.mp hv1
      have hgt2 : N < 2 * (2 ^ (d + 1) * q) := by
        have h1 : 2 ^ (k + (d + 1)) * 2 = 2 * (2 ^ (d + 1) * 2 ^ k) := by rw [pow_add]; ring
        have h2 : 2 * (2 ^ (d + 1) * 2 ^ k) ≤ 2 * (2 ^ (d + 1) * q) :=
          𝒵                   _ (𝒵                   _ hpq1)
        omega
      have ha2 : d + 2 ≤ a := by
        by_contra hlt
        have : 2 ^ a ≤ 2 ^ (d + 1) := 𝒰                    (by norm_num) (show a ≤ d + 1 by omega)
        have : 2 ^ a * q ≤ 2 ^ (d + 1) * q := 𝒲                    q this
        omega
      have heq : 2 * (2 ^ (d + 1) * q) = 2 ^ (d + 2) * q := by rw [pow_succ]; ring
      refine ⟨⟨d + 2, by omega, heq⟩, hgt2, ?_⟩
      rw [heq]; exact 𝒲                    q (𝒰                    (by norm_num) ha2)
    · rw [cond_true]
      have hv1gt : N < 2 ^ (d + 1) * q := 𝒶.mp          hv1
      have ha1 : d + 1 ≤ a := by
        by_contra hlt
        have h1 : 2 ^ a ≤ 2 ^ d := 𝒰                    (by norm_num) (show a ≤ d by omega)
        have h2 : 2 ^ a * q < 2 ^ d * (2 * 2 ^ k) :=
          lt_of_le_of_lt (𝒲                    q h1) (𝔁                          hpq2 (by positivity))
        have e : 2 ^ d * (2 * 2 ^ k) = 2 ^ (k + (d + 1)) := by rw [pow_add, pow_succ]; ring
        rw [e] at h2; omega
      exact ⟨⟨d + 1, by omega, rfl⟩, hv1gt, 𝒲                    q (𝒰                    (by norm_num) ha1)⟩
  · rw [cond_true]
    have h2qgt : N < 2 * q := 𝒶.mp          h2q
    refine ⟨⟨1, le_refl 1, by ring⟩, h2qgt, ?_⟩
    have : 2 ^ 1 ≤ 2 ^ a := 𝒰                    (by norm_num) ha
    exact 𝒲                    q (by omega)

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
    have hsub : ((L - 1 : ℕ) : ℚ) = (L : ℚ) - 1 := by rw [𝓍            (by omega)]; norm_num
    have hLq : (3 : ℚ) ≤ L := by exact_mod_cast hL
    refine ⟨by omega, ?_, fun q hq => ?_⟩
    · rw [𝓊            , hsub, le_div_iff₀ (by linarith)]; linarith
    · rw [𝓊            , hsub]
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
      · have h2k : 1 ≤ 2 ^ k := 𝓃              _ _ (by norm_num)
        have : v ≤ 2 ^ k * v := 𝒾                      _ h2k
        omega
      · rw [𝓋                    , 𝓢                 , 𝓫         ] at hb
        rcases hb with rfl | hgt
        · exact absurd rfl hn0
        · have := ble_false.mp hgt; omega
    · rw [cond_true]
      rw [𝒯               , 𝒷                , beq_false_iff, 𝓔         ] at hb
      have hLj4 : 4 ≤ Ljoint := hLj.resolve_left hb.1
      have hL := hB Ljoint (by omega)
      refine ⟨hL.1, hL.2.1, fun q _ _ hq => hL.2.2 q ?_⟩
      rcases hq with ⟨k, hk⟩ | ⟨_, hle⟩
      · have h2k : 1 ≤ 2 ^ k := 𝓃              _ _ (by norm_num)
        have : v ≤ 2 ^ k * v := 𝒾                      _ h2k
        omega
      · exact hle
  · rw [cond_true]
    have hv03 : 3 ∣ v - 1 := 𝒿                      (𝒱                     hm3)
    have hsolo_ge : ∀ q : ℕ, q.Prime → q ≠ 3 → (∃ k, q + 1 = 2 ^ k * v) → 2 * v - 1 ≤ q := by
      intro q hqp hq3 ⟨k, hk⟩
      rcases k with _ | k
      · rw [pow_zero, one_mul] at hk
        have hqeq : q = v - 1 := by omega
        exact absurd ((𝓀                          𝓂               hqp).mp (hqeq ▸ hv03)).symm hq3
      · have h2k : 2 ^ 1 ≤ 2 ^ (k + 1) := 𝒰                    (by norm_num) (show 1 ≤ k + 1 by omega)
        have : 2 * v ≤ 2 ^ (k + 1) * v := 𝒲                    _ (by omega)
        omega
    cases hb : (!(Nat.beq Ljoint 0) && Nat.ble Ljoint (2 * v - 1))
    · rw [cond_false]
      have hL := hB (2 * v - 1) (by omega)
      have ep : (2 * v, 2 * v - 2) = ((2 * v - 1) + 1, (2 * v - 1) - 1) := Prod.ext (by omega) (by omega)
      rw [ep]
      refine ⟨hL.1, hL.2.1, fun q hqp hq3 hq => hL.2.2 q ?_⟩
      rcases hq with hs | ⟨hn0, hle⟩
      · exact hsolo_ge q hqp hq3 hs
      · rw [𝓋                    , 𝓢                 , 𝓫         ] at hb
        rcases hb with rfl | hgt
        · exact absurd rfl hn0
        · have := ble_false.mp hgt; omega
    · rw [cond_true]
      rw [𝒯               , 𝒷                , beq_false_iff, 𝓔         ] at hb
      have hLj4 : 4 ≤ Ljoint := hLj.resolve_left hb.1
      have hL := hB Ljoint (by omega)
      refine ⟨hL.1, hL.2.1, fun q hqp hq3 hq => hL.2.2 q ?_⟩
      rcases hq with hs | ⟨_, hle⟩
      · exact hb.2.trans (hsolo_ge q hqp hq3 hs)
      · exact hle

theorem badSolo_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {F : List ℕ}
    (hfX : ∀ x ∈ F, x ∈ X) {q : ℕ} (hqP : q ∈ P) (hqX : q ∉ X) : badSolo F q = false := by
  unfold badSolo
  rw [𝓰                   , 𝓰                   , 𝓰                   ]
  refine ⟨?_, C.hbad q hqP, ?_, not_smallComp (C.hP q hqP).1⟩
  · rw [beq_false_iff]
    intro h0
    have h3 : 3 ∣ q := 𝒿                      h0
    have := (𝓀                          𝓂               (C.hP q hqP).1).mp h3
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
    have hsub : ((L - 1 : ℕ) : ℚ) = (L : ℚ) - 1 := by rw [𝓍            (by omega)]; norm_num
    have hLq : (3 : ℚ) ≤ L := by exact_mod_cast hL
    refine ⟨by omega, ?_, fun q hq => ?_⟩
    · rw [𝓊            , hsub, le_div_iff₀ (by linarith)]; linarith
    · rw [𝓊            , hsub]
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
      · have : v ≤ 2 ^ a * v := 𝒾                      _ (𝓃              _ _ (by norm_num))
        omega
      · rw [𝓋                    , 𝓢                 , 𝓫         ] at hb
        rcases hb with rfl | hgt
        · exact absurd rfl hn0
        · have := ble_false.mp hgt; omega
    · rw [cond_true]
      rw [𝒯               , 𝒷                , beq_false_iff, 𝓔         ] at hb
      have hLj4 : 4 ≤ Ljoint := hLj.resolve_left hb.1
      have hL := hB Ljoint (by omega)
      refine ⟨hL.1, hL.2.1, fun q _ _ hq => hL.2.2 q ?_⟩
      rcases hq with ⟨a, ha⟩ | ⟨_, hle⟩
      · have : v ≤ 2 ^ a * v := 𝒾                      _ (𝓃              _ _ (by norm_num))
        omega
      · exact hle
  | succ k ih =>
    intro v hv
    rw [gcd3Pair_succ]
    cases hb : (!(Nat.beq Ljoint 0) && Nat.ble Ljoint (v - 1))
    · rw [cond_false]
      have hLj_gt : Ljoint ≠ 0 → v - 1 < Ljoint := by
        intro hn0
        rw [𝓋                    , 𝓢                 , 𝓫         ] at hb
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
          · have : v ≤ 2 ^ a * v := 𝒾                      _ (𝓃              _ _ (by norm_num))
            omega
          · have := hLj_gt hn0; omega
        · rw [cond_true]
          simp only [𝒯               , 𝒴              , 𝓔         , 𝓫         ] at hsh
          obtain ⟨hv8, hLj2, hsc⟩ := hsh
          set v0 := v - 1
          have hv_eq : v = v0 + 1 := by omega
          have hvq : (8 : ℚ) ≤ v0 := by exact_mod_cast hv8
          have he : ((4 * v : ℕ) : ℚ) / ((4 * v0 - 1 : ℕ) : ℚ) =
              4 * ((v0 : ℚ) + 1) / (4 * (v0 : ℚ) - 1) := by
            rw [hv_eq, 𝓍            (by omega)]; push_cast; ring
          refine ⟨by omega, ?_, fun q _ _ hq => ?_⟩
          · rw [he, le_div_iff₀ (by linarith)]; linarith
          · rw [he]
            rcases hq with ⟨a, ha⟩ | ⟨hn0, hle⟩
            · rcases a with _ | a
              · rw [pow_zero, one_mul] at ha
                have hqv : q = v0 := by omega
                rw [hqv]; unfold β_sharp; rw [if_pos ⟨hsc, hv8⟩]
              · have h2a : 2 ^ 1 ≤ 2 ^ (a + 1) := 𝒰                    (by norm_num) (show 1 ≤ a + 1 by omega)
                have : 2 * v ≤ 2 ^ (a + 1) * v := 𝒲                    _ (by omega)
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
      rw [𝒯               , 𝒷                , beq_false_iff, 𝓔         ] at hb
      have hLj4 : 4 ≤ Ljoint := hLj.resolve_left hb.1
      have hL := hB Ljoint (by omega)
      refine ⟨hL.1, hL.2.1, fun q _ _ hq => hL.2.2 q ?_⟩
      rcases hq with ⟨a, ha⟩ | ⟨_, hle⟩
      · have : v ≤ 2 ^ a * v := 𝒾                      _ (𝓃              _ _ (by norm_num))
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
  have hQP : ∀ q ∈ Q, q ∈ P := fun q hq => (𝒞.mp                 hq).1
  have hQX : ∀ q ∈ Q, q ∉ X := fun q hq => (𝒞.mp                 hq).2
  have hQN : ∀ q ∈ Q, N ≤ q := fun q hq => by by_contra hlt; exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hno3 : ∀ q ∈ Q, ¬ 3 ∣ q + 1 := fun q hq h3 => by
    have h1 := prod_mul_dvd b.xP b.nd (T := {q}) (𝓛.mpr                           (hQP q hq))
      (fun r hr => (𝒦.mp                    hr) ▸ hQX q hq)
    rw [𝓒                    , ← b.hS] at h1
    have h2 : ¬ 3 ^ 7 ∣ 3 ^ 1 * S := fun hd => by
      have h3' : 3 ^ 1 * S ∣ (q + 1) * S := 𝓓                     (by simpa using h3) S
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
      · have hm := 𝒞.mp                 (𝓩               (SQ q) h1); exact ⟨hm.1, hm.2.1, hm.2.2.1⟩
      · have hm := 𝒞.mp                 (𝓩               (SX q) h2); exact ⟨hm.1, hm.2.1, hm.2.2.1⟩
      · exact absurd rfl hg1
    have hc := 𝓘                             hmem.1
    have hcd := 𝔀                           hmem.1
    have hcP := C.s1 _ hc hmem.2.1 hmem.2.2 q (hQP q hq) hcd
    exact ⟨hc, hmem.2.1, hmem.2.2, hcd, hcP, two_mul_le hc hmem.2.1 (C.hP q (hQP q hq)).1 (C.hP q (hQP q hq)).2 hcd⟩
  have hgQ1 : ∀ q ∈ Q, g q ∈ Q → g q ≠ 1 := fun q _ hgq h1 => by
    have := (C.hP _ (hQP _ hgq)).1; rw [h1] at this; exact 𝓥                 this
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
  have hRQ : ∀ q ∈ R, q ∈ Q := fun q hq => (𝒞.mp                 hq).1
  have hRg : ∀ q ∈ R, g q ∉ Q := fun q hq => (𝒞.mp                 hq).2
  have hSQ_empty : ∀ q ∈ R, ¬ (SQ q).Nonempty := fun q hq hne => by
    have hgq : g q = (SQ q).min' hne := by dsimp only [g]; rw [dif_pos hne]
    have hm := 𝒞.mp                 (𝓩               (SQ q) hne)
    have hc := 𝓘                             hm.1
    have hcd := 𝔀                           hm.1
    have hcP := C.s1 _ hc hm.2.1 hm.2.2.1 q (hQP q (hRQ q hq)) hcd
    exact hRg q hq (hgq ▸ 𝒞.mpr                 ⟨hcP, hm.2.2.2⟩)
  refine ⟨g, R, hpath, fun q hq => ⟨hQP q (hRQ q hq), hQX q (hRQ q hq), hQN q (hRQ q hq)⟩, ?_, ?_, ?_, ?_⟩
  · intro q hq hg1
    refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
    by_cases hc3 : c = 3
    · exact hno3 q (hRQ q hq) (hc3 ▸ hcd)
    · have hpf : c ∈ (q + 1).primeFactors := 𝔐.mpr                    ⟨hc, hcd, by omega⟩
      by_cases hcX : c ∈ X
      · have hne : (SX q).Nonempty := ⟨c, 𝒞.mpr                 ⟨hpf, hc2, hc3, hcX⟩⟩
        have hgq : g q = (SX q).min' hne := by dsimp only [g]; rw [dif_neg (hSQ_empty q hq), dif_pos hne]
        have hm := 𝒞.mp                 (𝓩               (SX q) hne)
        have hcp := 𝓘                             hm.1
        rw [hgq] at hg1; rw [hg1] at hcp; exact 𝓥                 hcp
      · exact hSQ_empty q hq ⟨c, 𝒞.mpr                 ⟨hpf, hc2, hc3, hcX⟩⟩
  · intro q hq hg1
    obtain ⟨hc, hc2, hc3, hcd, hcP, -⟩ := hgdvd q (hRQ q hq) hg1
    have hcX : g q ∈ X := by by_contra hcX; exact hRg q hq (𝒞.mpr                 ⟨hcP, hcX⟩)
    have hop : g q ∈ opens X := mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr (fun e => C.hc547 q (hQP q (hRQ q hq)) (e ▸ hcd)),
      fun x hx hcx => hQX q (hRQ q hq) ((C.s3 _ hc hc2 hc3 q (hQP q (hRQ q hq)) x (b.xP x hx) hcd hcx) ▸ hx)⟩
    obtain ⟨e, he, hec⟩ := b.op _ hop
    exact 𝒹.mpr            ⟨e, he, hec⟩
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
      have hpf : c ∈ (q + 1).primeFactors := 𝔐.mpr                    ⟨hcp, hcd', by omega⟩
      have hcX : c ∈ X := by
        by_contra hcX
        exact hSQ_empty q hq ⟨c, 𝒞.mpr                 ⟨hpf, hc2', hc3', hcX⟩⟩
      have hcSX : c ∈ SX q := 𝒞.mpr                 ⟨hpf, hc2', hc3', hcX⟩
      have he_le_c : e.1 ≤ c := by rw [← hge, hgq_min]; exact 𝔯              (SX q) c hcSX
      have he_lt_c : e.1 < c := lt_of_le_of_ne he_le_c (Ne.symm hce)
      have hop : c ∈ opens X := mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr (fun heq => C.hc547 q (hQP q (hRQ q hq)) (heq ▸ hcd')),
        fun x hx hcx => hQX q (hRQ q hq) ((C.s3 _ hcp hc2' hc3' q (hQP q (hRQ q hq)) x (b.xP x hx) hcd' hcx) ▸ hx)⟩
      obtain ⟨e', he', he'c⟩ := b.op c hop
      refine ⟨e', he', he'c ▸ he_lt_c, ?_⟩
      have hqodd : q % 2 = 1 := (C.hP q (hQP q (hRQ q hq))).1.eq_two_or_odd.resolve_left (C.hP q (hQP q (hRQ q hq))).2
      have h2dvd : 2 ∣ q + 1 := ⟨(q + 1) / 2, by omega⟩
      have he_dvd : e.1 ∣ q + 1 := hge ▸ hcd
      have hcop1 : 𝓣           2 e.1 := 𝔑.mpr                    (𝔏.mpr           ((hge ▸ hc).eq_two_or_odd.resolve_left (hge ▸ hc2)))
      have h2e : 2 * e.1 ∣ q + 1 := hcop1.mul_dvd_of_dvd_of_dvd h2dvd he_dvd
      have hcop2 : 𝓣           (2 * e.1) c := 𝓣.mul_left          
        ((𝓸                  Nat.prime_two hcp).mpr (Ne.symm hc2'))
        ((𝓸                  (hge ▸ hc) hcp).mpr (Ne.symm hce))
      have h2ec : 2 * e.1 * c ∣ q + 1 := hcop2.mul_dvd_of_dvd_of_dvd h2e hcd'
      have hle : 2 * e.1 * c ≤ q + 1 := 𝓨             (by omega) h2ec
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
    exact_mod_cast 𝒶.mp          h
  | [(q, pq)], num, den, hden, hpos, h => by
    have h0 : lowMod3Loop N PN [(q, pq)] num den =
        Nat.blt (num * (mod3Pair 0 (liftQ N PN q pq)).1) (den * (mod3Pair 0 (liftQ N PN q pq)).2) := by
      unfold lowMod3Loop; rcases mod3Pair 0 (liftQ N PN q pq) with ⟨fn, fd⟩; rfl
    rw [h0] at h
    have hfd : 0 < (mod3Pair 0 (liftQ N PN q pq)).2 := hpos (q, pq) [] (𝓗                 _)
    have hlt := 𝒶.mp          h
    have hsp : stepProd (mod3Step N PN) [(q, pq)] =
        ((mod3Pair 0 (liftQ N PN q pq)).1 : ℚ) / ((mod3Pair 0 (liftQ N PN q pq)).2 : ℚ) := by
      simp [stepProd, mod3Step]
    rw [hsp, div_mul_div_comm, div_lt_one (by exact_mod_cast 𝓆           hden hfd)]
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
    have hstep_pos : 0 < (mod3Step N PN ((q, pq) :: (q2, pq2) :: rest)).2 := hpos _ _ (𝓗                 _)
    have htail_pos : ∀ (e : ℕ × ℕ) (r : List (ℕ × ℕ)), (e :: r).Sublist ((q2, pq2) :: rest) →
        0 < (mod3Step N PN (e :: r)).2 := fun e r hs => hpos e r (𝔂                 _ hs)
    have hstep_def : mod3Step N PN ((q, pq) :: (q2, pq2) :: rest) =
        cond (Nat.ble (2 * (q * q2) - 1) N) (N + 1, N - 1) (mod3Pair (2 * (q * q2) - 1) (liftQ N PN q pq)) := rfl
    rw [stepProd, hstep_def]; rw [hstep_def] at hstep_pos
    cases hb : Nat.ble (2 * (q * q2) - 1) N
    · rw [hb, cond_false] at h hstep_pos; rw [cond_false]
      have ih := lowMod3Loop_lt N PN ((q2, pq2) :: rest) _ _ (𝓆           hden hstep_pos) htail_pos h
      have e : (num : ℚ) / (den : ℚ) *
          ((((mod3Pair (2 * (q * q2) - 1) (liftQ N PN q pq)).1 : ℚ) /
            ((mod3Pair (2 * (q * q2) - 1) (liftQ N PN q pq)).2 : ℚ)) *
            stepProd (mod3Step N PN) ((q2, pq2) :: rest)) =
          ((num * (mod3Pair (2 * (q * q2) - 1) (liftQ N PN q pq)).1 : ℕ) : ℚ) /
            ((den * (mod3Pair (2 * (q * q2) - 1) (liftQ N PN q pq)).2 : ℕ) : ℚ) *
            stepProd (mod3Step N PN) ((q2, pq2) :: rest) := by push_cast; ring
      rw [e]; exact ih
    · rw [hb, cond_true] at h hstep_pos; rw [cond_true]
      have ih := lowMod3Loop_lt N PN ((q2, pq2) :: rest) _ _ (𝓆           hden hstep_pos) htail_pos h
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
    exact_mod_cast 𝒶.mp          h
  | [(q, pq)], num, den, hden, hpos, h => by
    have h0 : lowGcd3Loop N PN F [(q, pq)] num den =
        Nat.blt (num * (gcd3Pair F 0 3 (liftQ N PN q pq)).1) (den * (gcd3Pair F 0 3 (liftQ N PN q pq)).2) := by
      unfold lowGcd3Loop; rcases gcd3Pair F 0 3 (liftQ N PN q pq) with ⟨fn, fd⟩; rfl
    rw [h0] at h
    have hfd : 0 < (gcd3Pair F 0 3 (liftQ N PN q pq)).2 := hpos (q, pq) [] (𝓗                 _)
    have hlt := 𝒶.mp          h
    have hsp : stepProd (gcd3Step N PN F) [(q, pq)] =
        ((gcd3Pair F 0 3 (liftQ N PN q pq)).1 : ℚ) / ((gcd3Pair F 0 3 (liftQ N PN q pq)).2 : ℚ) := by
      simp [stepProd, gcd3Step]
    rw [hsp, div_mul_div_comm, div_lt_one (by exact_mod_cast 𝓆           hden hfd)]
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
    have hstep_pos : 0 < (gcd3Step N PN F ((q, pq) :: (q2, pq2) :: rest)).2 := hpos _ _ (𝓗                 _)
    have htail_pos : ∀ (e : ℕ × ℕ) (r : List (ℕ × ℕ)), (e :: r).Sublist ((q2, pq2) :: rest) →
        0 < (gcd3Step N PN F (e :: r)).2 := fun e r hs => hpos e r (𝔂                 _ hs)
    have hstep_def : gcd3Step N PN F ((q, pq) :: (q2, pq2) :: rest) =
        cond (Nat.ble (2 * (q * q2) - 1) N) (N + 1, N - 1) (gcd3Pair F (2 * (q * q2) - 1) 3 (liftQ N PN q pq)) := rfl
    rw [stepProd, hstep_def]; rw [hstep_def] at hstep_pos
    cases hb : Nat.ble (2 * (q * q2) - 1) N
    · rw [hb, cond_false] at h hstep_pos; rw [cond_false]
      have ih := lowGcd3Loop_lt N PN F ((q2, pq2) :: rest) _ _ (𝓆           hden hstep_pos) htail_pos h
      have e : (num : ℚ) / (den : ℚ) *
          ((((gcd3Pair F (2 * (q * q2) - 1) 3 (liftQ N PN q pq)).1 : ℚ) /
            ((gcd3Pair F (2 * (q * q2) - 1) 3 (liftQ N PN q pq)).2 : ℚ)) *
            stepProd (gcd3Step N PN F) ((q2, pq2) :: rest)) =
          ((num * (gcd3Pair F (2 * (q * q2) - 1) 3 (liftQ N PN q pq)).1 : ℕ) : ℚ) /
            ((den * (gcd3Pair F (2 * (q * q2) - 1) 3 (liftQ N PN q pq)).2 : ℕ) : ℚ) *
            stepProd (gcd3Step N PN F) ((q2, pq2) :: rest) := by push_cast; ring
      rw [e]; exact ih
    · rw [hb, cond_true] at h hstep_pos; rw [cond_true]
      have ih := lowGcd3Loop_lt N PN F ((q2, pq2) :: rest) _ _ (𝓆           hden hstep_pos) htail_pos h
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
    rw [𝓁                 ] at hsort
    rcases 𝔶.mp                    hs with heq | hs'
    · injection heq with h1 h2; subst h1; subst h2
      rcases 𝒢.mp             he' with rfl | he'
      · omega
      · exact he'
    · rcases 𝒢.mp             he' with rfl | he'
      · have hem : e ∈ t := hs'.subset 𝒪                 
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
    rw [𝓁                 ] at hsort
    have hs := hstep e rest (𝔵                _)
    have hnotmem : e.1 ∉ rest.map Prod.fst := by
      intro hm; obtain ⟨b, hb, hbe⟩ := 𝒹.mp            hm
      have := hsort.1 b hb; omega
    have hpart : R.filter (fun q => g q ∈ (e :: rest).map Prod.fst) =
        R.filter (fun q => g q = e.1) ∪ R.filter (fun q => g q ∈ rest.map Prod.fst) := by
      ext q; simp only [𝓇            , 𝒢            , 𝒞                , 𝓧               ]; tauto
    have hdisj : Disjoint (R.filter (fun q => g q = e.1)) (R.filter (fun q => g q ∈ rest.map Prod.fst)) := by
      refine 𝓮.mpr                    fun q h1 h2 => ?_
      exact hnotmem ((𝒞.mp                 h1).2 ▸ (𝒞.mp                 h2).2)
    rw [hpart, 𝓴                 hdisj, stepProd]
    have hhead : ∏ q ∈ R.filter (fun q => g q = e.1), β_sharp q ≤
        ((step (e :: rest)).1 : ℚ) / ((step (e :: rest)).2 : ℚ) := by
      by_cases hne : (R.filter (fun q => g q = e.1)).Nonempty
      · obtain ⟨q, hq⟩ := hne
        have hsing : R.filter (fun q => g q = e.1) = {q} := by
          ext q'; simp only [𝒞                , 𝒦                   ]
          constructor
          · intro ⟨hq'R, hq'g⟩
            have ⟨hqR, hqg⟩ := 𝒞.mp                 hq
            exact hinj q' hq'R q hqR (hq'g ▸ hne1 e 𝒪                 ) (hq'g.trans hqg.symm)
          · rintro rfl; exact 𝒞.mp                 hq
        rw [hsing, 𝓒                    ]
        exact hs.2.2 q (𝒞.mp                 hq).1 (𝒞.mp                 hq).2
      · rw [𝔭.mp                                hne, 𝓵                ]
        exact hs.2.1
    obtain ⟨htail, htail_nn⟩ := ih hsort.2 (fun x hx => hne1 x (𝒩                    _ hx))
      (fun x r hsuf => hstep x r (hsuf.trans (𝔷                e rest)))
    have htail0 : 0 ≤ ∏ q ∈ R.filter (fun q => g q ∈ rest.map Prod.fst), β_sharp q :=
      𝒻                  fun q hq => hβ0 q (𝒞.mp                 hq).1
    have hs0 : (0 : ℚ) ≤ ((step (e :: rest)).1 : ℚ) / ((step (e :: rest)).2 : ℚ) := le_trans zero_le_one hs.2.1
    exact ⟨mul_le_mul hhead htail htail0 hs0, mul_nonneg hs0 htail_nn⟩

theorem lowOkBoundary_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu ng : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hcl : ∀ p ∈ P, p < N → p ∈ X)
    (hchk : lowOkBoundary OQ F S Pi N PN ng = true) : False := by
  rw [lowOkBoundary_eq, 𝒯               , 𝓔         , 𝒴              ] at hchk
  obtain ⟨hN8, hfast | hrest⟩ := hchk
  · exact lowOkFast_kill C b hcl hN8 (𝒶.mp          hfast)
  · rw [𝒯               , 𝓫         , 𝒴              ] at hrest
    obtain ⟨hled0, hmod_or_gcd⟩ := hrest
    obtain ⟨g, R, hpath, hRinfo, hR0pow, hR1oq, hinj, hR1dich⟩ := led0_setup C b hcl hled0
    set SOQ := sortOQ OQ
    have hSOQ_sort : SOQ.Pairwise (fun a b => a.1 < b.1) := pairwise_sortOQ OQ b.oq_nd
    have hSOQ_mem : ∀ e, e ∈ SOQ ↔ e ∈ OQ := mem_sortOQ OQ
    have hβ0 : ∀ q ∈ R, 0 ≤ β_sharp q := fun q hq => β_sharp_nonneg (C.hP q (hRinfo q hq).1).1.pos
    have hsplitR := 𝒸                                      R (fun q => g q = 1) β_sharp
    obtain ⟨hR0m, hmd⟩ := mPair_bound hN8
      (fun q hq => (C.hP q (hRinfo q (𝒞.mp                 hq).1).1).1)
      (fun q hq => (hRinfo q (𝒞.mp                 hq).1).2.2)
      (fun q hq => hR0pow q (𝒞.mp                 hq).1 (𝒞.mp                 hq).2)
    have hR0le : ∏ q ∈ R.filter (fun q => g q = 1), β_sharp q ≤ (((mPair N).1 : ℚ) / ((mPair N).2 : ℚ)) := by
      have h1 : ∏ q ∈ R.filter (fun q => g q = 1), β_sharp q ≤
          ∏ q ∈ R.filter (fun q => g q = 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
        𝓌                   (fun q hq => hβ0 q (𝒞.mp                 hq).1)
          (fun q hq => β_sharp_le_B (C.hP q (hRinfo q (𝒞.mp                 hq).1).1).1.two_le)
      exact h1.trans hR0m
    have hR1eq : R.filter (fun q => ¬ g q = 1) = R.filter (fun q => g q ∈ SOQ.map Prod.fst) := by
      ext q; simp only [𝒞                ]
      constructor
      · rintro ⟨hqR, hne⟩
        obtain ⟨e, he, heq⟩ := 𝒹.mp            (hR1oq q hqR hne)
        exact ⟨hqR, 𝒹.mpr            ⟨e, (hSOQ_mem e).mpr he, heq⟩⟩
      · rintro ⟨hqR, hm⟩
        refine ⟨hqR, fun h1 => ?_⟩
        obtain ⟨e, he, he1⟩ := 𝒹.mp            hm
        have hp := (C.hP _ (b.xP _ (b.oq e ((hSOQ_mem e).mp he)).1)).1
        rw [he1, h1] at hp; exact 𝓥                 hp
    have hne1 : ∀ e ∈ SOQ, e.1 ≠ 1 := fun e he => (C.hP _ (b.xP _ (b.oq e ((hSOQ_mem e).mp he)).1)).1.ne_one
    have hge2 : ∀ e ∈ SOQ, 2 ≤ e.1 := fun e he => (C.hP _ (b.xP _ (b.oq e ((hSOQ_mem e).mp he)).1)).1.two_le
    have hPipos : 0 < Pi := b.hPi ▸ 𝓖             (fun x hx => (C.hP x (b.xP x hx)).1.pos)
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
          (by have h1 : N < 2 ^ (N + 1) := lt_trans Nat.lt_two_pow_self (𝓲                    (by norm_num) (by omega))
              have h2 : 2 ^ (N + 1) ≤ 2 ^ (N + 1) * e.1 := 𝓐                       _ hep.pos
              omega)
        omega
      refine ⟨hlift4, fun q hq hge ⟨a, ha1, haeq⟩ => ?_⟩
      have hqN := (hRinfo q hq).2.2
      obtain ⟨⟨b0, hb1, hbeq⟩, -, hble⟩ := liftQ_spec b.pn b.pn1 b.pn2 ⟨k, hk⟩ hk1 hk2 ha1 (by omega)
      have hb_le_a : b0 ≤ a := by
        by_contra hgt
        have : 2 ^ a < 2 ^ b0 := 𝓲                    (by norm_num) (by omega)
        have : 2 ^ a * e.1 < 2 ^ b0 * e.1 := 𝓾                           this hep.pos
        omega
      refine ⟨a - b0, ?_⟩
      rw [hbeq, haeq, ← mul_assoc, ← pow_add, 𝔔                  hb_le_a]
    have hjoint_ok : ∀ (e : ℕ × ℕ) (rest : List (ℕ × ℕ)), (e :: rest) <:+ SOQ →
        ∀ q ∈ R, g q = e.1 →
          (∃ a', q + 1 = 2 ^ a' * liftQ N PN e.1 e.2) ∨
          match rest with
          | [] => False
          | e2 :: _ => 2 * (e.1 * e2.1) - 1 ≤ q := by
      intro e rest hsuf q hq hge
      have he : e ∈ SOQ := hsuf.subset 𝒪                 
      rcases hR1dich q hq e ((hSOQ_mem e).mp he) hge with hsolo | ⟨e', he', hlt, hle⟩
      · exact Or.inl ((hlq_ok e he).2 q hq hge hsolo)
      · right
        have he'r := suffix_mem_gt hSOQ_sort hsuf e' ((hSOQ_mem e').mpr he') hlt
        cases rest with
        | nil => exact absurd he'r 𝒜               
        | cons e2 t =>
          have hsort_suf : (e :: e2 :: t).Pairwise (fun a b => a.1 < b.1) := hSOQ_sort.sublist hsuf.sublist
          have hsort_r := (𝓁.mp                  hsort_suf).2
          have he2le : e2.1 ≤ e'.1 := by
            rcases 𝒢.mp             he'r with rfl | hm
            · exact le_refl _
            · exact le_of_lt ((𝓁.mp                  hsort_r).1 e' hm)
          have hmul : 2 * (e.1 * e2.1) ≤ 2 * e.1 * e'.1 := by
            rw [← mul_assoc]; exact 𝒵                   _ he2le
          omega
    rcases hmod_or_gcd with hmod | hgcd
    · have hstep_ok : ∀ (e : ℕ × ℕ) (rest : List (ℕ × ℕ)), (e :: rest) <:+ SOQ →
          0 < (mod3Step N PN (e :: rest)).2 ∧
          (1 : ℚ) ≤ ((mod3Step N PN (e :: rest)).1 : ℚ) / ((mod3Step N PN (e :: rest)).2 : ℚ) ∧
          (∀ q ∈ R, g q = e.1 → β_sharp q ≤ ((mod3Step N PN (e :: rest)).1 : ℚ) / ((mod3Step N PN (e :: rest)).2 : ℚ)) := by
        intro e rest hsuf
        have he : e ∈ SOQ := hsuf.subset 𝒪                 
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
          have he2 : e2 ∈ SOQ := hsuf.subset (𝒩                    _ 𝒪                 )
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
            have hsub : ((N - 1 : ℕ) : ℚ) = (N : ℚ) - 1 := by rw [𝓍            (by omega)]; norm_num
            have hNq : (8 : ℚ) ≤ N := by exact_mod_cast hN8
            refine ⟨by omega, ?_, fun q' hq' _ => ?_⟩
            · rw [𝓊            , hsub, le_div_iff₀ (by linarith)]; linarith
            · rw [𝓊            , hsub]
              exact (β_sharp_le_B (C.hP q' (hRinfo q' hq').1).1.two_le).trans (B_anti (by omega) (hRinfo q' hq').2.2)
      obtain ⟨hR1le, hsp0⟩ := list_prod_bound_suffix hinj hβ0 (mod3Step N PN) SOQ hSOQ_sort hne1 hstep_ok
      have hstep_pos_sub : ∀ (e : ℕ × ℕ) (r : List (ℕ × ℕ)), (e :: r).Sublist SOQ → 0 < (mod3Step N PN (e :: r)).2 := by
        intro e r hs
        have he : e ∈ SOQ := hs.subset 𝒪                 
        have hlv4 := (hlq_ok e he).1
        cases r with
        | nil => exact (mod3Pair_spec (Ljoint := 0) hlv4 (Or.inl rfl)).1
        | cons e2 t =>
          have he2 : e2 ∈ SOQ := hs.subset (𝒩                    _ 𝒪                 )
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
        exact mul_le_mul hR0le hR1le (𝒻                  fun q hq => hβ0 q (𝒞.mp                 hq).1)
          (div_nonneg (𝓎               _) (𝓎               _))
      exact contra_from_bound C b hmd (hpath.trans hRle) hsp0 hlt
    · rw [𝒯               ] at hgcd
      have hstep_ok : ∀ (e : ℕ × ℕ) (rest : List (ℕ × ℕ)), (e :: rest) <:+ SOQ →
          0 < (gcd3Step N PN F (e :: rest)).2 ∧
          (1 : ℚ) ≤ ((gcd3Step N PN F (e :: rest)).1 : ℚ) / ((gcd3Step N PN F (e :: rest)).2 : ℚ) ∧
          (∀ q ∈ R, g q = e.1 → β_sharp q ≤ ((gcd3Step N PN F (e :: rest)).1 : ℚ) / ((gcd3Step N PN F (e :: rest)).2 : ℚ)) := by
        intro e rest hsuf
        have he : e ∈ SOQ := hsuf.subset 𝒪                 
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
          have he2 : e2 ∈ SOQ := hsuf.subset (𝒩                    _ 𝒪                 )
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
            have hsub : ((N - 1 : ℕ) : ℚ) = (N : ℚ) - 1 := by rw [𝓍            (by omega)]; norm_num
            have hNq : (8 : ℚ) ≤ N := by exact_mod_cast hN8
            refine ⟨by omega, ?_, fun q' hq' _ => ?_⟩
            · rw [𝓊            , hsub, le_div_iff₀ (by linarith)]; linarith
            · rw [𝓊            , hsub]
              exact (β_sharp_le_B (C.hP q' (hRinfo q' hq').1).1.two_le).trans (B_anti (by omega) (hRinfo q' hq').2.2)
      obtain ⟨hR1le, hsp0⟩ := list_prod_bound_suffix hinj hβ0 (gcd3Step N PN F) SOQ hSOQ_sort hne1 hstep_ok
      have hstep_pos_sub : ∀ (e : ℕ × ℕ) (r : List (ℕ × ℕ)), (e :: r).Sublist SOQ → 0 < (gcd3Step N PN F (e :: r)).2 := by
        intro e r hs
        have he : e ∈ SOQ := hs.subset 𝒪                 
        have hlv4 := (hlq_ok e he).1
        cases r with
        | nil => exact (gcd3Pair_spec C b.fX 0 (Or.inl rfl) 3 _ hlv4).1
        | cons e2 t =>
          have he2 : e2 ∈ SOQ := hs.subset (𝒩                    _ 𝒪                 )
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
        exact mul_le_mul hR0le hR1le (𝒻                  fun q hq => hβ0 q (𝒞.mp                 hq).1)
          (div_nonneg (𝓎               _) (𝓎               _))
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
    · exact absurd h 𝒜               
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
    · rw [cond_true]; exact 𝒬                     hb
  · rw [advP_eq]; cases hb : Nat.ble (2 * PN) (2 * N - 1)
    · rw [cond_false]; exact ble_false.mp hb
    · rw [cond_true]; omega
  · rw [advFu_eq]; cases hb : Nat.ble (2 * (2 * N - 1)) (256 ^ fu)
    · rw [cond_false, pow_succ]; omega
    · rw [cond_true]; exact 𝒬                     hb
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
  have hyl : y ∈ pre ++ y :: r := 𝓚.mpr               (Or.inr 𝒪                 )
  have hrl : ∀ v ∈ r, v ∈ pre ++ y :: r := fun v hv => 𝓚.mpr               (Or.inr (𝒩                    _ hv))
  obtain ⟨hyN, hy2⟩ := w.lb y hyl
  have hyX : y ∉ X := fun hm => by
    have hF := w.lX y hyl hm
    rw [dead_eq, (memB_iff y F).mpr hF, 𝔇           , 𝔇           , 𝔇           ] at hy
    exact absurd hy (by simp)
  obtain ⟨kp, hkp⟩ := b.pn
  have hp1 := b.pn1; have hp2 := b.pn2
  have hXP' : ∀ x ∈ y :: X, x ∈ P := fun x hx => by
    rcases 𝒢.mp             hx with rfl | hx
    · exact hyP
    · exact b.xP x hx
  have hnd' : (y :: X).Nodup := 𝓙.mpr               ⟨hyX, b.nd⟩
  have hS' : (y + 1) * S = succProd (y :: X) := by rw [succProd_cons, b.hS]
  refine ⟨⟨hXP', hnd', hS', by rw [𝓑             , b.hPi], fun e he => ?_, ?_, fun c hc => ?_,
    fun x hx => 𝒩                    _ (b.fX x hx), b.pn, b.pn1, b.pn2, b.hfu⟩, fun p hp hpb => ?_,
    fun x hx => ?_, fun v hv hvX => ?_, fun v hv => w.lb v (hrl v ((mem_keepR _ _ _ r v).mp hv).1)⟩
  · rw [consO_eq] at he
    cases hcl : isClosed y
    · rw [hcl, cond_false] at he
      rcases 𝒢.mp             he with rfl | he
      · refine ⟨𝒪                 , ?_⟩
        cases hb : Nat.ble (2 * PN) y
        · rw [cond_false]; exact ⟨kp, hkp, by omega, by have := ble_false.mp hb; omega⟩
        · rw [cond_true]; have := 𝒬                     hb
          exact ⟨kp + 1, by rw [hkp, pow_succ]; ring, this, by omega⟩
      · have h1 := ((mem_keepO _ OQ e).mp he).1
        exact ⟨𝒩                    _ (b.oq e h1).1, (b.oq e h1).2⟩
    · rw [hcl, cond_true] at he
      have h1 := ((mem_keepO _ OQ e).mp he).1
      exact ⟨𝒩                    _ (b.oq e h1).1, (b.oq e h1).2⟩
  · rw [consO_eq]
    cases isClosed y
    · rw [cond_false, 𝓇            , 𝓙              ]
      refine ⟨fun hm => ?_, nodup_keepO (y + 1) b.oq_nd⟩
      obtain ⟨e, he, hey⟩ := 𝒹.mp            hm
      dsimp only at hey
      exact hyX (hey ▸ (b.oq e ((mem_keepO _ OQ e).mp he).1).1)
    · rw [cond_true]; exact nodup_keepO (y + 1) b.oq_nd
  · obtain ⟨hcm, hcc, hcd⟩ := mem_opens_iff.mp hc
    rw [consO_eq]
    rcases 𝒢.mp             hcm with rfl | hcX
    · rw [hcc, cond_false]; exact ⟨_, 𝒪                 , rfl⟩
    · have hop : c ∈ opens X :=
        mem_opens_iff.mpr ⟨hcX, hcc, fun x hx => hcd x (𝒩                    _ hx)⟩
      obtain ⟨e, he, hec⟩ := b.op c hop
      have hk : e ∈ keepO (y + 1) OQ :=
        (mem_keepO _ OQ e).mpr ⟨he, by rw [hec]; exact hcd y 𝒪                 ⟩
      cases isClosed y
      · rw [cond_false]; exact ⟨e, 𝒩                    _ hk, hec⟩
      · rw [cond_true]; exact ⟨e, hk, hec⟩
  · rcases w.cov p hp hpb with h | h
    · exact Or.inl (𝒩                    _ h)
    · rcases 𝓚.mp               h with h | h
      · exact Or.inl (𝒩                    _ (live_of_mem C b.hfu hng b.fX hp hpb (hpre p h)))
      · rcases 𝒢.mp             h with rfl | h
        · exact Or.inl 𝒪                 
        · by_cases hpy : p = y
          · exact Or.inl (hpy ▸ 𝒪                 )
          · by_cases hpX : p ∈ X
            · exact Or.inl (𝒩                    _ hpX)
            · right
              refine (mem_keepR _ _ _ r p).mpr ⟨h, hpy, ?_, fun hd => ?_⟩
              · by_contra hg
                obtain ⟨c, hc, hcg⟩ := Nat.exists_prime_and_dvd hg
                have hcp : c ∣ p + 1 := hcg.trans (𝔙                _ _)
                have hcy : c ∣ y + 1 := (hcg.trans (𝓻                 _ _)).trans (𝔙                _ _)
                have hcPi : c ∣ X.prod := by
                  rw [← b.hPi]; exact (hcg.trans (𝓻                 _ _)).trans (𝓻                 _ _)
                obtain ⟨x, hx, hcx⟩ := (Prime.dvd_prod_iff (𝓦               hc)).mp hcPi
                have hxP := b.xP x hx
                have hcx' : c = x := (𝓀                          hc (C.hP x hxP).1).mp hcx
                have hcP : c ∈ P := hcx' ▸ hxP
                exact hpy (C.s3 c hc (C.hP c hcP).2 (fun hz => C.hz (hz ▸ hcP)) p hp y hyP hcp hcy)
              · have h4 := prod_mul_dvd hXP' hnd' (T := {p}) (𝓛.mpr                           hp)
                  (fun q hq => by rw [𝒦.mp                    hq]; exact fun hm => (𝒢.mp             hm).elim hpy hpX)
                rw [𝓒                    , ← hS'] at h4
                exact C.led (hd.trans h4)
  · rcases 𝒢.mp             hx with rfl | hx
    · exact Or.inr hy2
    · exact w.xb x hx
  · obtain ⟨hvr, hvy, -, -⟩ := (mem_keepR _ _ _ r v).mp hv
    rcases 𝒢.mp             hvX with h | h
    · exact absurd h hvy
    · exact w.lX v (hrl v hvr) h

theorem excl_win {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu ng : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {pre r : List ℕ} {y : ℕ}
    (w : Win P X N PN fu F OQ S Pi (pre ++ y :: r))
    (hng : ∀ q ∈ P, q ∉ X → ng ≤ q) (hpre : ∀ v ∈ pre, dead fu ng F v = true) (hyP : y ∉ P) :
    Win P X N PN fu F OQ S Pi r := by
  have b := w.base
  have hrl : ∀ v ∈ r, v ∈ pre ++ y :: r := fun v hv => 𝓚.mpr               (Or.inr (𝒩                    _ hv))
  refine ⟨b, fun p hp hpb => ?_, w.xb, fun v hv hvX => w.lX v (hrl v hv) hvX, fun v hv => w.lb v (hrl v hv)⟩
  rcases w.cov p hp hpb with h | h
  · exact Or.inl h
  · rcases 𝓚.mp               h with h | h
    · exact Or.inl (live_of_mem C b.hfu hng b.fX hp hpb (hpre p h))
    · rcases 𝒢.mp             h with rfl | h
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
  rw [𝒴              , 𝒴              , 𝒴              ] at h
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
    · rw [hup, 𝕌            ] at h
      have hng_le : ∀ q ∈ P, q ∉ X → ngap Pi S ≤ q := fun q hqP hqX => ngap_le C w.base hup hqP hqX
      cases hng : ngap Pi S with
      | zero => rw [hng] at h; simp at h
      | succ ng0 =>
        rw [hng] at h
        dsimp only at h
        cases htele : Nat.ble (advN N) (ng0 + 1)
        · rw [htele, cond_false, 𝒴              ] at h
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
              rw [𝒯               , 𝒴              ] at hfl
              by_cases hyP : y ∈ P
              · exact sound C holes hh f _ _ _ _ _ _ _ _ (y :: X) hN
                  (incl_win C w (hng ▸ hng_le) hpre hy hyP) hfl.1
              · rcases hfl.2 with hmust | hexcl
                · exact absurd (C.hmust y hmust) hyP
                · exact sound C holes hh f _ _ _ _ _ _ _ _ X hN
                    (excl_win C w (hng ▸ hng_le) hpre hyP) hexcl
        · rw [htele, cond_true] at h
          have hle_tele : advN N ≤ ngap Pi S := hng.symm ▸ 𝒬                     htele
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

def mkOQ (X : List ℕ) : List (ℕ × ℕ) := (opens X).map (fun c => (c, 2 ^ 𝓱        c))

theorem inv_root {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N fu : ℕ} (hXP : ∀ x ∈ X, x ∈ P)
    (hn : X.Nodup) (hoq_nd : ((mkOQ X).map Prod.fst).Nodup)
    (hcl : ∀ p ∈ P, p < N → p ∈ X) (hN : 1 ≤ N) (hfu : 2 * N ≤ 256 ^ fu) :
    Inv P X N (2 ^ 𝓱        N) fu (keepGe N X) (mkOQ X) (succProd X) X.prod := by
  have hN0 : N ≠ 0 := by omega
  refine ⟨⟨hXP, hn, rfl, rfl, fun e he => ?_, hoq_nd, fun c hc => ⟨(c, 2 ^ 𝓱        c), ?_, rfl⟩,
    fun x hx => ((mem_keepGe N X x).mp hx).1, ⟨_, rfl⟩, 𝔘                hN0, ?_, hfu⟩, hcl,
    fun x hx hxN => (mem_keepGe N X x).mpr ⟨hx, hxN⟩⟩
  · obtain ⟨c, hc, rfl⟩ := 𝒹.mp            he
    have hcX := (mem_opens_iff.mp hc).1
    have hc0 : c ≠ 0 := (C.hP c (hXP c hcX)).1.ne_zero
    refine ⟨hcX, 𝓱        c, rfl, 𝔘                hc0, ?_⟩
    have h1 : c < 2 ^ (𝓱        c + 1) := 𝔗               
    rw [pow_succ] at h1; omega
  · exact 𝒹.mpr            ⟨c, hc, rfl⟩
  · have h1 : N < 2 ^ (𝓱        N + 1) := 𝔗               
    rw [pow_succ] at h1; omega

def x0 : List ℕ := [5, 7, 11, 23, 137, 547, 191, 1663, 13, 9343, 73, 37, 19]

set_option maxHeartbeats 4000000 in
private theorem part0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 547905 524288 3 [] [(524287, 262144), (388111, 262144), (131071, 65536), (7933, 4096), (3061, 2048), (43, 32), (1663, 1024), (9343, 8192)]
      669827036251385632966923864698084896636758429914514288090808320 335067600184892086207851694894908567780745749759839079775279735 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 2449811 2097152 3 [] [(388111, 262144), (131071, 65536), (126943, 65536), (8191, 4096), (3061, 2048), (43, 32), (1663, 1024), (9343, 8192)]
      167456759062846408241730966174521224159189607478628572022702080 83766732499080827324010472409372325232197167400556249180722205 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part2 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 9584420 8388608 4 [] [(2338603, 2097152), (1048573, 524288), (131071, 65536), (126943, 65536), (8191, 4096), (127, 64), (43, 32), (1663, 1024), (9343, 8192)]
      554716777684052100973276735362322264866362546104345365934291865980706488320 277485239187797878190392168221593131074555326678362100218770991910674317715 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 1879906 1048576 3 [] [(1048573, 524288), (131071, 65536), (126943, 65536), (8191, 4096), (3061, 2048), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]
      237199961038316919398614188362938857911113872252140749752541202350080 118654273165559899730904376767494581626105553904772250877455896494905 → False := by
  refine chunk_sound C [(277485239187797878190392168221593131074555326678362100218770991910674317715, 9584420, 554716777684052100973276735362322264866362546104345365934291865980706488320, 8388608, 4, [], [(2338603, 2097152), (1048573, 524288), (131071, 65536), (126943, 65536), (8191, 4096), (127, 64), (43, 32), (1663, 1024), (9343, 8192)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [𝒢            , 𝒜               , or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact part2 C

set_option maxHeartbeats 4000000 in
private theorem part4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 36409271 33554432 4 [] [(2096893, 1048576), (524287, 262144), (131071, 65536), (126943, 65536), (3061, 2048), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]
      497323407950985859405416675959482127802250005370441025008346361242887127040 248775417551358826333113270036925267050301240143178954573673053985599556935 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 1880311 1048576 3 [] [(1048447, 524288), (524287, 262144), (131071, 65536), (126943, 65536), (3061, 2048), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]
      237171458333604778975673866184691323358381494424821199835731496796160 118640015275628668860601504243147011817151013496243706557117150939795 → False := by
  refine chunk_sound C [(248775417551358826333113270036925267050301240143178954573673053985599556935, 36409271, 497323407950985859405416675959482127802250005370441025008346361242887127040, 33554432, 4, [], [(2096893, 1048576), (524287, 262144), (131071, 65536), (126943, 65536), (3061, 2048), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [𝒢            , 𝒜               , or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact part4 C

set_option maxHeartbeats 4000000 in
private theorem part6 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 18175741 16777216 4 [] [(699007, 524288), (524287, 262144), (131071, 65536), (126943, 65536), (8191, 4096), (3061, 2048), (191, 128), (1663, 1024), (9343, 8192)]
      158123957265268672687847025178195497113920319991936097216814760591360 79098133866348388553968370052553408316558947177080791484329478101395 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part7 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 3278584 2097152 3 [] [(2541061, 2097152), (524287, 262144), (131071, 65536), (126943, 65536), (8191, 4096), (3061, 2048), (127, 64), (43, 32), (9343, 8192)]
      730325387593425149123677188838050979779639770622840024759705681265982177280 365329774907483267094577363292985838268730221696288224887135879310937873635 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part8 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 673120 524288 3 [] [(524287, 262144), (131071, 65536), (126943, 65536), (8191, 4096), (3061, 2048), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]
      226211942159844626510493478155036132796649423171031085791313920 113157856597070399229147018631506420274130226417018415386869485 → False := by
  refine chunk_sound C [(118654273165559899730904376767494581626105553904772250877455896494905, 1879906, 237199961038316919398614188362938857911113872252140749752541202350080, 1048576, 3, [], [(1048573, 524288), (131071, 65536), (126943, 65536), (8191, 4096), (3061, 2048), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]), (118640015275628668860601504243147011817151013496243706557117150939795, 1880311, 237171458333604778975673866184691323358381494424821199835731496796160, 1048576, 3, [], [(1048447, 524288), (524287, 262144), (131071, 65536), (126943, 65536), (3061, 2048), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]), (79098133866348388553968370052553408316558947177080791484329478101395, 18175741, 158123957265268672687847025178195497113920319991936097216814760591360, 16777216, 4, [], [(699007, 524288), (524287, 262144), (131071, 65536), (126943, 65536), (8191, 4096), (3061, 2048), (191, 128), (1663, 1024), (9343, 8192)]), (365329774907483267094577363292985838268730221696288224887135879310937873635, 3278584, 730325387593425149123677188838050979779639770622840024759705681265982177280, 2097152, 3, [], [(2541061, 2097152), (524287, 262144), (131071, 65536), (126943, 65536), (8191, 4096), (3061, 2048), (127, 64), (43, 32), (9343, 8192)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [𝒢            , 𝒜               , or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact part3 C
  · exact part5 C
  · exact part6 C
  · exact part7 C

set_option maxHeartbeats 4000000 in
private theorem part9 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 211637 131072 3 [] [(126943, 65536), (8191, 4096), (3061, 2048), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]
      3291817005954284490297046113919876120004474406174720 1646679240557289618502750977872121840046415998893805 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part10 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 1880055 1048576 3 [] [(524287, 262144), (524221, 262144), (388111, 262144), (131071, 65536), (3967, 2048), (3061, 2048), (43, 32), (1663, 1024), (9343, 8192)]
      95030402289660599966051571017325164810897672632903692701509257567393546240 47536977915367738926451630695027299159934819056153514923072241006993740695 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part11 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 423273 262144 3 [] [(388111, 262144), (262111, 131072), (131071, 65536), (3967, 2048), (3061, 2048), (43, 32), (1663, 1024), (9343, 8192)]
      345762115826512460274267291135745739119718193813321561239715840 172960951151828574484010216661753618072177526484541873352672285 → False := by
  refine chunk_sound C [(47536977915367738926451630695027299159934819056153514923072241006993740695, 1880055, 95030402289660599966051571017325164810897672632903692701509257567393546240, 1048576, 3, [], [(524287, 262144), (524221, 262144), (388111, 262144), (131071, 65536), (3967, 2048), (3061, 2048), (43, 32), (1663, 1024), (9343, 8192)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [𝒢            , 𝒜               , or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact part10 C

set_option maxHeartbeats 4000000 in
private theorem part12 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 423273 262144 3 [] [(262111, 131072), (131071, 65536), (3967, 2048), (3061, 2048), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]
      890882311875212465149923968173480178710573735966219960320 445648155171661134273468715552389955636860399433517404435 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part13 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 105819 65536 3 [] [(8191, 4096), (3967, 2048), (3061, 2048), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]
      25931253197900526927598359228635273191363706880 12971800261198251329358459921950181105270995635 → False := by
  refine chunk_sound C [(83766732499080827324010472409372325232197167400556249180722205, 2449811, 167456759062846408241730966174521224159189607478628572022702080, 2097152, 3, [], [(388111, 262144), (131071, 65536), (126943, 65536), (8191, 4096), (3061, 2048), (43, 32), (1663, 1024), (9343, 8192)]), (113157856597070399229147018631506420274130226417018415386869485, 673120, 226211942159844626510493478155036132796649423171031085791313920, 524288, 3, [], [(524287, 262144), (131071, 65536), (126943, 65536), (8191, 4096), (3061, 2048), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]), (1646679240557289618502750977872121840046415998893805, 211637, 3291817005954284490297046113919876120004474406174720, 131072, 3, [], [(126943, 65536), (8191, 4096), (3061, 2048), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]), (172960951151828574484010216661753618072177526484541873352672285, 423273, 345762115826512460274267291135745739119718193813321561239715840, 262144, 3, [], [(388111, 262144), (262111, 131072), (131071, 65536), (3967, 2048), (3061, 2048), (43, 32), (1663, 1024), (9343, 8192)]), (445648155171661134273468715552389955636860399433517404435, 423273, 890882311875212465149923968173480178710573735966219960320, 262144, 3, [], [(262111, 131072), (131071, 65536), (3967, 2048), (3061, 2048), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [𝒢            , 𝒜               , or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact part1 C
  · exact part8 C
  · exact part9 C
  · exact part11 C
  · exact part12 C

set_option maxHeartbeats 4000000 in
private theorem part14 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 207459 131072 3 [] [(131071, 65536), (63487, 32768), (16381, 8192), (5503, 4096), (3061, 2048), (127, 64), (191, 128), (1663, 1024), (9343, 8192)]
      4903416244561169408185181520826834903622997842758074661601280 2452840982585446158606992413788028938315485889249452688596455 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part15 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 819103 524288 3 [] [(524287, 262144), (131071, 65536), (97927, 65536), (7873, 4096), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]
      3168033302962591912125188494545609577358109681172666948085706915840 1584742873658685115947212098893345028890363261941135020479455217085 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part16 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 422527 262144 3 [] [(262111, 131072), (131071, 65536), (10663, 8192), (6121, 4096), (127, 64), (191, 128), (1663, 1024), (9343, 8192)]
      14657575316993886287553555307862247695302730856135221229649920 7332156080484643859892538217846472348743814361002240389978515 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part17 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 647049 524288 3 [] [(524287, 262144), (131071, 65536), (8191, 4096), (10663, 8192), (6121, 4096), (127, 64), (191, 128), (1663, 1024), (9343, 8192)]
      29318729580469763513035948011722020051256249828704610502574080 14666130436986820375228354340794829092658637752275873989800755 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part18 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 323525 262144 3 [] [(131071, 65536), (8191, 4096), (10663, 8192), (6121, 4096), (127, 64), (191, 128), (1663, 1024), (9343, 8192)]
      55921038781108405138084312461322822668564319283875676160 27973477192810083742737001567452233400138927252203228365 → False := by
  refine chunk_sound C [(14666130436986820375228354340794829092658637752275873989800755, 647049, 29318729580469763513035948011722020051256249828704610502574080, 524288, 3, [], [(524287, 262144), (131071, 65536), (8191, 4096), (10663, 8192), (6121, 4096), (127, 64), (191, 128), (1663, 1024), (9343, 8192)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [𝒢            , 𝒜               , or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact part17 C

set_option maxHeartbeats 4000000 in
private theorem part19 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 12520051 8388608 4 [] [(3405823, 2097152), (4194271, 2097152), (524287, 262144), (63487, 32768), (12241, 8192), (8191, 4096), (127, 64), (43, 32), (191, 128), (9343, 8192)]
      30524448454334731989405258917311140582687267845365175222676560321588040680079360 15269204058648152584141777083821590238322594184652361736987549247784593899746235 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part20 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 1634235 1048576 3 [] [(524287, 262144), (131071, 65536), (63487, 32768), (12241, 8192), (8191, 4096), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]
      2136825376887729681423396170772842981015688992166708639389838213120 1068901871405003836429667252614526843485640193479765253791191240795 → False := by
  refine chunk_sound C [(15269204058648152584141777083821590238322594184652361736987549247784593899746235, 12520051, 30524448454334731989405258917311140582687267845365175222676560321588040680079360, 8388608, 4, [], [(3405823, 2097152), (4194271, 2097152), (524287, 262144), (63487, 32768), (12241, 8192), (8191, 4096), (127, 64), (43, 32), (191, 128), (9343, 8192)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [𝒢            , 𝒜               , or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact part19 C

set_option maxHeartbeats 4000000 in
private theorem part21 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 793883 524288 3 [] [(131071, 65536), (63487, 32768), (12241, 8192), (8191, 4096), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]
      4075670961165866244169990865274129831344011291821877745418240 2038772411684828798787052230199350438759000687561898833637285 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part22 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 394137 262144 3 [] [(262111, 131072), (391711, 262144), (63487, 32768), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]
      3192588679203566726404702135681974415371589123829394066408713748480 1597030278731433657458237445021551637029632865311400561511660947035 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part23 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 394137 262144 3 [] [(388111, 262144), (391711, 262144), (63487, 32768), (8191, 4096), (43, 32), (1663, 1024), (9343, 8192)]
      4727299694264492618874304706704776791214054289874838961596640788480 2364742488902546815012624395865718826753580891259325184097013257035 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part24 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 197069 131072 3 [] [(63487, 32768), (12241, 8192), (8191, 4096), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]
      31094901742293291047439505502884901667358484587264081920 15554717761250229255800689932932154624279975643444383835 → False := by
  refine chunk_sound C [(1597030278731433657458237445021551637029632865311400561511660947035, 394137, 3192588679203566726404702135681974415371589123829394066408713748480, 262144, 3, [], [(262111, 131072), (391711, 262144), (63487, 32768), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]), (2364742488902546815012624395865718826753580891259325184097013257035, 394137, 4727299694264492618874304706704776791214054289874838961596640788480, 262144, 3, [], [(388111, 262144), (391711, 262144), (63487, 32768), (8191, 4096), (43, 32), (1663, 1024), (9343, 8192)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [𝒢            , 𝒜               , or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact part22 C
  · exact part23 C

set_option maxHeartbeats 4000000 in
private theorem part25 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 29672271 16777216 4 [] [(4194271, 2097152), (253951, 131072), (262111, 131072), (97927, 65536), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]
      1755130797057704227070398016524269151205382666005008916113550033717127618232320 877966722177644750893753965714215671225622508037469219171659745343104788196035 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part26 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 6539721 4194304 3 [] [(253951, 131072), (262111, 131072), (131071, 65536), (97927, 65536), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]
      418458983360569897963317118328107750571584929638566339072322928440770560 209325225331802535147050337404096128081762601424054196586643959186973085 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part27 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 10514045 8388608 4 [] [(4194271, 2097152), (524287, 262144), (524221, 262144), (97927, 65536), (127, 64), (31, 16), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]
      1899516235757798865183583357973440873255614166582663812176263072568278863039965429760 950192573028474722660697984980254710538484965607989240531549602439539044739344936695 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part28 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 14811807 8388608 4 [] [(3405823, 2097152), (524287, 262144), (524221, 262144), (131071, 65536), (97927, 65536), (127, 64), (31, 16), (43, 32), (191, 128), (9343, 8192)]
      1542441211283762608198755971617133149379660847767439592721075076405818647535073361920 771573348419679812142903115535311389991327332216229885754850809980909242147512640535 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part29 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 2332948 2097152 3 [] [(524287, 262144), (524221, 262144), (131071, 65536), (97927, 65536), (127, 64), (31, 16), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]
      452883417135989002426066635157052492841573976743202112828224557817966708654080 226545345550746416400060459846360597714950933215328537553140844365931301229545 → False := by
  refine chunk_sound C [(950192573028474722660697984980254710538484965607989240531549602439539044739344936695, 10514045, 1899516235757798865183583357973440873255614166582663812176263072568278863039965429760, 8388608, 4, [], [(4194271, 2097152), (524287, 262144), (524221, 262144), (97927, 65536), (127, 64), (31, 16), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]), (771573348419679812142903115535311389991327332216229885754850809980909242147512640535, 14811807, 1542441211283762608198755971617133149379660847767439592721075076405818647535073361920, 8388608, 4, [], [(3405823, 2097152), (524287, 262144), (524221, 262144), (131071, 65536), (97927, 65536), (127, 64), (31, 16), (43, 32), (191, 128), (9343, 8192)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [𝒢            , 𝒜               , or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact part27 C
  · exact part28 C

set_option maxHeartbeats 4000000 in
private theorem part30 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 617745 524288 3 [] [(524287, 262144), (262111, 131072), (131071, 65536), (97927, 65536), (127, 64), (31, 16), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]
      863915320486337853859751470096738581825207596673169216149311852264816640 432156181363864508289558144077327306069293166842473951927032385894367645 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part31 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 308873 262144 3 [] [(262111, 131072), (131071, 65536), (97927, 65536), (127, 64), (31, 16), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]
      1647787705395389278144362392610051311159529870363558227823852257280 824274073863865608511288939220936826717605370422066448199235124835 → False := by
  refine chunk_sound C [(226545345550746416400060459846360597714950933215328537553140844365931301229545, 2332948, 452883417135989002426066635157052492841573976743202112828224557817966708654080, 2097152, 3, [], [(524287, 262144), (524221, 262144), (131071, 65536), (97927, 65536), (127, 64), (31, 16), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]), (432156181363864508289558144077327306069293166842473951927032385894367645, 617745, 863915320486337853859751470096738581825207596673169216149311852264816640, 524288, 3, [], [(524287, 262144), (262111, 131072), (131071, 65536), (97927, 65536), (127, 64), (31, 16), (43, 32), (191, 128), (1663, 1024), (9343, 8192)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [𝒢            , 𝒜               , or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact part29 C
  · exact part30 C

set_option maxHeartbeats 4000000 in
private theorem part32 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 4085676 2097152 3 [] [(524287, 262144), (507901, 262144), (131071, 65536), (97927, 65536), (8191, 4096), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]
      425124204178055673692459418616289224204807321260282772106851369631930520698880 212659347601316678725651358580215681799339601751459448883425185391802585831945 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part33 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 7808763 4194304 3 [] [(776221, 524288), (253951, 131072), (131071, 65536), (97927, 65536), (8191, 4096), (43, 32), (1663, 1024), (9343, 8192)]
      480960056299536120493880187033720619064328932425102425908637559175973772984320 240590048630884609435522726176355389627459594577362940154663678979253860821785 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part34 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 1693126 1048576 3 [] [(1048447, 524288), (388111, 262144), (253951, 131072), (131071, 65536), (97927, 65536), (43, 32), (1663, 1024), (9343, 8192)]
      649635811800150016953355733714234221159355880847533035960149585612017374330880 324966619966356329072320248603711158534413690889389030335866551194520339718995 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part35 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 139108200 134217728 4 [] [(32505727, 16777216), (33554167, 16777216), (1048447, 524288), (1048573, 524288), (97927, 65536), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]
      4209638980747210833411418512515029283089785812040958556457151964951654809164762616743773647511320201789440 2105781928689372258775076802281799937031814846182295977887936393900557741629956325741817778909643199483505 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part36 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 29518109 16777216 4 [] [(4194271, 2097152), (1048447, 524288), (1048573, 524288), (253951, 131072), (97927, 65536), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]
      3859566077713286749898388075506919540692946357842946229177888775717316723024250455573135360 1930665557889698484528314424242762384160858770707634304145197475044682112759755024609963945 → False := by
  refine chunk_sound C [(2105781928689372258775076802281799937031814846182295977887936393900557741629956325741817778909643199483505, 139108200, 4209638980747210833411418512515029283089785812040958556457151964951654809164762616743773647511320201789440, 134217728, 4, [], [(32505727, 16777216), (33554167, 16777216), (1048447, 524288), (1048573, 524288), (97927, 65536), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [𝒢            , 𝒜               , or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact part35 C

set_option maxHeartbeats 4000000 in
private theorem part37 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 6532201 4194304 3 [] [(1048447, 524288), (1048573, 524288), (253951, 131072), (131071, 65536), (97927, 65536), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]
      920199280760352869317580756686004040914119627397304282883391629278529557220955258880 460310160666704293673039826049094677993114601013533532798714597851374437359854674295 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part38 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 1974630469 1073741824 4 [] [(67108351, 33554432), (803497, 524288), (1048573, 524288), (253951, 131072), (97927, 65536), (8191, 4096), (127, 64), (191, 128), (1663, 1024)]
      47325626057722965403642031221671023640393435060342015768098755883153957885431253701503221760 23673632799894207804297452021961821840034792303760124456659568692768809051563972769354849295 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part39 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 9883905 8388608 4 [] [(8126431, 4194304), (4194271, 2097152), (1270531, 1048576), (1048573, 524288), (97927, 65536), (8191, 4096), (127, 64), (43, 32), (9343, 8192)]
      38008182132386664300139089297392566736144227924943412692360385447370884631565907641690010345799680 19012782755249478600334340874315830469374985913505118072423534257413898833501761279308973401603035 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part40 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 19767809 16777216 4 [] [(16777183, 8388608), (8126431, 4194304), (3405823, 2097152), (4194271, 2097152), (2096893, 1048576), (97927, 65536), (127, 64), (43, 32), (191, 128), (9343, 8192)]
      3583909607894350966708579290945936531937726336204803190548718832985890791813463889359659083418882825942644817920 1792774292946332917955446297568703281209918902026931700942119623386022193315003613807344417578987583839665624855 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part41 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 4941953 4194304 3 [] [(3405823, 2097152), (4194271, 2097152), (2096893, 1048576), (524287, 262144), (253951, 131072), (97927, 65536), (127, 64), (43, 32), (191, 128), (9343, 8192)]
      26286821390959701553509272224276549612653606038974066902651162274870282528397270018774221549731840 13149423784929147177357617137415978592774279548095993089048605452887559191505817744293774064674135 → False := by
  refine chunk_sound C [(1792774292946332917955446297568703281209918902026931700942119623386022193315003613807344417578987583839665624855, 19767809, 3583909607894350966708579290945936531937726336204803190548718832985890791813463889359659083418882825942644817920, 16777216, 4, [], [(16777183, 8388608), (8126431, 4194304), (3405823, 2097152), (4194271, 2097152), (2096893, 1048576), (97927, 65536), (127, 64), (43, 32), (191, 128), (9343, 8192)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [𝒢            , 𝒜               , or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact part40 C

set_option maxHeartbeats 4000000 in
private theorem part42 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 615649919 536870912 4 [] [(306151423, 268435456), (65011447, 33554432), (33554167, 16777216), (16777183, 8388608), (1270531, 1048576), (1048447, 524288), (97927, 65536), (127, 64), (43, 32)]
      425810703891442674042565023188423571947755111343439012847232273183751477038572250630727281864982929878820971804502784991706480640 213002703050094113041854017149902065096251881670465097802350432208890566593004776247195976319753952348623971825751938391510913465 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part43 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 45668641 33554432 4 [] [(33554167, 16777216), (16777183, 8388608), (8126431, 4194304), (1270531, 1048576), (1048447, 524288), (97927, 65536), (127, 64), (43, 32), (9343, 8192)]
      21393924133946861098383505542170980740410526989376092626610472801335823551990896707906800879679410714479763128320 10701853459091417301732098991315001106347982011108166762251605033689232256749785607257269151449093398863544297265 → False := by
  refine chunk_sound C [(213002703050094113041854017149902065096251881670465097802350432208890566593004776247195976319753952348623971825751938391510913465, 615649919, 425810703891442674042565023188423571947755111343439012847232273183751477038572250630727281864982929878820971804502784991706480640, 536870912, 4, [], [(306151423, 268435456), (65011447, 33554432), (33554167, 16777216), (16777183, 8388608), (1270531, 1048576), (1048447, 524288), (97927, 65536), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [𝒢            , 𝒜               , or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact part42 C

set_option maxHeartbeats 4000000 in
private theorem part44 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 9883905 8388608 4 [] [(8126431, 4194304), (4194271, 2097152), (1270531, 1048576), (1048447, 524288), (524287, 262144), (97927, 65536), (127, 64), (43, 32), (9343, 8192)]
      38003614947859219675628260757631451675682349056386169359987813355590649062627923956835290563215360 19010498116385840652090735396251676810412623495032487511769077805343862554431995777125345813777865 → False := by
  refine chunk_sound C [(10701853459091417301732098991315001106347982011108166762251605033689232256749785607257269151449093398863544297265, 45668641, 21393924133946861098383505542170980740410526989376092626610472801335823551990896707906800879679410714479763128320, 33554432, 4, [], [(33554167, 16777216), (16777183, 8388608), (8126431, 4194304), (1270531, 1048576), (1048447, 524288), (97927, 65536), (127, 64), (43, 32), (9343, 8192)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [𝒢            , 𝒜               , or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact part43 C

set_option maxHeartbeats 4000000 in
private theorem part45 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 1235489 1048576 3 [] [(1048447, 524288), (524287, 262144), (253951, 131072), (131071, 65536), (97927, 65536), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]
      877572093872585882653566421336027825326700478361378675118200174025418861445120 438987233761220528921724883292908245771266856016255933348192827634675351510915 → False := by
  refine chunk_sound C [(13149423784929147177357617137415978592774279548095993089048605452887559191505817744293774064674135, 4941953, 26286821390959701553509272224276549612653606038974066902651162274870282528397270018774221549731840, 4194304, 3, [], [(3405823, 2097152), (4194271, 2097152), (2096893, 1048576), (524287, 262144), (253951, 131072), (97927, 65536), (127, 64), (43, 32), (191, 128), (9343, 8192)]), (19010498116385840652090735396251676810412623495032487511769077805343862554431995777125345813777865, 9883905, 38003614947859219675628260757631451675682349056386169359987813355590649062627923956835290563215360, 8388608, 4, [], [(8126431, 4194304), (4194271, 2097152), (1270531, 1048576), (1048447, 524288), (524287, 262144), (97927, 65536), (127, 64), (43, 32), (9343, 8192)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [𝒢            , 𝒜               , or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact part41 C
  · exact part44 C

set_option maxHeartbeats 4000000 in
private theorem part46 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 617745 524288 3 [] [(524287, 262144), (253951, 131072), (131071, 65536), (97927, 65536), (8191, 4096), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]
      837020142031446368969721360845771869779617566499605774552672306137661440 418702360501981052854102194286318951526655001174361635207304544373416445 → False := by
  refine chunk_sound C [(1930665557889698484528314424242762384160858770707634304145197475044682112759755024609963945, 29518109, 3859566077713286749898388075506919540692946357842946229177888775717316723024250455573135360, 16777216, 4, [], [(4194271, 2097152), (1048447, 524288), (1048573, 524288), (253951, 131072), (97927, 65536), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]), (460310160666704293673039826049094677993114601013533532798714597851374437359854674295, 6532201, 920199280760352869317580756686004040914119627397304282883391629278529557220955258880, 4194304, 3, [], [(1048447, 524288), (1048573, 524288), (253951, 131072), (131071, 65536), (97927, 65536), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]), (23673632799894207804297452021961821840034792303760124456659568692768809051563972769354849295, 1974630469, 47325626057722965403642031221671023640393435060342015768098755883153957885431253701503221760, 1073741824, 4, [], [(67108351, 33554432), (803497, 524288), (1048573, 524288), (253951, 131072), (97927, 65536), (8191, 4096), (127, 64), (191, 128), (1663, 1024)]), (19012782755249478600334340874315830469374985913505118072423534257413898833501761279308973401603035, 9883905, 38008182132386664300139089297392566736144227924943412692360385447370884631565907641690010345799680, 8388608, 4, [], [(8126431, 4194304), (4194271, 2097152), (1270531, 1048576), (1048573, 524288), (97927, 65536), (8191, 4096), (127, 64), (43, 32), (9343, 8192)]), (438987233761220528921724883292908245771266856016255933348192827634675351510915, 1235489, 877572093872585882653566421336027825326700478361378675118200174025418861445120, 1048576, 3, [], [(1048447, 524288), (524287, 262144), (253951, 131072), (131071, 65536), (97927, 65536), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [𝒢            , 𝒜               , or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact part36 C
  · exact part37 C
  · exact part38 C
  · exact part39 C
  · exact part45 C

set_option maxHeartbeats 4000000 in
private theorem part47 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 308873 262144 3 [] [(253951, 131072), (131071, 65536), (97927, 65536), (8191, 4096), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]
      1596489223540203798236315461818259944495425351142131375413269626880 798612898092039384638761201949159432766128096203723600255784607235 → False := by
  refine chunk_sound C [(212659347601316678725651358580215681799339601751459448883425185391802585831945, 4085676, 425124204178055673692459418616289224204807321260282772106851369631930520698880, 2097152, 3, [], [(524287, 262144), (507901, 262144), (131071, 65536), (97927, 65536), (8191, 4096), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]), (240590048630884609435522726176355389627459594577362940154663678979253860821785, 7808763, 480960056299536120493880187033720619064328932425102425908637559175973772984320, 4194304, 3, [], [(776221, 524288), (253951, 131072), (131071, 65536), (97927, 65536), (8191, 4096), (43, 32), (1663, 1024), (9343, 8192)]), (324966619966356329072320248603711158534413690889389030335866551194520339718995, 1693126, 649635811800150016953355733714234221159355880847533035960149585612017374330880, 1048576, 3, [], [(1048447, 524288), (388111, 262144), (253951, 131072), (131071, 65536), (97927, 65536), (43, 32), (1663, 1024), (9343, 8192)]), (418702360501981052854102194286318951526655001174361635207304544373416445, 617745, 837020142031446368969721360845771869779617566499605774552672306137661440, 524288, 3, [], [(524287, 262144), (253951, 131072), (131071, 65536), (97927, 65536), (8191, 4096), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [𝒢            , 𝒜               , or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact part32 C
  · exact part33 C
  · exact part34 C
  · exact part46 C

set_option maxHeartbeats 4000000 in
private theorem part48 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 617745 524288 3 [] [(524287, 262144), (388111, 262144), (131071, 65536), (97927, 65536), (8191, 4096), (31, 16), (43, 32), (1663, 1024), (9343, 8192)]
      1279208517216279899955804627648430458999759533176722358450363667463536640 639899003495888452513510309967897486507088372011855313040476997614937645 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part49 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 308873 262144 3 [] [(131071, 65536), (97927, 65536), (8191, 4096), (127, 64), (31, 16), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]
      6286578658723710773044967008797961600993200884978780932669440 3144751932821841160848987410757033572484960075777309796991485 → False := by
  refine chunk_sound C [(639899003495888452513510309967897486507088372011855313040476997614937645, 617745, 1279208517216279899955804627648430458999759533176722358450363667463536640, 524288, 3, [], [(524287, 262144), (388111, 262144), (131071, 65536), (97927, 65536), (8191, 4096), (31, 16), (43, 32), (1663, 1024), (9343, 8192)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [𝒢            , 𝒜               , or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact part48 C

set_option maxHeartbeats 4000000 in
private theorem part50 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 647783 524288 3 [] [(524287, 262144), (388111, 262144), (524221, 262144), (253951, 131072), (97927, 65536), (43, 32), (1663, 1024), (9343, 8192)]
      340553384533498242187322049439143291884599858569655463177101536068702972006482575360 170354813817700889839433474941001425217300334002851244145516809070283869610223933095 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part51 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 154437 131072 3 [] [(97927, 65536), (8191, 4096), (127, 64), (31, 16), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]
      47962788839139639076575981207259838874765021400289771520 23992736248459546054039317703817271345186655139407724035 → False := by
  refine chunk_sound C [(170354813817700889839433474941001425217300334002851244145516809070283869610223933095, 647783, 340553384533498242187322049439143291884599858569655463177101536068702972006482575360, 524288, 3, [], [(524287, 262144), (388111, 262144), (524221, 262144), (253951, 131072), (97927, 65536), (43, 32), (1663, 1024), (9343, 8192)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [𝒢            , 𝒜               , or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact part50 C

set_option maxHeartbeats 4000000 in
private theorem part52 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 617745 524288 3 [] [(524287, 262144), (391711, 262144), (524221, 262144), (507901, 262144), (131071, 65536), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]
      233656555707966936698595802481153000465886553178459374380649945180100648796932038490849280 116881952164990416717511779084258748189833688836041994784234046582500240089578423309272435 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part53 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 661487 524288 3 [] [(524287, 262144), (388111, 262144), (391711, 262144), (507901, 262144), (262111, 131072), (131071, 65536), (43, 32), (1663, 1024), (9343, 8192)]
      172989521898986428909823346010974841416072125792504367824362219677425256868034701563002880 86534441269439025950219876907202777108709004041892817414227701776885608705882388246531585 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part54 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 3511876 2097152 3 [] [(776221, 524288), (524287, 262144), (391711, 262144), (524221, 262144), (253951, 131072), (131071, 65536), (43, 32), (1663, 1024), (9343, 8192)]
      138592926695089018003588380549316966777224100010343846609292418629144809746892543812483111976960 69328168714276464036907137085453404150820453046653436801213480489977407948934802358141866411485 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part55 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 143100595 134217728 4 [] [(8126431, 4194304), (6267367, 4194304), (524287, 262144), (388111, 262144), (524221, 262144), (131071, 65536), (43, 32), (1663, 1024), (9343, 8192)]
      7124198032481916202108298620748646727458958873493006912495973667182766137497207205704753704775788241312808960 3563727826458070684917878271278609026348857222429568936376824953828257611573470798021590069923746086041781845 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part56 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 7297596 4194304 3 [] [(6267367, 4194304), (524287, 262144), (388111, 262144), (524221, 262144), (253951, 131072), (131071, 65536), (43, 32), (1663, 1024), (9343, 8192)]
      876669863536902320982726320819351805006054178942616748961410575660113336024617840363981844033862369280 438535419356673388959787915664159214093967846700423462203373775502217100172692144684621092571110993995 → False := by
  refine chunk_sound C [(3563727826458070684917878271278609026348857222429568936376824953828257611573470798021590069923746086041781845, 143100595, 7124198032481916202108298620748646727458958873493006912495973667182766137497207205704753704775788241312808960, 134217728, 4, [], [(8126431, 4194304), (6267367, 4194304), (524287, 262144), (388111, 262144), (524221, 262144), (131071, 65536), (43, 32), (1663, 1024), (9343, 8192)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [𝒢            , 𝒜               , or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact part55 C

set_option maxHeartbeats 4000000 in
private theorem part57 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 3371680 2097152 3 [] [(783421, 524288), (524287, 262144), (388111, 262144), (524221, 262144), (253951, 131072), (131071, 65536), (43, 32), (1663, 1024), (9343, 8192)]
      139878472675755168833667708808442683596376370263022172778335431342170004382161353915069586472960 69971236622440235103479326432321453984419269958249367270717316458764438108170806765364321663485 → False := by
  refine chunk_sound C [(438535419356673388959787915664159214093967846700423462203373775502217100172692144684621092571110993995, 7297596, 876669863536902320982726320819351805006054178942616748961410575660113336024617840363981844033862369280, 4194304, 3, [], [(6267367, 4194304), (524287, 262144), (388111, 262144), (524221, 262144), (253951, 131072), (131071, 65536), (43, 32), (1663, 1024), (9343, 8192)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [𝒢            , 𝒜               , or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact part56 C

set_option maxHeartbeats 4000000 in
private theorem part58 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 635712 524288 3 [] [(524287, 262144), (388111, 262144), (391711, 262144), (524221, 262144), (253951, 131072), (131071, 65536), (43, 32), (1663, 1024), (9343, 8192)]
      178548052870298726399906702656349558215593090649767523478196210142388143787334736470343680 89314987244968203690581853731673587999835682166101454097754995664865299893889501003118785 → False := by
  refine chunk_sound C [(69328168714276464036907137085453404150820453046653436801213480489977407948934802358141866411485, 3511876, 138592926695089018003588380549316966777224100010343846609292418629144809746892543812483111976960, 2097152, 3, [], [(776221, 524288), (524287, 262144), (391711, 262144), (524221, 262144), (253951, 131072), (131071, 65536), (43, 32), (1663, 1024), (9343, 8192)]), (69971236622440235103479326432321453984419269958249367270717316458764438108170806765364321663485, 3371680, 139878472675755168833667708808442683596376370263022172778335431342170004382161353915069586472960, 2097152, 3, [], [(783421, 524288), (524287, 262144), (388111, 262144), (524221, 262144), (253951, 131072), (131071, 65536), (43, 32), (1663, 1024), (9343, 8192)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [𝒢            , 𝒜               , or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact part54 C
  · exact part57 C

set_option maxHeartbeats 4000000 in
private theorem part59 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 617745 524288 3 [] [(388111, 262144), (391711, 262144), (524221, 262144), (253951, 131072), (131071, 65536), (43, 32), (1663, 1024), (9343, 8192)]
      340553384533498242187322049439143291884599858569655463177101536068702972006482575360 170355143738006480592846768528827890067531108278674569649361887029175432337421109055 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part60 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 2045447 1048576 3 [] [(699007, 524288), (783421, 524288), (1048573, 524288), (524221, 262144), (253951, 131072), (131071, 65536), (191, 128), (1663, 1024), (9343, 8192)]
      264164857512997441566389705387747479619000230831567041145609329973609906493230565837320527428305551360 132142887703206060997348132171523584759056311659973986197556524566917155198231987650991629424139464985 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part61 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 617745 524288 3 [] [(524287, 262144), (391711, 262144), (524221, 262144), (253951, 131072), (131071, 65536), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]
      460042598194074716576417896525615178648413578167558651827813131627953126384483696640 230127430670525194314466360736164623006912151848572841526663752547248853791542885935 → False := by
  refine chunk_sound C [(132142887703206060997348132171523584759056311659973986197556524566917155198231987650991629424139464985, 2045447, 264164857512997441566389705387747479619000230831567041145609329973609906493230565837320527428305551360, 1048576, 3, [], [(699007, 524288), (783421, 524288), (1048573, 524288), (524221, 262144), (253951, 131072), (131071, 65536), (191, 128), (1663, 1024), (9343, 8192)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [𝒢            , 𝒜               , or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact part60 C

set_option maxHeartbeats 4000000 in
private theorem part62 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 1235489 1048576 3 [] [(783421, 524288), (1048573, 524288), (388111, 262144), (253951, 131072), (262111, 131072), (131071, 65536), (43, 32), (1663, 1024), (9343, 8192)]
      279791633329977186010114577595186731021183307972916458673749473666089119066007263182659591864320 139959958679453941454387801623968906184232350779406803213068283550479670139881819618783610079805 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part63 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 24018385 16777216 4 [] [(16777183, 8388608), (8126431, 4194304), (6267367, 4194304), (3405823, 2097152), (4194271, 2097152), (776221, 524288), (262111, 131072), (43, 32), (9343, 8192)]
      2528159954583042249524494704213047401515686885309826423695381967228678201267410450149447802904205952985156180322931726291482705920 1264658027191402137208800147461447893430241169857023555761838210964377971391408849625788056368069320027556053615832138029286066955 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part64 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 2470977 2097152 3 [] [(783421, 524288), (776221, 524288), (524287, 262144), (253951, 131072), (262111, 131072), (131071, 65536), (43, 32), (1663, 1024), (9343, 8192)]
      207119784780722725605577820592624874092553267276656830499950565194291512262991729570035489832960 103607339771407825577872359639585196574040166544763147817892579845024504765666487603926319483485 → False := by
  refine chunk_sound C [(1264658027191402137208800147461447893430241169857023555761838210964377971391408849625788056368069320027556053615832138029286066955, 24018385, 2528159954583042249524494704213047401515686885309826423695381967228678201267410450149447802904205952985156180322931726291482705920, 16777216, 4, [], [(16777183, 8388608), (8126431, 4194304), (6267367, 4194304), (3405823, 2097152), (4194271, 2097152), (776221, 524288), (262111, 131072), (43, 32), (9343, 8192)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [𝒢            , 𝒜               , or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact part63 C

set_option maxHeartbeats 4000000 in
private theorem part65 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 617745 524288 3 [] [(524287, 262144), (388111, 262144), (391711, 262144), (253951, 131072), (262111, 131072), (131071, 65536), (43, 32), (1663, 1024), (9343, 8192)]
      340596260497077052088440970917568431343196376057791400357474905941353365153188413440 170376591637817263502572109342574196760213120355921365412211635292873234559259360085 → False := by
  refine chunk_sound C [(139959958679453941454387801623968906184232350779406803213068283550479670139881819618783610079805, 1235489, 279791633329977186010114577595186731021183307972916458673749473666089119066007263182659591864320, 1048576, 3, [], [(783421, 524288), (1048573, 524288), (388111, 262144), (253951, 131072), (262111, 131072), (131071, 65536), (43, 32), (1663, 1024), (9343, 8192)]), (103607339771407825577872359639585196574040166544763147817892579845024504765666487603926319483485, 2470977, 207119784780722725605577820592624874092553267276656830499950565194291512262991729570035489832960, 2097152, 3, [], [(783421, 524288), (776221, 524288), (524287, 262144), (253951, 131072), (262111, 131072), (131071, 65536), (43, 32), (1663, 1024), (9343, 8192)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [𝒢            , 𝒜               , or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact part62 C
  · exact part64 C

set_option maxHeartbeats 4000000 in
private theorem part66 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 308873 262144 3 [] [(253951, 131072), (262111, 131072), (131071, 65536), (12241, 8192), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]
      4273129067892430131967538582714930873412965950888064078428262891520 2137563954086232960746784210729381356334438933328440538223819367355 → False := by
  refine chunk_sound C [(116881952164990416717511779084258748189833688836041994784234046582500240089578423309272435, 617745, 233656555707966936698595802481153000465886553178459374380649945180100648796932038490849280, 524288, 3, [], [(524287, 262144), (391711, 262144), (524221, 262144), (507901, 262144), (131071, 65536), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]), (86534441269439025950219876907202777108709004041892817414227701776885608705882388246531585, 661487, 172989521898986428909823346010974841416072125792504367824362219677425256868034701563002880, 524288, 3, [], [(524287, 262144), (388111, 262144), (391711, 262144), (507901, 262144), (262111, 131072), (131071, 65536), (43, 32), (1663, 1024), (9343, 8192)]), (89314987244968203690581853731673587999835682166101454097754995664865299893889501003118785, 635712, 178548052870298726399906702656349558215593090649767523478196210142388143787334736470343680, 524288, 3, [], [(524287, 262144), (388111, 262144), (391711, 262144), (524221, 262144), (253951, 131072), (131071, 65536), (43, 32), (1663, 1024), (9343, 8192)]), (170355143738006480592846768528827890067531108278674569649361887029175432337421109055, 617745, 340553384533498242187322049439143291884599858569655463177101536068702972006482575360, 524288, 3, [], [(388111, 262144), (391711, 262144), (524221, 262144), (253951, 131072), (131071, 65536), (43, 32), (1663, 1024), (9343, 8192)]), (230127430670525194314466360736164623006912151848572841526663752547248853791542885935, 617745, 460042598194074716576417896525615178648413578167558651827813131627953126384483696640, 524288, 3, [], [(524287, 262144), (391711, 262144), (524221, 262144), (253951, 131072), (131071, 65536), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]), (170376591637817263502572109342574196760213120355921365412211635292873234559259360085, 617745, 340596260497077052088440970917568431343196376057791400357474905941353365153188413440, 524288, 3, [], [(524287, 262144), (388111, 262144), (391711, 262144), (253951, 131072), (262111, 131072), (131071, 65536), (43, 32), (1663, 1024), (9343, 8192)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [𝒢            , 𝒜               , or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact part52 C
  · exact part53 C
  · exact part58 C
  · exact part59 C
  · exact part61 C
  · exact part65 C

set_option maxHeartbeats 4000000 in
private theorem part67 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 308873 262144 3 [] [(262111, 131072), (131071, 65536), (12241, 8192), (127, 64), (31, 16), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]
      16826522602272989115925602407994151939787699844411794663669760 8417229914771877097340763417861640065738819431025829936577605 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part68 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 617745 524288 3 [] [(524287, 262144), (388111, 262144), (391711, 262144), (507901, 262144), (131071, 65536), (8191, 4096), (43, 32), (1663, 1024), (9343, 8192)]
      659983220527814174512511239512020973538304716275883468991737195082351272997934858240 330144256705895692856155891615394917072190804818923347033232873770599512061235080735 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part69 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 308873 262144 3 [] [(253951, 131072), (131071, 65536), (12241, 8192), (8191, 4096), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]
      16302683844663464976679963461096519325376045167287510981672960 8155185986418856746747691667764349288410020690960854516688805 → False := by
  refine chunk_sound C [(330144256705895692856155891615394917072190804818923347033232873770599512061235080735, 617745, 659983220527814174512511239512020973538304716275883468991737195082351272997934858240, 524288, 3, [], [(524287, 262144), (388111, 262144), (391711, 262144), (507901, 262144), (131071, 65536), (8191, 4096), (43, 32), (1663, 1024), (9343, 8192)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [𝒢            , 𝒜               , or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact part68 C

set_option maxHeartbeats 4000000 in
private theorem part70 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 77219 65536 3 [] [(12241, 8192), (8191, 4096), (127, 64), (31, 16), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]
      489776048108198258685728098268726399750480162979840 245006343995624761853618692534411054614015084087205 → False := by
  refine chunk_sound C [(877966722177644750893753965714215671225622508037469219171659745343104788196035, 29672271, 1755130797057704227070398016524269151205382666005008916113550033717127618232320, 16777216, 4, [], [(4194271, 2097152), (253951, 131072), (262111, 131072), (97927, 65536), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]), (209325225331802535147050337404096128081762601424054196586643959186973085, 6539721, 418458983360569897963317118328107750571584929638566339072322928440770560, 4194304, 3, [], [(253951, 131072), (262111, 131072), (131071, 65536), (97927, 65536), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]), (824274073863865608511288939220936826717605370422066448199235124835, 308873, 1647787705395389278144362392610051311159529870363558227823852257280, 262144, 3, [], [(262111, 131072), (131071, 65536), (97927, 65536), (127, 64), (31, 16), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]), (798612898092039384638761201949159432766128096203723600255784607235, 308873, 1596489223540203798236315461818259944495425351142131375413269626880, 262144, 3, [], [(253951, 131072), (131071, 65536), (97927, 65536), (8191, 4096), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]), (3144751932821841160848987410757033572484960075777309796991485, 308873, 6286578658723710773044967008797961600993200884978780932669440, 262144, 3, [], [(131071, 65536), (97927, 65536), (8191, 4096), (127, 64), (31, 16), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]), (23992736248459546054039317703817271345186655139407724035, 154437, 47962788839139639076575981207259838874765021400289771520, 131072, 3, [], [(97927, 65536), (8191, 4096), (127, 64), (31, 16), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]), (2137563954086232960746784210729381356334438933328440538223819367355, 308873, 4273129067892430131967538582714930873412965950888064078428262891520, 262144, 3, [], [(253951, 131072), (262111, 131072), (131071, 65536), (12241, 8192), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]), (8417229914771877097340763417861640065738819431025829936577605, 308873, 16826522602272989115925602407994151939787699844411794663669760, 262144, 3, [], [(262111, 131072), (131071, 65536), (12241, 8192), (127, 64), (31, 16), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]), (8155185986418856746747691667764349288410020690960854516688805, 308873, 16302683844663464976679963461096519325376045167287510981672960, 262144, 3, [], [(253951, 131072), (131071, 65536), (12241, 8192), (8191, 4096), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [𝒢            , 𝒜               , or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact part25 C
  · exact part26 C
  · exact part31 C
  · exact part47 C
  · exact part49 C
  · exact part51 C
  · exact part66 C
  · exact part67 C
  · exact part69 C

set_option maxHeartbeats 4000000 in
private theorem part71 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 5825 4096 2 [9343] [(3061, 2048), (127, 64), (31, 16), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]
      797740973131134492431097929820253716480 399209737851567069433756950523363995955 → False := by
  refine chunk_sound C [(1584742873658685115947212098893345028890363261941135020479455217085, 819103, 3168033302962591912125188494545609577358109681172666948085706915840, 524288, 3, [], [(524287, 262144), (131071, 65536), (97927, 65536), (7873, 4096), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]), (7332156080484643859892538217846472348743814361002240389978515, 422527, 14657575316993886287553555307862247695302730856135221229649920, 262144, 3, [], [(262111, 131072), (131071, 65536), (10663, 8192), (6121, 4096), (127, 64), (191, 128), (1663, 1024), (9343, 8192)]), (27973477192810083742737001567452233400138927252203228365, 323525, 55921038781108405138084312461322822668564319283875676160, 262144, 3, [], [(131071, 65536), (8191, 4096), (10663, 8192), (6121, 4096), (127, 64), (191, 128), (1663, 1024), (9343, 8192)]), (1068901871405003836429667252614526843485640193479765253791191240795, 1634235, 2136825376887729681423396170772842981015688992166708639389838213120, 1048576, 3, [], [(524287, 262144), (131071, 65536), (63487, 32768), (12241, 8192), (8191, 4096), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]), (2038772411684828798787052230199350438759000687561898833637285, 793883, 4075670961165866244169990865274129831344011291821877745418240, 524288, 3, [], [(131071, 65536), (63487, 32768), (12241, 8192), (8191, 4096), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]), (15554717761250229255800689932932154624279975643444383835, 197069, 31094901742293291047439505502884901667358484587264081920, 131072, 3, [], [(63487, 32768), (12241, 8192), (8191, 4096), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]), (245006343995624761853618692534411054614015084087205, 77219, 489776048108198258685728098268726399750480162979840, 65536, 3, [], [(12241, 8192), (8191, 4096), (127, 64), (31, 16), (43, 32), (191, 128), (1663, 1024), (9343, 8192)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [𝒢            , 𝒜               , or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact part15 C
  · exact part16 C
  · exact part18 C
  · exact part20 C
  · exact part21 C
  · exact part24 C
  · exact part70 C

set_option maxHeartbeats 4000000 in
private theorem part72 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 2165342 2097152 3 [] [(1015423, 524288), (524287, 262144), (388111, 262144), (262111, 131072), (131071, 65536), (48991, 32768), (5503, 4096), (1663, 1024), (9343, 8192)]
      128613143360039460866340683059168188085331980211255118305631665933235969316702126080 64336005402544985150915127648940891394062310416995555368531860987035374218357612165 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part73 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 535811323 268435456 4 [] [(81314047, 67108864), (25083391, 16777216), (8123383, 4194304), (1048573, 524288), (524221, 262144), (131071, 65536), (5503, 4096), (127, 64), (9343, 8192)]
      3018084813773054005365621363370994678188449761941807580560785421354321396442359527205116448843348663725855866880 1509732415377200039180815020277452351465053111566306270688652799515948498046585220736954881681075402971291339045 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part74 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 18507776 16777216 4 [] [(8123383, 4194304), (1048573, 524288), (524221, 262144), (131071, 65536), (48991, 32768), (5503, 4096), (127, 64), (191, 128), (1663, 1024), (9343, 8192)]
      1479720167656777349548397546846859286953159162310861759496249377746940502323106595203503022407680 740198422900413946580226489637245346755447578329736262207144398691840381398340507042711869826085 → False := by
  refine chunk_sound C [(1509732415377200039180815020277452351465053111566306270688652799515948498046585220736954881681075402971291339045, 535811323, 3018084813773054005365621363370994678188449761941807580560785421354321396442359527205116448843348663725855866880, 268435456, 4, [], [(81314047, 67108864), (25083391, 16777216), (8123383, 4194304), (1048573, 524288), (524221, 262144), (131071, 65536), (5503, 4096), (127, 64), (9343, 8192)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [𝒢            , 𝒜               , or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact part73 C

set_option maxHeartbeats 4000000 in
private theorem part75 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 2407436 2097152 3 [] [(1397761, 1048576), (1015423, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (48991, 32768), (191, 128), (1663, 1024), (9343, 8192)]
      242815694587298294644813138146074536791402070694153211517124922783525591078660105578741760 121463411166048452569011196107254726873350384280291425438763472897842710186536892189313215 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part76 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 9495167 8388608 4 [] [(4194271, 2097152), (1270531, 1048576), (1015423, 524288), (524287, 262144), (524221, 262144), (48991, 32768), (5503, 4096), (127, 64), (9343, 8192)]
      925732953854893131425058199839677026723886059092763266544289616177718517118109085811926284369920 463078170176946596824878093134871697515812503109836107728833999845762855714802796075127530497315 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part77 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 920833 524288 3 [] [(524287, 262144), (524221, 262144), (131071, 65536), (48991, 32768), (7933, 4096), (5503, 4096), (127, 64), (191, 128), (1663, 1024), (9343, 8192)]
      171078762813249135075199530739202046761082590148027219771914687317743784427520 85578675115650338261618129381661656142869505980562335222436473592848599187905 → False := by
  refine chunk_sound C [(740198422900413946580226489637245346755447578329736262207144398691840381398340507042711869826085, 18507776, 1479720167656777349548397546846859286953159162310861759496249377746940502323106595203503022407680, 16777216, 4, [], [(8123383, 4194304), (1048573, 524288), (524221, 262144), (131071, 65536), (48991, 32768), (5503, 4096), (127, 64), (191, 128), (1663, 1024), (9343, 8192)]), (121463411166048452569011196107254726873350384280291425438763472897842710186536892189313215, 2407436, 242815694587298294644813138146074536791402070694153211517124922783525591078660105578741760, 2097152, 3, [], [(1397761, 1048576), (1015423, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (48991, 32768), (191, 128), (1663, 1024), (9343, 8192)]), (463078170176946596824878093134871697515812503109836107728833999845762855714802796075127530497315, 9495167, 925732953854893131425058199839677026723886059092763266544289616177718517118109085811926284369920, 8388608, 4, [], [(4194271, 2097152), (1270531, 1048576), (1015423, 524288), (524287, 262144), (524221, 262144), (48991, 32768), (5503, 4096), (127, 64), (9343, 8192)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [𝒢            , 𝒜               , or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact part74 C
  · exact part75 C
  · exact part76 C

set_option maxHeartbeats 4000000 in
private theorem part78 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 230209 131072 3 [] [(131071, 65536), (48991, 32768), (8191, 4096), (7933, 4096), (5503, 4096), (127, 64), (191, 128), (1663, 1024), (9343, 8192)]
      2374783572478837631824028213053357839417950487391195480719360 1187946295360942584540303239339357127347811451675695892349365 → False := by
  refine chunk_sound C [(64336005402544985150915127648940891394062310416995555368531860987035374218357612165, 2165342, 128613143360039460866340683059168188085331980211255118305631665933235969316702126080, 2097152, 3, [], [(1015423, 524288), (524287, 262144), (388111, 262144), (262111, 131072), (131071, 65536), (48991, 32768), (5503, 4096), (1663, 1024), (9343, 8192)]), (85578675115650338261618129381661656142869505980562335222436473592848599187905, 920833, 171078762813249135075199530739202046761082590148027219771914687317743784427520, 524288, 3, [], [(524287, 262144), (524221, 262144), (131071, 65536), (48991, 32768), (7933, 4096), (5503, 4096), (127, 64), (191, 128), (1663, 1024), (9343, 8192)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [𝒢            , 𝒜               , or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact part72 C
  · exact part77 C

set_option maxHeartbeats 4000000 in
private theorem part79 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 211705 131072 3 [] [(131071, 65536), (195967, 131072), (63463, 32768), (8191, 4096), (5503, 4096), (127, 64), (191, 128), (1663, 1024), (9343, 8192)]
      602853058575187805864320506052873207683283238927179319953493852160 301567159571121872019156974872898479303913579059193627499972355315 → False := by
  refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  exact fun _ _ _ _ _ _ _ h => absurd h 𝒜               

set_option maxHeartbeats 4000000 in
private theorem part80 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 2913 2048 2 [9343] [(1531, 1024), (127, 64), (31, 16), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]
      260529383778946601055224666825687040 130418078357258108276300865901131655 → False := by
  refine chunk_sound C [(335067600184892086207851694894908567780745749759839079775279735, 547905, 669827036251385632966923864698084896636758429914514288090808320, 524288, 3, [], [(524287, 262144), (388111, 262144), (131071, 65536), (7933, 4096), (3061, 2048), (43, 32), (1663, 1024), (9343, 8192)]), (12971800261198251329358459921950181105270995635, 105819, 25931253197900526927598359228635273191363706880, 65536, 3, [], [(8191, 4096), (3967, 2048), (3061, 2048), (127, 64), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]), (2452840982585446158606992413788028938315485889249452688596455, 207459, 4903416244561169408185181520826834903622997842758074661601280, 131072, 3, [], [(131071, 65536), (63487, 32768), (16381, 8192), (5503, 4096), (3061, 2048), (127, 64), (191, 128), (1663, 1024), (9343, 8192)]), (399209737851567069433756950523363995955, 5825, 797740973131134492431097929820253716480, 4096, 2, [9343], [(3061, 2048), (127, 64), (31, 16), (43, 32), (191, 128), (1663, 1024), (9343, 8192)]), (1187946295360942584540303239339357127347811451675695892349365, 230209, 2374783572478837631824028213053357839417950487391195480719360, 131072, 3, [], [(131071, 65536), (48991, 32768), (8191, 4096), (7933, 4096), (5503, 4096), (127, 64), (191, 128), (1663, 1024), (9343, 8192)]), (301567159571121872019156974872898479303913579059193627499972355315, 211705, 602853058575187805864320506052873207683283238927179319953493852160, 131072, 3, [], [(131071, 65536), (195967, 131072), (63463, 32768), (8191, 4096), (5503, 4096), (127, 64), (191, 128), (1663, 1024), (9343, 8192)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [𝒢            , 𝒜               , or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact part0 C
  · exact part13 C
  · exact part14 C
  · exact part71 C
  · exact part78 C
  · exact part79 C

set_option maxHeartbeats 4000000 in
private theorem part81 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 13 8 1 [23, 137, 547, 191, 1663, 13, 9343, 73, 37, 19] [(11, 8), (191, 128), (1663, 1024), (9343, 8192)]
      2457276900655989962833920 1313802130442483650553585 → False := by
  refine chunk_sound C [(130418078357258108276300865901131655, 2913, 260529383778946601055224666825687040, 2048, 2, [9343], [(1531, 1024), (127, 64), (31, 16), (43, 32), (191, 128), (1663, 1024), (9343, 8192)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [𝒢            , 𝒜               , or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact part80 C

private theorem root_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 13 (2 ^ 𝓱        13) 1 (keepGe 13 x0) (mkOQ x0) (succProd x0) x0.prod → False :=
  part81 C

theorem excluded {m : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h3P : 3 ∉ P) (hbad : ∀ p ∈ P, isBad p = false)
    (hmust : ∀ y, isMust y = true → y ∈ P)
    (hmust_kill : ∀ (N Pi : ℕ) (X : List ℕ), Pi = X.prod → (∀ p ∈ P, p < N → p ∈ X) → mustKill N Pi = true → False)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * (∏ p ∈ P, (p + 1)) = 2 ^ (m + 1) * 3 ^ 7 * (∏ p ∈ P, p))
    (hodd : Odd m) (hm256 : 256 ≤ m)
    (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h11 : 11 ∈ P) (h191 : 191 ∈ P) (h1663 : 1663 ∈ P) (h9343 : 9343 ∈ P) : False := by
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (𝒦.mp                    h')
  obtain ⟨S1, _, S3, _, _, S6, S7, S8⟩ := facts hp (prime_dvd_prime_pow (z := 3) (e := 7) (by norm_num)) E
  have hdiv : 547 ∣ 1 + 3 ^ 7 := by decide
  have h547 := S7 547 (by norm_num) (by decide) (hn3 (by decide)) hdiv
  have h137 := S1 137 (by norm_num) (by decide) (hn3 (by decide)) 547 h547 (by decide)
  have h23 := S1 23 (by norm_num) (by decide) (hn3 (by decide)) 137 h137 (by decide)
  have closed := S8 547 (by norm_num) (by decide) (hn3 (by decide)) hdiv
  have hj := three_dvd_two_pow_add_one (𝔏.mp           hodd)
  have hled : ¬ 3 ^ 7 ∣ ∏ p ∈ P, (p + 1) := by
    intro h
    have hprod := Nat.mul_dvd_mul hj h
    have h8 : 3 ^ 7 * 3 ∣ (2 ^ m + 1) * (1 + 3 ^ 7) * (∏ p ∈ P, (p + 1)) := by
      convert Nat.dvd_mul_right_of_dvd hprod (1 + 3 ^ 7) using 1 <;> ring
    rw [E, show 2 ^ (m + 1) * 3 ^ 7 * (∏ p ∈ P, p) = 3 ^ 7 * (2 ^ (m + 1) * (∏ p ∈ P, p)) by ring] at h8
    have hh := 𝓿                           (by decide : 0 < 3 ^ 7) h8
    rcases 𝓂.dvd_mul.mp               hh with htwo | hsup
    · exact (by decide : ¬ 3 ∣ 2) (𝓂.dvd_of_dvd_pow               htwo)
    obtain ⟨p, hpP, hd⟩ := (Prime.dvd_finsetProd_iff 𝓂.prime               _).mp hsup
    exact h3P (((𝓀                          𝓂               (hp p hpP).1).mp hd).symm ▸ hpP)
  have C : Ctx P m := {
    hP := hp, hz := h3P, hbad := hbad, hmust := hmust, hmust_kill := hmust_kill, E := E,
    s1 := fun c hc hc2 hcz => S1 c hc hc2 (hn3 hcz),
    s3 := fun c hc hc2 hcz => S3 c hc hc2 (hn3 hcz),
    s6 := fun c hc hc2 hcz => S6 c hc hc2 (hn3 hcz),
    hc547 := closed, led := hled, hm := hm256
  }
  have h13 := C.s1 13 (by norm_num) (by decide) (by decide) 1663 h1663 (by decide)
  have h73 := C.s1 73 (by norm_num) (by decide) (by decide) 9343 h9343 (by decide)
  have h37 := C.s1 37 (by norm_num) (by decide) (by decide) 73 h73 (by decide)
  have h19 := C.s1 19 (by norm_num) (by decide) (by decide) 37 h37 (by decide)
  apply root_false C x0
  apply inv_root C _ (by decide +kernel) (by decide +kernel) _ (by decide) (by decide)
  · intro x hx
    simp only [x0, 𝒢            , 𝒜               , or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro p hpP hlt
    have hpr := (hp p hpP).1
    have hn2 := (hp p hpP).2
    interval_cases p <;> first | decide | exact absurd hpr (by decide) | exact False.elim (h3P hpP) | exact False.elim (hn2 rfl)

end OMA.E1052Branch1

open OMA.E1052Branch1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
  refine ⟨255, ?_⟩
  intro R hR ho hv hw he h_47 h_61 h_191 h_1663 h_extra
  let b := ∑ x ∈ R, (x + 1).factorization 2
  change Odd (b + 13) at ho
  change (2 ^ (b + 13) + 1) * (∏ x ∈ R, (x + 1)) = 2 ^ b * 10395 * (∏ x ∈ R, x) at he
  change b + 13 ≤ 255
  by_contra! hbig
  let D : Finset ℕ := {5, 7, 11, 23, 137, 547}
  let P := D ∪ R
  have dis : Disjoint D R := by
    refine 𝓮.mpr                    fun x hx h => (hR x h).2 ?_
    simp only [D, 𝒳                , 𝒦                   ] at hx ⊢
    tauto
  have hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := by
    intro p h
    rcases 𝓧.mp                h with hd | hr
    · simp only [D, 𝒳                , 𝒦                   ] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · exact ⟨(hR p hr).1, fun e => (hR p hr).2 (e.symm ▸ 𝔄                      2 _)⟩
  have h3P : 3 ∉ P := fun h => (𝓧.mp                h).elim (by decide) fun hr => (hR 3 hr).2 (by decide)
  have E : (2 ^ (b + 13) + 1) * (1 + 3 ^ 7) * (∏ p ∈ P, (p + 1)) = 2 ^ (b + 13 + 1) * 3 ^ 7 * (∏ p ∈ P, p) := by
    simp only [P, 𝓴                 dis]
    calc
      _ = ((2 ^ (b + 13) + 1) * (∏ p ∈ R, (p + 1))) * ((1 + 3 ^ 7) * ∏ p ∈ D, (p + 1)) := by ring
      _ = _ := by
        rw [he]
        simp only [show (∏ p ∈ D, (p + 1)) = 1045426176 from by dsimp [D]; decide +kernel,
          show (∏ p ∈ D, p) = 663584845 from by dsimp [D]; decide +kernel, pow_add]
        ring
  have hbad : ∀ p ∈ P, isBad p = false := by
    intro p hpP
    rcases 𝓧.mp                hpP with hpD | hpR
    · simp only [D, 𝒳                , 𝒦                   ] at hpD
      rcases hpD with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · have hne17 : p ≠ 17 := fun h => (hR p hpR).2 (by rw [h]; decide)
      have hne47 : p ≠ 47 := fun h => h_47 (h ▸ hpR)
      have hne61 : p ≠ 61 := fun h => h_61 (h ▸ hpR)
      unfold isBad
      rw [beq_false_iff.mpr hne17]
      rw [beq_false_iff.mpr hne47]
      rw [beq_false_iff.mpr hne61]
      rfl
  have hmust : ∀ y, isMust y = true → y ∈ P := by
    intro y hy
    unfold isMust at hy
    simp only [𝒴              ] at hy
    rcases hy with h0 | h1
    · rw [𝒱                     h0]; exact 𝒽                      _ h_191
    · rw [𝒱                     h1]; exact 𝒽                      _ h_1663
  have hmust_kill : ∀ (N Pi : ℕ) (X : List ℕ), Pi = X.prod → (∀ p ∈ P, p < N → p ∈ X) → mustKill N Pi = true → False := by
    intro N Pi X hPi hcl hm
    unfold mustKill at hm
    simp only [𝒴              , 𝒯               , 𝒷                , beq_false_iff, 𝒶         ] at hm
    rcases hm with h0 | h1
    · have hmem : 191 ∈ X := hcl 191 (𝒽                      _ h_191) h0.1
      exact h0.2 (𝓉                      (hPi ▸ 𝔃             hmem))
    · have hmem : 1663 ∈ X := hcl 1663 (𝒽                      _ h_1663) h1.1
      exact h1.2 (𝓉                      (hPi ▸ 𝔃             hmem))
  exact excluded hp h3P hbad hmust hmust_kill E ho (by omega)
    (𝓪                     _ (by decide)) (𝓪                     _ (by decide)) (𝓪                     _ (by decide))
    (𝒽                      _ h_191) (𝒽                      _ h_1663) (𝒽                      _ h_extra)
