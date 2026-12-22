import OMAReductions.R_oeis_a121571_R1_H2_R1
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Eval
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

-- Step oeis-a121571.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a121571.R1.H2.R1
-- adapted from proofs/oeis-a121571.R1.H2.lean by @psufka
-- Credit: @YevhenDiachenko0 for this wrapper. The mathematics is the merged proof file
-- proofs/oeis-a121571.R1.H2.lean of this repository (credit line there: none; author per the site: @psufka).
-- That file proves this hypothesis itself (as the second half of FourthQuotientCount.DAG.Audit.Two.both) and feeds it to the main theorem of the
-- reduction. Below are its lines 6915-8892, unchanged; the rest of that file is not needed here.

/-!

The infinite assertion reduces to three finite claims with explicit endpoints.
First, a consecutive interval of length 827^4 can be represented using primes
at most 823. For primes above 823 a chain of 225 Lucas certificates supplies
enough earlier fourth powers to double or overlap that interval. Above 2^65
an elementary dyadic bound for primes gives the same extension indefinitely.

Two disjoint finite checks reach down to the last proposed exception. In eight
residue classes there is a choice between cardinalities k and k+65, because
3^4-2^4=65 and the same exchange works after adding 5^4. Describing those
cases in the quotient by 240 gives four shorter windows. Outside the windows
the last finite check concerns only primes at most 827.

Original conjecture: https://oeis.org/A121571.
-/



/-!

The quotient of a prime fourth power by 240 is used as a subset-sum weight.
Two fixed-cardinality intervals and their complements start the calculation.
For each new prime and cardinality, the intervals from skipping and taking
the prime are merged where they overlap or meet. The two widest intervals
are retained. Lean checks each transition and verifies coverage for all 240
residues after adjoining subsets of the small primes 2, 3 and 5.
-/

namespace FourthQuotientCount
open Finset

def Reach (w : ℕ → ℕ) (P : Finset ℕ) (k q : ℕ) :=
  ∃ s ⊆ P, s.card = k ∧ ∑ i ∈ s, w i = q

theorem reach_step {w : ℕ → ℕ} {P : Finset ℕ} {p k q : ℕ} (fresh : p ∉ P) :
    Reach w (insert p P) (k+1) q ↔ Reach w P (k+1) q ∨ (w p ≤ q ∧ Reach w P k (q-w p)) := by
  constructor
  · rintro ⟨s,hs,hk,hw⟩
    by_cases hp : p ∈ s
    · right
      have wt := Finset.add_sum_erase s w hp
      constructor
      · omega
      · refine ⟨s.erase p, ?_, ?_, ?_⟩
        · intro i hi
          obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
          exact (Finset.mem_insert.mp (hs mem)).resolve_left ne
        · rw [Finset.card_erase_of_mem hp,hk]; omega
        · omega
    · left
      refine ⟨s, ?_, hk, hw⟩
      intro i hi
      rcases Finset.mem_insert.mp (hs hi) with eq | mem
      · exact (hp (eq ▸ hi)).elim
      · exact mem
  · rintro (⟨s,hs,hk,hw⟩ | ⟨le,s,hs,hk,hw⟩)
    · exact ⟨s, hs.trans (Finset.subset_insert _ _), hk, hw⟩
    · have no : p ∉ s := fun h => fresh (hs h)
      refine ⟨insert p s, Finset.insert_subset_insert p hs, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem no,hk]
      · rw [Finset.sum_insert no,hw]; omega

theorem empty_card {w : ℕ → ℕ} {P : Finset ℕ} {q : ℕ} : Reach w P 0 q ↔ q=0 := by
  constructor
  · rintro ⟨s,_,hk,hw⟩
    have hz : s=∅ := Finset.card_eq_zero.mp hk
    simpa [hz] using hw.symm
  · rintro rfl
    exact ⟨∅, by simp, by simp, by simp⟩

def fullMask (v lo hi : ℕ) : Bool := decide ((v >>> lo) % (1 <<< (hi+1-lo)) = (1 <<< (hi+1-lo))-1)

theorem fullMask_sound {v lo hi : ℕ} (check : fullMask v lo hi = true) :
    ∀ q, lo ≤ q → q ≤ hi → v.testBit q = true := by
  intro q h₁ h₂
  have m := of_decide_eq_true check
  simp only [Nat.one_shiftLeft] at m
  have bit := congrArg (fun x : ℕ => x.testBit (q-lo)) m
  have lt : q-lo < hi+1-lo := by omega
  have eq : lo+(q-lo)=q := by omega
  simpa [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,lt,eq] using bit

end FourthQuotientCount
namespace FourthQuotientCount.DAG
open Finset

structure Band where
  n : ℕ
  k : ℕ
  lo : ℕ
  hi : ℕ
  deriving DecidableEq, Repr

def empty : Band := ⟨0,0,1,0⟩

def Good (w : ℕ → ℕ) (b : Band) : Prop :=
  ∀ q, b.lo ≤ q → q ≤ b.hi → Reach w (range b.n) b.k q

theorem empty_good (w : ℕ → ℕ) : Good w empty := by
  intro q lhs rhs
  change 1 ≤ q at lhs
  change q ≤ 0 at rhs
  omega

def flip (w : ℕ → ℕ) (b : Band) : Band :=
  let total := ∑ i ∈ range b.n, w i
  if b.lo ≤ b.hi ∧ b.hi ≤ total then ⟨b.n,b.n-b.k,total-b.hi,total-b.lo⟩ else empty

theorem flip_good {w : ℕ → ℕ} {b : Band} (h : Good w b) : Good w (flip w b) := by
  dsimp only [flip]
  split
  · rename_i ok
    intro q hq htop
    let total := ∑ i ∈ range b.n, w i
    change total-b.hi ≤ q at hq
    change q ≤ total-b.lo at htop
    change b.lo ≤ b.hi ∧ b.hi ≤ total at ok
    obtain ⟨s,sub,card,wt⟩ := h (total-q) (by omega) (by omega)
    have hs := Finset.sum_sdiff (f := w) sub
    change (∑ i ∈ range b.n \ s, w i) + (∑ i ∈ s, w i) = total at hs
    refine ⟨range b.n \ s, Finset.sdiff_subset, ?_, ?_⟩
    · rw [Finset.card_sdiff_of_subset sub,Finset.card_range,card]
    · omega
  · exact empty_good w

theorem on_larger_prefix {w : ℕ → ℕ} {i j k q : ℕ} (smaller : i ≤ j)
    (h : Reach w (range i) k q) : Reach w (range j) k q := by
  obtain ⟨s,sub,card,sum⟩ := h
  exact ⟨s,sub.trans (Finset.range_mono smaller),card,sum⟩

end FourthQuotientCount.DAG

namespace FourthQuotientCount.DAG
open Finset

private def extras : List (ℕ × Finset ℕ) :=
  [(0,∅),(16,{2}),(81,{3}),(97,{2,3}),(625,{5}),(641,{2,5}),(706,{3,5}),(722,{2,3,5})]

def allowed (e : ℕ) := e ∈ extras.map Prod.fst

instance (e : ℕ) : Decidable (allowed e) := inferInstanceAs (Decidable (e ∈ extras.map Prod.fst))

def Supported (C m : ℕ) := ∃ s ⊆ C.primesLE, m = ∑ p ∈ s, p^4

theorem add_early {C k q e : ℕ} {S : Finset ℕ}
    (pr : ∀ p ∈ S, p.Prime ∧ 7 ≤ p ∧ p ≤ C) (wt : (∑ p ∈ S,p^4) = 240*q+k)
    (choice : allowed e) (smallEnough : 5 ≤ C) : Supported C (240*q+k+e) := by
  obtain ⟨⟨x,T⟩,member,eq⟩ := List.mem_map.mp choice
  change x=e at eq
  subst x
  have allok : extras.all (fun z => decide (z.2 ⊆ ({2,3,5} : Finset ℕ) ∧ (∑ p ∈ z.2,p^4) = z.1)) = true := by decide
  obtain ⟨sub,sm⟩ := of_decide_eq_true (List.all_eq_true.mp allok (e,T) member)
  have smallPr : ({2,3,5} : Finset ℕ) ⊆ (5 : ℕ).primesLE := by decide
  have dis : Disjoint S T := Finset.disjoint_left.mpr fun p hp ht => by
    have lower := (pr p hp).2.1
    have upper := Nat.le_of_mem_primesLE (smallPr (sub ht))
    omega
  refine ⟨S ∪ T, Finset.union_subset ?_ (sub.trans (smallPr.trans (Nat.primesLE_mono smallEnough))), ?_⟩
  · exact fun p hp => Nat.mem_primesLE.mpr ⟨(pr p hp).2.2,(pr p hp).1⟩
  · rw [Finset.sum_union dis,wt,sm]

theorem indexed_sum {primes w : ℕ → ℕ} {N C n k q e : ℕ} (hn : n ≤ N)
    (pr : ∀ i < N, (primes i).Prime ∧ 7 ≤ primes i ∧ primes i ≤ C ∧ (primes i)^4 = 240*w i+1)
    (inj : ∀ i < N, ∀ j < N, primes i = primes j → i = j)
    (h : Reach w (range n) k q) (choice : allowed e) (smallEnough : 5 ≤ C) : Supported C (240*q+k+e) := by
  obtain ⟨s,hs,card,sum⟩ := h
  have lim (i : ℕ) (hi : i ∈ s) : i < N := (Finset.mem_range.mp (hs hi)).trans_le hn
  apply add_early (S := s.image primes) _ _ choice smallEnough
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨(pr i (lim i hi)).1,(pr i (lim i hi)).2.1,(pr i (lim i hi)).2.2.1⟩
  · rw [Finset.sum_image (fun i hi j hj eq => inj i (lim i hi) j (lim j hj) eq)]
    calc
      _ = ∑ i ∈ s, (240*w i+1) := Finset.sum_congr rfl (fun i hi => (pr i (lim i hi)).2.2.2)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum,sum]; simp [card]

abbrev Segment := ℕ × ℕ

def intervalCheck : List Segment → ℕ → ℕ → Bool
  | [], lo, hi => decide (hi < lo)
  | (a,b)::tail, lo, hi => decide (hi<lo) || (decide (a≤lo) && intervalCheck tail (max lo (b+1)) hi)

theorem intervalCheck_sound {F : ℕ → Prop} {segments : List Segment}
    (ok : ∀ I ∈ segments, ∀ q, I.1 ≤ q → q ≤ I.2 → F q) {lo hi : ℕ}
    (check : intervalCheck segments lo hi = true) : ∀ q, lo ≤ q → q ≤ hi → F q := by
  intro q left right
  induction segments generalizing lo with
  | nil => simp [intervalCheck] at check; omega
  | cons s tail ih =>
    obtain ⟨a,b⟩ := s
    have good : ¬ hi < lo := by omega
    simp only [intervalCheck,decide_eq_false good,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at check
    by_cases inside : q ≤ b
    · exact ok (a,b) List.mem_cons_self q (check.1.trans left) inside
    · apply ih (fun I hI => ok I (List.mem_cons_of_mem _ hI)) check.2
      omega

end FourthQuotientCount.DAG

namespace FourthQuotientCount.DAG.Audit.Data
open Finset

def primes : Array ℕ := #[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823]
def atPrime (i : ℕ) := primes[i]?.getD 0
def weight (i : ℕ) := (atPrime i)^4/240

end FourthQuotientCount.DAG.Audit.Data

namespace FourthQuotientCount.DAG.Audit.Broad
open Finset Data
abbrev Ranges := List (ℕ × ℕ)
abbrev Row := List Ranges

def Valid (w : ℕ → ℕ) (n k : ℕ) (I : ℕ × ℕ) : Prop :=
  Good w ⟨n,k,I.1,I.2⟩

def RowGood (w : ℕ → ℕ) (n : ℕ) (row : Row) : Prop :=
  ∀ k, ∀ I ∈ row[k]?.getD [], Valid w n k I

def insertRange (out : Ranges) (I : ℕ × ℕ) : Ranges :=
  match out with
  | [] => [I]
  | J :: tail =>
    if I.1 ≤ I.2 ∧ J.1 ≤ J.2 ∧ I.1 ≤ J.2+1 ∧ J.1 ≤ I.2+1 then
      (min I.1 J.1,max I.2 J.2) :: tail
    else I :: J :: tail

theorem insertRange_good {w : ℕ → ℕ} {n k : ℕ} {out : Ranges} {I : ℕ × ℕ}
    (old : ∀ J ∈ out, Valid w n k J) (newRange : Valid w n k I) :
    ∀ J ∈ insertRange out I, Valid w n k J := by
  cases out with
  | nil => simpa [insertRange] using newRange
  | cons J tail =>
    simp only [insertRange]
    split
    · rename_i touch
      intro b hb
      rcases List.mem_cons.mp hb with rfl | h
      · have head := old J List.mem_cons_self
        intro q h₁ h₂
        change min I.1 J.1 ≤ q at h₁
        change q ≤ max I.2 J.2 at h₂
        by_cases hi : I.1 ≤ q ∧ q ≤ I.2
        · exact newRange q hi.1 hi.2
        · exact head q (by change J.1 ≤ q; omega) (by change q ≤ J.2; omega)
      · exact old b (List.mem_cons_of_mem _ h)
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | h
      · exact newRange
      · exact old b h

def orderedInsert (first : Segment → Segment → Bool) (v : Segment) : Ranges → Ranges
  | [] => [v]
  | x :: xs => if first v x then v :: x :: xs else x :: orderedInsert first v xs

def ordered (first : Segment → Segment → Bool) (xs : Ranges) : Ranges :=
  xs.foldr (orderedInsert first) []

theorem mem_orderedInsert (f : Segment → Segment → Bool) (v I : Segment) (xs : Ranges) :
    I ∈ orderedInsert f v xs ↔ I = v ∨ I ∈ xs := by
  induction xs with
  | nil => simp [orderedInsert]
  | cons x xs ih =>
    by_cases h : f v x <;> simp [orderedInsert,h,ih,or_left_comm]

theorem mem_ordered (f : Segment → Segment → Bool) (I : Segment) (xs : Ranges) :
    I ∈ ordered f xs ↔ I ∈ xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simpa only [ordered,List.foldr_cons,mem_orderedInsert,List.mem_cons] using
      (or_congr_right (a := I=x) ih)

def selectRanges (inbox : Ranges) : Ranges :=
  let sorted := ordered (fun a b => a.1 ≤ b.1) inbox
  let united := sorted.foldl insertRange []
  (ordered (fun a b => b.2-b.1 ≤ a.2-a.1) united).take 2

theorem selectRanges_good {w : ℕ → ℕ} {n k : ℕ} {inbox : Ranges}
    (old : ∀ I ∈ inbox, Valid w n k I) :
    ∀ I ∈ selectRanges inbox, Valid w n k I := by
  have fold (items acc : Ranges) (ha : ∀ I ∈ acc, Valid w n k I)
      (hi : ∀ I ∈ items, Valid w n k I) :
      ∀ I ∈ items.foldl insertRange acc, Valid w n k I := by
    induction items generalizing acc with
    | nil => exact ha
    | cons I rest ih =>
      exact ih _ (insertRange_good ha (hi _ List.mem_cons_self))
        (fun J h => hi J (List.mem_cons_of_mem _ h))
  intro I hI
  apply fold (ordered (fun a b => a.1 ≤ b.1) inbox) [] (by simp)
    (fun J h => old J ((mem_ordered _ _ _).mp h)) I
  exact (mem_ordered _ _ _).mp (List.mem_of_mem_take hI)

def beginnings (w : ℕ → ℕ) : List Band :=
  let a : Band := ⟨51,11,1796974,8465346⟩
  let b : Band := ⟨72,8,15976560,220000000⟩
  [a,flip w a,b,flip w b]

def added (starts : List Band) (n k : ℕ) : Ranges :=
  (starts.filter (fun b => b.n=n ∧ b.k=k)).map (fun b => (b.lo,b.hi))

def stepCell (w : ℕ → ℕ) (starts : List Band) (n k : ℕ) (old : Row) : Ranges :=
  let kept := old[k]?.getD []
  let took := if k=0 then [] else
    (old[k-1]?.getD []).map (fun I => (I.1+w n,I.2+w n))
  selectRanges (kept ++ took ++ added starts (n+1) k)

def advanceRow (w : ℕ → ℕ) (starts : List Band) (n : ℕ) (old : Row) : Row :=
  (List.range (n+2)).map (fun k => stepCell w starts n k old)

theorem advanceRow_good {w : ℕ → ℕ} {starts : List Band} {n : ℕ} {old : Row}
    (fresh : ∀ b ∈ starts, Good w b) (sound : RowGood w n old) :
    RowGood w (n+1) (advanceRow w starts n old) := by
  intro k I hi
  by_cases hk : k < n+2
  · have eq : (advanceRow w starts n old)[k]?.getD [] = stepCell w starts n k old := by
      simp [advanceRow,hk]
    rw [eq] at hi
    apply selectRanges_good (inbox := _) _ I hi
    intro J hJ
    simp only [List.mem_append] at hJ
    rcases hJ with (keep | take) | start
    · intro q h₁ h₂
      exact on_larger_prefix (Nat.le_succ n) (sound k J keep q h₁ h₂)
    · by_cases zero : k=0
      · simp [zero] at take
      · simp only [if_neg zero,List.mem_map] at take
        obtain ⟨a,ha,rfl⟩ := take
        intro q h₁ h₂
        change a.1+w n ≤ q at h₁
        change q ≤ a.2+w n at h₂
        change Reach w (range (n+1)) k q
        have eqk : k = (k-1)+1 := by omega
        rw [Finset.range_add_one,eqk,reach_step (by simp)]
        exact Or.inr ⟨by omega,sound (k-1) a ha (q-w n) (by change a.1 ≤ q-w n; omega)
          (by change q-w n ≤ a.2; omega)⟩
    · simp only [added,List.mem_map,List.mem_filter,decide_eq_true_eq] at start
      obtain ⟨b,⟨hb,hn,hk'⟩,rfl⟩ := start
      rw [←hn,←hk']
      exact fresh b hb
  · have no : (advanceRow w starts n old)[k]? = none :=
      List.getElem?_eq_none (by simpa [advanceRow] using Nat.le_of_not_gt hk)
    simp [no] at hi

end FourthQuotientCount.DAG.Audit.Broad

namespace FourthQuotientCount.DAG.Audit.Broad
open Finset Data

private def A : Band := ⟨51,11,1796974,8465346⟩
private def B : Band := ⟨72,8,15976560,220000000⟩
private def A' : Band := ⟨51,40,148193973,154862345⟩
private def B' : Band := ⟨72,64,887161744,1091185184⟩
private def starts : List Band := [A,A',B,B']

def Initial : Prop := Good weight ⟨51,11,1796974,8465346⟩ ∧
  Good weight ⟨72,8,15976560,220000000⟩

private theorem seedsGood (h : Initial) : ∀ I ∈ starts, Good weight I := by
  intro I hi
  simp only [starts,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact h.1
  · have eq : A' = flip weight A := by decide +kernel
    exact eq.symm ▸ flip_good h.1
  · exact h.2
  · have eq : B' = flip weight B := by decide +kernel
    exact eq.symm ▸ flip_good h.2

private theorem checkedAdvance {n : ℕ} {old row : Row} (oldOK : Initial → RowGood weight n old)
    (eq : row = advanceRow weight starts n old) (h : Initial) : RowGood weight (n+1) row :=
  eq.symm ▸ advanceRow_good (seedsGood h) (oldOK h)

private def r50 : Row := []
private def h50 (_ : Initial) : RowGood weight 50 r50 := by
  intro k I me
  simp [r50] at me

private def r51 : Row := eval% (advanceRow weight starts 50 r50)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h51 : Initial → RowGood weight 51 r51 := checkedAdvance h50 (by decide +kernel)
private def r52 : Row := eval% (advanceRow weight starts 51 r51)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h52 : Initial → RowGood weight 52 r52 := checkedAdvance h51 (by decide +kernel)
private def r53 : Row := eval% (advanceRow weight starts 52 r52)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h53 : Initial → RowGood weight 53 r53 := checkedAdvance h52 (by decide +kernel)
private def r54 : Row := eval% (advanceRow weight starts 53 r53)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h54 : Initial → RowGood weight 54 r54 := checkedAdvance h53 (by decide +kernel)
private def r55 : Row := eval% (advanceRow weight starts 54 r54)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h55 : Initial → RowGood weight 55 r55 := checkedAdvance h54 (by decide +kernel)
private def r56 : Row := eval% (advanceRow weight starts 55 r55)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h56 : Initial → RowGood weight 56 r56 := checkedAdvance h55 (by decide +kernel)
private def r57 : Row := eval% (advanceRow weight starts 56 r56)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h57 : Initial → RowGood weight 57 r57 := checkedAdvance h56 (by decide +kernel)
private def r58 : Row := eval% (advanceRow weight starts 57 r57)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h58 : Initial → RowGood weight 58 r58 := checkedAdvance h57 (by decide +kernel)
private def r59 : Row := eval% (advanceRow weight starts 58 r58)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h59 : Initial → RowGood weight 59 r59 := checkedAdvance h58 (by decide +kernel)
private def r60 : Row := eval% (advanceRow weight starts 59 r59)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h60 : Initial → RowGood weight 60 r60 := checkedAdvance h59 (by decide +kernel)
private def r61 : Row := eval% (advanceRow weight starts 60 r60)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h61 : Initial → RowGood weight 61 r61 := checkedAdvance h60 (by decide +kernel)
private def r62 : Row := eval% (advanceRow weight starts 61 r61)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h62 : Initial → RowGood weight 62 r62 := checkedAdvance h61 (by decide +kernel)
private def r63 : Row := eval% (advanceRow weight starts 62 r62)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h63 : Initial → RowGood weight 63 r63 := checkedAdvance h62 (by decide +kernel)
private def r64 : Row := eval% (advanceRow weight starts 63 r63)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h64 : Initial → RowGood weight 64 r64 := checkedAdvance h63 (by decide +kernel)
private def r65 : Row := eval% (advanceRow weight starts 64 r64)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h65 : Initial → RowGood weight 65 r65 := checkedAdvance h64 (by decide +kernel)
private def r66 : Row := eval% (advanceRow weight starts 65 r65)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h66 : Initial → RowGood weight 66 r66 := checkedAdvance h65 (by decide +kernel)
private def r67 : Row := eval% (advanceRow weight starts 66 r66)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h67 : Initial → RowGood weight 67 r67 := checkedAdvance h66 (by decide +kernel)
private def r68 : Row := eval% (advanceRow weight starts 67 r67)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h68 : Initial → RowGood weight 68 r68 := checkedAdvance h67 (by decide +kernel)
private def r69 : Row := eval% (advanceRow weight starts 68 r68)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h69 : Initial → RowGood weight 69 r69 := checkedAdvance h68 (by decide +kernel)
private def r70 : Row := eval% (advanceRow weight starts 69 r69)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h70 : Initial → RowGood weight 70 r70 := checkedAdvance h69 (by decide +kernel)
private def r71 : Row := eval% (advanceRow weight starts 70 r70)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h71 : Initial → RowGood weight 71 r71 := checkedAdvance h70 (by decide +kernel)
private def r72 : Row := eval% (advanceRow weight starts 71 r71)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h72 : Initial → RowGood weight 72 r72 := checkedAdvance h71 (by decide +kernel)
private def r73 : Row := eval% (advanceRow weight starts 72 r72)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h73 : Initial → RowGood weight 73 r73 := checkedAdvance h72 (by decide +kernel)
private def r74 : Row := eval% (advanceRow weight starts 73 r73)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h74 : Initial → RowGood weight 74 r74 := checkedAdvance h73 (by decide +kernel)
private def r75 : Row := eval% (advanceRow weight starts 74 r74)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h75 : Initial → RowGood weight 75 r75 := checkedAdvance h74 (by decide +kernel)
private def r76 : Row := eval% (advanceRow weight starts 75 r75)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h76 : Initial → RowGood weight 76 r76 := checkedAdvance h75 (by decide +kernel)
private def r77 : Row := eval% (advanceRow weight starts 76 r76)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h77 : Initial → RowGood weight 77 r77 := checkedAdvance h76 (by decide +kernel)
private def r78 : Row := eval% (advanceRow weight starts 77 r77)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h78 : Initial → RowGood weight 78 r78 := checkedAdvance h77 (by decide +kernel)
private def r79 : Row := eval% (advanceRow weight starts 78 r78)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h79 : Initial → RowGood weight 79 r79 := checkedAdvance h78 (by decide +kernel)
private def r80 : Row := eval% (advanceRow weight starts 79 r79)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h80 : Initial → RowGood weight 80 r80 := checkedAdvance h79 (by decide +kernel)
private def r81 : Row := eval% (advanceRow weight starts 80 r80)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h81 : Initial → RowGood weight 81 r81 := checkedAdvance h80 (by decide +kernel)
private def r82 : Row := eval% (advanceRow weight starts 81 r81)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h82 : Initial → RowGood weight 82 r82 := checkedAdvance h81 (by decide +kernel)
private def r83 : Row := eval% (advanceRow weight starts 82 r82)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h83 : Initial → RowGood weight 83 r83 := checkedAdvance h82 (by decide +kernel)
private def r84 : Row := eval% (advanceRow weight starts 83 r83)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h84 : Initial → RowGood weight 84 r84 := checkedAdvance h83 (by decide +kernel)
private def r85 : Row := eval% (advanceRow weight starts 84 r84)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h85 : Initial → RowGood weight 85 r85 := checkedAdvance h84 (by decide +kernel)
private def r86 : Row := eval% (advanceRow weight starts 85 r85)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h86 : Initial → RowGood weight 86 r86 := checkedAdvance h85 (by decide +kernel)
private def r87 : Row := eval% (advanceRow weight starts 86 r86)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h87 : Initial → RowGood weight 87 r87 := checkedAdvance h86 (by decide +kernel)
private def r88 : Row := eval% (advanceRow weight starts 87 r87)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h88 : Initial → RowGood weight 88 r88 := checkedAdvance h87 (by decide +kernel)
private def r89 : Row := eval% (advanceRow weight starts 88 r88)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h89 : Initial → RowGood weight 89 r89 := checkedAdvance h88 (by decide +kernel)
private def r90 : Row := eval% (advanceRow weight starts 89 r89)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h90 : Initial → RowGood weight 90 r90 := checkedAdvance h89 (by decide +kernel)
private def r91 : Row := eval% (advanceRow weight starts 90 r90)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h91 : Initial → RowGood weight 91 r91 := checkedAdvance h90 (by decide +kernel)
private def r92 : Row := eval% (advanceRow weight starts 91 r91)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h92 : Initial → RowGood weight 92 r92 := checkedAdvance h91 (by decide +kernel)
private def r93 : Row := eval% (advanceRow weight starts 92 r92)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h93 : Initial → RowGood weight 93 r93 := checkedAdvance h92 (by decide +kernel)
private def r94 : Row := eval% (advanceRow weight starts 93 r93)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h94 : Initial → RowGood weight 94 r94 := checkedAdvance h93 (by decide +kernel)
private def r95 : Row := eval% (advanceRow weight starts 94 r94)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h95 : Initial → RowGood weight 95 r95 := checkedAdvance h94 (by decide +kernel)
private def r96 : Row := eval% (advanceRow weight starts 95 r95)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h96 : Initial → RowGood weight 96 r96 := checkedAdvance h95 (by decide +kernel)
private def r97 : Row := eval% (advanceRow weight starts 96 r96)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h97 : Initial → RowGood weight 97 r97 := checkedAdvance h96 (by decide +kernel)
private def r98 : Row := eval% (advanceRow weight starts 97 r97)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h98 : Initial → RowGood weight 98 r98 := checkedAdvance h97 (by decide +kernel)
private def r99 : Row := eval% (advanceRow weight starts 98 r98)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h99 : Initial → RowGood weight 99 r99 := checkedAdvance h98 (by decide +kernel)
private def r100 : Row := eval% (advanceRow weight starts 99 r99)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h100 : Initial → RowGood weight 100 r100 := checkedAdvance h99 (by decide +kernel)
private def r101 : Row := eval% (advanceRow weight starts 100 r100)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h101 : Initial → RowGood weight 101 r101 := checkedAdvance h100 (by decide +kernel)
private def r102 : Row := eval% (advanceRow weight starts 101 r101)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h102 : Initial → RowGood weight 102 r102 := checkedAdvance h101 (by decide +kernel)
private def r103 : Row := eval% (advanceRow weight starts 102 r102)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h103 : Initial → RowGood weight 103 r103 := checkedAdvance h102 (by decide +kernel)
private def r104 : Row := eval% (advanceRow weight starts 103 r103)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h104 : Initial → RowGood weight 104 r104 := checkedAdvance h103 (by decide +kernel)
private def r105 : Row := eval% (advanceRow weight starts 104 r104)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h105 : Initial → RowGood weight 105 r105 := checkedAdvance h104 (by decide +kernel)
private def r106 : Row := eval% (advanceRow weight starts 105 r105)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h106 : Initial → RowGood weight 106 r106 := checkedAdvance h105 (by decide +kernel)
private def r107 : Row := eval% (advanceRow weight starts 106 r106)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h107 : Initial → RowGood weight 107 r107 := checkedAdvance h106 (by decide +kernel)
private def r108 : Row := eval% (advanceRow weight starts 107 r107)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h108 : Initial → RowGood weight 108 r108 := checkedAdvance h107 (by decide +kernel)
private def r109 : Row := eval% (advanceRow weight starts 108 r108)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h109 : Initial → RowGood weight 109 r109 := checkedAdvance h108 (by decide +kernel)
private def r110 : Row := eval% (advanceRow weight starts 109 r109)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h110 : Initial → RowGood weight 110 r110 := checkedAdvance h109 (by decide +kernel)
private def r111 : Row := eval% (advanceRow weight starts 110 r110)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h111 : Initial → RowGood weight 111 r111 := checkedAdvance h110 (by decide +kernel)
private def r112 : Row := eval% (advanceRow weight starts 111 r111)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h112 : Initial → RowGood weight 112 r112 := checkedAdvance h111 (by decide +kernel)
private def r113 : Row := eval% (advanceRow weight starts 112 r112)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h113 : Initial → RowGood weight 113 r113 := checkedAdvance h112 (by decide +kernel)
private def r114 : Row := eval% (advanceRow weight starts 113 r113)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h114 : Initial → RowGood weight 114 r114 := checkedAdvance h113 (by decide +kernel)
private def r115 : Row := eval% (advanceRow weight starts 114 r114)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h115 : Initial → RowGood weight 115 r115 := checkedAdvance h114 (by decide +kernel)
private def r116 : Row := eval% (advanceRow weight starts 115 r115)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h116 : Initial → RowGood weight 116 r116 := checkedAdvance h115 (by decide +kernel)
private def r117 : Row := eval% (advanceRow weight starts 116 r116)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h117 : Initial → RowGood weight 117 r117 := checkedAdvance h116 (by decide +kernel)
private def r118 : Row := eval% (advanceRow weight starts 117 r117)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h118 : Initial → RowGood weight 118 r118 := checkedAdvance h117 (by decide +kernel)
private def r119 : Row := eval% (advanceRow weight starts 118 r118)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h119 : Initial → RowGood weight 119 r119 := checkedAdvance h118 (by decide +kernel)
private def r120 : Row := eval% (advanceRow weight starts 119 r119)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h120 : Initial → RowGood weight 120 r120 := checkedAdvance h119 (by decide +kernel)
private def r121 : Row := eval% (advanceRow weight starts 120 r120)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h121 : Initial → RowGood weight 121 r121 := checkedAdvance h120 (by decide +kernel)
private def r122 : Row := eval% (advanceRow weight starts 121 r121)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h122 : Initial → RowGood weight 122 r122 := checkedAdvance h121 (by decide +kernel)
private def r123 : Row := eval% (advanceRow weight starts 122 r122)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h123 : Initial → RowGood weight 123 r123 := checkedAdvance h122 (by decide +kernel)
private def r124 : Row := eval% (advanceRow weight starts 123 r123)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h124 : Initial → RowGood weight 124 r124 := checkedAdvance h123 (by decide +kernel)
private def r125 : Row := eval% (advanceRow weight starts 124 r124)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h125 : Initial → RowGood weight 125 r125 := checkedAdvance h124 (by decide +kernel)
private def r126 : Row := eval% (advanceRow weight starts 125 r125)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h126 : Initial → RowGood weight 126 r126 := checkedAdvance h125 (by decide +kernel)
private def r127 : Row := eval% (advanceRow weight starts 126 r126)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h127 : Initial → RowGood weight 127 r127 := checkedAdvance h126 (by decide +kernel)
private def r128 : Row := eval% (advanceRow weight starts 127 r127)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h128 : Initial → RowGood weight 128 r128 := checkedAdvance h127 (by decide +kernel)
private def r129 : Row := eval% (advanceRow weight starts 128 r128)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h129 : Initial → RowGood weight 129 r129 := checkedAdvance h128 (by decide +kernel)
private def r130 : Row := eval% (advanceRow weight starts 129 r129)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h130 : Initial → RowGood weight 130 r130 := checkedAdvance h129 (by decide +kernel)
private def r131 : Row := eval% (advanceRow weight starts 130 r130)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h131 : Initial → RowGood weight 131 r131 := checkedAdvance h130 (by decide +kernel)
private def r132 : Row := eval% (advanceRow weight starts 131 r131)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h132 : Initial → RowGood weight 132 r132 := checkedAdvance h131 (by decide +kernel)
private def r133 : Row := eval% (advanceRow weight starts 132 r132)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h133 : Initial → RowGood weight 133 r133 := checkedAdvance h132 (by decide +kernel)
private def r134 : Row := eval% (advanceRow weight starts 133 r133)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h134 : Initial → RowGood weight 134 r134 := checkedAdvance h133 (by decide +kernel)
private def r135 : Row := eval% (advanceRow weight starts 134 r134)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h135 : Initial → RowGood weight 135 r135 := checkedAdvance h134 (by decide +kernel)
private def r136 : Row := eval% (advanceRow weight starts 135 r135)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h136 : Initial → RowGood weight 136 r136 := checkedAdvance h135 (by decide +kernel)
private def r137 : Row := eval% (advanceRow weight starts 136 r136)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h137 : Initial → RowGood weight 137 r137 := checkedAdvance h136 (by decide +kernel)
private def r138 : Row := eval% (advanceRow weight starts 137 r137)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h138 : Initial → RowGood weight 138 r138 := checkedAdvance h137 (by decide +kernel)
private def r139 : Row := eval% (advanceRow weight starts 138 r138)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h139 : Initial → RowGood weight 139 r139 := checkedAdvance h138 (by decide +kernel)
private def r140 : Row := eval% (advanceRow weight starts 139 r139)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private def h140 : Initial → RowGood weight 140 r140 := checkedAdvance h139 (by decide +kernel)
def finalRow := r140
theorem finalRow_good (h : Initial) : RowGood weight 140 finalRow := h140 h
end FourthQuotientCount.DAG.Audit.Broad

namespace FourthQuotientCount.DAG.Audit.CompactRoutes
open Finset Broad Data

def translated (memo : ℕ → Band) (pair : ℕ × ℕ) : Segment :=
  let b := memo pair.1
  let z := (b.k+pair.2)/240
  (b.lo+z,b.hi+z)

def pairOK (memo : ℕ → Band) (N r : ℕ) (pair : ℕ × ℕ) : Bool :=
  let b := memo pair.1
  decide (b.n ≤ N ∧ allowed pair.2 ∧ (b.k+pair.2)%240 = r)

def checkResidue (memo : ℕ → Band) (N U r start : ℕ) (pairs : List (ℕ × ℕ)) :=
  pairs.all (pairOK memo N r) &&
    intervalCheck (pairs.map (translated memo)) ((start+239-r)/240) ((U-r)/240)

theorem from_residue {w primes : ℕ → ℕ} {memo : ℕ → Band} {N C r start U : ℕ}
    (sound : ∀ i, Good w (memo i)) (smallEnough : 5 ≤ C)
    (pr : ∀ i < N, (primes i).Prime ∧ 7 ≤ primes i ∧ primes i ≤ C ∧ (primes i)^4 = 240*w i+1)
    (inj : ∀ i < N, ∀ j < N, primes i = primes j → i = j)
    (pairs : List (ℕ × ℕ)) (check : checkResidue memo N U r start pairs = true)
    (m : ℕ) (residue : m%240=r) (lo : start ≤ m) (hi : m ≤ U) : Supported C m := by
  simp only [checkResidue,Bool.and_eq_true] at check
  have all : ∀ I ∈ pairs.map (translated memo), ∀ x, I.1 ≤ x → x ≤ I.2 → Supported C (240*x+r) := by
    intro I hI x hx ht
    obtain ⟨⟨j,e⟩,member,rfl⟩ := List.mem_map.mp hI
    let b := memo j
    have valid := List.all_eq_true.mp check.1 (j,e) member
    change decide (b.n ≤ N ∧ allowed e ∧ (b.k+e)%240=r) = true at valid
    obtain ⟨hn,he,modulus⟩ := of_decide_eq_true valid
    let z := (b.k+e)/240
    change b.lo+z ≤ x at hx
    change x ≤ b.hi+z at ht
    have rep := (sound j) (x-z) (by change b.lo ≤ x-z; omega) (by change x-z ≤ b.hi; omega)
    have result := indexed_sum hn pr inj rep he smallEnough
    have eq : 240*x+r = 240*(x-z)+b.k+e := by dsimp [z] at *; omega
    rw [eq]
    exact result
  have covered := intervalCheck_sound all check.2 (m/240) (by omega) (by omega)
  have eq : 240*(m/240)+r=m := by omega
  rwa [eq] at covered




private def storePair (p : ℕ × ℕ) := (p.1+1) ||| ((p.2+1) <<< 40)

private def storeSlot (xs : Ranges) : ℕ :=
  ((xs[0]?.map storePair).getD 0) ||| (((xs[1]?.map storePair).getD 0) <<< 80)

private def finalPage : ℕ := eval% (finalRow.foldr (fun s acc => storeSlot s ||| (acc <<< 160)) 0)

private def readPair (z : ℕ) : Ranges :=
  if z=0 then [] else [((z &&& 1099511627775)-1,(z >>> 40)-1)]

private def readRanges (k : ℕ) : Ranges :=
  let z := finalPage >>> (160*k)
  readPair (z &&& 1208925819614629174706175) ++
    readPair ((z >>> 80) &&& 1208925819614629174706175)

private def materialized : Row := (List.range 141).map readRanges
set_option maxRecDepth 6000 in
private def final_checked : materialized = finalRow := by decide +kernel

def getBand (i : ℕ) : Band :=
  if 140 < i/2 then empty else
  match (readRanges (i/2))[i%2]? with
  | none => empty
  | some p => ⟨140,i/2,p.1,p.2⟩

theorem all_good (h : Initial) (i : ℕ) : Good weight (getBand i) := by
  have covered : RowGood weight 140 materialized := final_checked.symm ▸ finalRow_good h
  unfold getBand
  split
  · exact empty_good _
  · rename_i valid
    split
    · exact empty_good _
    · rename_i p found
      apply covered (i/2) p
      have n : i/2 < 141 := by omega
      simpa [materialized,n] using List.mem_of_getElem? found

def qMin (k : ℕ) : ℕ := match k with | 5 | 6 => 1417710522 | _ => 1417710521
def qMax (k : ℕ) : ℕ := match k with
  | 5 => 1528486176 | 6 => 1659379393 | 7 => 1803159181 | _ => 1949626369

def threshold : ℕ := 467910329514
def endpoint : ℕ := 935669206554
def B : ℕ := 340250525752


def pairInfo (r : ℕ) : ℕ × ℕ :=
  if 86 ≤ r ∧ r ≤ 89 then (r-81,81)
  else if 231 ≤ r ∧ r ≤ 234 then (r-226,706) else (0,0)

private def startAt (r : ℕ) : ℕ :=
  let p := pairInfo r
  if p.1 = 0 then B+1 else min threshold (240*(qMax p.1+1)+p.1+p.2)

private def labels : ℕ := 0xd70000c70000b70000a74a60970004960004860004760004660004560004460004360004260004160004060003f60003e60003d60003c60003b60003a60003960003860003760003660004550004450004350004250004150004050003f50003e50003d50003c50003b50003a50003950003850003750003650003550003450003350003250003150003050002f50002e50002d50002c50002b50001a60001960001860001760001660001560002450002350002250002150002050001f50001e50001d50001c50001b50001a50001950001850001750001650004540004440004340004240004140004040003f40003e40003d40003c40003b40003a40003940003840003740003640004530004430004330004230004130004030003f30003e30003d30003c30003b30003a30003930003830003730003630003530003430003330003230003130003030002f30002e30002d30002c30002b30001a40001940001840001740001640001540002430002330002230002130002030001f30001e30001d30001c30001b30001a30001930001830001730001630001530001430001330001230001130001030000f30000e30000d30000c30000b30000a34a20930004920004820004720004620004520004420004320004220004120004020003f20003e20003d20003c20003b20003a20003920003820004580004480004510004410004310004210004110004010003f10003e10003d10003c10003b10003a10003910003810004570004470004370004270004170004070003f70003e70003d70003c70003b70003a70003970003870003770003670003570003470003370003270003170003070002f70002e70002d70002c70002b70001c10001b10001a10001910001810001710002470002370002270002170002070001f70001e70001d70001c70001b70001a70001970001870001770001670001570001470001370001270001170001070000f70000e7

private def routeLabel (tag : ℕ) : ℕ × ℕ :=
  let t := tag-1
  let e := match t%8 with
    | 0 => 0 | 1 => 16 | 2 => 81 | 3 => 97 | 4 => 625 | 5 => 641 | 6 => 706 | _ => 722
  (t/8,e)

def rowInfo (r : ℕ) : ℕ × List (ℕ × ℕ) :=
  let tags := labels >>> (24*r)
  let a := routeLabel (tags &&& 4095)
  let b := (tags >>> 12) &&& 4095
  (startAt r, if b=0 then [a] else [a,routeLabel b])

def routing (r : ℕ) : Bool :=
  let a := (rowInfo r).1
  let k := (pairInfo r).1
  let e := (pairInfo r).2
  decide (a ≤ threshold ∧ (a ≤ B+1 ∨
    (5 ≤ k ∧ k ≤ 8 ∧ (e=81 ∨ e=706) ∧ 65 ≤ e ∧ k+e ≤ B ∧ (k+e)%240=r ∧
      qMin k ≤ (B-(k+e))/240+1 ∧ (a-1-(k+e))/240 ≤ qMax k)))


def routeCheck (r : ℕ) : Bool :=
  checkResidue getBand 140 endpoint r (rowInfo r).1 (rowInfo r).2 && routing r

private def routeGroup (j : ℕ) := (List.range 8).all (fun t => routeCheck (8*j+t))
set_option maxRecDepth 4000 in
private def batch0 : routeGroup 0=true := by decide +kernel
set_option maxRecDepth 4000 in
private def batch1 : routeGroup 1=true := by decide +kernel
set_option maxRecDepth 4000 in
private def batch2 : routeGroup 2=true := by decide +kernel
set_option maxRecDepth 4000 in
private def batch3 : routeGroup 3=true := by decide +kernel
set_option maxRecDepth 4000 in
private def batch4 : routeGroup 4=true := by decide +kernel
set_option maxRecDepth 4000 in
private def batch5 : routeGroup 5=true := by decide +kernel
set_option maxRecDepth 4000 in
private def batch6 : routeGroup 6=true := by decide +kernel
set_option maxRecDepth 4000 in
private def batch7 : routeGroup 7=true := by decide +kernel
set_option maxRecDepth 4000 in
private def batch8 : routeGroup 8=true := by decide +kernel
set_option maxRecDepth 4000 in
private def batch9 : routeGroup 9=true := by decide +kernel
set_option maxRecDepth 4000 in
private def batch10 : routeGroup 10=true := by decide +kernel
set_option maxRecDepth 4000 in
private def batch11 : routeGroup 11=true := by decide +kernel
set_option maxRecDepth 4000 in
private def batch12 : routeGroup 12=true := by decide +kernel
set_option maxRecDepth 4000 in
private def batch13 : routeGroup 13=true := by decide +kernel
set_option maxRecDepth 4000 in
private def batch14 : routeGroup 14=true := by decide +kernel
set_option maxRecDepth 4000 in
private def batch15 : routeGroup 15=true := by decide +kernel
set_option maxRecDepth 4000 in
private def batch16 : routeGroup 16=true := by decide +kernel
set_option maxRecDepth 4000 in
private def batch17 : routeGroup 17=true := by decide +kernel
set_option maxRecDepth 4000 in
private def batch18 : routeGroup 18=true := by decide +kernel
set_option maxRecDepth 4000 in
private def batch19 : routeGroup 19=true := by decide +kernel
set_option maxRecDepth 4000 in
private def batch20 : routeGroup 20=true := by decide +kernel
set_option maxRecDepth 4000 in
private def batch21 : routeGroup 21=true := by decide +kernel
set_option maxRecDepth 4000 in
private def batch22 : routeGroup 22=true := by decide +kernel
set_option maxRecDepth 4000 in
private def batch23 : routeGroup 23=true := by decide +kernel
set_option maxRecDepth 4000 in
private def batch24 : routeGroup 24=true := by decide +kernel
set_option maxRecDepth 4000 in
private def batch25 : routeGroup 25=true := by decide +kernel
set_option maxRecDepth 4000 in
private def batch26 : routeGroup 26=true := by decide +kernel
set_option maxRecDepth 4000 in
private def batch27 : routeGroup 27=true := by decide +kernel
set_option maxRecDepth 4000 in
private def batch28 : routeGroup 28=true := by decide +kernel
set_option maxRecDepth 4000 in
private def batch29 : routeGroup 29=true := by decide +kernel
private theorem allGroups (j : Fin 30) : routeGroup j.val=true := by
  fin_cases j
  · exact batch0
  · exact batch1
  · exact batch2
  · exact batch3
  · exact batch4
  · exact batch5
  · exact batch6
  · exact batch7
  · exact batch8
  · exact batch9
  · exact batch10
  · exact batch11
  · exact batch12
  · exact batch13
  · exact batch14
  · exact batch15
  · exact batch16
  · exact batch17
  · exact batch18
  · exact batch19
  · exact batch20
  · exact batch21
  · exact batch22
  · exact batch23
  · exact batch24
  · exact batch25
  · exact batch26
  · exact batch27
  · exact batch28
  · exact batch29
theorem all_flags (r : Fin 240) : routeCheck r.val=true := by
  have group := allGroups ⟨r.val/8,by omega⟩
  have check := List.all_eq_true.mp group (r.val%8)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have eq : 8*(r.val/8)+r.val%8=r.val := by omega
  simpa only [eq] using check

theorem checked_routes (r : Fin 240) :
    checkResidue getBand 140 endpoint r.val (rowInfo r.val).1 (rowInfo r.val).2 = true ∧
    routing r.val = true :=
  Bool.and_eq_true_iff.mp (all_flags r)

def tableMark (i : ℕ) :=
  (if i<140 then decide ((atPrime i).Prime ∧ 7 ≤ atPrime i ∧ atPrime i ≤ 823 ∧
    (atPrime i)^4=240*weight i+1) else true) &&
  (if i<139 then decide (atPrime i < atPrime (i+1)) else true)

def primeGroup (j : ℕ) := (List.range 8).all (fun t => tableMark (8*j+t))

set_option maxRecDepth 4000 in
private def pg0 : primeGroup 0=true := by decide +kernel
set_option maxRecDepth 4000 in
private def pg1 : primeGroup 1=true := by decide +kernel
set_option maxRecDepth 4000 in
private def pg2 : primeGroup 2=true := by decide +kernel
set_option maxRecDepth 4000 in
private def pg3 : primeGroup 3=true := by decide +kernel
set_option maxRecDepth 4000 in
private def pg4 : primeGroup 4=true := by decide +kernel
set_option maxRecDepth 4000 in
private def pg5 : primeGroup 5=true := by decide +kernel
set_option maxRecDepth 4000 in
private def pg6 : primeGroup 6=true := by decide +kernel
set_option maxRecDepth 4000 in
private def pg7 : primeGroup 7=true := by decide +kernel
set_option maxRecDepth 4000 in
private def pg8 : primeGroup 8=true := by decide +kernel
set_option maxRecDepth 4000 in
private def pg9 : primeGroup 9=true := by decide +kernel
set_option maxRecDepth 4000 in
private def pg10 : primeGroup 10=true := by decide +kernel
set_option maxRecDepth 4000 in
private def pg11 : primeGroup 11=true := by decide +kernel
set_option maxRecDepth 4000 in
private def pg12 : primeGroup 12=true := by decide +kernel
set_option maxRecDepth 4000 in
private def pg13 : primeGroup 13=true := by decide +kernel
set_option maxRecDepth 4000 in
private def pg14 : primeGroup 14=true := by decide +kernel
set_option maxRecDepth 4000 in
private def pg15 : primeGroup 15=true := by decide +kernel
set_option maxRecDepth 4000 in
private def pg16 : primeGroup 16=true := by decide +kernel
set_option maxRecDepth 4000 in
private def pg17 : primeGroup 17=true := by decide +kernel
private theorem everyGroup (j : Fin 18) : primeGroup j.val=true := by
  fin_cases j
  · exact pg0
  · exact pg1
  · exact pg2
  · exact pg3
  · exact pg4
  · exact pg5
  · exact pg6
  · exact pg7
  · exact pg8
  · exact pg9
  · exact pg10
  · exact pg11
  · exact pg12
  · exact pg13
  · exact pg14
  · exact pg15
  · exact pg16
  · exact pg17

private theorem mark_ok (i : ℕ) (hi : i<140) : tableMark i=true := by
  have group := everyGroup ⟨i/8,by omega⟩
  have check := List.all_eq_true.mp group (i%8) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have eq : 8*(i/8)+i%8=i := by omega
  simpa only [eq] using check

theorem primes_ok (i : ℕ) (hi : i < 140) : (atPrime i).Prime ∧ 7 ≤ atPrime i ∧
    atPrime i ≤ 823 ∧ (atPrime i)^4=240*weight i+1 := by
  have raw := (Bool.and_eq_true_iff.mp (mark_ok i hi)).1
  simpa only [if_pos hi,decide_eq_true_eq] using raw

theorem unique_primes (i : ℕ) (hi : i < 140) (j : ℕ) (hj : j < 140) (eq : atPrime i=atPrime j) : i=j := by
  have step (v : Fin 139) : atPrime v.val < atPrime (v.val+1) := by
    have raw := (Bool.and_eq_true_iff.mp (mark_ok v.val (by omega))).2
    simpa only [if_pos v.isLt,decide_eq_true_eq] using raw
  have mono : StrictMono (fun v : Fin 140 => atPrime v.val) :=
    Fin.strictMono_iff_lt_succ.mpr (fun v => step v)
  have same : (⟨i,hi⟩ : Fin 140) = ⟨j,hj⟩ := mono.injective eq
  exact congrArg Fin.val same

def Ordinary (m : ℕ) : Prop := ¬ (∃ k q e : ℕ, 5 ≤ k ∧ k ≤ 8 ∧ (e=81 ∨ e=706) ∧
    (if k ≤ 6 then 1417710522 else 1417710521) ≤ q ∧
    q ≤ (if k=5 then 1528486176 else if k=6 then 1659379393 else if k=7 then 1803159181 else 1949626369) ∧
    m=240*q+k+e)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem finite_coverage (hs : Initial) :
    (∀ m : ℕ, 467910329514 ≤ m → m ≤ 935669206554 → Supported 823 m) ∧
    (∀ m : ℕ, 340250525752 < m → m < 467910329514 → Ordinary m → Supported 827 m) := by
  have one (m : ℕ) (start : (rowInfo (m%240)).1 ≤ m) (hi : m ≤ endpoint) : Supported 823 m := by
    let r : Fin 240 := ⟨m%240,Nat.mod_lt _ (by decide)⟩
    exact from_residue (all_good hs) (by decide) primes_ok unique_primes (rowInfo r.val).2
      (checked_routes r).1 m rfl start hi
  constructor
  · intro m low hi
    let r : Fin 240 := ⟨m%240,Nat.mod_lt _ (by decide)⟩
    have bound := of_decide_eq_true (checked_routes r).2
    exact one m (bound.1.trans low) hi
  · intro m low hi ordinary
    let r : Fin 240 := ⟨m%240,Nat.mod_lt _ (by decide)⟩
    have above : (rowInfo (m%240)).1 ≤ m := by
      by_contra! below
      let k := (pairInfo (m%240)).1
      let e := (pairInfo (m%240)).2
      let a := (rowInfo (m%240)).1
      have raw := (checked_routes r).2
      change decide (a ≤ threshold ∧ (a ≤ B+1 ∨ (5 ≤ k ∧ k ≤ 8 ∧ (e=81 ∨ e=706) ∧
        65 ≤ e ∧ k+e ≤ B ∧ (k+e)%240=m%240 ∧ qMin k ≤ (B-(k+e))/240+1 ∧
        (a-1-(k+e))/240 ≤ qMax k)))=true at raw
      have h := of_decide_eq_true raw
      change m < a at below
      change B < m at low
      rcases h.2 with small | ⟨hk1,hk2,he,hle,hb,mod,ql,qh⟩
      · omega
      · let q := (m-(k+e))/240
        have eq : m=240*q+k+e := by dsimp [q]; omega
        have qb : qMin k ≤ q ∧ q ≤ qMax k := by dsimp [q]; omega
        apply ordinary
        refine ⟨k,q,e,hk1,hk2,he,?_,?_,eq⟩
        · have casesk : k=5 ∨ k=6 ∨ k=7 ∨ k=8 := by omega
          rcases casesk with hk|hk|hk|hk <;> rw [hk] at qb ⊢ <;> exact qb.1
        · have casesk : k=5 ∨ k=6 ∨ k=7 ∨ k=8 := by omega
          rcases casesk with hk|hk|hk|hk <;> rw [hk] at qb ⊢ <;> exact qb.2
    obtain ⟨s,sub,eq⟩ := one m above (by change m ≤ 935669206554; omega)
    exact ⟨s,sub.trans (Nat.primesLE_mono (by decide)),eq⟩


end FourthQuotientCount.DAG.Audit.CompactRoutes

namespace FourthQuotientCount.DAG.Cells
open Finset
def CellOK (w : ℕ → ℕ) (n k v : ℕ) : Prop :=
  ∀ q, v.testBit q = true → Reach w (range n) k q

def mix (a b d cap : ℕ) : ℕ :=
  a ||| ((b <<< d) &&& ((1 <<< (cap+1))-1))

theorem cell_unit (w : ℕ → ℕ) (n : ℕ) : CellOK w n 0 1 := by
  intro q h
  exact empty_card.mpr (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h)

theorem cell_empty (w : ℕ → ℕ) (n k : ℕ) : CellOK w n k 0 := by
  intro q h
  simp at h

theorem cell_step (w : ℕ → ℕ) (n k a b cap : ℕ)
    (skip : CellOK w n (k+1) a) (take : CellOK w n k b) :
    CellOK w (n+1) (k+1) (mix a b (w n) cap) := by
  intro q h
  rw [Finset.range_add_one,reach_step (by simp)]
  simp only [mix,Nat.testBit_lor,Nat.testBit_land,Bool.or_eq_true,Bool.and_eq_true,
    Nat.testBit_shiftLeft,decide_eq_true_eq] at h
  rcases h with h | ⟨⟨le,hit⟩,_⟩
  · exact Or.inl (skip q h)
  · exact Or.inr ⟨le,take (q-w n) hit⟩

def mixPlain (a b d : ℕ) : ℕ := a ||| (b <<< d)

theorem cell_step_plain (w : ℕ → ℕ) (n k a b : ℕ)
    (skip : CellOK w n (k+1) a) (take : CellOK w n k b) :
    CellOK w (n+1) (k+1) (mixPlain a b (w n)) := by
  intro q h
  rw [Finset.range_add_one,reach_step (by simp)]
  simp only [mixPlain,Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_shiftLeft,
    Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with h | ⟨le,hit⟩
  · exact Or.inl (skip q h)
  · exact Or.inr ⟨le,take (q-w n) hit⟩

def clip (v cap : ℕ) := v &&& ((1 <<< (cap+1))-1)

theorem cell_cut {w : ℕ → ℕ} {n k v : ℕ} (h : CellOK w n k v) (cap : ℕ) :
    CellOK w n k (clip v cap) := by
  intro q hq
  simp only [clip,Nat.testBit_land,Bool.and_eq_true] at hq
  exact h q hq.1

theorem cell_band {w : ℕ → ℕ} {n k v lo hi : ℕ} (sound : CellOK w n k v)
    (ok : fullMask v lo hi = true) : Good w ⟨n,k,lo,hi⟩ := by
  intro q a b
  exact sound q (fullMask_sound ok q a b)

end FourthQuotientCount.DAG.Cells

namespace FourthQuotientCount.DAG.Cells
def lowMask (w : ℕ) := (1 <<< w)-1

/-- Pure numerical candidate for a single checkpoint. Every proposed row is compared to its
two certified parents by a kernel-checked equality. -/
def proposal (w : ℕ → ℕ) (n k cap : ℕ) : ℕ := Id.run do
  let mask := lowMask (cap+1)
  let mut row : Array ℕ := (Array.replicate (k+1) 0).set! 0 1
  for i in [:n] do
    let d := w i
    if d ≤ cap then
      for j in [:min k (i+1)] do
        let t := min k (i+1)-j
        row := row.set! t ((row[t]?.getD 0) ||| (((row[t-1]?.getD 0) <<< d) &&& mask))
  return row[k]?.getD 0

def splitGaps (v : ℕ) (origin : ℕ) (spans : List (ℕ × ℕ)) : List ℕ :=
  match spans with
  | [] => [v]
  | (l,r)::rest =>
    (v &&& lowMask (l-origin)) :: splitGaps (v >>> (r-origin)) r rest


end FourthQuotientCount.DAG.Cells

namespace FourthQuotientCount.DAG.Audit.Data.BroadSeeds
open FourthQuotientCount.DAG.Cells
private abbrev wt := FourthQuotientCount.DAG.Audit.Data.weight


noncomputable section

structure Bitmap (n k : ℕ) where
  bits : ℕ
  valid : CellOK wt n k bits

private def zeroBits (n k : ℕ) : Bitmap n k := ⟨0,cell_empty wt n k⟩
private def unitBits (n : ℕ) : Bitmap n 0 := ⟨1,cell_unit wt n⟩

private def combine {n k : ℕ} (s : Bitmap n (k+1)) (t : Bitmap n k) : Bitmap (n+1) (k+1) :=
  ⟨mixPlain s.bits t.bits (wt n),cell_step_plain _ _ _ _ _ s.valid t.valid⟩

private def capBits {n k : ℕ} (c : Bitmap n k) (cap : ℕ) : Bitmap n k :=
  ⟨clip c.bits cap,cell_cut c.valid cap⟩

private def certified {n k : ℕ} (c : Bitmap n k) (bits : ℕ) (eq : bits=c.bits) : Bitmap n k :=
  ⟨bits,eq.symm ▸ c.valid⟩

private noncomputable def basis1 : ℕ := eval% (proposal wt 72 1 13595036)
private noncomputable def basis2 : ℕ := eval% (proposal wt 72 2 22473261)
private noncomputable def basis3 : ℕ := eval% (proposal wt 72 3 30708615)
private noncomputable def basis4 : ℕ := eval% (proposal wt 72 4 34177106)
private noncomputable def basis5 : ℕ := eval% (proposal wt 72 5 44034464)
private noncomputable def basis6 : ℕ := eval% (proposal wt 72 6 64698592)
private noncomputable def basis7 : ℕ := eval% (proposal wt 72 7 85971983)
private noncomputable def basis8 : ℕ := eval% (proposal wt 72 8 89662121)
def c1_1 := combine (zeroBits 0 1) (unitBits 0)
def c2_1 := combine c1_1 (unitBits 1)
def c2_2 := combine (zeroBits 1 2) c1_1
def c3_1 := combine c2_1 (unitBits 2)
def c3_2 := combine c2_2 c2_1
def c3_3 := combine (zeroBits 2 3) c2_2
def c4_1 := combine c3_1 (unitBits 3)
def c4_2 := combine c3_2 c3_1
def c4_3 := combine c3_3 c3_2
def c4_4 := combine (zeroBits 3 4) c3_3
def c5_1 := combine c4_1 (unitBits 4)
def c5_2 := combine c4_2 c4_1
def c5_3 := combine c4_3 c4_2
def c5_4 := combine c4_4 c4_3
def c5_5 := combine (zeroBits 4 5) c4_4
def c6_1 := combine c5_1 (unitBits 5)
def c6_2 := combine c5_2 c5_1
def c6_3 := combine c5_3 c5_2
def c6_4 := combine c5_4 c5_3
def c6_5 := combine c5_5 c5_4
def c6_6 := combine (zeroBits 5 6) c5_5
def c7_1 := combine c6_1 (unitBits 6)
def c7_2 := combine c6_2 c6_1
def c7_3 := combine c6_3 c6_2
def c7_4 := combine c6_4 c6_3
def c7_5 := combine c6_5 c6_4
def c7_6 := combine c6_6 c6_5
def c7_7 := combine (zeroBits 6 7) c6_6
def c8_1 : Bitmap 8 1 := combine c7_1 (unitBits 7)
def c8_2 : Bitmap 8 2 := combine c7_2 c7_1
def c8_3 : Bitmap 8 3 := combine c7_3 c7_2
def c8_4 : Bitmap 8 4 := combine c7_4 c7_3
def c8_5 : Bitmap 8 5 := combine c7_5 c7_4
def c8_6 : Bitmap 8 6 := combine c7_6 c7_5
def c8_7 : Bitmap 8 7 := combine c7_7 c7_6
def c8_8 : Bitmap 8 8 := combine (zeroBits 7 8) c7_7
def c9_1 := combine c8_1 (unitBits 8)
def c9_2 := combine c8_2 c8_1
def c9_3 := combine c8_3 c8_2
def c9_4 := combine c8_4 c8_3
def c9_5 := combine c8_5 c8_4
def c9_6 := combine c8_6 c8_5
def c9_7 := combine c8_7 c8_6
def c9_8 := combine c8_8 c8_7
def c10_1 := combine c9_1 (unitBits 9)
def c10_2 := combine c9_2 c9_1
def c10_3 := combine c9_3 c9_2
def c10_4 := combine c9_4 c9_3
def c10_5 := combine c9_5 c9_4
def c10_6 := combine c9_6 c9_5
def c10_7 := combine c9_7 c9_6
def c10_8 := combine c9_8 c9_7
def c11_1 := combine c10_1 (unitBits 10)
def c11_2 := combine c10_2 c10_1
def c11_3 := combine c10_3 c10_2
def c11_4 := combine c10_4 c10_3
def c11_5 := combine c10_5 c10_4
def c11_6 := combine c10_6 c10_5
def c11_7 := combine c10_7 c10_6
def c11_8 := combine c10_8 c10_7
def c12_1 := combine c11_1 (unitBits 11)
def c12_2 := combine c11_2 c11_1
def c12_3 := combine c11_3 c11_2
def c12_4 := combine c11_4 c11_3
def c12_5 := combine c11_5 c11_4
def c12_6 := combine c11_6 c11_5
def c12_7 := combine c11_7 c11_6
def c12_8 := combine c11_8 c11_7
def c13_1 := combine c12_1 (unitBits 12)
def c13_2 := combine c12_2 c12_1
def c13_3 := combine c12_3 c12_2
def c13_4 := combine c12_4 c12_3
def c13_5 := combine c12_5 c12_4
def c13_6 := combine c12_6 c12_5
def c13_7 := combine c12_7 c12_6
def c13_8 := combine c12_8 c12_7
def c14_1 := combine c13_1 (unitBits 13)
def c14_2 := combine c13_2 c13_1
def c14_3 := combine c13_3 c13_2
def c14_4 := combine c13_4 c13_3
def c14_5 := combine c13_5 c13_4
def c14_6 := combine c13_6 c13_5
def c14_7 := combine c13_7 c13_6
def c14_8 := combine c13_8 c13_7
def c15_1 := combine c14_1 (unitBits 14)
def c15_2 := combine c14_2 c14_1
def c15_3 := combine c14_3 c14_2
def c15_4 := combine c14_4 c14_3
def c15_5 := combine c14_5 c14_4
def c15_6 := combine c14_6 c14_5
def c15_7 := combine c14_7 c14_6
def c15_8 := combine c14_8 c14_7
def c16_1 : Bitmap 16 1 := combine c15_1 (unitBits 15)
def c16_2 : Bitmap 16 2 := combine c15_2 c15_1
def c16_3 : Bitmap 16 3 := combine c15_3 c15_2
def c16_4 : Bitmap 16 4 := combine c15_4 c15_3
def c16_5 : Bitmap 16 5 := combine c15_5 c15_4
def c16_6 : Bitmap 16 6 := combine c15_6 c15_5
def c16_7 : Bitmap 16 7 := combine c15_7 c15_6
def c16_8 : Bitmap 16 8 := combine c15_8 c15_7
def c17_1 := combine c16_1 (unitBits 16)
def c17_2 := combine c16_2 c16_1
def c17_3 := combine c16_3 c16_2
def c17_4 := combine c16_4 c16_3
def c17_5 := combine c16_5 c16_4
def c17_6 := combine c16_6 c16_5
def c17_7 := combine c16_7 c16_6
def c17_8 := combine c16_8 c16_7
def c18_1 := combine c17_1 (unitBits 17)
def c18_2 := combine c17_2 c17_1
def c18_3 := combine c17_3 c17_2
def c18_4 := combine c17_4 c17_3
def c18_5 := combine c17_5 c17_4
def c18_6 := combine c17_6 c17_5
def c18_7 := combine c17_7 c17_6
def c18_8 := combine c17_8 c17_7
def c19_1 := combine c18_1 (unitBits 18)
def c19_2 := combine c18_2 c18_1
def c19_3 := combine c18_3 c18_2
def c19_4 := combine c18_4 c18_3
def c19_5 := combine c18_5 c18_4
def c19_6 := combine c18_6 c18_5
def c19_7 := combine c18_7 c18_6
def c19_8 := combine c18_8 c18_7
def c20_1 := combine c19_1 (unitBits 19)
def c20_2 := combine c19_2 c19_1
def c20_3 := combine c19_3 c19_2
def c20_4 := combine c19_4 c19_3
def c20_5 := combine c19_5 c19_4
def c20_6 := combine c19_6 c19_5
def c20_7 := combine c19_7 c19_6
def c20_8 := combine c19_8 c19_7
def c21_1 := combine c20_1 (unitBits 20)
def c21_2 := combine c20_2 c20_1
def c21_3 := combine c20_3 c20_2
def c21_4 := combine c20_4 c20_3
def c21_5 := combine c20_5 c20_4
def c21_6 := combine c20_6 c20_5
def c21_7 := combine c20_7 c20_6
def c21_8 := combine c20_8 c20_7
def c22_1 := combine c21_1 (unitBits 21)
def c22_2 := combine c21_2 c21_1
def c22_3 := combine c21_3 c21_2
def c22_4 := combine c21_4 c21_3
def c22_5 := combine c21_5 c21_4
def c22_6 := combine c21_6 c21_5
def c22_7 := combine c21_7 c21_6
def c22_8 := combine c21_8 c21_7
def c23_1 := combine c22_1 (unitBits 22)
def c23_2 := combine c22_2 c22_1
def c23_3 := combine c22_3 c22_2
def c23_4 := combine c22_4 c22_3
def c23_5 := combine c22_5 c22_4
def c23_6 := combine c22_6 c22_5
def c23_7 := combine c22_7 c22_6
def c23_8 := combine c22_8 c22_7
def c24_1 : Bitmap 24 1 := combine c23_1 (unitBits 23)
def c24_2 : Bitmap 24 2 := combine c23_2 c23_1
def c24_3 : Bitmap 24 3 := combine c23_3 c23_2
def c24_4 : Bitmap 24 4 := combine c23_4 c23_3
def c24_5 : Bitmap 24 5 := combine c23_5 c23_4
def c24_6 : Bitmap 24 6 := combine c23_6 c23_5
def c24_7 : Bitmap 24 7 := combine c23_7 c23_6
def c24_8 : Bitmap 24 8 := combine c23_8 c23_7
def c25_1 := combine c24_1 (unitBits 24)
def c25_2 := combine c24_2 c24_1
def c25_3 := combine c24_3 c24_2
def c25_4 := combine c24_4 c24_3
def c25_5 := combine c24_5 c24_4
def c25_6 := combine c24_6 c24_5
def c25_7 := combine c24_7 c24_6
def c25_8 := combine c24_8 c24_7
def c26_1 := combine c25_1 (unitBits 25)
def c26_2 := combine c25_2 c25_1
def c26_3 := combine c25_3 c25_2
def c26_4 := combine c25_4 c25_3
def c26_5 := combine c25_5 c25_4
def c26_6 := combine c25_6 c25_5
def c26_7 := combine c25_7 c25_6
def c26_8 := combine c25_8 c25_7
def c27_1 := combine c26_1 (unitBits 26)
def c27_2 := combine c26_2 c26_1
def c27_3 := combine c26_3 c26_2
def c27_4 := combine c26_4 c26_3
def c27_5 := combine c26_5 c26_4
def c27_6 := combine c26_6 c26_5
def c27_7 := combine c26_7 c26_6
def c27_8 := combine c26_8 c26_7
def c28_1 := combine c27_1 (unitBits 27)
def c28_2 := combine c27_2 c27_1
def c28_3 := combine c27_3 c27_2
def c28_4 := combine c27_4 c27_3
def c28_5 := combine c27_5 c27_4
def c28_6 := combine c27_6 c27_5
def c28_7 := combine c27_7 c27_6
def c28_8 := combine c27_8 c27_7
def c29_1 := combine c28_1 (unitBits 28)
def c29_2 := combine c28_2 c28_1
def c29_3 := combine c28_3 c28_2
def c29_4 := combine c28_4 c28_3
def c29_5 := combine c28_5 c28_4
def c29_6 := combine c28_6 c28_5
def c29_7 := combine c28_7 c28_6
def c29_8 := combine c28_8 c28_7
def c30_1 := combine c29_1 (unitBits 29)
def c30_2 := combine c29_2 c29_1
def c30_3 := combine c29_3 c29_2
def c30_4 := combine c29_4 c29_3
def c30_5 := combine c29_5 c29_4
def c30_6 := combine c29_6 c29_5
def c30_7 := combine c29_7 c29_6
def c30_8 := combine c29_8 c29_7
def c31_1 := combine c30_1 (unitBits 30)
def c31_2 := combine c30_2 c30_1
def c31_3 := combine c30_3 c30_2
def c31_4 := combine c30_4 c30_3
def c31_5 := combine c30_5 c30_4
def c31_6 := combine c30_6 c30_5
def c31_7 := combine c30_7 c30_6
def c31_8 := combine c30_8 c30_7
def c32_1 : Bitmap 32 1 := combine c31_1 (unitBits 31)
def c32_2 : Bitmap 32 2 := combine c31_2 c31_1
def c32_3 : Bitmap 32 3 := combine c31_3 c31_2
def c32_4 : Bitmap 32 4 := combine c31_4 c31_3
def c32_5 : Bitmap 32 5 := combine c31_5 c31_4
def c32_6 : Bitmap 32 6 := combine c31_6 c31_5
def c32_7 : Bitmap 32 7 := combine c31_7 c31_6
def c32_8 : Bitmap 32 8 := combine c31_8 c31_7
def c33_1 := combine c32_1 (unitBits 32)
def c33_2 := combine c32_2 c32_1
def c33_3 := combine c32_3 c32_2
def c33_4 := combine c32_4 c32_3
def c33_5 := combine c32_5 c32_4
def c33_6 := combine c32_6 c32_5
def c33_7 := combine c32_7 c32_6
def c33_8 := combine c32_8 c32_7
def c34_1 : Bitmap 34 1 := certified (combine c33_1 (unitBits 33)) ((basis1 &&& ((1 <<< 2531556)-1))) (by decide +kernel)
private noncomputable def upper34_2 : ℕ := eval% ((proposal wt 34 2 4697745) >>> 2941309)
def c34_2 : Bitmap 34 2 := certified (combine c33_2 c33_1) ((basis2 &&& ((1 <<< 2941309)-1)) ||| (upper34_2 <<< 2941309)) (by decide +kernel)
private noncomputable def upper34_3 : ℕ := eval% ((proposal wt 34 3 6751430) >>> 2941370)
def c34_3 : Bitmap 34 3 := certified (combine c33_3 c33_2) ((basis3 &&& ((1 <<< 2941370)-1)) ||| (upper34_3 <<< 2941370)) (by decide +kernel)
private noncomputable def upper34_4 : ℕ := eval% ((proposal wt 34 4 8306851) >>> 2941489)
def c34_4 : Bitmap 34 4 := certified (combine c33_4 c33_3) ((basis4 &&& ((1 <<< 2941489)-1)) ||| (upper34_4 <<< 2941489)) (by decide +kernel)
private noncomputable def upper34_5 : ℕ := eval% ((proposal wt 34 5 9774665) >>> 2941837)
def c34_5 : Bitmap 34 5 := certified (combine c33_5 c33_4) ((basis5 &&& ((1 <<< 2941837)-1)) ||| (upper34_5 <<< 2941837)) (by decide +kernel)
private noncomputable def upper34_6 : ℕ := eval% ((proposal wt 34 6 11001748) >>> 2942380)
def c34_6 : Bitmap 34 6 := certified (combine c33_6 c33_5) ((basis6 &&& ((1 <<< 2942380)-1)) ||| (upper34_6 <<< 2942380)) (by decide +kernel)
private noncomputable def upper34_7 : ℕ := eval% ((proposal wt 34 7 12085684) >>> 2943546)
def c34_7 : Bitmap 34 7 := certified (combine c33_7 c33_6) ((basis7 &&& ((1 <<< 2943546)-1)) ||| (upper34_7 <<< 2943546)) (by decide +kernel)
private noncomputable def upper34_8 : ℕ := eval% ((proposal wt 34 8 12765048) >>> 2946493)
def c34_8 : Bitmap 34 8 := certified (combine c33_8 c33_7) ((basis8 &&& ((1 <<< 2946493)-1)) ||| (upper34_8 <<< 2946493)) (by decide +kernel)
def c35_1 := combine c34_1 (unitBits 34)
def c35_2 := combine c34_2 c34_1
def c35_3 := combine c34_3 c34_2
def c35_4 := combine c34_4 c34_3
def c35_5 := combine c34_5 c34_4
def c35_6 := combine c34_6 c34_5
def c35_7 := combine c34_7 c34_6
def c35_8 := combine c34_8 c34_7
def c36_1 := combine c35_1 (unitBits 35)
def c36_2 := combine c35_2 c35_1
def c36_3 := combine c35_3 c35_2
def c36_4 := combine c35_4 c35_3
def c36_5 := combine c35_5 c35_4
def c36_6 := combine c35_6 c35_5
def c36_7 := combine c35_7 c35_6
def c36_8 := combine c35_8 c35_7
def c37_1 := combine c36_1 (unitBits 36)
def c37_2 := combine c36_2 c36_1
def c37_3 := combine c36_3 c36_2
def c37_4 := combine c36_4 c36_3
def c37_5 := combine c36_5 c36_4
def c37_6 := combine c36_6 c36_5
def c37_7 := combine c36_7 c36_6
def c37_8 := combine c36_8 c36_7
def c38_1 := combine c37_1 (unitBits 37)
def c38_2 := combine c37_2 c37_1
def c38_3 := combine c37_3 c37_2
def c38_4 := combine c37_4 c37_3
def c38_5 := combine c37_5 c37_4
def c38_6 := combine c37_6 c37_5
def c38_7 := combine c37_7 c37_6
def c38_8 := combine c37_8 c37_7
def c39_1 := combine c38_1 (unitBits 38)
def c39_2 := combine c38_2 c38_1
def c39_3 := combine c38_3 c38_2
def c39_4 := combine c38_4 c38_3
def c39_5 := combine c38_5 c38_4
def c39_6 := combine c38_6 c38_5
def c39_7 := combine c38_7 c38_6
def c39_8 := combine c38_8 c38_7
def c40_1 : Bitmap 40 1 := combine c39_1 (unitBits 39)
def c40_2 : Bitmap 40 2 := combine c39_2 c39_1
def c40_3 : Bitmap 40 3 := combine c39_3 c39_2
def c40_4 : Bitmap 40 4 := combine c39_4 c39_3
def c40_5 : Bitmap 40 5 := combine c39_5 c39_4
def c40_6 : Bitmap 40 6 := combine c39_6 c39_5
def c40_7 : Bitmap 40 7 := combine c39_7 c39_6
def c40_8 : Bitmap 40 8 := combine c39_8 c39_7
def c41_1 := combine c40_1 (unitBits 40)
def c41_2 := combine c40_2 c40_1
def c41_3 := combine c40_3 c40_2
def c41_4 := combine c40_4 c40_3
def c41_5 := combine c40_5 c40_4
def c41_6 := combine c40_6 c40_5
def c41_7 := combine c40_7 c40_6
def c41_8 := combine c40_8 c40_7
def c42_1 := combine c41_1 (unitBits 41)
def c42_2 := combine c41_2 c41_1
def c42_3 := combine c41_3 c41_2
def c42_4 := combine c41_4 c41_3
def c42_5 := combine c41_5 c41_4
def c42_6 := combine c41_6 c41_5
def c42_7 := combine c41_7 c41_6
def c42_8 := combine c41_8 c41_7
def c43_1 : Bitmap 43 1 := certified (combine c42_1 (unitBits 42)) ((basis1 &&& ((1 <<< 6534331)-1))) (by decide +kernel)
private noncomputable def upper43_2 : ℕ := eval% ((proposal wt 43 2 12809907) >>> 8258841)
def c43_2 : Bitmap 43 2 := certified (combine c42_2 c42_1) ((basis2 &&& ((1 <<< 8258841)-1)) ||| (upper43_2 <<< 8258841)) (by decide +kernel)
private noncomputable def upper43_3 : ℕ := eval% ((proposal wt 43 3 18591107) >>> 8258902)
def c43_3 : Bitmap 43 3 := certified (combine c42_3 c42_2) ((basis3 &&& ((1 <<< 8258902)-1)) ||| (upper43_3 <<< 8258902)) (by decide +kernel)
private noncomputable def upper43_4 : ℕ := eval% ((proposal wt 43 4 24136371) >>> 8259021)
def c43_4 : Bitmap 43 4 := certified (combine c42_4 c42_3) ((basis4 &&& ((1 <<< 8259021)-1)) ||| (upper43_4 <<< 8259021)) (by decide +kernel)
private noncomputable def upper43_5 : ℕ := eval% ((proposal wt 43 5 28608384) >>> 8259369)
def c43_5 : Bitmap 43 5 := certified (combine c42_5 c42_4) ((basis5 &&& ((1 <<< 8259369)-1)) ||| (upper43_5 <<< 8259369)) (by decide +kernel)
private noncomputable def upper43_6 : ℕ := eval% ((proposal wt 43 6 32885991) >>> 8259912)
def c43_6 : Bitmap 43 6 := certified (combine c42_6 c42_5) ((basis6 &&& ((1 <<< 8259912)-1)) ||| (upper43_6 <<< 8259912)) (by decide +kernel)
private noncomputable def upper43_7 : ℕ := eval% ((proposal wt 43 7 36618262) >>> 8261078)
def c43_7 : Bitmap 43 7 := certified (combine c42_7 c42_6) ((basis7 &&& ((1 <<< 8261078)-1)) ||| (upper43_7 <<< 8261078)) (by decide +kernel)
private noncomputable def upper43_8 : ℕ := eval% ((proposal wt 43 8 39859080) >>> 8264025)
def c43_8 : Bitmap 43 8 := certified (combine c42_8 c42_7) ((basis8 &&& ((1 <<< 8264025)-1)) ||| (upper43_8 <<< 8264025)) (by decide +kernel)
def c44_1 := combine c43_1 (unitBits 43)
def c44_2 := combine c43_2 c43_1
def c44_3 := combine c43_3 c43_2
def c44_4 := combine c43_4 c43_3
def c44_5 := combine c43_5 c43_4
def c44_6 := combine c43_6 c43_5
def c44_7 := combine c43_7 c43_6
def c44_8 := combine c43_8 c43_7
def c45_1 := combine c44_1 (unitBits 44)
def c45_2 := combine c44_2 c44_1
def c45_3 := combine c44_3 c44_2
def c45_4 := combine c44_4 c44_3
def c45_5 := combine c44_5 c44_4
def c45_6 := combine c44_6 c44_5
def c45_7 := combine c44_7 c44_6
def c45_8 := combine c44_8 c44_7
def c46_1 := combine c45_1 (unitBits 45)
def c46_2 := combine c45_2 c45_1
def c46_3 := combine c45_3 c45_2
def c46_4 := combine c45_4 c45_3
def c46_5 := combine c45_5 c45_4
def c46_6 := combine c45_6 c45_5
def c46_7 := combine c45_7 c45_6
def c46_8 := combine c45_8 c45_7
def c47_1 := combine c46_1 (unitBits 46)
def c47_2 := combine c46_2 c46_1
def c47_3 := combine c46_3 c46_2
def c47_4 := combine c46_4 c46_3
def c47_5 := combine c46_5 c46_4
def c47_6 := combine c46_6 c46_5
def c47_7 := combine c46_7 c46_6
def c47_8 := combine c46_8 c46_7
def c48_1 : Bitmap 48 1 := combine c47_1 (unitBits 47)
def c48_2 : Bitmap 48 2 := combine c47_2 c47_1
def c48_3 : Bitmap 48 3 := combine c47_3 c47_2
def c48_4 : Bitmap 48 4 := combine c47_4 c47_3
def c48_5 : Bitmap 48 5 := combine c47_5 c47_4
def c48_6 : Bitmap 48 6 := combine c47_6 c47_5
def c48_7 : Bitmap 48 7 := combine c47_7 c47_6
def c48_8 : Bitmap 48 8 := combine c47_8 c47_7
def c49_1 : Bitmap 49 1 := certified (combine c48_1 (unitBits 48)) ((basis1 &&& ((1 <<< 13595037)-1))) (by decide +kernel)
private noncomputable def upper49_2 : ℕ := eval% ((proposal wt 49 2 25875434) >>> 14055854)
def c49_2 : Bitmap 49 2 := certified (combine c48_2 c48_1) ((basis2 &&& ((1 <<< 14055854)-1)) ||| (upper49_2 <<< 14055854)) (by decide +kernel)
private noncomputable def upper49_3 : ℕ := eval% ((proposal wt 49 3 37334011) >>> 14055915)
def c49_3 : Bitmap 49 3 := certified (combine c48_3 c48_2) ((basis3 &&& ((1 <<< 14055915)-1)) ||| (upper49_3 <<< 14055915)) (by decide +kernel)
private noncomputable def upper49_4 : ℕ := eval% ((proposal wt 49 4 48397502) >>> 14056034)
def c49_4 : Bitmap 49 4 := certified (combine c48_4 c48_3) ((basis4 &&& ((1 <<< 14056034)-1)) ||| (upper49_4 <<< 14056034)) (by decide +kernel)
private noncomputable def upper49_5 : ℕ := eval% ((proposal wt 49 5 58701558) >>> 14056382)
def c49_5 : Bitmap 49 5 := certified (combine c48_5 c48_4) ((basis5 &&& ((1 <<< 14056382)-1)) ||| (upper49_5 <<< 14056382)) (by decide +kernel)
private noncomputable def upper49_6 : ℕ := eval% ((proposal wt 49 6 66960389) >>> 14056925)
def c49_6 : Bitmap 49 6 := certified (combine c48_6 c48_5) ((basis6 &&& ((1 <<< 14056925)-1)) ||| (upper49_6 <<< 14056925)) (by decide +kernel)
private noncomputable def upper49_7 : ℕ := eval% ((proposal wt 49 7 73494719) >>> 14058091)
def c49_7 : Bitmap 49 7 := certified (combine c48_7 c48_6) ((basis7 &&& ((1 <<< 14058091)-1)) ||| (upper49_7 <<< 14058091)) (by decide +kernel)
private noncomputable def upper49_8 : ℕ := eval% ((proposal wt 49 8 79770296) >>> 14061038)
def c49_8 : Bitmap 49 8 := certified (combine c48_8 c48_7) ((basis8 &&& ((1 <<< 14061038)-1)) ||| (upper49_8 <<< 14061038)) (by decide +kernel)
def c50_1 := combine c49_1 (unitBits 49)
def c50_2 := combine c49_2 c49_1
def c50_3 := combine c49_3 c49_2
def c50_4 := combine c49_4 c49_3
def c50_5 := combine c49_5 c49_4
def c50_6 := combine c49_6 c49_5
def c50_7 := combine c49_7 c49_6
def c50_8 := combine c49_8 c49_7
def c51_1 := combine c50_1 (unitBits 50)
def c51_2 := combine c50_2 c50_1
def c51_3 := combine c50_3 c50_2
def c51_4 := combine c50_4 c50_3
def c51_5 := combine c50_5 c50_4
def c51_6 := combine c50_6 c50_5
def c51_7 := combine c50_7 c50_6
def c51_8 := combine c50_8 c50_7
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
def c52_1 := combine c51_1 (unitBits 51)
def c52_2 := combine c51_2 c51_1
def c52_3 := combine c51_3 c51_2
def c52_4 := combine c51_4 c51_3
def c52_5 := combine c51_5 c51_4
def c52_6 := combine c51_6 c51_5
def c52_7 := combine c51_7 c51_6
def c52_8 := combine c51_8 c51_7
def c53_1 := combine c52_1 (unitBits 52)
def c53_2 := combine c52_2 c52_1
def c53_3 := combine c52_3 c52_2
def c53_4 := combine c52_4 c52_3
def c53_5 := combine c52_5 c52_4
def c53_6 := combine c52_6 c52_5
def c53_7 := combine c52_7 c52_6
def c53_8 := combine c52_8 c52_7
def c54_1 : Bitmap 54 1 := certified (capBits (combine c53_1 (zeroBits 53 0)) 13592150) ((basis1 &&& ((1 <<< 13592151)-1))) (by decide +kernel)
private noncomputable def upper54_2 : ℕ := eval% ((proposal wt 54 2 41751937) >>> 22473262)
def c54_2 : Bitmap 54 2 := certified (combine c53_2 c53_1) ((basis2 &&& ((1 <<< 22473262)-1)) ||| (upper54_2 <<< 22473262)) (by decide +kernel)
private noncomputable def upper54_3 : ℕ := eval% ((proposal wt 54 3 59928897) >>> 22473323)
def c54_3 : Bitmap 54 3 := certified (combine c53_3 c53_2) ((basis3 &&& ((1 <<< 22473323)-1)) ||| (upper54_3 <<< 22473323)) (by decide +kernel)
private noncomputable def upper54_4 : ℕ := eval% ((proposal wt 54 4 76466922) >>> 22473442)
def c54_4 : Bitmap 54 4 := certified (combine c53_4 c53_3) ((basis4 &&& ((1 <<< 22473442)-1)) ||| (upper54_4 <<< 22473442)) (by decide +kernel)
private noncomputable def upper54_5 : ℕ := eval% ((proposal wt 54 5 90522766) >>> 22473790)
def c54_5 : Bitmap 54 5 := certified (combine c53_5 c53_4) ((basis5 &&& ((1 <<< 22473790)-1)) ||| (upper54_5 <<< 22473790)) (by decide +kernel)
private noncomputable def upper54_6 : ℕ := eval% ((proposal wt 54 6 104117802) >>> 22474333)
def c54_6 : Bitmap 54 6 := certified (combine c53_6 c53_5) ((basis6 &&& ((1 <<< 22474333)-1)) ||| (upper54_6 <<< 22474333)) (by decide +kernel)
private noncomputable def upper54_7 : ℕ := eval% ((proposal wt 54 7 116398200) >>> 22475499)
def c54_7 : Bitmap 54 7 := certified (combine c53_7 c53_6) ((basis7 &&& ((1 <<< 22475499)-1)) ||| (upper54_7 <<< 22475499)) (by decide +kernel)
private noncomputable def ends54_8 : List ℕ := eval% (splitGaps ((proposal wt 54 8 127856777) >>> 22478446) 0 [(0,18870690)])
def c54_8 : Bitmap 54 8 := certified (combine c53_8 c53_7) ((basis8 &&& ((1 <<< 22478446)-1)) ||| (((1 <<< 18870690)-1) <<< 22478446) ||| ((ends54_8[1]?.getD 0) <<< 41349136)) (by decide +kernel)
def c55_2 := capBits (combine c54_2 c54_1) 36065402
def c55_3 := combine c54_3 c54_2
def c55_4 := combine c54_4 c54_3
def c55_5 := combine c54_5 c54_4
def c55_6 := combine c54_6 c54_5
def c55_7 := combine c54_7 c54_6
def c55_8 := combine c54_8 c54_7
def c56_2 : Bitmap 56 2 := capBits (combine c55_2 (zeroBits 55 1)) 20604629
def c56_3 : Bitmap 56 3 := capBits (combine c55_3 c55_2) 60595983
def c56_4 : Bitmap 56 4 := combine c55_4 c55_3
def c56_5 : Bitmap 56 5 := combine c55_5 c55_4
def c56_6 : Bitmap 56 6 := combine c55_6 c55_5
def c56_7 : Bitmap 56 7 := combine c55_7 c55_6
def c56_8 : Bitmap 56 8 := combine c55_8 c55_7
def c57_2 := capBits (combine c56_2 (zeroBits 56 1)) 4507964
def c57_3 := capBits (combine c56_3 c56_2) 46583127
def c57_4 := capBits (combine c56_4 c56_3) 86574481
def c57_5 := combine c56_5 c56_4
def c57_6 := combine c56_6 c56_5
def c57_7 := combine c56_7 c56_6
def c57_8 := combine c56_8 c56_7
private noncomputable def upper58_3 : ℕ := eval% ((proposal wt 58 3 31233997) >>> 30708616)
def c58_3 : Bitmap 58 3 := certified (capBits (combine c57_3 c57_2) 31233997) ((basis3 &&& ((1 <<< 30708616)-1)) ||| (upper58_3 <<< 30708616)) (by decide +kernel)
private noncomputable def upper58_4 : ℕ := eval% ((proposal wt 58 4 73309160) >>> 30708735)
def c58_4 : Bitmap 58 4 := certified (capBits (combine c57_4 c57_3) 73309160) ((basis4 &&& ((1 <<< 30708735)-1)) ||| (upper58_4 <<< 30708735)) (by decide +kernel)
private noncomputable def upper58_5 : ℕ := eval% ((proposal wt 58 5 113300514) >>> 30709083)
def c58_5 : Bitmap 58 5 := certified (capBits (combine c57_5 c57_4) 113300514) ((basis5 &&& ((1 <<< 30709083)-1)) ||| (upper58_5 <<< 30709083)) (by decide +kernel)
private noncomputable def upper58_6 : ℕ := eval% ((proposal wt 58 6 141460301) >>> 30709626)
def c58_6 : Bitmap 58 6 := certified (combine c57_6 c57_5) ((basis6 &&& ((1 <<< 30709626)-1)) ||| (upper58_6 <<< 30709626)) (by decide +kernel)
private noncomputable def upper58_7 : ℕ := eval% ((proposal wt 58 7 159637261) >>> 30710792)
def c58_7 : Bitmap 58 7 := certified (combine c57_7 c57_6) ((basis7 &&& ((1 <<< 30710792)-1)) ||| (upper58_7 <<< 30710792)) (by decide +kernel)
private noncomputable def ends58_8 : List ℕ := eval% (splitGaps ((proposal wt 58 8 176175286) >>> 30713739) 0 [(0,34767101)])
def c58_8 : Bitmap 58 8 := certified (combine c57_8 c57_7) ((basis8 &&& ((1 <<< 30713739)-1)) ||| (((1 <<< 34767101)-1) <<< 30713739) ||| ((ends58_8[1]?.getD 0) <<< 65480840)) (by decide +kernel)
def c59_3 := capBits (combine c58_3 (zeroBits 58 2)) 11927489
def c59_4 := capBits (combine c58_4 c58_3) 61942542
def c59_5 := capBits (combine c58_5 c58_4) 104017705
def c59_6 := capBits (combine c58_6 c58_5) 144009059
def c59_7 := combine c58_7 c58_6
def c59_8 := combine c58_8 c58_7
def c60_4 := capBits (combine c59_4 c59_3) 48939464
def c60_5 := capBits (combine c59_5 c59_4) 98954517
def c60_6 := capBits (combine c59_6 c59_5) 141029680
def c60_7 := capBits (combine c59_7 c59_6) 181021034
def c60_8 := combine c59_8 c59_7
def c61_4 : Bitmap 61 4 := certified (capBits (combine c60_4 (zeroBits 60 3)) 34177106) ((basis4 &&& ((1 <<< 34177107)-1))) (by decide +kernel)
private noncomputable def upper61_5 : ℕ := eval% ((proposal wt 61 5 87918430) >>> 39991892)
def c61_5 : Bitmap 61 5 := certified (capBits (combine c60_5 c60_4) 87918430) ((basis5 &&& ((1 <<< 39991892)-1)) ||| (upper61_5 <<< 39991892)) (by decide +kernel)
private noncomputable def upper61_6 : ℕ := eval% ((proposal wt 61 6 137933483) >>> 39992435)
def c61_6 : Bitmap 61 6 := certified (capBits (combine c60_6 c60_5) 137933483) ((basis6 &&& ((1 <<< 39992435)-1)) ||| (upper61_6 <<< 39992435)) (by decide +kernel)
private noncomputable def upper61_7 : ℕ := eval% ((proposal wt 61 7 180008646) >>> 39993601)
def c61_7 : Bitmap 61 7 := certified (capBits (combine c60_7 c60_6) 180008646) ((basis7 &&& ((1 <<< 39993601)-1)) ||| (upper61_7 <<< 39993601)) (by decide +kernel)
private noncomputable def ends61_8 : List ℕ := eval% (splitGaps ((proposal wt 61 8 220000000) >>> 39996548) 0 [(0,45139980)])
def c61_8 : Bitmap 61 8 := certified (capBits (combine c60_8 c60_7) 220000000) ((basis8 &&& ((1 <<< 39996548)-1)) ||| (((1 <<< 45139980)-1) <<< 39996548) ||| ((ends61_8[1]?.getD 0) <<< 85136528)) (by decide +kernel)
def c62_4 := capBits (combine c61_4 (zeroBits 61 3)) 13758763
def c62_5 := capBits (combine c61_5 c61_4) 74168460
def c62_6 := capBits (combine c61_6 c61_5) 127909784
def c62_7 := capBits (combine c61_7 c61_6) 177924837
def c62_8 := capBits (combine c61_8 c61_7) 220000000
def c63_5 := capBits (combine c62_5 c62_4) 55833926
def c63_6 := capBits (combine c62_6 c62_5) 116243623
private noncomputable def upper63_7 : ℕ := eval% ((proposal wt 63 7 169984947) >>> 50017300)
def c63_7 : Bitmap 63 7 := certified (capBits (combine c62_7 c62_6) 169984947) ((basis7 &&& ((1 <<< 50017300)-1)) ||| (upper63_7 <<< 50017300)) (by decide +kernel)
private noncomputable def ends63_8 : List ℕ := eval% (splitGaps ((proposal wt 63 8 220000000) >>> 50020247) 0 [(0,53458129)])
def c63_8 : Bitmap 63 8 := certified (capBits (combine c62_8 c62_7) 220000000) ((basis8 &&& ((1 <<< 50020247)-1)) ||| (((1 <<< 53458129)-1) <<< 50020247) ||| ((ends63_8[1]?.getD 0) <<< 103478376)) (by decide +kernel)
def c64_5 : Bitmap 64 5 := certified (capBits (combine c63_5 (zeroBits 63 4)) 44034464) ((basis5 &&& ((1 <<< 44034465)-1))) (by decide +kernel)
private noncomputable def upper64_6 : ℕ := eval% ((proposal wt 64 6 105848979) >>> 53742405)
def c64_6 : Bitmap 64 6 := certified (capBits (combine c63_6 c63_5) 105848979) ((basis6 &&& ((1 <<< 53742405)-1)) ||| (upper64_6 <<< 53742405)) (by decide +kernel)
private noncomputable def upper64_7 : ℕ := eval% ((proposal wt 64 7 166258676) >>> 53743571)
def c64_7 : Bitmap 64 7 := certified (capBits (combine c63_7 c63_6) 166258676) ((basis7 &&& ((1 <<< 53743571)-1)) ||| (upper64_7 <<< 53743571)) (by decide +kernel)
private noncomputable def ends64_8 : List ℕ := eval% (splitGaps ((proposal wt 64 8 220000000) >>> 53746518) 0 [(0,56356626)])
def c64_8 : Bitmap 64 8 := certified (capBits (combine c63_8 c63_7) 220000000) ((basis8 &&& ((1 <<< 53746518)-1)) ||| (((1 <<< 56356626)-1) <<< 53746518) ||| ((ends64_8[1]?.getD 0) <<< 110103144)) (by decide +kernel)
def c65_5 := capBits (combine c64_5 (zeroBits 64 4)) 33078276
def c65_6 := capBits (combine c64_6 c64_5) 97775788
def c65_7 := capBits (combine c64_7 c64_6) 159590303
def c65_8 := capBits (combine c64_8 c64_7) 220000000
def c66_5 := capBits (combine c65_5 (zeroBits 65 4)) 24278339
def c66_6 := capBits (combine c65_6 c65_5) 93487973
private noncomputable def upper66_7 : ℕ := eval% ((proposal wt 66 7 158185485) >>> 61816762)
def c66_7 : Bitmap 66 7 := certified (capBits (combine c65_7 c65_6) 158185485) ((basis7 &&& ((1 <<< 61816762)-1)) ||| (upper66_7 <<< 61816762)) (by decide +kernel)
private noncomputable def ends66_8 : List ℕ := eval% (splitGaps ((proposal wt 66 8 220000000) >>> 61819709) 0 [(0,74088675)])
def c66_8 : Bitmap 66 8 := certified (capBits (combine c65_8 c65_7) 220000000) ((basis8 &&& ((1 <<< 61819709)-1)) ||| (((1 <<< 74088675)-1) <<< 61819709) ||| ((ends66_8[1]?.getD 0) <<< 135908384)) (by decide +kernel)
def c67_5 : Bitmap 67 5 := certified (capBits (combine c66_5 (zeroBits 66 4)) 10504826) ((basis5 &&& ((1 <<< 10504827)-1))) (by decide +kernel)
private noncomputable def upper67_6 : ℕ := eval% ((proposal wt 67 6 86092854) >>> 64698593)
def c67_6 : Bitmap 67 6 := certified (capBits (combine c66_6 c66_5) 86092854) ((basis6 &&& ((1 <<< 64698593)-1)) ||| (upper67_6 <<< 64698593)) (by decide +kernel)
private noncomputable def upper67_7 : ℕ := eval% ((proposal wt 67 7 155302488) >>> 64699759)
def c67_7 : Bitmap 67 7 := certified (capBits (combine c66_7 c66_6) 155302488) ((basis7 &&& ((1 <<< 64699759)-1)) ||| (upper67_7 <<< 64699759)) (by decide +kernel)
private noncomputable def ends67_8 : List ℕ := eval% (splitGaps ((proposal wt 67 8 220000000) >>> 64702706) 0 [(0,80619758)])
def c67_8 : Bitmap 67 8 := certified (capBits (combine c66_8 c66_7) 220000000) ((basis8 &&& ((1 <<< 64702706)-1)) ||| (((1 <<< 80619758)-1) <<< 64702706) ||| ((ends67_8[1]?.getD 0) <<< 145322464)) (by decide +kernel)
def c68_6 := capBits (combine c67_6 c67_5) 75202338
def c68_7 := capBits (combine c67_7 c67_6) 150790366
def c68_8 := capBits (combine c67_8 c67_7) 220000000
def c69_6 := capBits (combine c68_6 (zeroBits 68 5)) 63758311
private noncomputable def upper69_7 : ℕ := eval% ((proposal wt 69 7 144411972) >>> 75590275)
def c69_7 : Bitmap 69 7 := certified (capBits (combine c68_7 c68_6) 144411972) ((basis7 &&& ((1 <<< 75590275)-1)) ||| (upper69_7 <<< 75590275)) (by decide +kernel)
private noncomputable def ends69_8 : List ℕ := eval% (splitGaps ((proposal wt 69 8 220000000) >>> 75593222) 0 [(0,102765706)])
def c69_8 : Bitmap 69 8 := certified (capBits (combine c68_8 c68_7) 220000000) ((basis8 &&& ((1 <<< 75593222)-1)) ||| (((1 <<< 102765706)-1) <<< 75593222) ||| ((ends69_8[1]?.getD 0) <<< 178358928)) (by decide +kernel)
def c70_6 : Bitmap 70 6 := certified (capBits (combine c69_6 (zeroBits 69 5)) 53376602) ((basis6 &&& ((1 <<< 53376603)-1))) (by decide +kernel)
private noncomputable def upper70_7 : ℕ := eval% ((proposal wt 70 7 139346339) >>> 80655908)
def c70_7 : Bitmap 70 7 := certified (capBits (combine c69_7 c69_6) 139346339) ((basis7 &&& ((1 <<< 80655908)-1)) ||| (upper70_7 <<< 80655908)) (by decide +kernel)
private noncomputable def ends70_8 : List ℕ := eval% (splitGaps ((proposal wt 70 8 220000000) >>> 80658855) 0 [(0,111356153)])
def c70_8 : Bitmap 70 8 := certified (capBits (combine c69_8 c69_7) 220000000) ((basis8 &&& ((1 <<< 80658855)-1)) ||| (((1 <<< 111356153)-1) <<< 80658855) ||| ((ends70_8[1]?.getD 0) <<< 192015008)) (by decide +kernel)
private noncomputable def upper71_7 : ℕ := eval% ((proposal wt 71 7 134030263) >>> 85971984)
def c71_7 : Bitmap 71 7 := certified (capBits (combine c70_7 c70_6) 134030263) ((basis7 &&& ((1 <<< 85971984)-1)) ||| (upper71_7 <<< 85971984)) (by decide +kernel)
private noncomputable def ends71_8 : List ℕ := eval% (splitGaps ((proposal wt 71 8 220000000) >>> 85974931) 0 [(0,121850749)])
def c71_8 : Bitmap 71 8 := certified (capBits (combine c70_8 c70_7) 220000000) ((basis8 &&& ((1 <<< 85974931)-1)) ||| (((1 <<< 121850749)-1) <<< 85974931) ||| ((ends71_8[1]?.getD 0) <<< 207825680)) (by decide +kernel)
private noncomputable def ends72_8 : List ℕ := eval% (splitGaps ((proposal wt 72 8 220000000) >>> 89662122) 0 [(0,130337878)])
def c72_8 : Bitmap 72 8 := certified (capBits (combine c71_8 c71_7) 220000000) ((basis8 &&& ((1 <<< 89662122)-1)) ||| (((1 <<< 130337878)-1) <<< 89662122) ||| ((ends72_8[1]?.getD 0) <<< 220000000)) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem actual_72_8_15976560 : Good wt ⟨72,8,15976560,220000000⟩ := cell_band c72_8.valid (by decide +kernel)
theorem prefix72 : Good weight ⟨72,8,15976560,220000000⟩ := actual_72_8_15976560
end
end FourthQuotientCount.DAG.Audit.Data.BroadSeeds


namespace FourthBroadStrict

def forceNat {β : Type} (x : ℕ) (ret : ℕ → β) : β :=
  match x with
  | 0 => ret 0
  | n+1 => ret (n+1)

def cut (x endAt : ℕ) : ℕ :=
  if x >>> endAt = 0 then x else x &&& ((1 <<< endAt)-1)

def merged {β : Type} (w endAt a b : ℕ) (ret : ℕ → β) : β :=
  if endAt=0 then ret 0 else
  forceNat (cut a endAt) (fun x =>
    if endAt≤w then ret x else
    forceNat (cut b (endAt-w)) (fun y =>
      forceNat (x ||| (y <<< w)) ret))

def build {β : Type} (w : ℕ) : List ℕ → ℕ → List ℕ → List ℕ → (List ℕ → β) → β
  | [], _, _, acc, ret => ret acc.reverse
  | c::cs, lower, old, acc, ret =>
    let upper := old.headD 0
    merged w c upper lower (fun x => build w cs upper old.tail (x::acc) ret)

def run {β : Type} : List (ℕ × List ℕ) → List ℕ → (List ℕ → β) → β
  | [], old, ret => ret old
  | (w,cs)::rest, old, ret =>
    build w cs 1 old.tail [1] (fun new => run rest new ret)

def check (steps : List (ℕ × List ℕ)) (k lo hi : ℕ) := run steps [1] fun rows =>
  let needed := (1 <<< (hi+1-lo))-1
  decide (((rows[k]?.getD 0 >>> lo) &&& needed) = needed)
end FourthBroadStrict

namespace FourthBroadStrict
open Finset FourthQuotientCount FourthQuotientCount.DAG FourthQuotientCount.DAG.Cells

def field (r : List ℕ) (k : ℕ) : ℕ := r[k]?.getD 0

@[simp] theorem force_eq {β : Type} (x : ℕ) (ret : ℕ → β) : forceNat x ret = ret x := by
  cases x <;> rfl

def value (w c a b : ℕ) :=
  if c=0 then 0 else if c≤w then cut a c else cut a c ||| (cut b (c-w) <<< w)

theorem merged_eq {β : Type} (w c a b : ℕ) (ret : ℕ → β) :
    merged w c a b ret = ret (value w c a b) := by
  by_cases h : c=0 <;> by_cases z : c≤w <;> simp [merged,value,h,z]

def cells (w : ℕ) : List ℕ → ℕ → List ℕ → List ℕ
  | [], _, _ => []
  | c::cs, lower, old => value w c (old.headD 0) lower :: cells w cs (old.headD 0) old.tail

theorem build_eq {β : Type} (w : ℕ) (cs : List ℕ) (lower : ℕ) (old acc : List ℕ)
    (ret : List ℕ → β) : build w cs lower old acc ret = ret (acc.reverse ++ cells w cs lower old) := by
  induction cs generalizing lower old acc with
  | nil => simp [build,cells]
  | cons c cs ih => simp [build,cells,merged_eq,ih,List.append_assoc]

def plain : List (ℕ × List ℕ) → List ℕ → List ℕ
  | [], old => old
  | (w,cs)::steps, old => plain steps (1 :: cells w cs 1 old.tail)

theorem run_eq {β : Type} (steps : List (ℕ × List ℕ)) (old : List ℕ) (ret : List ℕ → β) :
    run steps old ret = ret (plain steps old) := by
  induction steps generalizing old with
  | nil => rfl
  | cons a steps ih => obtain ⟨w,cs⟩ := a; simp [run,plain,build_eq,ih]

def aligned (w : ℕ → ℕ) : ℕ → List (ℕ × List ℕ) → Bool
  | _, [] => true
  | n, (a,_)::xs => decide (a=w n) && aligned w (n+1) xs

theorem cut_ok {w : ℕ → ℕ} {n k x : ℕ} (hx : CellOK w n k x) (c : ℕ) :
    CellOK w n k (cut x c) := by
  unfold cut
  split
  · exact hx
  · intro q h
    simp only [Nat.testBit_land,Bool.and_eq_true] at h
    exact hx q h.1

theorem value_ok {w : ℕ → ℕ} {n k a b : ℕ} (left : CellOK w n (k+1) a)
    (below : CellOK w n k b) (c : ℕ) : CellOK w (n+1) (k+1) (value (w n) c a b) := by
  unfold value
  split
  · exact cell_empty _ _ _
  · split
    · intro q h
      exact on_larger_prefix (Nat.le_succ _) (cut_ok left c q h)
    · exact cell_step_plain w n k _ _ (cut_ok left _) (cut_ok below _)

theorem head_eq (xs : List ℕ) : xs.headD 0 = field xs 0 := by cases xs <;> rfl

theorem field_tail (xs : List ℕ) (i : ℕ) : field xs.tail i = field xs (i+1) := by
  cases xs <;> rfl

theorem cells_ok {w : ℕ → ℕ} {n : ℕ} (cs : List ℕ) (j : ℕ) (lower : ℕ) (old : List ℕ)
    (low : CellOK w n j lower) (tail : ∀ i, CellOK w n (j+i+1) (field old i)) :
    ∀ i, CellOK w (n+1) (j+i+1) (field (cells (w n) cs lower old) i) := by
  induction cs generalizing j lower old with
  | nil =>
    intro i
    exact cell_empty _ _ _
  | cons c cs ih =>
    intro i
    cases i with
    | zero =>
      have h : CellOK w n (j+1) (old.headD 0) := by rw [head_eq]; simpa only [Nat.add_zero] using tail 0
      exact value_ok h low c
    | succ i =>
      have h : CellOK w n (j+1) (old.headD 0) := by rw [head_eq]; simpa only [Nat.add_zero] using tail 0
      have more (s : ℕ) : CellOK w n (j+1+s+1) (field old.tail s) := by
        rw [field_tail]
        simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using tail (s+1)
      have res := ih (j+1) (old.headD 0) old.tail h more i
      simpa [cells,field,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using res

def valid (w : ℕ → ℕ) (n : ℕ) (row : List ℕ) := ∀ k, CellOK w n k (field row k)

theorem next_ok {w : ℕ → ℕ} {n : ℕ} {old : List ℕ} (h : valid w n old) (cs : List ℕ) :
    valid w (n+1) (1::cells (w n) cs 1 old.tail) := by
  intro k
  cases k with
  | zero => exact cell_unit _ _
  | succ k =>
    have tail (i : ℕ) : CellOK w n (0+i+1) (field old.tail i) := by
      simpa [field_tail] using h (i+1)
    simpa only [Nat.zero_add,field,List.getElem?_cons_succ] using cells_ok cs 0 1 old.tail (cell_unit w n) tail k

theorem plain_ok (w : ℕ → ℕ) (ss : List (ℕ × List ℕ)) (n : ℕ) (old : List ℕ)
    (h : valid w n old) (hw : aligned w n ss=true) : valid w (n+ss.length) (plain ss old) := by
  induction ss generalizing n old with
  | nil => simpa [plain] using h
  | cons it ss ih =>
    obtain ⟨x,cs⟩ := it
    simp only [aligned,Bool.and_eq_true,decide_eq_true_eq] at hw
    rcases hw with ⟨rfl,hs⟩
    simpa [plain,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (n+1) _ (next_ok h cs) hs

theorem good (w : ℕ → ℕ) (ss : List (ℕ × List ℕ)) (k lo hi : ℕ)
    (align : aligned w 0 ss=true) (h : check ss k lo hi=true) :
    Good w ⟨ss.length,k,lo,hi⟩ := by
  have init : valid w 0 [1] := by
    intro i
    cases i with
    | zero => exact cell_unit _ _
    | succ i => exact cell_empty _ _ _
  have table : valid w ss.length (plain ss [1]) := by simpa using plain_ok w ss 0 [1] init align
  apply cell_band (table k)
  simpa only [check,run_eq,fullMask,field,Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod] using h
end FourthBroadStrict

namespace FourthBroadStrict
def st51Short : List (ℕ × List ℕ) := [
  (10,[11,0,0,0,0,0,0,0,0,0,0]),
  (61,[62,72,0,0,0,0,0,0,0,0,0]),
  (119,[120,181,191,0,0,0,0,0,0,0,0]),
  (348,[349,468,529,539,0,0,0,0,0,0,0]),
  (543,[544,892,1011,1072,1082,0,0,0,0,0,0]),
  (1166,[1167,1710,2058,2177,2238,2248,0,0,0,0,0]),
  (2947,[2948,4114,4657,5005,5124,5185,5195,0,0,0,0]),
  (3848,[3849,6796,7962,8505,8853,8972,9033,9043,0,0,0]),
  (7809,[7810,11658,14605,15771,16314,16662,16781,16842,16852,0,0]),
  (11774,[11775,19584,23432,26379,27545,28088,28436,28555,28616,28626,0]),
  (14245,[14246,26020,33829,37677,40624,41790,42333,42681,42800,42861,42871]),
  (20332,[20333,34578,46352,54161,58009,60956,62122,62665,63013,63132,63193]),
  (32877,[32878,53210,67455,79229,87038,90886,93833,94999,95542,95890,96009]),
  (50489,[50490,83367,103699,117944,129718,137527,141375,144322,145488,146031,146379]),
  (57691,[57692,108181,141058,161390,175635,187409,195218,199066,202013,203179,203722]),
  (83963,[83964,141655,192144,225021,245353,259598,271372,279181,283029,285976,287142]),
  (105882,[105883,189846,247537,298026,330903,351235,365480,377254,385063,388911,391858]),
  (118326,[118327,224209,308172,365863,416352,449229,469561,483806,495580,503389,507237]),
  (162292,[162293,280619,386501,470464,528155,578644,611521,631853,646098,657872,665681]),
  (197743,[197744,360036,478362,584244,668207,725898,776387,809264,829596,843841,855615]),
  (261426,[45986,459170,621462,739788,845670,929633,987324,1037813,1070690,1091022,1105267]),
  (368872,[0,414858,828042,990334,1108660,1214542,1298505,1356196,1406685,1439562,1459894]),
  (433585,[0,0,848443,1261627,1423919,1542245,1648127,1732090,1789781,1840270,1873147]),
  (468962,[0,0,0,1317405,1730589,1892881,2011207,2117089,2201052,2258743,2309232]),
  (546165,[0,0,0,0,1863570,2276754,2439046,2557372,2663254,2747217,2804908]),
  (588159,[0,0,0,0,398044,2451729,2864913,3027205,3145531,3251413,3335376]),
  (679364,[0,0,0,0,0,1077408,3131093,3544277,3706569,3824895,3930777]),
  (1083936,[0,0,0,0,0,0,2161344,4215029,4628213,4790505,4908831]),
  (1227083,[0,0,0,0,0,0,1222237,3388427,5442112,5855296,6017588]),
  (1467814,[0,0,0,0,0,0,158496,2690051,4856241,6909926,7323110]),
  (1555421,[0,0,0,0,0,0,0,1713917,4245472,6411662,8465347]),
  (2053685,[0,0,0,0,0,0,0,826303,3767602,6299157,8465347]),
  (2166190,[0,0,0,0,0,0,0,0,2992493,5933792,8465347]),
  (2531555,[0,0,0,0,0,0,0,0,2283230,5524048,8465347]),
  (2941299,[0,0,0,0,0,0,0,0,1492258,5224529,8465347]),
  (3240818,[0,0,0,0,0,0,0,0,455469,4733076,8465347]),
  (3732271,[0,0,0,0,0,0,0,0,0,4187740,8465347]),
  (4277607,[0,0,0,0,0,0,0,0,0,3993334,8465347]),
  (4472013,[0,0,0,0,0,0,0,0,0,2920083,8465347]),
  (5545264,[0,0,0,0,0,0,0,0,0,2684147,8465347]),
  (5781200,[0,0,0,0,0,0,0,0,0,2189770,8465347]),
  (6275577,[0,0,0,0,0,0,0,0,0,1931017,8465347]),
  (6534330,[0,0,0,0,0,0,0,0,0,206516,8465347]),
  (8258831,[0,0,0,0,0,0,0,0,0,0,8465347]),
  (10304056,[0,0,0,0,0,0,0,0,0,0,8465347]),
  (11063491,[0,0,0,0,0,0,0,0,0,0,8465347]),
  (11458577,[0,0,0,0,0,0,0,0,0,0,8465347]),
  (12280398,[0,0,0,0,0,0,0,0,0,0,8465347]),
  (13595036,[0,0,0,0,0,0,0,0,0,0,8465347]),
  (14055844,[0,0,0,0,0,0,0,0,0,0,8465347]),
  (16538025,[0,0,0,0,0,0,0,0,0,0,8465347])]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem ok51Short : check st51Short 11 1796974 8465346 = true := by decide +kernel
end FourthBroadStrict

namespace FourthBroadStrict
open FourthQuotientCount.DAG FourthQuotientCount.DAG.Audit.Data

theorem smallSeed : Good weight ⟨51,11,1796974,8465346⟩ := by
  have len : st51Short.length=51 := by decide +kernel
  have ok : aligned weight 0 st51Short=true := by decide +kernel
  simpa only [len] using good weight st51Short 11 1796974 8465346 ok ok51Short
end FourthBroadStrict

namespace FourthQuotientCount.DAG.Audit.Two
open Finset
theorem both : (∀ m : ℕ, 467910329514 ≤ m → m ≤ 935669206554 →
    ∃ s ⊆ (823 : ℕ).primesLE, m=∑ p ∈ s,p^4) ∧ (∀ m : ℕ, 340250525752 < m → m < 467910329514 →
    (¬ (∃ k q e : ℕ, 5 ≤ k ∧ k ≤ 8 ∧ (e=81 ∨ e=706) ∧
      (if k ≤ 6 then 1417710522 else 1417710521) ≤ q ∧ q ≤ (if k=5 then 1528486176 else if k=6 then 1659379393 else if k=7 then 1803159181 else 1949626369) ∧ m=240*q+k+e)) →
    ∃ s ⊆ (827 : ℕ).primesLE, m=∑ p ∈ s,p^4) := CompactRoutes.finite_coverage ⟨FourthBroadStrict.smallSeed, Data.BroadSeeds.prefix72⟩
end FourthQuotientCount.DAG.Audit.Two

theorem OMA.solution : OMA.R_oeis_a121571_R1_H2_R1.H2 :=
  FourthQuotientCount.DAG.Audit.Two.both.2
