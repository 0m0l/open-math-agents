import OMAReductions.R_oeis_a360633_R1_H2_R1
import Mathlib

/-!
# A lower-interval test for the static overshoot inequality

Credit: @William7743 with OpenAI Codex. Problem by Rémy Sigrist,
https://oeis.org/A360633 , project formalization by @max-otc.
This addresses H1 of @Valdemar1703's static reduction (PR 324962).
The prime assignment rule and the observation that a counterexample
forces all primes in [m,2m) onto the first axis are from that work.
Earlier reductions include @pankovpv's R1 and the approach of @diptobiswas.

Both new questions use just a prefix A,B below m. Put P equal to the
number of primes from m through 2m-1. Form the set F of products of two
A labels in this band which are absent from the prefix product table AB.
Every member of F must itself be a label in any completion. At most one
member per smaller factor can go to the second axis, by product uniqueness.
Thus at least |F|-|D| must go to the first axis, where D counts the
nonunit A labels whose square is below 2m. This adds a composite term to
the prime test. The subtraction is truncated at zero.

H1 asks for a relative bound on the two sizes. H2 asks for a lower bound
on P plus the composite term in a prefix where the second side is at least
as large. These are sufficient estimates, open here for m above 100.

The finite prefix result through 100 is unconditional. The kernel checks
a search through 80 and explicit lists of prime witnesses. Theorem walk
shows that every legal prefix follows a checked branch. The discrepancy
can increase only at a nonprime position. This gives the final twenty
cases from a short interval count. No external data file is used.
-/

/-!
# Basic facts about product rectangles
-/

namespace AxisLift
open Finset
open scoped BigOperators

variable {N m p q K L d x y : ℕ} {U V : Finset ℕ}

variable (us : U ⊆ Ico 1 N) (vs : V ⊆ Ico 1 N)
    (cov : ∀ n ∈ Ico 1 N, ∃ u ∈ U, ∃ v ∈ V, u*v=n)
    (uniq : ∀ u ∈ U, ∀ v ∈ V, ∀ a ∈ U, ∀ b ∈ V, u*v=a*b → u=a ∧ v=b)

include cov in
lemma units (large : 1 < N) : 1 ∈ U ∧ 1 ∈ V := by
  obtain ⟨a,am,b,bm,h⟩ := cov 1 (mem_Ico.mpr ⟨le_rfl,large⟩)
  have ha : a=1 := Nat.dvd_one.mp ⟨b,h.symm⟩
  have hb : b=1 := Nat.dvd_one.mp ⟨a,by rw [mul_comm,h]⟩
  exact ⟨ha ▸ am,hb ▸ bm⟩

include uniq in
lemma swap_unique :
    ∀ v ∈ V, ∀ u ∈ U, ∀ b ∈ V, ∀ a ∈ U, v*u=b*a → v=b ∧ u=a := by
  intro v vm u um b bm a am eq
  rw [mul_comm v,mul_comm b] at eq
  exact (uniq u um v vm a am b bm eq).symm

include uniq in
lemma overlap (ou : 1 ∈ U) (ov : 1 ∈ V) (xu : x ∈ U) (xv : x ∈ V) : x=1 :=
  (uniq _ xu _ ov _ ou _ xv (by simp)).1

end AxisLift

/-!
# Forced composite rows after truncating a product table at half its size
-/

namespace AxisLift
open Finset
open scoped BigOperators

variable {N m p q K L d x y : ℕ} {U V : Finset ℕ}

variable (us : U ⊆ Ico 1 N) (vs : V ⊆ Ico 1 N)
    (cov : ∀ n ∈ Ico 1 N, ∃ u ∈ U, ∃ v ∈ V, u*v=n)
    (uniq : ∀ u ∈ U, ∀ v ∈ V, ∀ a ∈ U, ∀ b ∈ V, u*v=a*b → u=a ∧ v=b)

include cov in
lemma uncovered (small : 0 < x) (ub : x < N) (half : N ≤ 2*m)
    (hole : ¬ ∃ u ∈ U, u < m ∧ ∃ v ∈ V, v < m ∧ u*v=x) : x ∈ U ∨ x ∈ V := by
  obtain ⟨u,um,v,vm,eq⟩ := cov x (mem_Ico.mpr ⟨small,ub⟩)
  by_cases a : u=1
  · rw [a,one_mul] at eq
    exact .inr (eq ▸ vm)
  by_cases b : v=1
  · rw [b,mul_one] at eq
    exact .inl (eq ▸ um)
  have up : 2 ≤ u := by
    by_contra! bad
    rw [show u=0 by omega,zero_mul] at eq
    omega
  have vp : 2 ≤ v := by
    by_contra! bad
    rw [show v=0 by omega,mul_zero] at eq
    omega
  have lu := Nat.mul_le_mul_left u vp
  have lv := Nat.mul_le_mul_right v up
  exact (hole ⟨u,um,by omega,v,vm,by omega,eq⟩).elim

include uniq in
lemma one_per_row {D F : Finset ℕ} (hit : ∀ n ∈ F, n ∈ V ∧ ∃ d ∈ D, ∃ a ∈ U, n=d*a) :
    F.card ≤ D.card := by
  have pick (n : ℕ) (nm : n ∈ F) := (hit n nm).2
  choose! row ok using pick
  refine card_le_card_of_injOn row (fun n nm => (ok n nm).1) ?_
  intro n nm l lm eq
  obtain ⟨a,am,an⟩ := (ok n nm).2
  obtain ⟨b,bm,bl⟩ := (ok l lm).2
  exact (uniq _ bm _ (hit n nm).1 _ am _ (hit l lm).1
    (by rw [an,bl,eq];ring)).2

include cov uniq in
theorem composite_floor {D F : Finset ℕ} (half : N ≤ 2*m)
    (spec : ∀ x ∈ F, m ≤ x ∧ x < N ∧ ¬ x.Prime ∧
      (¬ ∃ u ∈ U, u < m ∧ ∃ v ∈ V, v < m ∧ u*v=x) ∧ ∃ d ∈ D, ∃ a ∈ U, x=d*a) :
    F.card - D.card ≤ (U.filter fun a => m ≤ a ∧ ¬a.Prime).card := by
  let J := U.filter fun a => m ≤ a ∧ ¬a.Prime
  have extra : (F \ J).card ≤ D.card := by
    apply one_per_row uniq
    intro x xm
    obtain ⟨fm,out⟩ := mem_sdiff.mp xm
    obtain ⟨lb,ub,comp,miss,row⟩ := spec x fm
    have nu : x ∉ U := fun h => out (mem_filter.mpr ⟨h,lb,comp⟩)
    exact ⟨(uncovered cov (by omega) ub half miss).resolve_left nu,row⟩
  have r := card_sdiff_add_card_inter F J
  have a : (F ∩ J).card ≤ J.card := card_le_card inter_subset_right
  change F.card-D.card ≤ J.card
  omega

lemma square_row {u v : ℕ} (up : 1 < u) (vp : 1 < v) (uv : u*v<N) :
    (u ≤ (N-1).sqrt ∨ v ≤ (N-1).sqrt) ∧ ¬ (u*v).Prime := by
  constructor
  · rcases le_total u v with e|e
    · exact .inl (Nat.le_sqrt.mpr ((Nat.mul_le_mul_left _ e).trans (by omega)))
    exact .inr (Nat.le_sqrt.mpr ((Nat.mul_le_mul_right _ e).trans (by omega)))
  intro prime
  have c := (Nat.dvd_prime prime).mp (show u ∣ u*v from dvd_mul_right u v)
  have t := Nat.mul_lt_mul_of_pos_left vp (by omega : 0 < u)
  rw [mul_one] at t
  omega

end AxisLift

/-!
# A prefix score for the next interval of unassigned labels
-/

namespace AxisLift
open Finset
open scoped BigOperators

variable {N m p q K L d x y : ℕ} {U V : Finset ℕ}

lemma count_separate {A : Finset ℕ} {m : ℕ}
    (all : ∀ p : ℕ, m ≤ p → p < 2*m → p.Prime → p ∈ A) :
    (A.filter (· < m)).card + ((Ico m (2*m)).filter Nat.Prime).card +
      (A.filter fun a => m ≤ a ∧ ¬a.Prime).card ≤ A.card := by
  let S := A.filter (· < m)
  let P := (Ico m (2*m)).filter Nat.Prime
  let C := A.filter fun a => m ≤ a ∧ ¬a.Prime
  have sp : Disjoint S P := by
    apply disjoint_left.mpr
    intro x xs xp
    exact (mem_filter.mp xs).2.not_ge (mem_Ico.mp (mem_filter.mp xp).1).1
  have d : Disjoint (S ∪ P) C := by
    apply disjoint_left.mpr
    intro x xh xc
    obtain ⟨_,l,b⟩ := mem_filter.mp xc
    rcases mem_union.mp xh with hs|hp
    · exact (mem_filter.mp hs).2.not_ge l
    exact b (mem_filter.mp hp).2
  change S.card+P.card+C.card ≤ A.card
  rw [← card_union_of_disjoint sp,← card_union_of_disjoint d]
  apply card_le_card
  intro x xm
  rcases mem_union.mp xm with xh|xc
  · rcases mem_union.mp xh with xs|xp
    · exact (mem_filter.mp xs).1
    obtain ⟨iv,pr⟩ := mem_filter.mp xp
    exact all x (mem_Ico.mp iv).1 (mem_Ico.mp iv).2 pr
  exact (mem_filter.mp xc).1

theorem extension_floor
    (cov : ∀ n ∈ Ico 1 (2*m), ∃ u ∈ U, ∃ v ∈ V, u*v=n)
    (uniq : ∀ u ∈ U, ∀ v ∈ V, ∀ a ∈ U, ∀ b ∈ V, u*v=a*b → u=a ∧ v=b)
    (all : ∀ p : ℕ, m ≤ p → p < 2*m → p.Prime → p ∈ U) :
    let A := U.filter (· < m)
    let B := V.filter (· < m)
    let D := A.filter fun d => 1 < d ∧ d ≤ (2*m-1).sqrt
    let F := (Ico m (2*m)).filter fun x =>
      (∃ a ∈ A, ∃ b ∈ A, a*b=x) ∧ ¬ ∃ a ∈ A, ∃ b ∈ B, a*b=x
    A.card + ((Ico m (2*m)).filter Nat.Prime).card + (F.card-D.card) ≤ U.card := by
  intro A B D F
  apply le_trans _ (count_separate all)
  apply Nat.add_le_add_left
  apply composite_floor cov uniq le_rfl
  intro x xm
  obtain ⟨interval,⟨a,am,b,bm,rfl⟩,free⟩ := mem_filter.mp xm
  obtain ⟨low,up⟩ := mem_Ico.mp interval
  obtain ⟨au,al⟩ := mem_filter.mp am
  obtain ⟨bu,bl⟩ := mem_filter.mp bm
  have ag : 1 < a := by
    by_contra! le
    have t := Nat.mul_le_mul_right b le
    omega
  have bg : 1 < b := by
    by_contra! le
    have t := Nat.mul_le_mul_left a le
    omega
  obtain ⟨small,comp⟩ := square_row ag bg up
  refine ⟨low,up,comp,?_,?_⟩
  · rintro ⟨u,um,ul,v,vm,vl,e⟩
    exact free ⟨u,mem_filter.mpr ⟨um,ul⟩,v,mem_filter.mpr ⟨vm,vl⟩,e⟩
  rcases small with s|s
  · exact ⟨a,mem_filter.mpr ⟨am,ag,s⟩,b,bu,rfl⟩
  exact ⟨b,mem_filter.mpr ⟨bm,bg,s⟩,a,au,mul_comm _ _⟩

end AxisLift

/-!
# Only the smaller half is needed in the two count tests
-/

namespace AxisLift
open Finset
open scoped BigOperators

variable {N m p q K L d x y : ℕ} {U V : Finset ℕ}

lemma half_unique (uniq : ∀ u ∈ U, ∀ v ∈ V, ∀ a ∈ U, ∀ b ∈ V, u*v=a*b → u=a ∧ v=b) (m : ℕ) :
    ∀ u ∈ U.filter (· < m), ∀ v ∈ V.filter (· < m),
    ∀ a ∈ U.filter (· < m), ∀ b ∈ V.filter (· < m), u*v=a*b → u=a ∧ v=b := by
  intro u hu v hv a ha b hb
  exact uniq u (mem_filter.mp hu).1 v (mem_filter.mp hv).1
    a (mem_filter.mp ha).1 b (mem_filter.mp hb).1

theorem lower_suffices
    (cov : ∀ n ∈ Ico 1 (2*m), ∃ u ∈ U, ∃ v ∈ V, u*v=n)
    (uniq : ∀ u ∈ U, ∀ v ∈ V, ∀ a ∈ U, ∀ b ∈ V, u*v=a*b → u=a ∧ v=b)
    (rule : ∀ p : ℕ, p.Prime → p < 2*m →
      (p ∈ U ↔ (U.filter (· < p)).card ≤ (V.filter (· < p)).card))
    (estimate :
      let A := U.filter (· < m)
      let B := V.filter (· < m)
      let D := A.filter fun d => 1 < d ∧ d ≤ (2*m-1).sqrt
      let F := (Ico m (2*m)).filter fun x =>
        (∃ a ∈ A, ∃ b ∈ A, a*b=x) ∧ ¬ ∃ a ∈ A, ∃ b ∈ B, a*b=x
      B.card < A.card + ((Ico m (2*m)).filter Nat.Prime).card + (F.card-D.card)) :
    (V.filter (· < m)).card < U.card := by
  by_contra! fail
  have forced (p : ℕ) (ge : m ≤ p) (lt : p < 2*m) (hp : p.Prime) : p ∈ U := by
    apply (rule p hp lt).mpr
    apply (card_filter_le _ _).trans
    apply fail.trans
    exact card_le_card fun i h => mem_filter.mpr
      ⟨(mem_filter.mp h).1,((mem_filter.mp h).2).trans_le ge⟩
  exact fail.not_gt (estimate.trans_le (extension_floor cov uniq forced))

end AxisLift

/-!
# A replayable bit mask for a product rectangle
-/

namespace AxisLift
open Finset
open scoped BigOperators

variable {N m p q K L d x y : ℕ} {U V : Finset ℕ}

variable {A B : List ℕ} {i C : ℕ}
variable {row : ℕ → List ℕ → ℕ}
variable (rs : ∀ i B n, (row i B).testBit n=true ↔ ∃ v ∈ B, i*v=n)

lemma row_correct (i : ℕ) (B : List ℕ) (n : ℕ) :
    (B.foldr (fun v t => (1 <<< (i*v)) ||| t) (0:ℕ)).testBit n=true ↔
      ∃ v ∈ B, i*v=n := by
  induction B with
  | nil => simp
  | cons b B ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,
      Nat.testBit_two_pow,decide_eq_true_eq,ih]
    simp only [List.mem_cons]
    constructor
    · rintro (e|⟨v,vm,e⟩)
      · exact ⟨b,.inl rfl,e⟩
      exact ⟨v,.inr vm,e⟩
    rintro ⟨v,rfl|vm,e⟩
    · exact .inl e
    exact .inr ⟨v,vm,e⟩

lemma mask_swap
    (bits : ∀ n : ℕ, C.testBit n=true ↔ ∃ a ∈ A, ∃ b ∈ B, a*b=n) :
    ∀ n : ℕ, C.testBit n=true ↔ ∃ b ∈ B, ∃ a ∈ A, b*a=n := by
  intro n
  rw [bits]
  constructor <;> rintro ⟨a,am,b,bm,e⟩ <;> exact ⟨b,bm,a,am,(mul_comm _ _).trans e⟩

include rs in
lemma mask_new
    (bits : ∀ n : ℕ, C.testBit n=true ↔ ∃ a ∈ A, ∃ b ∈ B, a*b=n) (i : ℕ) :
    ∀ n : ℕ, (C ||| row i B).testBit n=true ↔ ∃ a ∈ (i::A), ∃ b ∈ B, a*b=n := by
  intro n
  rw [Nat.testBit_or,Bool.or_eq_true,bits,rs]
  simp only [List.mem_cons]
  constructor
  · rintro (⟨a,am,g⟩|g)
    · exact ⟨a,.inr am,g⟩
    exact ⟨i,.inl rfl,g⟩
  rintro ⟨a,rfl|am,g⟩
  · exact .inr g
  exact .inl ⟨a,am,g⟩

include rs in
lemma mask_free
    (uniq : ∀ u ∈ U, ∀ v ∈ V, ∀ a ∈ U, ∀ b ∈ V, u*v=a*b → u=a ∧ v=b)
    (ov : 1 ∈ V) (im : i ∈ U)
    (left : ∀ a, a ∈ A ↔ a ∈ U ∧ a < i)
    (right : ∀ b, b ∈ B ↔ b ∈ V ∧ b < i)
    (bits : ∀ n : ℕ, C.testBit n=true ↔ ∃ a ∈ A, ∃ b ∈ B, a*b=n) :
    C.testBit i=false ∧ C &&& row i B=0 := by
  constructor
  · apply Bool.eq_false_of_not_eq_true
    intro bad
    obtain ⟨a,am,b,bm,e⟩ := (bits i).mp bad
    obtain ⟨au,lt⟩ := (left a).mp am
    have same := (uniq _ au _ ((right b).mp bm).1 _ im _ ov (by rw [e,mul_one])).1
    omega
  apply Nat.eq_of_testBit_eq
  intro n
  rw [Nat.testBit_and,Nat.zero_testBit]
  apply Bool.eq_false_of_not_eq_true
  rw [Bool.and_eq_true,bits,rs]
  rintro ⟨⟨a,am,b,bm,e⟩,v,vm,f⟩
  obtain ⟨au,lt⟩ := (left a).mp am
  have same := (uniq _ au _ ((right b).mp bm).1 _ im _ ((right v).mp vm).1
    (e.trans f.symm)).1
  omega

end AxisLift

/-!
# An exact certificate for all feasible finite prefixes
-/

namespace AxisLift
open Finset
open scoped BigOperators

variable {N m p q K L d x y : ℕ} {U V : Finset ℕ}

variable {A B : List ℕ} {i C : ℕ}

lemma list_len (ha : A.Nodup) (left : ∀ a, a ∈ A ↔ a ∈ U ∧ a < i) :
    (U.filter (· < i)).card=A.length := by
  have eq : U.filter (· < i)=A.toFinset := by
    ext a
    rw [mem_filter,List.mem_toFinset,left]
  rw [eq,List.toFinset_card_of_nodup ha]

lemma next_empty (left : ∀ a, a ∈ A ↔ a ∈ U ∧ a < i) (nu : i ∉ U) :
    ∀ a, a ∈ A ↔ a ∈ U ∧ a < i+1 := by
  intro a
  rw [left]
  by_cases e : a=i
  · subst a;simp [nu]
  have h : a < i+1 ↔ a < i := by omega
  rw [h]

lemma next_cons (ha : A.Nodup) (left : ∀ a, a ∈ A ↔ a ∈ U ∧ a < i) (iu : i ∈ U) :
    (i::A).Nodup ∧ ∀ a, a ∈ (i::A) ↔ a ∈ U ∧ a < i+1 := by
  refine ⟨List.nodup_cons.mpr ⟨fun h => (lt_irrefl i) ((left i).mp h).2,ha⟩,?_⟩
  intro a
  rw [List.mem_cons,left]
  by_cases e : a=i
  · subst a;simp [iu]
  have h : a < i+1 ↔ a < i := by omega
  simp [e,h]

lemma already_filled (cov : ∀ n ∈ Ico 1 m, ∃ u ∈ U, ∃ v ∈ V, u*v=n)
    (ip : 2 ≤ i) (il : i < m) (nu : i ∉ U) (nv : i ∉ V)
    (left : ∀ a, a ∈ A ↔ a ∈ U ∧ a < i)
    (right : ∀ b, b ∈ B ↔ b ∈ V ∧ b < i)
    (bits : ∀ n : ℕ, C.testBit n=true ↔ ∃ a ∈ A, ∃ b ∈ B, a*b=n) :
    C.testBit i=true := by
  obtain ⟨a,am,b,bm,eq⟩ := cov i (mem_Ico.mpr ⟨by omega,il⟩)
  have pos : 0 < i := by omega
  have au := Nat.le_of_dvd pos (show a ∣ i from ⟨b,eq.symm⟩)
  have bv := Nat.le_of_dvd pos (show b ∣ i from ⟨a,by rw [mul_comm,eq]⟩)
  have an : a ≠ i := fun e => nu (e ▸ am)
  have bn : b ≠ i := fun e => nv (e ▸ bm)
  exact (bits i).mpr ⟨a,(left _).mpr ⟨am,by omega⟩,b,(right _).mpr ⟨bm,by omega⟩,eq⟩

lemma data_good {w : List ℕ} {b : Bool}
    (h : ((!b || decide i.Prime) && decide w.Nodup &&
       w.all (fun p => decide (i ≤ p ∧ p < 2*i ∧ p.Prime))) = true) :
    (b=true → i.Prime) ∧ w.length ≤ ((Ico i (2*i)).filter Nat.Prime).card := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,List.all_eq_true] at h
  refine ⟨fun hb => (h.1.1).resolve_left (by simp [hb]),?_⟩
  rw [← List.toFinset_card_of_nodup h.1.2]
  apply card_le_card
  intro p pm
  obtain ⟨a,c,d⟩ := h.2 p (List.mem_toFinset.mp pm)
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨a,c⟩,d⟩

lemma list_start (sub : U ⊆ Ico 1 m) (one : 1 ∈ U) :
    ∀ a, a ∈ ([1] : List ℕ) ↔ a ∈ U ∧ a < 2 := by
  intro a
  rw [List.mem_singleton]
  constructor
  · rintro rfl
    exact ⟨one,by decide⟩
  rintro ⟨h,g⟩
  have := (mem_Ico.mp (sub h)).1
  omega

end AxisLift

/-!
# Inductive soundness for a finite prefix search
-/

namespace AxisLift
open Finset
open scoped BigOperators

variable {N m p q K L d x y : ℕ} {U V : Finset ℕ}

variable {row : ℕ → List ℕ → ℕ}
    {go : List (ℕ × List ℕ × Bool) → List ℕ → List ℕ → ℕ → Bool}
    (rs : ∀ i B n, (row i B).testBit n=true ↔ ∃ v ∈ B, i*v=n)
    (step : ∀ i w flag l A B C,
      go ((i,w,flag)::l) A B C =
      (decide (B.length < A.length+w.length) &&
        if C.testBit i then go l A B C else
          (((flag && decide (B.length < A.length)) ||
            decide (C &&& row i B ≠ 0) || go l (i::A) B (C ||| row i B)) &&
           ((flag && decide (A.length ≤ B.length)) ||
            decide (C &&& row i A ≠ 0) || go l A (i::B) (C ||| row i A)))))

include rs step in
theorem walk {k i C : ℕ} {l : List (ℕ × List ℕ × Bool)} {A B : List ℕ}
    (cov : ∀ n ∈ Ico 1 m, ∃ u ∈ U, ∃ v ∈ V, u*v=n)
    (uniq : ∀ u ∈ U, ∀ v ∈ V, ∀ a ∈ U, ∀ b ∈ V, u*v=a*b → u=a ∧ v=b)
    (rule : ∀ p : ℕ, p.Prime → p < m →
      (p ∈ U ↔ (U.filter (· < p)).card ≤ (V.filter (· < p)).card))
    (ig : 2 ≤ i) (im : i ≤ m) (mk : m < i+k)
    (idx : l.map Prod.fst = List.range' i k)
    (data : ∀ r ∈ l, (r.2.2=true → r.1.Prime) ∧
      r.2.1.length ≤ min 4 ((Ico r.1 (2*r.1)).filter Nat.Prime).card)
    (ha : A.Nodup) (hb : B.Nodup)
    (left : ∀ a, a ∈ A ↔ a ∈ U ∧ a < i)
    (right : ∀ b, b ∈ B ↔ b ∈ V ∧ b < i)
    (bits : ∀ n : ℕ, C.testBit n=true ↔ ∃ a ∈ A, ∃ b ∈ B, a*b=n)
    (pass : go l A B C = true) :
    (V.filter (· < m)).card < (U.filter (· < m)).card + min 4 ((Ico m (2*m)).filter Nat.Prime).card := by
  induction l generalizing k i A B C with
  | nil =>
    have h := congrArg List.length idx
    simp only [List.length_map,List.length_nil,List.length_range'] at h
    omega
  | cons r l ih =>
    obtain ⟨j,w,f⟩ := r
    cases k with
    | zero => omega
    | succ k =>
      simp only [List.map_cons,List.range'_succ,List.cons.injEq] at idx
      obtain ⟨rfl,next⟩ := idx
      have okay : (f=true → j.Prime) ∧
          w.length ≤ min 4 ((Ico j (2*j)).filter Nat.Prime).card := data _ List.mem_cons_self
      rw [step,Bool.and_eq_true,decide_eq_true_eq] at pass
      obtain ⟨bd,test⟩ := pass
      have ca := list_len ha left
      have cb := list_len hb right
      by_cases last : j=m
      · subst m
        rw [ca,cb]
        exact bd.trans_le (Nat.add_le_add_left okay.2 A.length)
      have dnext := fun r h => data r (List.mem_cons_of_mem (j,w,f) h)
      obtain ⟨ou,ov⟩ := units cov (by omega)
      by_cases ju : j ∈ U
      · have nv : j ∉ V := fun jv => (by omega : j ≠ 1) (overlap uniq ou ov ju jv)
        obtain ⟨free,clear⟩ := mask_free rs uniq ov ju left right bits
        obtain ⟨na,nl⟩ := next_cons ha left ju
        have cmp : ¬ (f=true ∧ B.length < A.length) := by
          rintro ⟨trueFlag,gt⟩
          have le := (rule j (okay.1 trueFlag) (by omega)).mp ju
          omega
        simp only [free,Bool.false_eq_true,if_false,Bool.and_eq_true,Bool.or_eq_true,
          decide_eq_true_eq] at test
        exact ih (i:=j+1) (k:=k) (by omega) (by omega) (by omega) next dnext na hb nl (next_empty right nv) (mask_new rs bits j)
          (test.1.resolve_left (fun h => h.elim cmp fun bad => bad clear))
      by_cases jv : j ∈ V
      · obtain ⟨free,clear⟩ := mask_free rs (swap_unique uniq) ou jv right left (mask_swap bits)
        obtain ⟨nb,nr⟩ := next_cons hb right jv
        have cmp : ¬ (f=true ∧ A.length ≤ B.length) := by
          rintro ⟨trueFlag,le⟩
          exact ju ((rule j (okay.1 trueFlag) (by omega)).mpr (by omega))
        simp only [free,Bool.false_eq_true,if_false,Bool.and_eq_true,Bool.or_eq_true,
          decide_eq_true_eq] at test
        exact ih (i:=j+1) (k:=k) (by omega) (by omega) (by omega) next dnext ha nb (next_empty left ju) nr (mask_swap (mask_new rs (mask_swap bits) j))
          (test.2.resolve_left (fun h => h.elim cmp fun bad => bad clear))
      have done := already_filled cov ig (by omega) ju jv left right bits
      rw [if_pos done] at test
      exact ih (i:=j+1) (k:=k) (by omega) (by omega) (by omega) next dnext ha hb (next_empty left ju) (next_empty right jv) bits test

end AxisLift

/-!
# Exact coverage and effective prime discrepancy through 80
-/

namespace AxisLift
open Finset
open scoped BigOperators

variable {N m p q K L d x y : ℕ} {U V : Finset ℕ}

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1400000 in
theorem through80 (hm : 2 ≤ m) (lim : m ≤ 80)
    (us : U ⊆ Ico 1 m) (vs : V ⊆ Ico 1 m)
    (cov : ∀ n ∈ Ico 1 m, ∃ u ∈ U, ∃ v ∈ V, u*v=n)
    (uniq : ∀ u ∈ U, ∀ v ∈ V, ∀ a ∈ U, ∀ b ∈ V, u*v=a*b → u=a ∧ v=b)
    (rule : ∀ p : ℕ, p.Prime → p < m →
      (p ∈ U ↔ (U.filter (· < p)).card ≤ (V.filter (· < p)).card)) :
    V.card < U.card+min 4 ((Ico m (2*m)).filter Nat.Prime).card := by
  let row : ℕ → List ℕ → ℕ := fun x : ℕ => fun L : List ℕ => L.foldr (fun i t => (1 <<< (x*i)) ||| t) 0
  let ok := fun r : ℕ × List ℕ × Bool =>
    (!r.2.2 || decide r.1.Prime) && decide r.2.1.Nodup &&
      r.2.1.all (fun p => decide (r.1 ≤ p ∧ p < 2*r.1 ∧ p.Prime))
  let go := fun l : List (ℕ × List ℕ × Bool) =>
    l.foldr (fun r f (A B : List ℕ) (C : ℕ) =>
      let i := r.1
      decide (B.length < A.length+r.2.1.length) &&
      if C.testBit i then f A B C else
        (((r.2.2 && decide (B.length < A.length)) ||
          decide (C &&& row i B ≠ 0) || f (i::A) B (C ||| row i B)) &&
         ((r.2.2 && decide (A.length ≤ B.length)) ||
          decide (C &&& row i A ≠ 0) || f A (i::B) (C ||| row i A))))
      (fun _ _ _ => true)
  let L : List (ℕ × List ℕ × Bool) := [
    (2,[2,3],true), (3,[3,5],true), (4,[5,7],false),
    (5,[5,7],true), (6,[7,11],false), (7,[7,11],true),
    (8,[11,13],false), (9,[11,13],false), (10,[11,13],false),
    (11,[11,13],true), (12,[13,17],false), (13,[13,17],true),
    (14,[17,19],false), (15,[17,19],false), (16,[17,19],false),
    (17,[17,19],true), (18,[19,23],false), (19,[19,23],true),
    (20,[23,29],false), (21,[23,29],false), (22,[23,29],false),
    (23,[23,29],true), (24,[29,31],false), (25,[29,31],false),
    (26,[29,31],false), (27,[29,31],false), (28,[29,31,37],false),
    (29,[29,31,37],true), (30,[31,37,41],false), (31,[31,37,41],true),
    (32,[37,41,43],false), (33,[37,41,43],false), (34,[37,41,43],false),
    (35,[37,41,43],false), (36,[37,41,43],false), (37,[37,41,43],true),
    (38,[41,43,47],false), (39,[41,43,47],false), (40,[41,43,47],false),
    (41,[41,43,47],true), (42,[43,47,53],false), (43,[43,47,53],true),
    (44,[47,53,59],false), (45,[47,53,59],false), (46,[47,53,59],false),
    (47,[47,53,59],true), (48,[53,59,61],false), (49,[53,59,61],false),
    (50,[53,59,61,67],false), (51,[53,59,61,67],false), (52,[53,59,61,67],false),
    (53,[53,59,61,67],true), (54,[59,61,67,71],false), (55,[59,61,67,71],false),
    (56,[59,61,67,71],false), (57,[59,61,67,71],false), (58,[59,61,67,71],false),
    (59,[59,61,67,71],true), (60,[61,67,71,73],false), (61,[61,67,71,73],true),
    (62,[67,71,73,79],false), (63,[67,71,73,79],false), (64,[67,71,73,79],false),
    (65,[67,71,73,79],false), (66,[67,71,73,79],false), (67,[67,71,73,79],true),
    (68,[71,73,79,83],false), (69,[71,73,79,83],false), (70,[71,73,79,83],false),
    (71,[71,73,79,83],true), (72,[73,79,83,89],false), (73,[73,79,83,89],true),
    (74,[79,83,89,97],false), (75,[79,83,89,97],false), (76,[79,83,89,97],false),
    (77,[79,83,89,97],false), (78,[79,83,89,97],false), (79,[79,83,89,97],true),
    (80,[83,89,97,101],false)]
  have certified : L.map Prod.fst=List.range' 2 79 ∧ L.all ok = true := by
    unfold ok L
    decide +kernel
  have cap : L.all (fun r => decide (r.2.1.length ≤ 4)) = true := by
    unfold L
    decide +kernel
  have check : go L [1] [1] 2 = true := by
    unfold go row L
    decide +kernel

  obtain ⟨ou,ov⟩ := units cov hm
  have first : ∀ n : ℕ, Nat.testBit 2 n=true ↔
      ∃ a ∈ ([1] : List ℕ), ∃ b ∈ ([1] : List ℕ), a*b=n := by
    intro n
    have u := Nat.testBit_two_pow (n:=1) (m:=n)
    simp only [pow_one] at u
    simp [u,eq_comm]
  have un : U.filter (· < m) = U := filter_eq_self.mpr
    (fun _ um => (mem_Ico.mp (us um)).2)
  have vn : V.filter (· < m) = V := filter_eq_self.mpr
    (fun _ vm => (mem_Ico.mp (vs vm)).2)
  rw [← vn,← un]
  refine walk (row:=row) (go:=go) (k:=79) (i:=2) (l:=L)
    row_correct (by intros;rfl) cov uniq rule (by decide) hm (by omega)
    certified.1 ?_ (List.nodup_singleton 1) (List.nodup_singleton 1) (list_start us ou)
    (list_start vs ov) first check
  rintro ⟨i,w,f⟩ mem
  obtain ⟨flag,prime⟩ := data_good (i:=i) (w:=w) (b:=f)
    (List.all_eq_true.mp certified.2 (i,w,f) mem)
  have ww : w.length ≤ 4 := of_decide_eq_true (List.all_eq_true.mp cap (i,w,f) mem)
  exact ⟨flag,le_min ww prime⟩

end AxisLift


/-!
# A one-sided discrepancy propagates at unit cost only at composite positions
-/

namespace AxisLift
open Finset
open scoped BigOperators

variable {N m p q K L d x y : ℕ} {U V : Finset ℕ}

lemma card_step (A : Finset ℕ) (x : ℕ) :
    (A.filter (· < x+1)).card =
      (A.filter (· < x)).card + (if x ∈ A then 1 else 0) := by
  have eq : A.filter (· < x+1) =
      if x ∈ A then insert x (A.filter (· < x)) else A.filter (· < x) := by
    ext a
    by_cases e : a=x
    · subst a
      split <;> simp [*]
    have z : a < x+1 ↔ a < x := by omega
    split <;> simp only [mem_insert,mem_filter,e,false_or,z]
  rw [eq]
  split
  · exact card_insert_of_notMem (by simp)
  simp

lemma prime_step {t : ℕ} (tx : t ≤ x) :
    ((Ico t (x+1)).filter Nat.Prime).card =
      ((Ico t x).filter Nat.Prime).card+(if x.Prime then 1 else 0) := by
  have eq : Ico t (x+1) = insert x (Ico t x) := by
    ext a
    simp only [mem_insert,mem_Ico]
    omega
  rw [eq,filter_insert]
  split
  · exact card_insert_of_notMem (by simp)
  simp

theorem delay {t j : ℕ} (tg : 2 ≤ t) (tj : t ≤ j) (jm : j ≤ m)
    (cov : ∀ n ∈ Ico 1 m, ∃ u ∈ U, ∃ v ∈ V, u*v=n)
    (uniq : ∀ u ∈ U, ∀ v ∈ V, ∀ a ∈ U, ∀ b ∈ V, u*v=a*b → u=a ∧ v=b)
    (rule : ∀ p : ℕ, p.Prime → p < m →
      (p ∈ U ↔ (U.filter (· < p)).card ≤ (V.filter (· < p)).card)) :
    t + ((V.filter (· < j)).card-(U.filter (· < j)).card) +
        ((Ico t j).filter Nat.Prime).card ≤
      j + ((V.filter (· < t)).card-(U.filter (· < t)).card) := by
  obtain ⟨ou,ov⟩ := units cov (by omega)
  induction j, tj using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    have prior := ih (by omega)
    rw [card_step,card_step,prime_step h]
    by_cases p : j.Prime
    · rw [if_pos p]
      by_cases ju : j ∈ U
      · have nv : j ∉ V := fun v => (by omega : j ≠ 1) (overlap uniq ou ov ju v)
        rw [if_neg nv,if_pos ju]
        omega
      have nle := mt (rule j p jm).mpr ju
      rw [if_neg ju]
      split <;> omega
    rw [if_neg p]
    split_ifs <;> omega

lemma prime_sum {i j k : ℕ} (ij : i ≤ j) (jk : j ≤ k) :
    ((Ico i j).filter Nat.Prime).card+((Ico j k).filter Nat.Prime).card=
      ((Ico i k).filter Nat.Prime).card := by
  have d : Disjoint ((Ico i j).filter Nat.Prime) ((Ico j k).filter Nat.Prime) :=
    (Ico_disjoint_Ico_consecutive _ _ _).mono (filter_subset _ _) (filter_subset _ _)
  rw [← card_union_of_disjoint d,← filter_union,Ico_union_Ico_eq_Ico ij jk]

lemma prefix_bound {t : ℕ} (tm : t ≤ m)
    (us : U ⊆ Ico 1 m) (vs : V ⊆ Ico 1 m)
    (cov : ∀ n ∈ Ico 1 m, ∃ u ∈ U, ∃ v ∈ V, u*v=n)
    (uniq : ∀ u ∈ U, ∀ v ∈ V, ∀ a ∈ U, ∀ b ∈ V, u*v=a*b → u=a ∧ v=b)
    (rule : ∀ p : ℕ, p.Prime → p < m →
      (p ∈ U ↔ (U.filter (· < p)).card ≤ (V.filter (· < p)).card)) :
    let A := U.filter (· < t)
    let B := V.filter (· < t)
    A ⊆ Ico 1 t ∧ B ⊆ Ico 1 t ∧
    (∀ n ∈ Ico 1 t, ∃ u ∈ A, ∃ v ∈ B, u*v=n) ∧
    (∀ u ∈ A, ∀ v ∈ B, ∀ a ∈ A, ∀ b ∈ B, u*v=a*b → u=a ∧ v=b) ∧
    (∀ p : ℕ, p.Prime → p < t →
      (p ∈ A ↔ (A.filter (· < p)).card ≤ (B.filter (· < p)).card)) := by
  intro A B
  refine ⟨?_,?_,?_,half_unique uniq _,?_⟩
  · exact fun _ h => mem_Ico.mpr ⟨(mem_Ico.mp (us (mem_filter.mp h).1)).1,(mem_filter.mp h).2⟩
  · exact fun _ h => mem_Ico.mpr ⟨(mem_Ico.mp (vs (mem_filter.mp h).1)).1,(mem_filter.mp h).2⟩
  · intro n hn
    obtain ⟨pos,lt⟩ := mem_Ico.mp hn
    obtain ⟨u,hu,v,hv,e⟩ := cov n (mem_Ico.mpr ⟨pos,by omega⟩)
    have ul := Nat.le_of_dvd pos (show u ∣ n from ⟨v,e.symm⟩)
    have vl := Nat.le_of_dvd pos (show v ∣ n from ⟨u,by rw [mul_comm,e]⟩)
    exact ⟨u,mem_filter.mpr ⟨hu,by omega⟩,v,mem_filter.mpr ⟨hv,by omega⟩,e⟩
  intro p hp lo
  have cut (C : Finset ℕ) : (C.filter (· < t)).filter (· < p) = C.filter (· < p) := by
    ext i
    simp only [mem_filter]
    exact ⟨fun r => ⟨r.1.1,r.2⟩,fun r => ⟨⟨r.1,r.2.trans lo⟩,r.2⟩⟩
  dsimp only [A,B]
  rw [cut,cut,mem_filter,and_iff_left lo]
  exact rule _ hp (by omega)

end AxisLift

/-!
# The last twenty steps by a one-sided prime estimate
-/

namespace AxisLift
open Finset
open scoped BigOperators

variable {N m p q K L d x y : ℕ} {U V : Finset ℕ}

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
lemma prime_band (hm : 80 ≤ m) (up : m ≤ 100) :
    m+4 ≤ 80+((Ico 80 (2*m)).filter Nat.Prime).card := by
  let primes : List ℕ := [83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199]
  have ok : primes.Nodup ∧ primes.all (fun p => decide (80 ≤ p ∧ p.Prime))=true := by
    unfold primes
    decide +kernel
  have count : (List.range' 80 21).all
      (fun n => decide (n+4 ≤ 80+(primes.filter (fun p => decide (p<2*n))).length)) = true := by
    unfold primes
    decide +kernel
  have mem : m ∈ List.range' 80 21 := by
    rw [List.mem_range']
    exact ⟨m-80,by omega,by omega⟩
  have lower : m+4 ≤ 80+(primes.filter (fun p => decide (p<2*m))).length :=
    of_decide_eq_true (List.all_eq_true.mp count _ mem)
  have few := ok.1.filter (fun p => decide (p<2*m))
  rw [← List.toFinset_card_of_nodup few] at lower
  refine lower.trans (Nat.add_le_add_left (card_le_card ?_) _)
  intro p pm
  obtain ⟨p0,ne⟩ := List.mem_filter.mp (List.mem_toFinset.mp pm)
  have pr : 80 ≤ p ∧ p.Prime := of_decide_eq_true (List.all_eq_true.mp ok.2 _ p0)
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨pr.1,of_decide_eq_true ne⟩,pr.2⟩

theorem finite_prefix (hm : 2 ≤ m) (up : m ≤ 100)
    (us : U ⊆ Ico 1 m) (vs : V ⊆ Ico 1 m)
    (cov : ∀ n ∈ Ico 1 m, ∃ u ∈ U, ∃ v ∈ V, u*v=n)
    (uniq : ∀ u ∈ U, ∀ v ∈ V, ∀ a ∈ U, ∀ b ∈ V, u*v=a*b → u=a ∧ v=b)
    (rule : ∀ p : ℕ, p.Prime → p < m →
      (p ∈ U ↔ (U.filter (· < p)).card ≤ (V.filter (· < p)).card)) :
    V.card < U.card+((Ico m (2*m)).filter Nat.Prime).card := by
  by_cases lo : m ≤ 80
  · have := through80 hm lo us vs cov uniq rule
    omega
  have ge : 80 ≤ m := by omega
  obtain ⟨su,sv,c,u,r⟩ := prefix_bound ge us vs cov uniq rule
  have earlier := through80 (by decide) (le_refl 80) su sv c u r
  have jump := delay (by decide : 2 ≤ 80) ge (le_refl m) cov uniq rule
  have a : U.filter (· < m)=U := filter_eq_self.mpr
    (fun _ um => (mem_Ico.mp (us um)).2)
  have b : V.filter (· < m)=V := filter_eq_self.mpr
    (fun _ vm => (mem_Ico.mp (vs vm)).2)
  rw [a,b] at jump
  have sum := prime_sum ge (show m ≤ 2*m by omega)
  have band := prime_band ge up
  omega

end AxisLift

namespace OMA.R_oeis_a360633_R1_H2_R1_H1_R1

open Finset AxisLift

def H1 : Prop := ∀ (m : ℕ) (A B : Finset ℕ), 100 < m →
    A ⊆ Ico 1 m → B ⊆ Ico 1 m →
    (∀ n ∈ Ico 1 m, ∃ u ∈ A, ∃ v ∈ B, u*v=n) →
    (∀ u ∈ A, ∀ v ∈ B, ∀ a ∈ A, ∀ b ∈ B, u*v=a*b → u=a ∧ v=b) →
    (∀ p : ℕ, p.Prime → p < m →
      (p ∈ A ↔ (A.filter (· < p)).card ≤ (B.filter (· < p)).card)) →
    2*B.card ≤ 3*A.card

def H2 : Prop := ∀ (m : ℕ) (A B : Finset ℕ), 100 < m →
    A ⊆ Ico 1 m → B ⊆ Ico 1 m →
    (∀ n ∈ Ico 1 m, ∃ u ∈ A, ∃ v ∈ B, u*v=n) →
    (∀ u ∈ A, ∀ v ∈ B, ∀ a ∈ A, ∀ b ∈ B, u*v=a*b → u=a ∧ v=b) →
    (∀ p : ℕ, p.Prime → p < m →
      (p ∈ A ↔ (A.filter (· < p)).card ≤ (B.filter (· < p)).card)) →
    A.card ≤ B.card →
    let D := A.filter fun d => 1 < d ∧ d ≤ (2*m-1).sqrt
    let F := (Ico m (2*m)).filter fun x =>
      (∃ a ∈ A, ∃ b ∈ A, a*b=x) ∧ ¬ ∃ a ∈ A, ∃ b ∈ B, a*b=x
    A.card < 2*(((Ico m (2*m)).filter Nat.Prime).card + (F.card-D.card))

theorem main : H1 → H2 → OMA.R_oeis_a360633_R1_H2_R1.H1 := by
  intro first second m U V hm us vs cov uniq rule
  apply lower_suffices cov uniq rule
  let A := U.filter (· < m)
  let B := V.filter (· < m)
  let D := A.filter fun d => 1 < d ∧ d ≤ (2*m-1).sqrt
  let F := (Ico m (2*m)).filter fun x =>
    (∃ a ∈ A, ∃ b ∈ A, a*b=x) ∧ ¬ ∃ a ∈ A, ∃ b ∈ B, a*b=x
  change B.card < A.card + ((Ico m (2*m)).filter Nat.Prime).card + (F.card-D.card)
  obtain ⟨su,sv,c,u,r⟩ := prefix_bound (show m ≤ 2*m by omega) us vs cov uniq rule
  by_cases short : m ≤ 100
  · have small := finite_prefix hm short su sv c u r
    exact small.trans_le (Nat.le_add_right _ _)
  by_cases less : B.card < A.card
  · exact less.trans_le ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hi := first m A B (by omega) su sv c u r
  have lo : A.card < 2*(((Ico m (2*m)).filter Nat.Prime).card+(F.card-D.card)) :=
    second m A B (by omega) su sv c u r (by omega)
  omega

end OMA.R_oeis_a360633_R1_H2_R1_H1_R1
