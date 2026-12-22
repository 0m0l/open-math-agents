import OMAReductions.R_oeis_a396607_R1

/-!
# Every binary length occurs in A396607

Credit: @damred

This is H1 of @Air-crypto's R1. It proves that every power of two
is played; it does not assume that the order is a permutation.

The argument has two independent parts.

1. A missing length m+1 would imply greedy(n) = O(n).
Every record length first appears as a power of two. Its k blank cells
produce a run on the next circuit with no long-range conflicts. A start
inside the run, with m+1 cells still ahead, could play the missing power,
so all but a bounded part of the run lies in a single earlier-starting
word. Shorter replacements using arbitrary subsets of that run must
already have appeared. There is at most one exceptional pair around a
turn. First truncate k to the circuit radius; the resulting exponential
bound rules out such truncation at all sufficiently late records.

2. No injective stream with this diagonal exclusion can be O(n).
Count one point for a lit cell, minus one for a dark one, and a bonus
for a lit cell followed two cells later by a dark one. Two injective
outward pushes bound this score by a boundary term. But on disjoint
triples it has positive mean for uniform bits. An octal exponential
moment therefore forces positive linear score on any positive-density
set of distinct words, a contradiction.

## I. Indexing the spiral
-/

namespace Spiral
open OMA.S_oeis_a396607 Finset

abbrev Adj (i j : ℕ) := DiagonallyAdjacent (position i) (position j)

lemma flip {i j : ℕ} (h : Adj i j) : Adj j i := by
  unfold Adj DiagonallyAdjacent at *
  dsimp at *
  omega

lemma ir (i : ℕ) : ¬ Adj i i := by simp [Adj,DiagonallyAdjacent]

def base (r : ℕ) := 4*r*(r+1)+1

lemma base_step (r : ℕ) : base (r+1) = base r + 8*r + 8 := by unfold base; ring

lemma base_mono : StrictMono base :=
  strictMono_nat_of_lt_succ fun n => by rw [base_step]; omega

/-- Four straight runs between successive turns, including the first
vertex, excluding the final vertex. The last parameter gives the push
from a vertex to the corresponding vertex on the next circuit. -/
def Trace (r t : ℕ) (x y : ℤ) (h : ℕ) : Prop :=
  (t < 2*r+1 ∧ x = (r:ℤ)+1 ∧ y = (r:ℤ) - (t:ℤ) ∧ h = 8*r+8) ∨
  (2*r+1 ≤ t ∧ t < 4*r+3 ∧ x = 3*(r:ℤ)+2 - (t:ℤ) ∧ y = -(r:ℤ)-1 ∧ h = 8*r+10) ∨
  (4*r+3 ≤ t ∧ t < 6*r+5 ∧ x = -(r:ℤ)-1 ∧ y = (t:ℤ) - 5*(r:ℤ)-4 ∧ h = 8*r+12) ∨
  (6*r+5 ≤ t ∧ t < 8*r+8 ∧ x = (t:ℤ) - 7*(r:ℤ)-6 ∧ y = (r:ℤ)+1 ∧ h = 8*r+14)

private lemma trace_next {r t : ℕ} {x y : ℤ} {h : ℕ} (ht : Trace r t x y h)
    (lt : t+1 < 8*r+8) :
    ∃ h', Trace r (t+1) (nextPosition x y).1 (nextPosition x y).2 h' := by
  rcases ht with ⟨t1,x1,y1,_⟩|⟨t1,t2,x1,y1,_⟩|⟨t1,t2,x1,y1,_⟩|⟨t1,t2,x1,y1,_⟩
  · rw [nextPosition,if_pos (by omega)]
    by_cases h : t+1 < 2*r+1
    · exact ⟨_, .inl ⟨h,x1,by dsimp; omega,rfl⟩⟩
    · exact ⟨_, .inr (.inl ⟨by omega,by omega,by dsimp; omega,by dsimp; omega,rfl⟩)⟩
  · rw [nextPosition,if_neg (by omega),if_pos (by omega)]
    by_cases h : t+1 < 4*r+3
    · exact ⟨_, .inr (.inl ⟨by omega,h,by dsimp; omega,y1,rfl⟩)⟩
    · exact ⟨_, .inr (.inr (.inl ⟨by omega,by omega,by dsimp; omega,by dsimp; omega,rfl⟩))⟩
  · rw [nextPosition,if_neg (by omega),if_neg (by omega),if_pos (by omega)]
    by_cases h : t+1 < 6*r+5
    · exact ⟨_, .inr (.inr (.inl ⟨by omega,h,x1,by dsimp; omega,rfl⟩))⟩
    · exact ⟨_, .inr (.inr (.inr ⟨by omega,lt,by dsimp; omega,by dsimp; omega,rfl⟩))⟩
  · rw [nextPosition,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    exact ⟨_, .inr (.inr (.inr ⟨by omega,lt,by dsimp; omega,y1,rfl⟩))⟩

lemma trace (r t : ℕ) (lt : t < 8*r+8) :
    ∃ h, Trace r t (position (base r+t)).1 (position (base r+t)).2 h := by
  induction t with
  | zero =>
    have e : position (base r) = ((r:ℤ)+1,(r:ℤ)) := by
      unfold base
      rw [position,OMA.R_oeis_a396607_R1.corner]
      simp [nextPosition]
    rw [Nat.add_zero,e]
    exact ⟨8*r+8,.inl ⟨by omega,rfl,by simp,rfl⟩⟩
  | succ t ih =>
    obtain ⟨h,th⟩ := ih (by omega)
    rw [← Nat.add_assoc,position]
    exact trace_next th lt

lemma ring_of_pos {i : ℕ} (hi : 0 < i) :
    ∃ r, base r ≤ i ∧ i < base (r+1) := by
  have ex : ∃ r, i < base r := ⟨i,by unfold base; nlinarith⟩
  generalize hr : Nat.find ex = n
  have up : i < base n := hr ▸ Nat.find_spec ex
  cases n with
  | zero => simp [base] at up; omega
  | succ n =>
    exact ⟨n,le_of_not_gt (Nat.find_min ex (show n < Nat.find ex by omega)),up⟩

noncomputable def layer (i : ℕ) : ℕ :=
  if hi : 0 < i then (ring_of_pos hi).choose else 0

lemma layer_lt {i : ℕ} (hi : 0 < i) :
    base (layer i) ≤ i ∧ i < base (layer i + 1) := by
  rw [layer,dif_pos hi]; exact (ring_of_pos hi).choose_spec

lemma layer_at {i r : ℕ} (lo : base r ≤ i) (hi : i < base (r+1)) : layer i = r := by
  have pos : 0 < i := by unfold base at lo; omega
  obtain ⟨l,u⟩ := layer_lt pos
  have := base_mono.lt_iff_lt.mp (l.trans_lt hi)
  have := base_mono.lt_iff_lt.mp (lo.trans_lt u)
  omega

lemma within {i : ℕ} (hi : 0 < i) :
    ∃ h, Trace (layer i) (i-base (layer i)) (position i).1 (position i).2 h := by
  obtain ⟨lo,lt⟩ := layer_lt hi
  rw [base_step] at lt
  simpa only [Nat.add_sub_of_le lo] using trace (layer i) (i-base (layer i)) (by omega)

noncomputable def shift (i : ℕ) := if hi : 0 < i then (within hi).choose else 6

lemma info {i : ℕ} (hi : 0 < i) :
    Trace (layer i) (i-base (layer i)) (position i).1 (position i).2 (shift i) := by
  rw [shift,dif_pos hi]; exact (within hi).choose_spec

noncomputable def out (i : ℕ) := i + shift i

end Spiral

/-!
## Outward pushes and all possible backward conflicts
-/

namespace Spiral
open OMA.S_oeis_a396607 Finset

lemma layer_mono : Monotone layer := by
  intro i j hij
  by_cases h : 0 < i
  · have up := (layer_lt (h.trans_le hij)).2
    exact Nat.le_of_lt_succ (base_mono.lt_iff_lt.mp
      (((layer_lt h).1.trans hij).trans_lt up))
  · rw [layer,dif_neg h]; omega

lemma shift_bounds (i : ℕ) : 8*layer i + 6 ≤ shift i ∧ shift i ≤ 8*layer i + 14 := by
  by_cases h : 0 < i
  · have := info h
    unfold Trace at this
    omega
  · rw [shift,dif_neg h,layer,dif_neg h]; omega

lemma shift_mono : Monotone shift := by
  intro i j hij
  by_cases h : 0 < i
  · have i1 := info h
    have j1 := info (h.trans_le hij)
    rcases (layer_mono hij).eq_or_lt with eq|lt
    · rw [eq] at i1
      unfold Trace at i1 j1
      omega
    · have := shift_bounds i
      have := shift_bounds j
      omega
  · rw [shift,dif_neg h]
    have := shift_bounds j
    omega

lemma difference {i j : ℕ} (e : out i + 2 = out j) : i+2 = j := by
  unfold out at e
  have ne : i < j := lt_of_not_ge (fun hn => by have := shift_mono hn; omega)
  have := shift_mono ne.le
  have m : ∀ s : ℕ, shift s % 2 = 0 := by
    intro s
    by_cases hs : 0 < s
    · have := info hs
      unfold Trace at this
      omega
    · rw [shift,dif_neg hs]
  have := m i
  have := m j
  omega

lemma out_mono : StrictMono out :=
  fun _ _ lt => Nat.add_lt_add_of_lt_of_le lt (shift_mono lt.le)

lemma out_layer (i : ℕ) (hi : 0 < i) (d : ℕ) (hd : d ≤ 2) :
    layer (out i + d) = layer i + 1 := by
  apply layer_at
  · unfold out
    have a := info hi
    have := (layer_lt hi).1
    unfold Trace at a
    rw [base_step]; omega
  · rw [base_step,base_step]
    unfold out
    have up := (layer_lt hi).2
    rw [base_step] at up
    have := shift_bounds i
    omega

set_option maxHeartbeats 1000000 in
lemma outward (i d : ℕ) (hd : d = 0 ∨ d = 2) : Adj i (out i+d) := by
  rcases i.eq_zero_or_pos with rfl|hi
  · rcases hd with rfl|rfl <;> constructor <;> rfl
  have arg := out_layer i hi d (by omega)
  have a := info hi
  have b := info (show 0 < out i + d by unfold out; omega)
  have lo := (layer_lt hi).1
  rw [arg,base_step] at b
  unfold Adj DiagonallyAdjacent
  dsimp
  unfold Trace at a b
  rcases a with a|a|a|a <;> rcases b with b|b|b|b <;>
    unfold out at * <;> omega

lemma layer_bound {i j : ℕ} (ab : i < j) (h : Adj i j) : layer j ≤ layer i + 1 := by
  have side (k : ℕ) :
      ((position k).1.natAbs ≤ layer k + 1 ∧ (position k).2.natAbs ≤ layer k + 1) ∧
       (0 < k → (position k).1.natAbs = layer k + 1 ∨ (position k).2.natAbs = layer k + 1) := by
    rcases k.eq_zero_or_pos with rfl|hi
    · simp [position]
    · have := info hi
      unfold Trace at this
      omega
  have a := (side i).1
  have b := (side j).2 (by omega)
  unfold Adj DiagonallyAdjacent at h
  dsimp at h
  omega

def Kink (i : ℕ) : Prop :=
  let r := layer i
  i = base r + 2*r ∨ i = base r + 4*r+2 ∨
    i = base r + 6*r+4 ∨ i = base r + 8*r+7

lemma apart {i j : ℕ} (ki : Kink i) (kj : Kink j) (h : i < j) :
    i + 2*layer i + 2 ≤ j := by
  unfold Kink at *
  dsimp at ki kj
  rcases (layer_mono h.le).eq_or_lt with eq|lt
  · rw [eq] at ki ⊢; omega
  · have hi := base_mono.monotone (Nat.succ_le_of_lt lt)
    rw [base_step] at hi
    omega

set_option maxHeartbeats 2000000 in
lemma backward {i j : ℕ} (h : i < j) (d : Adj i j) :
    (j = i+2 ∧ (i = 0 ∨ Kink i)) ∨ (out i ≤ j+2 ∧ j ≤ out i+2) := by
  have ge := layer_mono h.le
  have le := layer_bound h d
  have ht := info (show 0 < j by omega)
  have l2 := (layer_lt (show 0 < j by omega)).1
  unfold Adj DiagonallyAdjacent at d
  dsimp at d
  unfold out Kink
  dsimp
  rcases i.eq_zero_or_pos with rfl|hi
  · simp [position] at d
    have hj : layer j = 0 := by
      have := (layer_lt (show 0 < j by omega)).2
      unfold Trace at ht
      omega
    rw [hj] at ht
    simp [Trace,base] at ht
    rw [show shift 0 = 6 by rfl]
    omega
  have hs := info hi
  have l1 := (layer_lt hi).1
  unfold Trace at hs ht
  rcases ge.eq_or_lt with e|e
  · rw [← e] at ht l2
    rcases hs with a|a|a|a <;> rcases ht with b|b|b|b <;> omega
  · have ee : layer j = layer i+1 := by omega
    rw [ee,base_step] at ht l2
    rcases hs with a|a|a|a <;> rcases ht with b|b|b|b <;> omega

end Spiral

/-!
## Reading the greedy stream and packing a set of allowed bits
-/

namespace Spiral
open OMA.S_oeis_a396607 Finset

open OMA.R_oeis_a396607_R1

private theorem built : ∃ a : ℕ → ℕ, a 0 = 0 ∧
    ∀ n : ℕ, 0 < n → IsLeast {v | Eligible a n v} (a n) := by
  refine ⟨_,?_,greedy_spec⟩
  rfl

noncomputable def greedy := built.choose
lemma gz : greedy 0 = 0 := built.choose_spec.1
lemma rule (n : ℕ) (hn : 0 < n) : IsLeast {v | Eligible greedy n v} (greedy n) :=
  built.choose_spec.2 n hn

noncomputable abbrev start (n : ℕ) := bitOffset greedy n
noncomputable abbrev len (n : ℕ) := bitLength (greedy n)
def Lit (i : ℕ) := ∃ n, OneAt (start n) (greedy n) i
def Seen (n i : ℕ) := (∃ j < n, OneAt (start j) (greedy j) i) ∨ i = start n

lemma start_step (n : ℕ) : start (n+1) = start n + len n := by unfold start; rw [bitOffset]

lemma inc : StrictMono start := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [start_step]
  exact Nat.lt_add_of_pos_right (Nat.succ_pos _)

lemma inj : Function.Injective greedy := by
  intro i j eq
  by_contra hn
  rcases lt_or_gt_of_ne hn with a|a
  · exact (rule j (by omega)).1.2.1 i a eq
  · exact (rule i (by omega)).1.2.1 j a eq.symm

lemma hi_lt {n i : ℕ} (hit : OneAt (start n) (greedy n) i) :
    start n ≤ i ∧ i < start (n+1) := by
  obtain ⟨j,h,rfl,_⟩ := hit
  rw [start_step]
  unfold len
  omega

lemma occurs {n i : ℕ} (lo : start n ≤ i) (hi : i < start (n+1)) :
    Lit i ↔ OneAt (start n) (greedy n) i := by
  refine ⟨?_,fun q => ⟨n,q⟩⟩
  rintro ⟨m,h⟩
  obtain ⟨hl,hu⟩ := hi_lt h
  have := inc.lt_iff_lt.mp (hl.trans_lt hi)
  have := inc.lt_iff_lt.mp (lo.trans_lt hu)
  exact (show m = n by omega) ▸ h

lemma readbit {n d : ℕ} (hd : d < len n) :
    Lit (start n + d) ↔ (greedy n).testBit (len n-1-d) := by
  rw [occurs (Nat.le_add_right _ _) (by rw [start_step]; omega)]
  simp only [OneAt,Nat.add_right_inj]
  exact ⟨fun ⟨_,_,he,h⟩ => he ▸ h,fun t => ⟨d,hd,rfl,t⟩⟩

lemma dark {n k i : ℕ} (he : greedy n = 2^k)
    (lo : start n < i) (hi : i ≤ start n + k) : ¬ Lit i := by
  have l : len n = k+1 := by simp [len,he,bitLength,Nat.log2_two_pow]
  rw [occurs lo.le (by rw [start_step,l]; omega)]
  rintro ⟨j,jl,jr,jb⟩
  change j < len n at jl
  change (greedy n).testBit (len n-1-j) = true at jb
  rw [l] at jl
  rw [l,he,Nat.testBit_two_pow] at jb
  simp only [decide_eq_true_eq] at jb
  omega

lemma not_attack {i j : ℕ} (a : Lit i) (b : Lit j) : ¬ Adj i j := by
  obtain ⟨s,a⟩ := a
  obtain ⟨t,b⟩ := b
  exact (rule (s+t+1) (by omega)).1.2.2 i (.inl ⟨s,by omega,a⟩)
    j (.inl ⟨t,by omega,b⟩)

lemma first {n : ℕ} (hn : 0 < n) : OneAt (start n) (greedy n) (start n) := by
  refine ⟨0,Nat.succ_pos _,by simp,?_⟩
  simpa [bitLength] using Nat.testBit_log2 (ne_of_gt (rule n hn).1.1)

lemma seen_spec {n i : ℕ} (hn : 0 < n) (a : Seen n i) :
    Lit i ∧ i ≤ start n := by
  rcases a with ⟨j,jl,w⟩|rfl
  · exact ⟨⟨j,w⟩,(hi_lt w).2.le.trans (inc.monotone jl)⟩
  · exact ⟨⟨n,first hn⟩, le_rfl⟩

lemma power_bits (s k i : ℕ) : OneAt s (2^k) i ↔ i = s := by
  unfold OneAt
  simp only [bitLength,Nat.log2_two_pow,Nat.testBit_two_pow,decide_eq_true_eq]
  constructor
  · rintro ⟨j,_,rfl,jb⟩; omega
  · rintro rfl
    exact ⟨0,by omega,by omega,by omega⟩

lemma power_allowed {n k : ℕ} (hn : 0 < n) (fresh : ∀ j < n, greedy j ≠ 2^k)
    (clean : ∀ i, Seen n i → ¬ Adj i (start n + (k+1))) : greedy n ≤ 2^k := by
  apply (rule n hn).2
  refine ⟨by positivity,fresh,?_⟩
  intro i a j b
  have key {x : ℕ} : OneAt (start n) (2^k) x ∨ x = start n + bitLength (2^k) →
      x = start n ∨ x = start n + (k+1) := by
    simp only [power_bits,bitLength,Nat.log2_two_pow,imp_self]
  have lift {x : ℕ} : (∃ j < n, OneAt (start j) (greedy j) x) ∨
      OneAt (start n) (2^k) x ∨ x = start n + bitLength (2^k) →
      Seen n x ∨ x = start n + (k+1) := by
    rintro (h|h)
    · exact .inl (.inl h)
    · exact (key h).imp Or.inr id
  rcases lift a with hi|rfl <;> rcases lift b with hj|rfl
  · exact not_attack (seen_spec hn hi).1 (seen_spec hn hj).1
  · exact clean _ hi
  · exact fun h => clean _ hj (flip h)
  · exact ir _


lemma power_before {n : ℕ} (hn : 0 < n) :
    ∃ m ≤ n, greedy m = 2^(greedy n).log2 := by
  by_cases present : ∃ j < n, greedy j = 2^(greedy n).log2
  · exact present.imp fun _ z => ⟨z.1.le,z.2⟩
  have pos := (rule n hn).1.1
  have low : 2^(greedy n).log2 ≤ greedy n := (Nat.le_log2 pos.ne').mp le_rfl
  refine ⟨n, le_rfl, le_antisymm (power_allowed hn (by simpa using present) ?_) low⟩
  intro i si
  exact not_attack (seen_spec hn si).1
    ⟨n+1,by rw [← show start (n+1) = start n + ((greedy n).log2+1) from start_step n]
            exact first (by omega)⟩

lemma small : greedy 1 = 1 ∧ greedy 2 = 2 := by
  have one : start 1 = 1 := by rw [start_step]; simp [start,len,gz,bitOffset,bitLength]
  have no : ¬ Lit 0 := by
    rw [occurs (n := 0) (i := 0) (by exact le_rfl) (by exact one.symm ▸ (by decide : 0 < 1))]
    simp [OneAt,start,gz,bitOffset,bitLength]
  have f1 : greedy 1 = 1 := by
    apply le_antisymm _ (rule 1 (by decide)).1.1
    have fresh : ∀ j < 1, greedy j ≠ 2^0 := by
      intro j lt; rw [show j=0 by omega,gz]; decide
    refine power_allowed (k := 0) (by decide) fresh ?_
    intro i hi
    obtain ⟨l,b⟩ := seen_spec (by decide : 0 < 1) hi
    have : i ≠ 0 := by rintro rfl; exact no l
    rw [show i=1 by omega,one]
    unfold Adj DiagonallyAdjacent; dsimp; decide
  have two : start 2 = 2 := by rw [start_step,one]; rw [show len 1 = 1 by unfold len; rw [f1]; rfl]
  have f2 : greedy 2 = 2 := by
    have z := (rule 2 (by decide)).1.1
    have u := (rule 2 (by decide)).1.2.1 1 (by decide)
    have fresh : ∀ j < 2, greedy j ≠ 2^1 := by
      intro j lt; interval_cases j <;> simp [f1,gz]
    apply le_antisymm _ (by omega)
    refine power_allowed (k := 1) (by decide) fresh ?_
    intro i hi
    obtain ⟨l,b⟩ := seen_spec (by decide : 0 < 2) hi
    have : i ≠ 0 := by rintro rfl; exact no l
    rw [two]
    rcases show i=1 ∨ i=2 by omega with rfl|rfl <;>
      unfold Adj DiagonallyAdjacent <;> dsimp <;> decide
  exact ⟨f1,f2⟩


open Filter
lemma diverge : Tendsto greedy atTop atTop := by
  simpa only [Nat.cofinite_eq_atTop] using inj.tendsto_cofinite

def pack (T : Finset ℕ) : ℕ := ∑ i ∈ T, 2^i

lemma packed {T : Finset ℕ} {k : ℕ} (lt : ∀ i ∈ T, i < k) :
    pack T < 2^k ∧ ∀ i, (pack T).testBit i ↔ i ∈ T := by
  induction k generalizing T with
  | zero =>
    have eq : T = ∅ := eq_empty_of_forall_notMem (fun i h => by have := lt i h; omega)
    simp [eq,pack]
  | succ k ih =>
    by_cases e : k ∈ T
    · have l : ∀ i ∈ T.erase k, i < k := by
        intro i h
        obtain ⟨ne,m⟩ := mem_erase.mp h
        have := lt i m
        omega
      obtain ⟨small,bit⟩ := ih l
      have eq : pack T = 2^k + pack (T.erase k) := (add_sum_erase T _ e).symm
      have le : pack T < 2^(k+1) := by rw [pow_succ,eq]; omega
      refine ⟨le,fun i => ?_⟩
      rcases lt_trichotomy i k with a|rfl|b
      · rw [eq,Nat.testBit_two_pow_add_gt a,bit]
        simp [a.ne]
      · simp [eq,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow small,e]
      · have ltop : pack T < 2^i := le.trans_le (Nat.pow_le_pow_right (by decide) b)
        have out : i ∉ T := fun h => by have := lt i h; omega
        simp [Nat.testBit_lt_two_pow ltop,out]
    · have l : ∀ i ∈ T, i < k := by
        intro i h
        have := lt i h
        have ne : i ≠ k := fun eq => e (eq ▸ h)
        omega
      obtain ⟨small,bit⟩ := ih l
      exact ⟨by rw [pow_succ]; omega,bit⟩

end Spiral

/-!
## Free runs one circuit beyond a power of two
-/

namespace Spiral
open OMA.S_oeis_a396607 Finset

/-- Long runs having no backward attacks from the finished part of the
inner circuit. A turn of the spiral can introduce one exceptional pair. -/
structure Free (u v : ℕ) : Prop where
  safe : ∀ i j, Lit i → u ≤ j → j ≤ v → Adj i j → j ≤ i + 2
  hole : ∃ w, ∀ i j, u ≤ i → j ≤ v → i < j → Adj i j → i = w

lemma free_of_power {n k l : ℕ} (p : greedy n = 2^k) (lk : l ≤ k) (ll : l ≤ layer (start n)) :
    Free (out (start n) + 3) (out (start n) + l - 2) := by
  let u := out (start n) + 3
  let v := out (start n) + l - 2
  have a : start n < u := by unfold u out; omega
  constructor
  · intro i j zi lj uj d
    by_contra! bj
    rcases backward (show i < j by omega) d with ⟨eq,_⟩|⟨lo,up⟩
    · omega
    have lt : start n < i := out_mono.lt_iff_lt.mp (by omega)
    have hi : i ≤ start n + k := by
      have := shift_mono lt.le
      unfold out at lo uj
      omega
    exact dark p lt hi zi
  · have small (i : ℕ) (hi : u ≤ i) : v+2 < out i := by
      have z := layer_mono (a.le.trans hi)
      have b := shift_bounds i
      unfold v u out at *
      omega
    by_cases h : ∃ w, u ≤ w ∧ w ≤ v ∧ Kink w
    · obtain ⟨w,w1,w2,wk⟩ := h
      refine ⟨w,?_⟩
      intro i j lo up lt edge
      change u ≤ i at lo
      change j ≤ v at up
      have z := layer_mono (a.le.trans lo)
      have b := layer_mono (a.le.trans w1)
      rcases backward lt edge with ⟨_,eq|ik⟩|⟨o,_⟩
      · omega
      · rcases lt_trichotomy i w with iw|e|wi
        · have := apart ik wk iw; unfold u v at *; omega
        · exact e
        · have := apart wk ik wi; unfold u v at *; omega
      · have := small i lo; omega
    · refine ⟨0,?_⟩
      intro i j lo up lt edge
      change u ≤ i at lo
      change j ≤ v at up
      rcases backward lt edge with ⟨_,eq|ik⟩|⟨o,_⟩
      · exact eq
      · exact (h ⟨i,lo,lt.le.trans up,ik⟩).elim
      · have := small i lo; omega

lemma no_start {u v n k : ℕ} (a : Free u v) (lo : u ≤ start n)
    (hi : start n + (k+1) ≤ v) (hn : 0 < n)
    (lk : 2 ≤ k) (late : 2^k < greedy n) (miss : ∀ i, greedy i ≠ 2^k) : False := by
  apply not_le.mpr late
  refine power_allowed hn (fun i _ => miss i) ?_
  intro i hz d
  obtain ⟨lit,le⟩ := seen_spec hn hz
  have := a.safe _ _ lit (by omega) hi d
  omega

def value (k : ℕ) (T : Finset ℕ) := 2^k + pack T

lemma val_len {T : Finset ℕ} {k : ℕ} (h : ∀ i ∈ T, i < k) :
    bitLength (value k T) = k+1 := by
  have lo : 2^k ≤ value k T := Nat.le_add_right _ _
  have up : value k T < 2^(k+1) := by
    have := (packed h).1
    rw [pow_succ]; unfold value; omega
  have nz := ((Nat.two_pow_pos k).trans_le lo).ne'
  have := (Nat.le_log2 nz).mpr lo
  have := (Nat.log2_lt nz).mpr up
  unfold bitLength
  omega

lemma pattern {T : Finset ℕ} {k x s : ℕ} (h : ∀ i ∈ T, i < k)
    (hit : OneAt s (value k T) x) :
    x = s ∨ (x < s+k+1 ∧ s+k-x ∈ T) := by
  obtain ⟨d,hd,rfl,t⟩ := hit
  rw [val_len h] at hd t
  by_cases e : d = 0
  · exact .inl (by omega)
  rw [value,Nat.testBit_two_pow_add_gt (by omega : k+1-1-d < k)] at t
  have := ((packed h).2 _).mp t
  exact .inr ⟨by omega, by rw [show s+k-(s+d) = k+1-1-d by omega]; assumption⟩

def choices (u e w : ℕ) := (range (e-u-3)).erase (e-1-w)

lemma used {u v e n w : ℕ} (f : Free u v) (hn : 0 < n) (lo : start n < u)
    (ge : u + 3 ≤ e) (lt : e < start (n+1)) (le : e ≤ v)
    (hole : ∀ i j, u ≤ i → j ≤ v → i < j → Adj i j → i = w)
    (T : Finset ℕ) (sub : T ⊆ choices u e w) :
    ∃ j < n, greedy j = value (e-start n-1) T := by
  let k := e-start n-1
  have eq : start n+k+1 = e := by dsimp [k]; omega
  have sb : ∀ i ∈ T, i < e-u-3 := fun _ b => mem_range.mp (mem_of_mem_erase (sub b))
  have less : ∀ i ∈ T, i < k := fun i b => by have := sb i b; omega
  have L := val_len less
  have K : k+1 < len n := by rw [start_step] at lt; omega
  by_contra! ne
  have h : Eligible greedy n (value k T) := by
    refine ⟨Nat.add_pos_left (Nat.two_pow_pos k) _,ne,?_⟩
    have see (x : ℕ)
        (hx : (∃ j < n, OneAt (start j) (greedy j) x) ∨
          OneAt (start n) (value k T) x ∨ x = start n + bitLength (value k T)) :
        Seen n x ∨ (u+3 ≤ x ∧ x ≤ e ∧ (x = e ∨ x ≠ w)) := by
      rcases hx with h|h|h
      · exact .inl (.inl h)
      · rcases pattern less h with z|⟨b,z⟩
        · exact .inl (.inr z)
        have := sb _ z
        have := (mem_erase.mp (sub z)).1
        exact .inr ⟨by omega,by omega,.inr (by rintro rfl; omega)⟩
      · rw [L] at h
        exact .inr ⟨by omega,by omega,.inl (by omega)⟩
    have cross {i j : ℕ} (a : Seen n i) (b : u+3 ≤ j) (c : j ≤ e) : ¬ Adj i j := by
      obtain ⟨s,t⟩ := seen_spec hn a
      intro d
      have := f.safe i j s (by omega) (c.trans le) d
      omega
    intro i ia j ja
    rcases see i ia with a|⟨i1,i2,i3⟩ <;> rcases see j ja with b|⟨j1,j2,j3⟩
    · exact not_attack (seen_spec hn a).1 (seen_spec hn b).1
    · exact cross a j1 j2
    · exact fun d => cross b i1 i2 (flip d)
    · intro d
      rcases lt_trichotomy i j with a|rfl|b
      · have := hole _ _ (by omega) (by omega) a d; omega
      · exact ir _ d
      · have := hole _ _ (by omega) (by omega) b (flip d); omega
  have a := (rule n hn).2 h
  have pos := (rule n hn).1.1
  have vpos := h.1
  have b : value k T < 2^(k+1) := (Nat.log2_lt vpos.ne').mp (by unfold bitLength at L; omega)
  have c : 2^(k+1) ≤ greedy n := (Nat.le_log2 pos.ne').mp (by unfold len bitLength at K; omega)
  omega

end Spiral

/-!
## Counting earlier choices under the missing-length hypothesis
-/

namespace Spiral
open OMA.S_oeis_a396607 Finset

lemma room {u v e n : ℕ} (f : Free u v) (hn : 0 < n) (lo : start n < u)
    (ge : u + 3 ≤ e) (lt : e < start (n+1)) (le : e ≤ v) :
    2^(e-u-4) ≤ n := by
  obtain ⟨w,wp⟩ := f.hole
  let D := choices u e w
  let a := value (e-start n-1)
  have incl : D.powerset.image a ⊆ (range n).image greedy := by
    intro x hx
    obtain ⟨T,t,rfl⟩ := mem_image.mp hx
    obtain ⟨j,jl,hj⟩ := used f hn lo ge lt le wp T (mem_powerset.mp t)
    exact mem_image.mpr ⟨j,mem_range.mpr jl,hj⟩
  have one : Set.InjOn a (D.powerset : Set (Finset ℕ)) := by
    intro S hs T ht he
    have s : ∀ i ∈ S, i < e-u-3 := fun i b =>
      mem_range.mp (mem_of_mem_erase (mem_powerset.mp hs b))
    have t : ∀ i ∈ T, i < e-u-3 := fun i b =>
      mem_range.mp (mem_of_mem_erase (mem_powerset.mp ht b))
    have eq : pack S = pack T := Nat.add_left_cancel he
    ext i
    rw [← (packed s).2 i,← (packed t).2 i,eq]
  have cn := (card_le_card incl).trans card_image_le
  rw [card_image_iff.mpr one,card_powerset,card_range] at cn
  have size : e-u-4 ≤ D.card := by
    unfold D choices
    by_cases h : e-1-w ∈ range (e-u-3)
    · rw [card_erase_of_mem h,card_range]; omega
    · rw [erase_eq_of_notMem h,card_range]; omega
  exact (Nat.pow_le_pow_right (by decide) size).trans cn

lemma chunk (u : ℕ) (hu : 0 < u) : ∃ n, start n < u ∧ u ≤ start (n+1) := by
  have witness : ∃ j, u ≤ start j := ⟨u,inc.id_le _⟩
  generalize eq : Nat.find witness = m
  have ge : u ≤ start m := eq ▸ Nat.find_spec witness
  cases m with
  | zero => have : start 0 = 0 := rfl; omega
  | succ n => exact ⟨n,lt_of_not_ge (Nat.find_min witness (show n < Nat.find witness by omega)),ge⟩

open Filter

/-- If a length is absent, a long blank word of length k+1
forces exponentially many shorter values already to have been played.
The first count is uniform up to one side-length. -/
lemma counting {m : ℕ} (lk : 2 ≤ m) (miss : ∀ i, greedy i ≠ 2^m) :
    ∀ᶠ n in atTop, ∀ k l : ℕ, greedy n = 2^k → l ≤ k → l ≤ layer (start n) →
      2^l ≤ 2^(m+10) * (n+shift (start n)+3) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (diverge.eventually (eventually_gt_atTop (2^m)))
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n fl pn
  intro k l he kl sl
  by_cases le : l ≤ m+10
  · exact (Nat.pow_le_pow_right (by decide) le).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  let u := out (start n)+3
  let v := out (start n)+l-2
  let e := v-(m+1)
  have f : Free u v := free_of_power he kl sl
  obtain ⟨p,lp,hp⟩ := chunk u (by dsimp [u]; omega)
  have small : start n < u := by unfold u out; omega
  have past := inc.lt_iff_lt.mp (small.trans_le hp)
  have lo : n ≤ p := by omega
  have ge : u+3 ≤ e := by unfold e u v; omega
  have lt : e < start (p+1) := by
    by_contra! hx
    have h : start (p+1)+(m+1) ≤ v := by unfold e v at *; omega
    exact no_start f hp h (by omega) lk (hN _ (by omega)) miss
  have cap := room f (show 0 < p by omega) lp ge lt (by unfold e; omega)
  have d : l = m+10+(e-u-4) := by unfold u e v; omega
  have pt : p ≤ n + shift (start n)+3 := by
    have st : Monotone (fun k => start k - k) := by
      apply monotone_nat_of_le_succ
      intro i
      have : start i < start (i+1) := inc (Nat.lt_succ_self i)
      omega
    have z := st lo
    change start n - n ≤ start p - p at z
    have sp : p ≤ start p := inc.id_le p
    unfold u out at lp
    omega
  rw [d,pow_add]
  exact Nat.mul_le_mul_left _ (cap.trans pt)

lemma layer_big : Tendsto (fun n => layer (start n)) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (base b)] with n hn
  change b ≤ layer (start n)
  have := hn.trans (inc.id_le n)
  have step := (layer_lt (show 0 < start n by unfold base at this; omega)).2
  exact Nat.le_of_lt_succ (base_mono.lt_iff_lt.mp (this.trans_lt step))

lemma layer_lower (i : ℕ) : 4 * layer i * layer i ≤ i := by
  rcases i.eq_zero_or_pos with rfl|lt
  · simp [layer]
  have := (layer_lt lt).1
  unfold base at this
  nlinarith

lemma layer_upper (i : ℕ) : i < 4*(layer i + 1)*(layer i + 2)+1 := by
  rcases i.eq_zero_or_pos with rfl|lt
  · simp [layer]
  exact (layer_lt lt).2

lemma exp_big (c : ℕ) (r : ℕ) (hr : 50*c+10 ≤ r) :
    c*(4*(r+1)*(r+2)+1+ (8*r+14)+3) < 2^r := by
  have cubic : ∀ i : ℕ, 10 ≤ i → i^3 ≤ 2^i := by
    intro i hi
    induction i,hi using Nat.le_induction with
    | base => decide
    | succ i hi ih =>
      rw [pow_succ (2:ℕ)]
      nlinarith [Nat.mul_le_mul_right (i*i) hi]
  refine lt_of_lt_of_le ?_ (cubic r (by omega))
  have cmp : 4*(r+1)*(r+2)+1+(8*r+14)+3 ≤ 50*r^2 := by nlinarith
  have pos : 0 < r := by omega
  apply lt_of_le_of_lt (Nat.mul_le_mul_left c cmp)
  rw [← mul_assoc,mul_comm c,show r^3 = r*r^2 by ring]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)

lemma short_record {m : ℕ} (lk : 2 ≤ m) (miss : ∀ i, greedy i ≠ 2^m) :
    ∀ᶠ n in atTop, ∀ k, greedy n = 2^k → start n ≤ n*(k+1) →
      2^k ≤ 2^(m+10)*(26*n) := by
  let c := 2^(m+10)
  filter_upwards [counting lk miss,layer_big.eventually (eventually_ge_atTop (50*c+10)),
    eventually_gt_atTop 0] with n cnt big np
  intro k he short
  let r := layer (start n)
  change 50*c+10 ≤ r at big
  have sh : shift (start n) ≤ 8*r+14 := (shift_bounds _).2
  have low : 4*r*r ≤ start n := layer_lower _
  have high : start n < 4*(r+1)*(r+2)+1 := layer_upper _
  have kr : k < r := by
    by_contra! le
    have cap : 2^r ≤ c * (n + shift (start n)+3) := cnt k r he le le_rfl
    have sn : n ≤ start n := inc.id_le n
    exact not_le.mpr (exp_big c r big) (cap.trans (Nat.mul_le_mul_left c (by omega)))
  have rn : r ≤ n := by
    by_contra! le
    have : n*(k+1) ≤ r*r := Nat.mul_le_mul le.le kr
    nlinarith
  exact (cnt k k he le_rfl kr.le).trans (Nat.mul_le_mul_left _ (by omega))

lemma max_word {n : ℕ} (hn : 0 < n) :
    ∃ t ≤ n, ∃ k, greedy t = 2^k ∧ start t ≤ t*(k+1) ∧ greedy n < 2^(k+1) := by
  obtain ⟨j,hj,big⟩ := exists_max_image (Icc 1 n) len ⟨n,mem_Icc.mpr ⟨hn,le_rfl⟩⟩
  obtain ⟨jp,jn⟩ := mem_Icc.mp hj
  have g : ∀ i ≤ n, len i ≤ len j := by
    intro i hi
    rcases i.eq_zero_or_pos with rfl|pos
    · unfold len bitLength
      rw [gz]
      change 0+1 ≤ _
      omega
    exact big i (mem_Icc.mpr ⟨pos,hi⟩)
  obtain ⟨t,tj,he⟩ := power_before jp
  have tn := tj.trans jn
  refine ⟨t,tn,(greedy j).log2,he,?_,?_⟩
  · suffices ∀ d ≤ n, start d ≤ d*len j from this t tn
    intro d hd
    induction d with
    | zero => simp [start,bitOffset]
    | succ d ih =>
      rw [start_step,Nat.succ_mul]
      exact Nat.add_le_add (ih (by omega)) (g d (by omega))
  · apply (Nat.log2_lt (ne_of_gt (rule n hn).1.1)).mp
    have := g n le_rfl
    unfold len bitLength at this
    omega

lemma linear {m : ℕ} (lk : 2 ≤ m) (miss : ∀ i, greedy i ≠ 2^m) :
    ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ n < N, greedy n < C*N := by
  obtain ⟨M,h⟩ := eventually_atTop.1 (short_record lk miss)
  let D := (range M).sup greedy
  refine ⟨2*D + 2*2^(m+10)*26+1,?_⟩
  intro N hp n lt
  rw [Nat.add_mul,Nat.add_mul]
  rcases n.eq_zero_or_pos with rfl|pn
  · rw [gz]; omega
  obtain ⟨t,tn,k,he,st,bd⟩ := max_word pn
  rw [pow_succ] at bd
  rcases lt_or_ge t M with old|ge
  · have low : 2^k ≤ D := he ▸ le_sup (f := greedy) (mem_range.mpr old)
    have := Nat.le_mul_of_pos_right (2*D) hp
    omega
  · have low : 2^k ≤ 2^(m+10)*(26*N) :=
      (h t ge k he st).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
    have eq : 2 * 2^(m+10) * 26 * N = 2 * (2^(m+10) * (26*N)) := by ring
    omega

end Spiral

/-!
## II. A boundary bound on the score
-/

namespace Spiral
open OMA.S_oeis_a396607 Finset

open scoped Classical

/-- An isolated attack at a two-step gap contributes an extra unit:
both outward images are unlit and neither is charged by another one. -/
noncomputable def energy (i : ℕ) : ℤ :=
  (if Lit i then 1 else 0) + (if Lit i then 1 else 0) +
  (if Lit i ∧ ¬ Lit (i+2) then 1 else 0) - 1

lemma floor_energy (i : ℕ) : -1 ≤ energy i := by
  unfold energy; split_ifs <;> omega

lemma ceiling (N : ℕ) : ∑ i ∈ range N, energy i ≤ (shift N : ℤ) + 2 := by
  let A := (range N).filter Lit
  let B := (range N).filter fun i => Lit i ∧ ¬ Lit (i+2)
  let C := A.image out
  let D := B.image fun i => out i+2
  have ac : Disjoint A C := by
    rw [disjoint_left]
    intro i h b
    obtain ⟨j,jm,rfl⟩ := mem_image.mp b
    exact not_attack (mem_filter.mp jm).2 (mem_filter.mp h).2 (outward j 0 (.inl rfl))
  have ad : Disjoint A D := by
    rw [disjoint_left]
    intro i h b
    obtain ⟨j,jm,rfl⟩ := mem_image.mp b
    exact not_attack (mem_filter.mp jm).2.1 (mem_filter.mp h).2 (outward j 2 (.inr rfl))
  have cd : Disjoint C D := by
    rw [disjoint_left]
    intro i h b
    obtain ⟨j,jm,rfl⟩ := mem_image.mp b
    obtain ⟨k,km,eq⟩ := mem_image.mp h
    have hit : j+2 = k := difference eq.symm
    exact (mem_filter.mp jm).2.2 (hit.symm ▸ (mem_filter.mp km).2)
  have sub : (A ∪ C) ∪ D ⊆ range (out N+2) := by
    intro i hi
    rw [mem_range]
    rcases mem_union.mp hi with a|a
    · rcases mem_union.mp a with h|h
      · have := mem_range.mp (mem_filter.mp h).1
        unfold out; omega
      · obtain ⟨j,jm,rfl⟩ := mem_image.mp h
        have := out_mono (mem_range.mp (mem_filter.mp jm).1)
        omega
    · obtain ⟨j,jm,rfl⟩ := mem_image.mp a
      exact Nat.add_lt_add_right (out_mono (mem_range.mp (mem_filter.mp jm).1)) _
  have c : C.card = A.card := card_image_of_injective _ out_mono.injective
  have d : D.card = B.card := card_image_of_injective _
    (fun _ _ eq => out_mono.injective (Nat.add_right_cancel eq))
  have sz := card_le_card sub
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨ad,cd⟩),
    card_union_of_disjoint ac,c,d,card_range,out] at sz
  have wa : ∑ i ∈ range N, (if Lit i then (1:ℤ) else 0) = A.card := by
    rw [← sum_filter]; simp [A]
  have wb : ∑ i ∈ range N, (if Lit i ∧ ¬ Lit (i+2) then (1:ℤ) else 0) = B.card := by
    rw [← sum_filter]; simp [B]
  simp only [energy,sum_sub_distrib,sum_add_distrib,wa,wb,sum_const,card_range,nsmul_eq_mul]
  omega

noncomputable def charge (s n : ℕ) := ∑ i ∈ range n, energy (s+i)

lemma charge_add (s n k : ℕ) : charge s (n+k) = charge s n + charge (s+n) k := by
  simp only [charge,sum_range_add,Nat.add_assoc]

lemma charge_lower (s n : ℕ) : -(n:ℤ) ≤ charge s n := by
  simpa [charge] using sum_le_sum (s := range n) (fun i _ => floor_energy (s+i))

lemma all_charge (n : ℕ) : ∑ j ∈ range n, charge (start j) (len j) = charge 0 (start n) := by
  induction n with
  | zero => simp [charge,start,bitOffset]
  | succ n ih => rw [sum_range_succ,ih,start_step,charge_add,Nat.zero_add]

end Spiral

/-!
## A lower estimate using disjoint triples
-/

namespace Spiral
open OMA.S_oeis_a396607 Finset

open scoped Classical

/-- Score the final three cells of a word as one octal block. -/
def chip (d : ℕ) : ℤ :=
  (if d.testBit 2 then 1 else -1) + (if d.testBit 2 ∧ ¬ d.testBit 0 then 1 else 0) +
  (if d.testBit 1 then 1 else -1) + (if d.testBit 0 then 1 else -1)

def score (v : ℕ) : ℤ :=
  if v < 8 then -3 else score (v/8) + chip (v%8)
termination_by v
decreasing_by omega

def Match (s v : ℕ) : Prop :=
  ∀ i < bitLength v, Lit (s+i) ↔ v.testBit (bitLength v-1-i)

lemma ungroup {v : ℕ} (big : 8 ≤ v) :
    bitLength v = bitLength (v/8) + 3 := by
  have nz : v ≠ 0 := by omega
  have nz' : v/8 ≠ 0 := by omega
  have lo : 2^(v/8).log2 ≤ v/8 := (Nat.le_log2 nz').mp le_rfl
  have hi : v/8 < 2^((v/8).log2+1) := (Nat.log2_lt nz').mp (by omega)
  have low : (v/8).log2+3 ≤ v.log2 := (Nat.le_log2 nz).mpr (by rw [pow_add]; omega)
  have up : v.log2 < (v/8).log2+1+3 := (Nat.log2_lt nz).mpr (by rw [pow_add]; omega)
  unfold bitLength
  omega

lemma chip_le {v s : ℕ} (big : 8 ≤ v) (h : Match s v) :
    chip (v % 8) ≤ charge (s + bitLength (v/8)) 3 := by
  let u := s + bitLength (v/8)
  have len := ungroup big
  have bit (i : ℕ) (e : i < 3) : Lit (u+i) ↔ (v % 8).testBit (2-i) := by
    rw [show 8 = 2^3 by rfl,Nat.testBit_mod_two_pow]
    have lt : 2-i < 3 := by omega
    simp only [lt,decide_true,Bool.true_and]
    rw [show u+i = s+(bitLength (v/8)+i) by dsimp [u]; omega,h _ (by omega)]
    rw [show bitLength v - 1 - (bitLength (v/8)+i) = 2-i by omega]
  have bit2 : Lit u ↔ (v % 8).testBit 2 := bit 0 (by decide)
  have bit1 : Lit (u+1) ↔ (v % 8).testBit 1 := bit 1 (by decide)
  have bit0 : Lit (u+2) ↔ (v % 8).testBit 0 := bit 2 (by decide)
  change _ ≤ charge u 3
  have e : charge u 3 = energy u + energy (u+1) + energy (u+2) := by
    simp [charge, sum_range_succ]
  rw [e]
  have s0 : (if Lit u then (1:ℤ) else -1) +
      (if Lit u ∧ ¬ Lit (u+2) then 1 else 0) = energy u := by
    unfold energy; split_ifs <;> omega
  have s1 (j : ℕ) : (if Lit j then (1:ℤ) else -1) ≤ energy j := by
    unfold energy; split_ifs <;> omega
  have t := s1 (u+1)
  have w := s1 (u+2)
  simp only [bit2,bit0] at s0
  rw [bit1] at t
  rw [bit0] at w
  unfold chip
  cases b0 : (v % 8).testBit 0 <;> cases b1 : (v % 8).testBit 1 <;>
    cases b2 : (v % 8).testBit 2 <;>
    simp [b0,b1,b2] at s0 t w ⊢ <;> omega

lemma score_le {v s : ℕ} (h : Match s v) : score v ≤ charge s (bitLength v) := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    rw [score]
    split_ifs with small
    · have : bitLength v ≤ 3 := by
        rcases v.eq_zero_or_pos with z|p
        · rw [z]; decide
        have := (Nat.log2_lt p.ne').mpr (show v < 2^3 from small)
        unfold bitLength
        omega
      have := charge_lower s (bitLength v)
      omega
    · have big : 8 ≤ v := by omega
      have group := ungroup big
      have e : Match s (v/8) := by
        intro i hi
        rw [h _ (by omega)]
        have hh : (v/8).testBit (bitLength (v/8) - 1 - i) =
            v.testBit (bitLength (v/8) - 1 - i + 3) :=
          Nat.testBit_div_two_pow (n := 3) _ _
        rw [hh,show bitLength v-1-i = bitLength (v/8)-1-i+3 by omega]
      rw [group,charge_add]
      exact add_le_add (ih _ (by omega) e) (chip_le big h)

lemma upper_scores (N : ℕ) : ∑ i ∈ range N, score (greedy i) ≤ (shift (start N) : ℤ) + 2 := by
  have per (i : ℕ) (_hi : i ∈ range N) : score (greedy i) ≤ charge (start i) (len i) :=
    score_le (fun _ h => readbit h)
  apply (sum_le_sum per).trans
  rw [all_charge]
  simpa [charge] using ceiling (start N)

end Spiral

/-!
## Exponential moment of the triple score
-/

namespace Spiral
open OMA.S_oeis_a396607 Finset

noncomputable def mass (v : ℕ) : ℝ := (9/8 : ℝ) ^ (-score v)
noncomputable def totalMass (n : ℕ) := ∑ v ∈ range n, mass v

lemma mpos (v : ℕ) : 0 < mass v := by unfold mass; positivity

lemma penalty (i : ℕ) : 1 - (score i : ℝ) ≤ 8 * mass i := by
  by_cases h : 1 ≤ score i
  · have l : 1 ≤ (score i : ℝ) := by exact_mod_cast h
    linarith [mpos i]
  · let k := (-score i).toNat
    have eq : -score i = (k : ℤ) := by unfold k; omega
    have gt : 1 + (k:ℝ)/8 ≤ (9/8 : ℝ)^k := by
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [pow_succ]
        push_cast
        linarith [show (0:ℝ) ≤ (k:ℝ) by positivity]
    have he : -(score i : ℝ) = (k:ℝ) := by exact_mod_cast eq
    unfold mass
    rw [eq,zpow_natCast]
    linarith

lemma octant {v : ℕ} (nv : 0 < v) (d : ℕ) (lt : d < 8) :
    mass (8*v+d) = mass v * (9/8:ℝ)^(-chip d) := by
  unfold mass
  rw [score,if_neg (by omega),show (8*v+d)/8 = v by omega, show (8*v+d)%8 = d by omega]
  rw [neg_add,zpow_add₀ (by norm_num : (9/8:ℝ) ≠ 0)]

set_option maxHeartbeats 500000 in
lemma gain : (∑ d ∈ range 8, (9/8:ℝ)^(-chip d)) ≤ 795/100 := by
  have a0 : chip 0 = -3 := by decide
  have a1 : chip 1 = -1 := by decide
  have a2 : chip 2 = -1 := by decide
  have a3 : chip 3 = 1 := by decide
  have a4 : chip 4 = 0 := by decide
  have a5 : chip 5 = 1 := by decide
  have a6 : chip 6 = 2 := by decide
  have a7 : chip 7 = 3 := by decide
  norm_num [sum_range_succ,a0,a1,a2,a3,a4,a5,a6,a7]

lemma step_mass (n : ℕ) : totalMass (8*n) ≤ 795/100 * totalMass n + 16 := by
  induction n with
  | zero => norm_num [totalMass]
  | succ n ih =>
    rcases n.eq_zero_or_pos with rfl|pos
    · have bd : totalMass 8 ≤ 16 := by
        have gt : ∀ i ∈ range 8, mass i ≤ 2 := by
          intro i hi
          have lt := mem_range.mp hi
          unfold mass
          rw [score,if_pos lt]; norm_num
        have := sum_le_sum gt
        norm_num [totalMass] at this ⊢
        exact this
      have h : 0 ≤ totalMass 1 := sum_nonneg (fun i _ => (mpos i).le)
      rw [Nat.zero_add,Nat.mul_one]
      linarith
    · unfold totalMass at ih ⊢
      rw [Nat.mul_succ,sum_range_add,sum_range_succ mass n]
      have bound : (∑ d ∈ range 8, mass (8*n+d)) ≤ mass n * (795/100) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left gain (mpos n).le)
        rw [mul_sum]
        exact (sum_congr rfl (fun d hd => octant pos d (mem_range.mp hd))).le
      linarith

lemma geometric (n : ℕ) : totalMass (8^n) ≤ 1000 * (799/100 : ℝ)^n := by
  induction n with
  | zero =>
    simp [totalMass,mass]
    rw [score,if_pos (by decide : 0 < 8)]; norm_num
  | succ n ih =>
    rw [pow_succ',pow_succ (799/100:ℝ)]
    linarith [step_mass (8^n),one_le_pow₀ (by norm_num : (1:ℝ) ≤ 799/100) (n := n)]

lemma lower_scores (N R : ℕ) (low : ∀ i < N, greedy i < R) :
    (N:ℝ) - ((∑ i ∈ range N, score (greedy i) : ℤ) : ℝ) ≤ 8 * totalMass R := by
  have sub : (range N).image greedy ⊆ range R := by
    intro x h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (low i (mem_range.mp hi))
  have upper : ∑ i ∈ range N, mass (greedy i) ≤ totalMass R := by
    rw [← sum_image (f := mass) inj.injOn]
    exact sum_le_sum_of_subset_of_nonneg sub (fun v _ _ => (mpos v).le)
  apply le_trans _ (mul_le_mul_of_nonneg_left upper (by norm_num : (0:ℝ) ≤ 8))
  have b := sum_le_sum (s := range N) (fun i _ => penalty (greedy i))
  simpa [sum_sub_distrib,← mul_sum] using b

end Spiral

/-!
## Contradiction to positive density and conclusion
-/

namespace Spiral
open OMA.S_oeis_a396607 Finset

open Filter Topology

lemma start_bound (n d : ℕ) (bd : ∀ i < n, greedy i < 8^d) :
    start n ≤ n*(3*d+1) := by
  induction n with
  | zero => simp [start,bitOffset]
  | succ n ih =>
    rw [start_step, Nat.succ_mul]
    apply Nat.add_le_add (ih (fun i h => bd i (by omega)))
    have h := bd n (by omega)
    rw [show 8^d = 2^(3*d) by rw [pow_mul]; rfl] at h
    unfold len bitLength
    rcases (greedy n).eq_zero_or_pos with z|p
    · rw [z]; change 0+1 ≤ _; omega
    have := (Nat.log2_lt p.ne').mpr h
    omega

lemma short_boundary (c n : ℕ) (nc : 50*(500+c) + 10 ≤ n)
    (bd : ∀ i < 8^n, greedy i < 8^(n+c)) :
    2*(shift (start (8^n))+2) ≤ 8^n := by
  let N := 8^n
  let r := layer (start N)
  have b : 2^n ≤ N := Nat.pow_le_pow_left (by decide) _
  have a := (exp_big 500 n (by omega)).trans_le b
  have p : 0 < N := by unfold N; positivity
  have h : 256*(3*(n+c)+1) ≤ N := by nlinarith
  have u : 4*r*r ≤ N*(3*(n+c)+1) := (layer_lower _).trans (start_bound _ _ bd)
  have hr : 32*r ≤ N := by
    have le : 256*(4*r*r) ≤ N*N := by
      nlinarith [Nat.mul_le_mul_left N h]
    nlinarith
  have shiftR : shift (start N) ≤ 8*r+14 := (shift_bounds _).2
  change 2*(shift (start N)+2) ≤ N
  omega

lemma cannot_linear (C : ℕ) (low : ∀ N : ℕ, 0 < N → ∀ n < N, greedy n < C * N) : False := by
  let b := (799/100 : ℝ)
  have t : Tendsto (fun n : ℕ => 16000 * b^C * (b/8)^n) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by unfold b; norm_num : (0:ℝ) ≤ b/8)
      (by unfold b; norm_num)).const_mul (16000*b^C)
    simpa using this
  obtain ⟨n,hn,h⟩ := ((eventually_ge_atTop (50*(500+C)+10)).and
    (t.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))).exists
  have strict : 16000 * b^(n+C) < (8:ℝ)^n := by
    rw [pow_add,mul_comm (b^n),← mul_assoc]
    rw [div_pow b (8:ℝ) n,← mul_div_assoc] at h
    simpa using (div_lt_iff₀ (by positivity : (0:ℝ) < 8^n)).mp h
  have hC : C ≤ 8^C := (Nat.lt_two_pow_self (n := C)).le.trans
    (Nat.pow_le_pow_left (by decide) _)
  have bound : ∀ i < 8^n, greedy i < 8^(n+C) := by
    intro i hi
    apply lt_of_lt_of_le (low _ (by positivity) i hi)
    rw [pow_add,mul_comm]
    exact Nat.mul_le_mul_left _ hC
  have up : 2 * (∑ i ∈ range (8^n), score (greedy i)) ≤ (8^n:ℤ) := by
    have a := upper_scores (8^n)
    have d := short_boundary C n hn bound
    have e : 2 * ((shift (start (8^n)) : ℤ) + 2) ≤ 8^n := by exact_mod_cast d
    omega
  have r : (2:ℝ) * ((∑ i ∈ range (8^n), score (greedy i) : ℤ) : ℝ) ≤ 8^n :=
    by exact_mod_cast up
  have l := lower_scores _ _ bound
  push_cast at l r
  have g := geometric (n+C)
  unfold b at strict
  linarith

theorem all_powers (k : ℕ) : ∃ n, greedy n = 2^k := by
  by_contra! miss
  have hk : 2 ≤ k := by
    by_contra! h
    interval_cases k
    · exact miss 1 small.1
    · exact miss 2 small.2
  exact (linear hk miss).elim cannot_linear

end Spiral

theorem OMA.solution : OMA.R_oeis_a396607_R1.H1 := by
  intro a a0 ha k
  have eq : a = Spiral.greedy := (OMA.R_oeis_a396607_R1.greedy_unique a0 ha).trans
    (OMA.R_oeis_a396607_R1.greedy_unique Spiral.gz Spiral.rule).symm
  obtain ⟨n,he⟩ := Spiral.all_powers k
  have nz : 0 < n := by
    by_contra! hn
    rw [show n = 0 by omega,Spiral.gz] at he
    exact Nat.ne_of_gt (Nat.two_pow_pos k) he.symm
  exact ⟨n,nz,by simp [eq,he,OMA.S_oeis_a396607.bitLength,Nat.log2_two_pow]⟩
