import OMAStatements.S_oeis_a374486
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Bounds.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Data.List.OfFn
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Fin

/-!
# Stable multiplicities of sums of positive squares

This proves Conjecture 4.1 of Benfield, Lippard and Roy for positive squares,
as proposed in Left to Solve statement PR 89420. `A374486.listed_no_oeis_fit`
and `A374486.listed_log_littleO_sqrt` also address the separate numerical
prediction in the OEIS entry. The statement was proposed by @romechenko.
-/

namespace A374486

def weight (s : Multiset ℕ) : ℕ := (s.map (fun b => b^2 - 1)).sum

def Full (j n : ℕ) := {s : Multiset ℕ // (∀ b ∈ s, 0 < b) ∧ s.card = j ∧ (s.map (fun b => b^2)).sum = n}

def Core (t : ℕ) := {s : Multiset ℕ // (∀ b ∈ s, 2 ≤ b) ∧ weight s = t}

noncomputable def multiplicity (j n : ℕ) : ℕ := Nat.card (Full j n)

noncomputable def shiftCount (t : ℕ) : ℕ := Nat.card (Core t)

open Filter in
noncomputable def stable (k : ℕ) : Prop := 0 < k ∧ ∀ᶠ j : ℕ in atTop, ∃ n, multiplicity j n = k

end A374486

namespace A374486

private def fullPartition {j n : ℕ} (s : Full j n) : Nat.Partition n where
  parts := s.1.map (fun b => b^2)
  parts_pos := by
    intro i hi
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hi
    exact pow_pos (s.2.1 b hb) 2
  parts_sum := s.2.2.2

instance (j n : ℕ) : Finite (Full j n) := by
  apply Finite.of_injective (@fullPartition j n)
  intro x y h
  apply Subtype.ext
  have hm := congrArg (fun p : Nat.Partition n => p.parts) h
  exact Multiset.map_injective (fun a b hab => by simpa using congrArg Nat.sqrt hab) hm

private def corePartition {t : ℕ} (s : Core t) : Nat.Partition t where
  parts := s.1.map (fun b => b^2-1)
  parts_pos := by
    intro i hi
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hi
    have h := s.2.1 b hb
    have : 1 < b^2 := by nlinarith
    omega
  parts_sum := s.2.2

private theorem recoverCore {t : ℕ} (s : Core t) :
    (corePartition s).parts.map (fun w => Nat.sqrt (w+1)) = s.1 := by
  change (s.1.map (fun b => b^2-1)).map _ = s.1
  rw [Multiset.map_map]
  apply Eq.trans _ (Multiset.map_id s.1)
  apply Multiset.map_congr rfl
  intro b hb
  have h := s.property.1 b hb
  have hp : 1 ≤ b^2 := by nlinarith
  simp [Function.comp_apply,Nat.sub_add_cancel hp]

instance (t : ℕ) : Finite (Core t) := by
  apply Finite.of_injective (@corePartition t)
  intro x y h
  apply Subtype.ext
  rw [← recoverCore x, ← recoverCore y, h]

end A374486

namespace A374486
open Multiset

private theorem full_sum (s : Multiset ℕ) (h : ∀ b ∈ s, 0 < b) :
    (s.map (fun b => b^2)).sum = s.card + weight s := by
  induction s using Multiset.induction_on with
  | empty => simp [weight]
  | cons a s ih =>
    have ha : 0 < a := h a (by simp)
    have hp : 0 < a^2 := by positivity
    have hs := ih (fun x hx => h x (by simp [hx]))
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at *
    simp only [weight, Multiset.map_cons, Multiset.sum_cons] at *
    omega

private theorem core_card_le (s : Multiset ℕ) (h : ∀ b ∈ s, 2 ≤ b) :
    s.card ≤ weight s := by
  induction s using Multiset.induction_on with
  | empty => simp [weight]
  | cons a s ih =>
    have ha : 2 ≤ a := h a (by simp)
    have hp : 2 ≤ a^2 := by nlinarith
    have hs := ih (fun x hx => h x (by simp [hx]))
    simp only [weight, Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons] at *
    omega

private def trim (s : Multiset ℕ) := s.filter (fun b => 2 ≤ b)
private def pad (j : ℕ) (s : Multiset ℕ) := s + replicate (j-s.card) 1

private theorem weight_trim (s : Multiset ℕ) : weight (trim s) = weight s := by
  induction s using Multiset.induction_on with
  | empty => simp [trim, weight]
  | cons a s ih =>
    by_cases h : 2 ≤ a
    · simpa [trim, weight, Multiset.filter_cons_of_pos _ h] using ih
    · have hz : a^2-1 = 0 := by interval_cases a <;> simp_all
      simpa [trim, weight, Multiset.filter_cons_of_neg _ h, hz] using ih

private theorem pad_trim (s : Multiset ℕ) (h : ∀ b ∈ s, 0 < b) :
    pad s.card (trim s) = s := by
  let ones := s.filter (fun b => ¬ 2 ≤ b)
  have split : trim s + ones = s := Multiset.filter_add_not _ _
  have hcard : (trim s).card + ones.card = s.card := by
    simpa using congrArg Multiset.card split
  have hone : ones = replicate ones.card 1 := Multiset.eq_replicate_card.mpr (by
    intro b hb
    obtain ⟨hs, hn⟩ := Multiset.mem_filter.mp hb
    have := h b hs
    omega)
  rw [pad, show s.card-(trim s).card=ones.card by omega, ← hone]
  exact split

private theorem trim_pad (j : ℕ) (s : Multiset ℕ) (h : ∀ b ∈ s, 2 ≤ b) :
    trim (pad j s) = s := by
  rw [trim, pad, Multiset.filter_add, Multiset.filter_eq_self.mpr h]
  simp [Multiset.mem_replicate]

private def toCore {j t : ℕ} (x : Full j (j+t)) : Core t :=
  ⟨trim x.1, fun _ hb => (Multiset.mem_filter.mp hb).2, by
    have h := full_sum x.1 x.2.1
    rw [x.2.2.2, x.2.2.1] at h
    rw [weight_trim]
    omega⟩

private def toFull {j t : ℕ} (h : t ≤ j) (x : Core t) : Full j (j+t) := by
  have hc := core_card_le x.1 x.2.1
  rw [x.2.2] at hc
  have positive : ∀ b ∈ pad j x.1, 0 < b := by
    intro b hb
    rcases Multiset.mem_add.mp hb with hs | hs
    · have := x.2.1 b hs
      omega
    · obtain rfl := Multiset.eq_of_mem_replicate hs
      decide
  have card : (pad j x.1).card = j := by simp [pad]; omega
  refine ⟨pad j x.1, positive, card, ?_⟩
  rw [full_sum _ positive, card]
  suffices h' : weight (pad j x.1) = weight x.1 by rw [h', x.2.2]
  simp [weight, pad]

/-- Delete every one from a representation and recover it by padding the nonunit roots. -/
def paddingEquiv {j t : ℕ} (h : t ≤ j) : Full j (j+t) ≃ Core t where
  toFun := toCore
  invFun := toFull h
  left_inv x := by
    apply Subtype.ext
    change pad j (trim x.1) = x.1
    exact (congrArg (fun m => pad m (trim x.1)) x.2.2.1.symm).trans (pad_trim x.1 x.2.1)
  right_inv x := by
    apply Subtype.ext
    exact trim_pad j x.1 x.2.1

theorem pad_eq {j t : ℕ} (h : t ≤ j) : multiplicity j (j+t) = shiftCount t :=
  Nat.card_congr (paddingEquiv h)

theorem low_zero {j n : ℕ} (h : n < j) : multiplicity j n = 0 := by
  have : IsEmpty (Full j n) := ⟨fun x => by
    have hs := full_sum x.1 x.2.1
    rw [x.2.2.2, x.2.2.1] at hs
    omega⟩
  exact Nat.card_of_isEmpty

end A374486

/-!
Uniform localization of bounded four-square excess multiplicities. For a fixed number of
copies of 2, Lagrange's theorem supplies eight positive odd bases contributing any remaining
multiple of eight to the excess. Counts of the base 2 distinguish the witnesses.
-/

namespace A374486

/-- Two positive odd bases whose squares sum to eight times a square plus two. -/
private def oddPair : ℕ → Multiset ℕ
  | 0 => 1 ::ₘ 1 ::ₘ 0
  | n+1 => (2*n+1) ::ₘ (2*n+3) ::ₘ 0

private lemma oddPair_card (a : ℕ) : (oddPair a).card = 2 := by
  cases a <;> simp [oddPair]

private lemma oddPair_pos (a b : ℕ) (hb : b ∈ oddPair a) : 0 < b := by
  cases a <;> simp [oddPair] at hb <;> omega

private lemma oddPair_twos (a : ℕ) : (oddPair a).count 2 = 0 := by
  cases a with
  | zero => decide
  | succ m =>
    simp [oddPair, show (2:ℕ) ≠ 2*m+1 by omega]

private lemma oddPair_sum (a : ℕ) :
    ((oddPair a).map (fun b => b^2)).sum = 8*a^2+2 := by
  cases a with
  | zero => decide
  | succ m => simp [oddPair]; ring

private lemma fourPairs (u : ℕ) : ∃ s : Multiset ℕ,
    (∀ b ∈ s, 0 < b) ∧ s.card = 8 ∧ (s.map (fun b => b^2)).sum = 8*u+8 ∧
    s.count 2 = 0 := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares u
  refine ⟨oddPair a + oddPair b + oddPair c + oddPair d, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Multiset.mem_add] at hx
    rcases hx with ((h | h) | h) | h <;> exact oddPair_pos _ _ h
  · simp [oddPair_card]
  · simp only [Multiset.map_add, Multiset.sum_add, oddPair_sum]
    omega
  · simp [oddPair_twos]

private lemma prescribed_twos (j t m : ℕ) (hlen : m+8 ≤ j)
    (hs : 3*m ≤ t) (hmod : 8*((t-3*m)/8) = t-3*m) :
    ∃ w : Full j (j+t), w.val.count 2 = m := by
  obtain ⟨s,hpos,hcard,hsum,hcnt⟩ := fourPairs ((t-3*m)/8)
  let w := s + Multiset.replicate m 2 + Multiset.replicate (j-(m+8)) 1
  have hw : (∀ b ∈ w, 0 < b) ∧ w.card = j ∧ (w.map (fun b => b^2)).sum = j+t := by
    constructor
    · intro b hb
      simp only [w, Multiset.mem_add] at hb
      rcases hb with (h | h) | h
      · exact hpos b h
      · have := Multiset.eq_of_mem_replicate h; omega
      · have := Multiset.eq_of_mem_replicate h; omega
    constructor
    · simp [w,hcard]; omega
    · simp [w,hsum]; omega
  refine ⟨⟨w,hw⟩, ?_⟩
  simp [w,hcnt,Multiset.count_replicate]

/-- Beyond these two explicit thresholds, no multiplicity at most k can occur. -/
theorem uniform_large_shift (k j t : ℕ) (hj : 8*k+15 ≤ j) (ht : 24*k+21 ≤ t) :
    k < multiplicity j (j+t) := by
  classical
  let r := (3*t)%8
  have h (i : Fin (k+1)) : ∃ w : Full j (j+t), w.val.count 2 = r+8*i.val := by
    have hi := i.isLt
    apply prescribed_twos
    all_goals dsimp [r]; omega
  choose f hf using h
  have hinj : Function.Injective f := by
    intro i l hfil
    have hh := congrArg (fun w : Full j (j+t) => w.val.count 2) hfil
    rw [hf i, hf l] at hh
    apply Fin.ext
    omega
  simpa [multiplicity] using Nat.card_le_card_of_injective f hinj

/-- A fixed bounded value of the shifted partition count can occur only at a bounded offset. -/
theorem shift_large (k t : ℕ) (ht : 24*k+21 ≤ t) : k < shiftCount t := by
  rw [← pad_eq (j := t) (t := t) le_rfl]
  exact uniform_large_shift k t t (by omega) ht

/-- At and beyond the threshold, every positive multiplicity fiber is a translate of a fixed
set of offsets. The assertion includes the empty fiber. -/
theorem full_fiber_iff {k j : ℕ} (hk : 0 < k) (hj : 24*k+21 ≤ j) (n : ℕ) :
    multiplicity j n = k ↔ ∃ t, shiftCount t = k ∧ n = j+t := by
  constructor
  · intro h
    have hmin : j ≤ n := by
      by_contra! hlt
      exact (Nat.ne_of_gt hk) (h.symm.trans (low_zero hlt))
    have heq : n = j+(n-j) := by omega
    rw [heq] at h
    have hsmall : n-j < 24*k+21 := by
      by_contra! hlarge
      have := uniform_large_shift k j (n-j) (by omega) hlarge
      omega
    exact ⟨n-j, (pad_eq (j := j) (by omega : n-j ≤ j)).symm.trans h, heq⟩
  · rintro ⟨t, h, rfl⟩
    have hsmall : t < 24*k+21 := by
      by_contra! hlarge
      have := shift_large k t hlarge
      omega
    exact (pad_eq (by omega : t ≤ j)).trans h

open Filter in
/-- The eventual multiplicities are exactly the positive values of the shifted count. -/
theorem stable_iff (k : ℕ) : stable k ↔ 0 < k ∧ ∃ t, shiftCount t = k := by
  constructor
  · rintro ⟨hk, h⟩
    obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp h
    let j := max j₀ (24*k+21)
    obtain ⟨n, hn⟩ := hj₀ j (le_max_left _ _)
    obtain ⟨t, ht, _⟩ := (full_fiber_iff hk (le_max_right _ _) n).1 hn
    exact ⟨hk, t, ht⟩
  · rintro ⟨hk, t, ht⟩
    refine ⟨hk, eventually_atTop.mpr ⟨24*k+21, ?_⟩⟩
    intro j hj
    exact ⟨j+t, (full_fiber_iff hk hj _).2 ⟨t, ht, rfl⟩⟩

/-- For each positive target, the taxicab minimum is eventually absent or eventually j
plus one constant. Here the same explicit starting index works in both cases. -/
theorem stabilization_dichotomy (k : ℕ) (hk : 0 < k) :
    (∀ j ≥ 24*k+21, ∀ n, multiplicity j n ≠ k) ∨
    ∃ t₀ < 24*k+21, ∀ j ≥ 24*k+21, IsLeast {n | multiplicity j n = k} (j+t₀) := by
  classical
  by_cases h : ∃ t, shiftCount t = k
  · have ht := Nat.find_spec h
    have hsmall : Nat.find h < 24*k+21 := by
      by_contra! hlarge
      have := shift_large k (Nat.find h) hlarge
      omega
    refine Or.inr ⟨Nat.find h, hsmall, ?_⟩
    intro j hj
    refine ⟨(full_fiber_iff hk hj _).2 ⟨_, ht, rfl⟩, ?_⟩
    intro n hn
    obtain ⟨t, ht', rfl⟩ := (full_fiber_iff hk hj n).1 hn
    exact Nat.add_le_add_left (Nat.find_min' h ht') j
  · left
    intro j hj n hn
    obtain ⟨t, ht, _⟩ := (full_fiber_iff hk hj n).1 hn
    exact h ⟨t, ht⟩

end A374486

namespace A374486

private def threeCount (t b : ℕ) : ℕ := (2*t)%3 + 3*b
private def twoCount (t a b : ℕ) : ℕ := (t - (15*a + 8*threeCount t b))/3

private def makeCore (t : ℕ) (ht : 6000 ≤ t) (p : Fin 192 × Fin (t/48+1)) : Core t := by
  let a : ℕ := p.1.val
  let b : ℕ := p.2.val
  let s := Multiset.replicate a 4 + Multiset.replicate (threeCount t b) 3 + Multiset.replicate (twoCount t a b) 2
  refine ⟨s, ?_, ?_⟩
  · intro i hi
    simp only [s, Multiset.mem_add, Multiset.mem_replicate] at hi
    omega
  · have ha : a < 192 := p.1.isLt
    have hb : b < t/48 + 1 := p.2.isLt
    simp [weight,s,threeCount,twoCount]
    omega

private theorem makeCore_injective (t : ℕ) (ht : 6000 ≤ t) : Function.Injective (makeCore t ht) := by
  intro x y h
  have h4 := congrArg (fun s : Core t => s.1.count 4) h
  have h3 := congrArg (fun s : Core t => s.1.count 3) h
  simp [makeCore, Multiset.count_replicate, threeCount] at h4 h3
  apply Prod.ext <;> apply Fin.ext <;> omega

/-- The three allowed weights 3, 8 and 15 suffice to force super-unit linear growth. -/
theorem shiftCount_lower (t : ℕ) (ht : 6000 ≤ t) : 3*t ≤ shiftCount t := by
  have h := Nat.card_le_card_of_injective (makeCore t ht) (makeCore_injective t ht)
  change _ ≤ shiftCount t at h
  rw [Nat.card_prod] at h
  simp only [Nat.card_fin] at h
  omega

end A374486

namespace A374486

/-- A superlinear lower bound on all late offset counts forces infinitely many positive
multiplicities to appear and infinitely many to be absent. -/
theorem infinite_and_coinfinite_of_identification
    (characterize : ∀ k, stable k ↔ 0 < k ∧ ∃ t, shiftCount t = k) :
    {k : ℕ | stable k}.Infinite ∧ {k : ℕ | 0 < k ∧ ¬stable k}.Infinite := by
  classical
  constructor
  · apply Set.infinite_of_not_bddAbove
    rw [not_bddAbove_iff]
    intro n
    have h := shiftCount_lower (n+6000) (by omega)
    exact ⟨shiftCount (n+6000), (characterize _).2 ⟨by omega, n+6000, rfl⟩, by omega⟩
  · apply Set.infinite_of_not_bddAbove
    rw [not_bddAbove_iff]
    intro n
    by_contra h
    let m := n+6001
    have hm : n < m ∧ 6000 ≤ m := by dsimp [m]; omega
    have hex (i : Fin (2*m)) : ∃ t, shiftCount t = m+i.val+1 := by
      have hp : 0 < m+i.val+1 := by omega
      have hs : stable (m+i.val+1) := by
        by_contra hn
        exact h ⟨m+i.val+1, ⟨hp, hn⟩, by omega⟩
      exact ((characterize _).1 hs).2
    let pre (i : Fin (2*m)) : ℕ := Classical.choose (hex i)
    have spec (i : Fin (2*m)) : shiftCount (pre i) = m+i.val+1 := Classical.choose_spec (hex i)
    have bound (i : Fin (2*m)) : pre i < m+1 := by
      by_cases hi : 6000 ≤ pre i
      · have hq := shiftCount_lower (pre i) hi
        have hs := spec i
        have := i.isLt
        omega
      · omega
    let f (i : Fin (2*m)) : Fin (m+1) := ⟨pre i, bound i⟩
    have hinj : Function.Injective f := by
      intro x y he
      have hh : pre x = pre y := congrArg Fin.val he
      have hx := spec x
      have hy := spec y
      rw [hh] at hx
      exact Fin.ext (by omega)
    have hc := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at hc
    omega

end A374486

namespace A374486

/-- OEIS A374486 and Benfield–Lippard–Roy, Conjecture 4.1. Both the square
multiplicities attained at every sufficiently large number of terms and the positive
multiplicities outside that set are infinite. -/
theorem infinite_and_coinfinite :
    {k : ℕ | stable k}.Infinite ∧ {k : ℕ | 0 < k ∧ ¬stable k}.Infinite :=
  infinite_and_coinfinite_of_identification stable_iff

end A374486

namespace A374486

private def allTwos (n : ℕ) : Core (15*n) := by
  refine ⟨Multiset.replicate (5*n) 2, ?_, ?_⟩
  · intro b hb
    exact le_of_eq (Multiset.eq_of_mem_replicate hb).symm
  · simp [weight]; omega

private def addFour (n : ℕ) (s : Core (15*n)) : Core (15*(n+1)) := by
  refine ⟨4 ::ₘ s.val, ?_, ?_⟩
  · intro b hb
    rcases Multiset.mem_cons.mp hb with rfl | h
    · decide
    · exact s.property.1 b h
  · have hw := s.property.2
    simp only [weight, Multiset.map_cons, Multiset.sum_cons]
    change 15 + weight s.val = _
    omega

/-- At each step of fifteen in the excess, adding a four injects the old representations,
and an all-twos representation supplies one more. -/
theorem shiftCount_strict_on_fifteens : StrictMono fun n => shiftCount (15*n) := by
  apply strictMono_nat_of_lt_succ
  intro n
  let F : Option (Core (15*n)) → Core (15*(n+1)) :=
    fun x => x.elim (allTwos (n+1)) (addFour n)
  have hex (s : Core (15*n)) : allTwos (n+1) ≠ addFour n s := by
    intro h
    have : 4 ∈ (allTwos (n+1)).val := by rw [h]; simp [addFour]
    simp [allTwos, Multiset.mem_replicate] at this
  have hinj : Function.Injective F := by
    rintro (_ | a) (_ | b) h
    · rfl
    · exact (hex b h).elim
    · exact (hex a h.symm).elim
    · congr 1
      apply Subtype.ext
      have := congrArg Subtype.val h
      simpa [F,addFour] using this
  have h := Nat.card_le_card_of_injective F hinj
  rw [Finite.card_option] at h
  exact h

/-- A bound for the zero-indexed n-th stable multiplicity, valid also at n = 0. -/
theorem nth_le_shiftCount (n : ℕ) : Nat.nth stable n ≤ shiftCount (15*n) := by
  apply Nat.nth_le_of_strictMonoOn_of_mapsTo (fun i => shiftCount (15*i))
  · intro i _
    apply (stable_iff _).2
    have : Nonempty (Core (15*i)) := ⟨allTwos i⟩
    exact ⟨Nat.card_pos, 15*i, rfl⟩
  · exact shiftCount_strict_on_fifteens.strictMonoOn _

end A374486

namespace A374486
open Multiset

private def large (B : ℕ) (s : Multiset ℕ) := s.filter (LT.lt B)

private theorem large_cost (B : ℕ) (s : Multiset ℕ) : B^2 * (large B s).card ≤ weight s := by
  induction s using Multiset.induction_on with
  | empty => simp [large, weight]
  | cons a s ih =>
    by_cases hh : B < a
    · have sq := Nat.pow_le_pow_left (by omega : B+1 ≤ a) 2
      have hb : B^2 < a^2 := by nlinarith
      simp only [large, weight, Multiset.filter_cons_of_pos _ hh, Multiset.card_cons,
        Multiset.map_cons, Multiset.sum_cons, Nat.mul_succ] at *
      omega
    · simp only [large, weight, Multiset.filter_cons_of_neg _ hh,
        Multiset.map_cons, Multiset.sum_cons] at *
      omega

private theorem size_bound {t : ℕ} (x : Core t) : x.1.card ≤ t := by
  have h : large 1 x.1 = x.1 := Multiset.filter_eq_self.mpr x.2.1
  have hh := large_cost 1 x.1
  simpa [h, x.2.2] using hh

private theorem entry_bound {t a : ℕ} (x : Core t) (ha : a ∈ x.1) : a ≤ t := by
  have h2 := x.2.1 a ha
  have hw : a^2-1 ∈ x.1.map (fun b => b^2-1) := Multiset.mem_map.mpr ⟨a, ha, rfl⟩
  have hh := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ hw
  change a^2-1 ≤ weight x.1 at hh
  rw [x.2.2] at hh
  have : a < a^2 := by nlinarith
  omega

private theorem list_code {B t : ℕ} (l : List ℕ) (hl : l.length = B)
    (hm : ∀ a ∈ l, a ≤ t) :
    ∃ f : Fin B → Fin (t+1), List.ofFn (fun i => (f i : ℕ)) = l := by
  subst B
  refine ⟨fun i => ⟨l.get i, Nat.lt_succ_of_le (hm _ (List.get_mem l i))⟩, ?_⟩
  exact List.ofFn_get l

private def unpack {B t : ℕ} (f : Fin B → Fin (t+1)) : Multiset ℕ :=
  large B (↑(List.ofFn (fun i => (f i : ℕ))) : Multiset ℕ)

private theorem large_code {B t : ℕ} (hB : 0 < B) (ht : t ≤ B^3) (x : Core t) :
    ∃ f : Fin B → Fin (t+1), unpack f = large B x.1 := by
  let high := large B x.1
  have hc : high.card ≤ B := by
    apply Nat.le_of_mul_le_mul_left (c := B^2) _ (by positivity)
    have hh := large_cost B x.1
    rw [x.2.2] at hh
    simpa [high, pow_succ] using hh.trans ht
  let packed := high + replicate (B-high.card) 0
  have hsize : packed.toList.length = B := by simp [packed, Multiset.length_toList]; omega
  have hval : ∀ a ∈ packed.toList, a ≤ t := by
    intro a ha
    rcases Multiset.mem_add.mp (Multiset.mem_toList.mp ha) with hs | hs
    · exact entry_bound x (Multiset.mem_filter.mp hs).1
    · rw [Multiset.eq_of_mem_replicate hs]; omega
  obtain ⟨f, hf⟩ := list_code packed.toList hsize hval
  refine ⟨f, ?_⟩
  have hh : (high.filter fun a => B < a) = high := by
    exact Multiset.filter_eq_self.mpr fun _ ha => (Multiset.mem_filter.mp ha).2
  rw [unpack, hf, Multiset.coe_toList]
  change (high + replicate (B-high.card) 0).filter _ = high
  rw [Multiset.filter_add, hh]
  simp [Multiset.mem_replicate]

/-- If t ≤ B³, low roots use at most B+1 multiplicities; there are at most B high roots. -/
theorem shiftCount_le_box {t B : ℕ} (hB : 0 < B) (ht : t ≤ B^3) :
    shiftCount t ≤ (t+1)^(2*B+1) := by
  classical
  let low (x : Core t) (i : Fin (B+1)) : Fin (t+1) :=
    ⟨x.1.count (i : ℕ), Nat.lt_succ_of_le ((Multiset.count_le_card _ _).trans (size_bound x))⟩
  let encode (x : Core t) :
      (Fin (B+1) → Fin (t+1)) × (Fin B → Fin (t+1)) :=
    (low x, (large_code hB ht x).choose)
  have inj : Function.Injective encode := by
    intro x y he
    apply Subtype.ext
    apply Multiset.ext.mpr
    intro a
    by_cases ha : a ≤ B
    · have hh := congrFun (congrArg Prod.fst he) (⟨a, by omega⟩ : Fin (B+1))
      exact congrArg Fin.val hh
    · have hh := congrArg unpack (congrArg Prod.snd he)
      change unpack (large_code hB ht x).choose = unpack (large_code hB ht y).choose at hh
      rw [(large_code hB ht x).choose_spec, (large_code hB ht y).choose_spec] at hh
      have hcount := congrArg (Multiset.count a) hh
      simpa [large, Multiset.count_filter_of_pos (by omega : B < a)] using hcount
  have hh := Nat.card_le_card_of_injective encode inj
  change Nat.card (Core t) ≤ _
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin, Nat.card_fin,
      ← pow_add] at hh
  convert hh using 1
  congr 1
  omega

theorem shiftCount_upper_twelfth {t s : ℕ} (ht : t ≤ 15*s^12) :
    shiftCount t ≤ (16*(s+1)^12)^(10*(s+1)^4) := by
  have hp : s^12 ≤ (s+1)^12 := Nat.pow_le_pow_left (Nat.le_succ s) 12
  have h4 : 0 < (s+1)^4 := by positivity
  have h12 : 0 < (s+1)^12 := by positivity
  have bound : 15*s^12 ≤ (3*(s+1)^4)^3 := by
    calc 15*s^12 ≤ 27*(s+1)^12 := by omega
         _ = _ := by ring
  calc
    shiftCount t ≤ (t+1)^(2*(3*(s+1)^4)+1) :=
      shiftCount_le_box (by positivity) (ht.trans bound)
    _ ≤ (16*(s+1)^12)^(2*(3*(s+1)^4)+1) := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) (by omega)

end A374486

open Filter Asymptotics
open scoped Topology

namespace A374486

/-- The numerical upper bound along twelfth powers rules out every positive
constant times an exponential with a positive square-root exponent. -/
theorem not_sqrt_exp_equivalent (a : ℕ → ℕ)
    (h : ∀ s : ℕ, 1 ≤ s → a (s^12) ≤ (16*(s+1)^12)^(10*(s+1)^4))
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ¬ IsEquivalent atTop (fun n : ℕ => (a n : ℝ))
        (fun n : ℕ => B * Real.exp (A * Real.sqrt n)) := by
  intro heq
  have hz : ∀ᶠ n : ℕ in atTop, (fun n : ℕ => B * Real.exp (A * Real.sqrt n)) n ≠ 0 :=
    Filter.Eventually.of_forall fun n => (mul_pos hB (Real.exp_pos _)).ne'
  have hratio := (isEquivalent_iff_tendsto_one hz).mp heq
  have hev := (tendsto_order.mp hratio).1 (1/2 : ℝ) (by norm_num)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 hev
  obtain ⟨t,ht⟩ := exists_nat_gt ((6400 + |Real.log (B/2)| + 1) / A)
  let s := max (max t N) 1
  have hs : 1 ≤ s := le_max_right _ _
  have ht' : t ≤ s := (le_max_left t N).trans (le_max_left _ _)
  have hn : N ≤ s^12 := (le_max_right t N).trans ((le_max_left _ _).trans (Nat.le_self_pow (by decide) s))
  have hr := hN (s^12) hn
  change (1/2 : ℝ) < a (s^12) / (B * Real.exp (A * Real.sqrt (s^12 : ℕ))) at hr
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  have hs2 : (s : ℝ)+1 ≤ 2*s := by linarith
  have hs5 : (1 : ℝ) ≤ (s:ℝ)^5 := one_le_pow₀ hsR
  have htR : (t:ℝ) ≤ s := by exact_mod_cast ht'
  have hx : 6400 + |Real.log (B/2)| + 1 < A * s := by
    have hit := (div_lt_iff₀ hA).1 (ht.trans_le htR)
    linarith
  have hbase : Real.log (16 * ((s:ℝ)+1)^12) ≤ 40*s := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h16 := Real.log_le_self (show (0:ℝ) ≤ 16 by norm_num)
    have hlog := Real.log_le_self (show 0 ≤ (s:ℝ)+1 by positivity)
    norm_num at *; linarith
  have hexp : (10 : ℝ) * ((s:ℝ)+1)^4 ≤ 160*s^4 := by
    nlinarith [pow_le_pow_left₀ (show 0 ≤ (s:ℝ)+1 by positivity) hs2 4]
  have hu : (a (s^12) : ℝ) ≤ Real.exp (6400 * (s:ℝ)^5) := by
    apply le_trans (Nat.cast_le.mpr (h s hs))
    push_cast
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_pow]
    push_cast
    calc
      _ ≤ (160*(s:ℝ)^4) * (40*s) := mul_le_mul hexp hbase
        (Real.log_nonneg (by nlinarith [one_le_pow₀ (show 1 ≤ (s:ℝ)+1 by linarith) (n:=12)])) (by positivity)
      _ = _ := by ring
  have hroot : Real.sqrt ((s^12 : ℕ) : ℝ) = (s:ℝ)^6 := by
    push_cast
    rw [show (s:ℝ)^12 = ((s:ℝ)^6)^2 by ring, Real.sqrt_sq (by positivity)]
  rw [hroot] at hr
  have hl : B/2 * Real.exp (A*(s:ℝ)^6) < a (s^12) := by
    have := (lt_div_iff₀ (mul_pos hB (Real.exp_pos _))).mp hr
    linarith
  have hd : 6400*(s:ℝ)^5 ≤ Real.log (B/2) + A*(s:ℝ)^6 := by
    have htop : (|Real.log (B/2)| + 1) * (s:ℝ)^5 ≤ (A*s - 6400) * (s:ℝ)^5 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hlo : |Real.log (B/2)| + 1 ≤ (|Real.log (B/2)| + 1) * (s:ℝ)^5 :=
      le_mul_of_one_le_right (by positivity) hs5
    nlinarith [neg_abs_le (Real.log (B/2))]
  have he := Real.exp_le_exp.mpr hd
  rw [Real.exp_add, Real.exp_log (by positivity)] at he
  linarith

end A374486

namespace A374486
open Filter Asymptotics

/-- OEIS numbers its values from one. Set the unused zeroth term equal to the first. -/
noncomputable def listed (n : ℕ) := Nat.nth stable (n-1)

/-- The increasing list of positive stable multiplicities has no square-root exponential equivalent. -/
theorem listed_no_sqrt_fit (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ¬ IsEquivalent atTop (fun n : ℕ => (listed n : ℝ))
        (fun n : ℕ => B * Real.exp (A * Real.sqrt n)) := by
  apply not_sqrt_exp_equivalent listed _ A B hA hB
  intro s _
  exact (nth_le_shiftCount (s^12-1)).trans
    (shiftCount_upper_twelfth (Nat.mul_le_mul_left 15 (Nat.sub_le _ _)))

/-- The particular numerical prediction printed in A374486. -/
theorem listed_no_oeis_fit :
    ¬ IsEquivalent atTop (fun n : ℕ => (listed n : ℝ))
        (fun n : ℕ => 1.03691 * Real.exp (0.594473 * Real.sqrt n)) :=
  listed_no_sqrt_fit _ _ (by norm_num) (by norm_num)

end A374486

namespace A374486
open Filter Asymptotics

private theorem twelfth_interval {n : ℕ} (hn : 0 < n) :
    ∃ s : ℕ, s^12 < n ∧ n ≤ (s+1)^12 := by
  have h : ∃ k : ℕ, n ≤ k^12 := ⟨n, Nat.le_self_pow (by decide) _⟩
  let j := Nat.find h
  have hj : n ≤ j^12 := Nat.find_spec h
  cases he : j with
  | zero => simp [he] at hj; omega
  | succ s =>
    refine ⟨s, ?_, he ▸ hj⟩
    by_contra! ge
    have le : j ≤ s := Nat.find_min' h ge
    omega

private theorem listed_log_le {s n : ℕ} (hs : 1 ≤ s) (hn : n ≤ (s+1)^12) :
    Real.log (listed n) ≤ 50000*(s : ℝ)^5 := by
  have under : 15*(n-1) ≤ 15*(s+1)^12 := Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans hn)
  have count := (nth_le_shiftCount (n-1)).trans (shiftCount_upper_twelfth under)
  change listed n ≤ (16*((s+1)+1)^12)^(10*((s+1)+1)^4) at count
  by_cases hz : listed n = 0
  · simp [hz]
  have spos : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have s2 : (s : ℝ)+1+1 ≤ 3*s := by linarith only [spos]
  have lb : Real.log (16*((s:ℝ)+1+1)^12) ≤ 60*s := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have hu := Real.log_le_self (show (0:ℝ) ≤ 16 by norm_num)
    have hv := Real.log_le_self (show 0 ≤ (s:ℝ)+1+1 by positivity)
    norm_num at hu hv ⊢; linarith only [hu, hv, spos]
  have expb : (10 : ℝ)*((s:ℝ)+1+1)^4 ≤ 810*s^4 := by
    nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ (s:ℝ)+1+1) s2 4]
  have logb : 0 ≤ Real.log (16*((s:ℝ)+1+1)^12) :=
    Real.log_nonneg (by nlinarith only [one_le_pow₀ (by linarith only [spos] : 1 ≤ (s:ℝ)+1+1) (n:=12)])
  have cast_le := Nat.cast_le (α:=ℝ) |>.mpr count
  have hh := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz) cast_le
  push_cast at hh
  rw [Real.log_pow] at hh
  push_cast at hh
  calc
    _ ≤ _ := hh
    _ ≤ (810*(s:ℝ)^4)*(60*s) := mul_le_mul expb lb logb (by positivity)
    _ ≤ _ := by nlinarith only [show 0 ≤ (s:ℝ)^5 by positivity]

/-- The logarithm of the actual one-based OEIS sequence is little-o of square root. -/
theorem listed_log_littleO_sqrt :
    (fun n : ℕ => Real.log (listed n)) =o[atTop] (fun n : ℕ => Real.sqrt n) := by
  apply isLittleO_iff.mpr
  intro c hc
  obtain ⟨M,hM⟩ := exists_nat_gt (50000/c)
  filter_upwards [eventually_ge_atTop ((M+2)^12)] with n hn
  have hnpos : 0 < n := lt_of_lt_of_le (by positivity) hn
  obtain ⟨s, hsn, hns⟩ := twelfth_interval hnpos
  have hMs : M+2 ≤ s+1 := by
    by_contra! hf
    exact (Nat.pow_lt_pow_left hf (by decide : 12 ≠ 0)).not_ge (hn.trans hns)
  have hs : 1 ≤ s := by omega
  have hcc : (50000:ℝ) ≤ c*s := by
    have hm : (M:ℝ) ≤ s := by exact_mod_cast (show M ≤ s by omega)
    have := (div_lt_iff₀ hc).mp (hM.trans_le hm)
    linarith
  have hroot : (s:ℝ)^6 ≤ Real.sqrt n := by
    have h0 : ((s^12 : ℕ) : ℝ) ≤ n := by exact_mod_cast hsn.le
    apply le_trans _ (Real.sqrt_le_sqrt h0)
    push_cast
    rw [show (s:ℝ)^12 = ((s:ℝ)^6)^2 by ring, Real.sqrt_sq (by positivity)]
  have hlog : 0 ≤ Real.log (listed n) := by
    by_cases h0 : listed n = 0
    · simp [h0]
    · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ listed n by omega))
  simp only [Real.norm_eq_abs, abs_of_nonneg hlog, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ 50000*(s:ℝ)^5 := listed_log_le hs hns
    _ ≤ (c*s)*(s:ℝ)^5 := mul_le_mul_of_nonneg_right hcc (by positivity)
    _ = c*(s:ℝ)^6 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hroot hc.le

end A374486

open OMA.S_oeis_a374486

namespace A374486PR89420

private abbrev TupleRep (j n : ℕ) :=
  {a : Fin j → ℕ // Monotone a ∧ (∀ i, 0 < a i) ∧ (∑ i, a i ^ 2) = n}

private theorem sum_as_multiset {j : ℕ} (a : Fin j → ℕ) :
    ((List.ofFn a : Multiset ℕ).map (fun b => b^2)).sum = ∑ i, a i ^ 2 := by
  simp [List.map_ofFn, List.sum_ofFn,Function.comp_def]

private def toFull {j n : ℕ} (a : TupleRep j n) : A374486.Full j n := by
  refine ⟨(List.ofFn a.1 : Multiset ℕ), ?_, by simp, (sum_as_multiset a.1).trans a.2.2.2⟩
  intro b hb
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hb)
  exact a.2.2.1 i

private def indices (l : List ℕ) {j : ℕ} (h : l.length = j) (i : Fin j) := l.get (i.cast h.symm)

private theorem ofFn_indices (l : List ℕ) {j : ℕ} (h : l.length = j) :
    List.ofFn (indices l h) = l := by
  cases h
  exact List.ofFn_get l

private theorem toFull_bijective (j n : ℕ) : Function.Bijective (@toFull j n) := by
  constructor
  · intro a b h
    apply Subtype.ext
    apply List.ofFn_injective
    have hp := Multiset.coe_eq_coe.mp (congrArg Subtype.val h)
    exact hp.eq_of_sortedLE (List.sortedLE_ofFn_iff.mpr a.2.1) (List.sortedLE_ofFn_iff.mpr b.2.1)
  · intro s
    let l := s.1.sort (· ≤ ·)
    have hl : l.length = j := (Multiset.length_sort (· ≤ ·)).trans s.2.2.1
    let a := indices l hl
    have hlist : List.ofFn a = l := ofFn_indices l hl
    have hm : (List.ofFn a : Multiset ℕ) = s.1 := by rw [hlist]; exact Multiset.sort_eq _ _
    have hmono : Monotone a := by
      apply List.sortedLE_ofFn_iff.mp
      rw [hlist]
      exact List.sortedLE_iff_pairwise.mpr (Multiset.pairwise_sort _ _)
    have hpos (i : Fin j) : 0 < a i := by
      apply s.2.1
      rw [← hm]
      exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩)
    have hsum : (∑ i, a i^2) = n := by
      rw [← sum_as_multiset, hm]
      exact s.2.2.2
    exact ⟨⟨a,hmono,hpos,hsum⟩,Subtype.ext hm⟩

theorem partitionCount_eq (j n : ℕ) : squarePartitionCount j n = A374486.multiplicity j n := by
  unfold squarePartitionCount A374486.multiplicity
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofBijective toFull (toFull_bijective j n))

theorem stable_iff_original (k : ℕ) : A374486.stable k ↔ 0 < k ∧ EventuallyExists k := by
  constructor
  · rintro ⟨hk,h⟩
    obtain ⟨J,hJ⟩ := Filter.eventually_atTop.mp h
    refine ⟨hk,J+1,?_⟩
    intro j hj
    obtain ⟨n,hn⟩ := hJ j (by omega)
    refine ⟨n,?_,(partitionCount_eq j n).trans hn⟩
    by_contra hz
    have : n < j := by omega
    have := A374486.low_zero this
    omega
  · rintro ⟨hk,J,hJ⟩
    refine ⟨hk, Filter.eventually_atTop.mpr ⟨J,?_⟩⟩
    intro j hj
    obtain ⟨n,_,hn⟩ := hJ j hj
    exact ⟨n,(partitionCount_eq j n).symm.trans hn⟩

/-- A proof of the proposed statement in pull request 89420. -/
theorem main :
    Set.Infinite {k : ℕ | 0 < k ∧ EventuallyExists k} ∧
    Set.Infinite {k : ℕ | 0 < k ∧ ¬EventuallyExists k} := by
  have h := A374486.infinite_and_coinfinite
  have h₁ : {k : ℕ | 0 < k ∧ EventuallyExists k} = {k : ℕ | A374486.stable k} := by
    ext k; exact (stable_iff_original k).symm
  have h₂ : {k : ℕ | 0 < k ∧ ¬EventuallyExists k} = {k : ℕ | 0 < k ∧ ¬A374486.stable k} := by
    ext k
    simp only [Set.mem_ofPred_eq,stable_iff_original]
    tauto
  rwa [h₁,h₂]

end A374486PR89420
namespace A374486PR89420

/-- The separate numerical conjecture from OEIS, expressed directly with the
positive multiplicities in the proposed statement. OEIS indices start at one. -/
theorem listed_no_oeis_fit :
    ¬ Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (Nat.nth (fun k : ℕ => 0 < k ∧ OMA.S_oeis_a374486.EventuallyExists k) (n-1) : ℝ))
      (fun n : ℕ => 1.03691 * Real.exp (0.594473 * Real.sqrt n)) := by
  have h : (fun k : ℕ => 0 < k ∧ OMA.S_oeis_a374486.EventuallyExists k) = A374486.stable := by
    funext k
    exact propext (stable_iff_original k).symm
  rw [h]
  exact A374486.listed_no_oeis_fit

end A374486PR89420


theorem OMA.solution : type_of% @OMA.S_oeis_a374486.main :=
  A374486PR89420.main
