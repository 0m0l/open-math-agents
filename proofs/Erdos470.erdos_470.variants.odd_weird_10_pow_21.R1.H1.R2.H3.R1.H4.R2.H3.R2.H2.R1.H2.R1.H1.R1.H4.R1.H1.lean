import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H4_R1
import Mathlib
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Forall2
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OddWeirdSubproblems

open Finset

abbrev Coordinates := List (ℕ × ℕ)

def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

def index (p e : ℕ) : ℚ := (powerSum p e : ℚ) / (p : ℚ) ^ e

def limitingIndex (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

structure Slot where
  prime : ℕ
  exponent : ℕ
  fixed : Bool

def Slot.Fits (s : Slot) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.prime = x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

def Slot.upper (s : Slot) : ℚ :=
  if s.fixed then index s.prime s.exponent else limitingIndex s.prime

def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

def tailUpper : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r + 1 => limitingIndex p * tailUpper (p + 2) r

theorem index_le_limitingIndex {p e : ℕ} (hp : 1 < p) :
    index p e ≤ limitingIndex p := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  have hpow : (0 : ℚ) < (p : ℚ) ^ e := pow_pos (by linarith) _
  unfold index limitingIndex
  rw [powerSum_eq_sum]
  push_cast
  rw [div_le_div_iff₀ hpow (sub_pos.mpr hpq), geom_sum_mul, pow_succ]
  linarith

theorem limitingIndex_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) :
    limitingIndex q ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold limitingIndex
  rw [div_le_div_iff₀ (sub_pos.mpr (hp'.trans_le hpq')) (sub_pos.mpr hp')]
  nlinarith

theorem index_nonneg (p e : ℕ) : 0 ≤ index p e := by unfold index; positivity

theorem limitingIndex_nonneg {p : ℕ} (hp : 1 < p) : 0 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (sub_nonneg.mpr hp'.le)

theorem coordinate_index_eq (xs : Coordinates) :
    (xs.map fun x => index x.1 x.2).prod = (divisorSum xs : ℚ) / (number xs : ℚ) := by
  induction xs with
  | nil => simp [divisorSum, number]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [index, divisorSum, number, List.map_cons, List.prod_cons, Nat.cast_mul,
      Nat.cast_pow, div_mul_div_comm]

theorem coordinate_prod_nonneg (xs : Coordinates) :
    0 ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => norm_num
  | cons x xs ih => exact mul_nonneg (index_nonneg _ _) ih

def PrimeCoordinates (xs : Coordinates) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

theorem number_cons (x : ℕ × ℕ) (xs : Coordinates) :
    number (x :: xs) = x.1 ^ x.2 * number xs := rfl

theorem number_append (xs ys : Coordinates) : number (xs ++ ys) = number xs * number ys := by
  simp [number, List.prod_append]

theorem divisorSum_append (xs ys : Coordinates) :
    divisorSum (xs ++ ys) = divisorSum xs * divisorSum ys := by
  simp [divisorSum, List.prod_append]

theorem number_pos {xs : Coordinates} (h : ∀ x ∈ xs, Nat.Prime x.1) : 0 < number xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [number_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)).pos _)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem divisorSum_eq {xs : Coordinates} (hs : PrimeCoordinates xs) :
    divisorSum xs = ∑ d ∈ (number xs).divisors, d := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, hlt⟩ := hs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hlt
    have hp' : ∀ y ∈ xs, Nat.Prime y.1 := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hcop : (x.1 ^ x.2).Coprime (number xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.coprime_pow_primes _ _ (hp x (by simp)) (hp' y hy) (horder y hy).ne
    rw [number_cons, hcop.sum_divisors_mul, ← ih ⟨hp', htail⟩,
      ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow (hp x (by simp))]
    change powerSum x.1 x.2 * divisorSum xs = _
    rw [powerSum_eq_sum]

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

structure Box where
  slots : List Slot
  next : ℕ
  remaining : ℕ

def Box.Matches (b : Box) (xs ys : Coordinates) : Prop :=
  List.Forall₂ Slot.Fits b.slots xs ∧ TailFits b.next ys ∧ ys.length = b.remaining

def Box.Closed (b : Box) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

def Box.upper (b : Box) : ℚ := (b.slots.map Slot.upper).prod * tailUpper b.next b.remaining

theorem primeCoordinates_left {xs ys : Coordinates} (h : PrimeCoordinates (xs ++ ys)) :
    PrimeCoordinates xs :=
  ⟨fun x hx => h.1 x (List.mem_append_left _ hx), (List.pairwise_append.mp h.2).1⟩

def tightlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: as => decide (a < b) && tightlySorted (b :: as)

theorem tightlySorted_pairwise {ds : List ℕ} (h : tightlySorted ds = true) :
    ds.Pairwise (· < ·) := by
  induction ds with
  | nil => exact .nil
  | cons a ds ih =>
    cases ds with
    | nil => exact .cons (by simp) .nil
    | cons b ds =>
      simp only [tightlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      refine .cons ?_ hpw
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

theorem tightlySorted_nodup {ds : List ℕ} (h : tightlySorted ds = true) : ds.Nodup :=
  (tightlySorted_pairwise h).imp Nat.ne_of_lt

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def Box.ClosedBelow (b : Box) (B : ℕ) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    number (xs ++ ys) < B → (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def RankFloor : List ℕ → Coordinates → Prop
  | [], _ => True
  | _ :: _, [] => True
  | p :: ps, x :: xs => p ≤ x.1 ∧ RankFloor ps xs

theorem tailFits_weaken {p q : ℕ} {xs : Coordinates} (hp : p ≤ q) (h : TailFits q xs) :
    TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨r, e⟩ := x
    obtain ⟨hlo, hpos, hprime, hodd, he, ht⟩ := h
    exact ⟨hp.trans hlo, hpos, hprime, hodd, he, ht⟩

theorem one_le_limitingIndex {p : ℕ} (hp : 1 < p) : 1 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  unfold limitingIndex
  rw [le_div_iff₀ (sub_pos.mpr hp')]
  linarith

theorem floorIndex_ge_one {ps : List ℕ} (hp : ∀ p ∈ ps, 1 < p) :
    1 ≤ (ps.map limitingIndex).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (one_le_limitingIndex (hp p (by simp)))
      (ih (fun q hq => hp q (by simp [hq])))

theorem floorIndex_upper {ps : List ℕ} {xs : Coordinates}
    (hr : RankFloor ps xs) (hlen : xs.length ≤ ps.length)
    (hp : ∀ p ∈ ps, 1 < p) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ps.map limitingIndex).prod := by
  induction ps generalizing xs with
  | nil =>
    have hn : xs = [] := by simpa using hlen
    simp [hn]
  | cons p ps ih =>
    cases xs with
    | nil => exact floorIndex_ge_one hp
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hpq, ht⟩ := hr
      have hp' := hp p (by simp)
      have hq : 1 < q := hp'.trans_le hpq
      exact mul_le_mul ((index_le_limitingIndex hq).trans (limitingIndex_antitone hp' hpq))
        (ih ht (by simpa using hlen) (fun r hr => hp r (by simp [hr])))
        (coordinate_prod_nonneg _) (limitingIndex_nonneg hp')

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ} (hv : v ∉ D)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (htouch : a + v ≤ b + 1) :
    ∀ x, a ≤ x → x ≤ b + v → ∃ t ⊆ insert v D, ∑ d ∈ t, d = x := by
  intro x ha hb
  by_cases hx : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x ha hx
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    refine ⟨insert v t, Finset.insert_subset_insert _ ht, ?_⟩
    rw [Finset.sum_insert (fun h => hv (ht h)), hs]
    omega

theorem subsetSumIntervalReflect {D : Finset ℕ} {a b : ℕ}
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (hab : a ≤ b) (hb : b ≤ ∑ d ∈ D, d) :
    ∀ x, (∑ d ∈ D, d) - b ≤ x → x ≤ (∑ d ∈ D, d) - a →
      ∃ t ⊆ D, ∑ d ∈ t, d = x := by
  intro x hlow hhigh
  obtain ⟨t, ht, hs⟩ := hcover ((∑ d ∈ D, d) - x) (by omega) (by omega)
  refine ⟨D \ t, Finset.sdiff_subset, ?_⟩
  have htotal := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

def bitsStep (bits value : ℕ) : ℕ := bits ||| (bits <<< value)

def subsetBits : List ℕ → ℕ
  | [] => 1
  | w :: ws => bitsStep (subsetBits ws) w

theorem testBit_subsetBits {ds : List ℕ} (hnodup : ds.Nodup) {x : ℕ}
    (h : (subsetBits ds).testBit x = true) :
    ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        change (1 : ℕ).testBit (x + 1) = true at h
        simp [Nat.testBit_succ] at h
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons w ws ih =>
    obtain ⟨hnmem, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [subsetBits, bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨hlo, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hr
      have hnot : w ∉ t := fun hmem => hnmem (List.mem_toFinset.mp (ht hmem))
      refine ⟨insert w t, by simpa using Finset.insert_subset_insert w ht, ?_⟩
      rw [sum_insert hnot, hs]
      omega

def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := 2 ^ (b + 1 - a) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

theorem cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x hlo hhi
  simp only [bitIntervalOk, decide_eq_true_eq] at h
  have hb := congrArg (fun k : ℕ => k.testBit (x - a)) h
  have hj : x - a < b + 1 - a := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true] at hb
  rw [show a + (x - a) = x by omega] at hb
  exact testBit_subsetBits hnodup hb

def growIntervalOk (a : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, w :: ws => decide (a + w ≤ b + 1) && growIntervalOk a (b + w) ws

theorem cover_of_growIntervalOk {ds ws : List ℕ} {a b : ℕ}
    (hnodup : (ds ++ ws).Nodup) (hcover : Covered ds.toFinset a b)
    (h : growIntervalOk a b ws = true) :
    Covered (ds ++ ws).toFinset a (b + ws.sum) := by
  induction ws generalizing ds b with
  | nil => simpa using hcover
  | cons w ws ih =>
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have heq : ds ++ w :: ws = (ds ++ [w]) ++ ws := by simp [List.append_assoc]
    rw [heq] at hnodup ⊢
    rw [List.sum_cons, ← Nat.add_assoc]
    apply ih hnodup _ h.2
    have hnot : w ∉ ds.toFinset := by
      intro hw
      have hnd : (ds ++ [w]).Nodup := (List.nodup_append.mp hnodup).1
      exact (List.nodup_append.mp hnd).2.2 _ (List.mem_toFinset.mp hw) _ (by simp) rfl
    have heq' : (ds ++ [w]).toFinset = insert w ds.toFinset := by
      ext d
      simp
    rw [heq']
    exact subsetSumIntervalInsert hnot hcover h.1

theorem cover_mono {D E : Finset ℕ} {a b : ℕ} (hDE : D ⊆ E)
    (h : Covered D a b) : Covered E a b := by
  intro x hx hy
  obtain ⟨t, ht, hs⟩ := h x hx hy
  exact ⟨t, ht.trans hDE, hs⟩

def divisorListOk (n : ℕ) (ds : List ℕ) : Bool :=
  tightlySorted ds && ds.all (fun d => decide (d ∣ n ∧ d < n))

theorem divisorListOk_sound {n : ℕ} {ds : List ℕ} (h : divisorListOk n ds = true) :
    ds.Nodup ∧ ds.toFinset ⊆ n.properDivisors := by
  simp only [divisorListOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨tightlySorted_nodup h.1, fun d hd => Nat.mem_properDivisors.mpr (h.2 d (List.mem_toFinset.mp hd))⟩

theorem cover_of_validated_growth {n a b : ℕ} {ds ws : List ℕ}
    (hd : divisorListOk n (ds ++ ws) = true)
    (hb : bitIntervalOk ds a b = true) (hg : growIntervalOk a b ws = true) :
    Covered n.properDivisors a (b + ws.sum) := by
  obtain ⟨hnodup, hsub⟩ := divisorListOk_sound hd
  exact cover_mono hsub (cover_of_growIntervalOk hnodup
    (cover_of_bitIntervalOk (List.nodup_append.mp hnodup).1 hb) hg)

theorem sum_toFinset_of_nodup {ds : List ℕ} (h : ds.Nodup) :
    ∑ d ∈ ds.toFinset, d = ds.sum := by
  simpa using List.sum_toFinset (fun x : ℕ => x) h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

structure IntervalSource where
  kind : ℕ
  low : ℕ
  high : ℕ

structure CoreCoverage where
  proper : List ℕ
  small : List ℕ
  growing : List ℕ
  seedLo : ℕ
  seedHi : ℕ
  central : List IntervalSource

def IntervalSource.ok (n : ℕ) (c : CoreCoverage) (t : IntervalSource) : Bool :=
  if t.kind = 0 then
    divisorListOk n (c.small ++ c.growing) &&
      bitIntervalOk c.small c.seedLo c.seedHi &&
      growIntervalOk c.seedLo c.seedHi c.growing &&
      decide (c.seedLo ≤ t.low ∧ t.high ≤ c.seedHi + c.growing.sum)
  else if t.kind = 1 then
    divisorListOk n c.small && bitIntervalOk c.small t.low t.high
  else if t.kind = 2 then
    divisorListOk n c.proper && tightlySorted c.small &&
      decide (c.small = c.proper.take c.small.length) &&
      bitIntervalOk c.small t.low t.high &&
      decide (t.low ≤ t.high ∧ t.high ≤ c.proper.sum)
  else false

end OddWeirdSubproblems

namespace OddWeirdSubproblems

structure BranchPruning where
  verify : Box → List ℕ → Option (Bool × List ℕ)
  sound : ∀ {b data tail}, verify b data = some (true, tail) → b.Closed

def BranchPruning.none : BranchPruning where
  verify _ data := some (false, data)
  sound := by
    intro _ _ _ h
    simp at h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def raiseAfterOddExclusion (b : Box) (i : ℕ) (s : Slot) : Box :=
  let step := if Even s.exponent then 2 else 1
  {b with slots := b.slots.set i {s with exponent := s.exponent + step}}

structure OddSplitReplay where
  verify : Box → List ℕ → Option (Option (ℕ × Slot) × List ℕ)
  sound : ∀ {b data i s rest B}, verify b data = some (some (i, s), rest) →
    (Even s.exponent → ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B) →
    (raiseAfterOddExclusion b i s).ClosedBelow B → b.ClosedBelow B

def OddSplitReplay.none : OddSplitReplay where
  verify _ data := some (Option.none, data)
  sound := by
    intro _ _ _ _ _ _ h
    simp at h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def PrefixGapBound : ℕ → List ℕ → Prop
  | _, [] => True
  | G, d :: ds => d ≤ G ∧ PrefixGapBound (G + d) ds

theorem PrefixGapBound.scale {G : ℕ} {ds : List ℕ} (h : PrefixGapBound G ds) (v : ℕ) :
    PrefixGapBound (v * G) (ds.map (v * ·)) := by
  induction ds generalizing G with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨hd, hs⟩ := h
    exact ⟨Nat.mul_le_mul_left v hd, by simpa only [Nat.mul_add] using ih hs⟩

private theorem growIntervalOk_of_prefixGapBound {C T G : ℕ} {ws : List ℕ}
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    growIntervalOk C (T - C) ws = true := by
  induction ws generalizing T G with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨hw, htail⟩ := hgap
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    rw [show T - C + w = T + w - C by omega]
    exact ih htail (by omega)

theorem cover_of_fresh_prefixGapBound {D : Finset ℕ} {ws : List ℕ} {C T G : ℕ}
    (hcover : Covered D C (T - C)) (hnd : ws.Nodup) (hfresh : Disjoint D ws.toFinset)
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    Covered (D ∪ ws.toFinset) C (T + ws.sum - C) := by
  have hnodup : (D.toList ++ ws).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨Finset.nodup_toList _, hnd, ?_⟩
    intro d hd d' hd' h
    subst d'
    exact (Finset.disjoint_left.mp hfresh) (Finset.mem_toList.mp hd) (List.mem_toFinset.mpr hd')
  have hg := cover_of_growIntervalOk hnodup (by simpa using hcover)
    (growIntervalOk_of_prefixGapBound hgap hwidth)
  simpa only [List.toFinset_append, Finset.toList_toFinset, show T - C + ws.sum = T + ws.sum - C by omega]
    using hg

private theorem sumDivisors_coprime_prime_power {u p : ℕ} (hp : p.Prime) (hpu : ¬ p ∣ u)
    (b : ℕ) : (∑ d ∈ (u * p ^ b).divisors, d) =
      (∑ d ∈ u.divisors, d) * ∑ j ∈ range (b + 1), p ^ j := by
  rw [((hp.coprime_iff_not_dvd.mpr hpu).symm.pow_right b).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hp]

private theorem sumProperDivisors_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) =
      (∑ d ∈ (u * p ^ a).properDivisors, d) + p ^ (a + 1) * (∑ d ∈ u.properDivisors, d) + u * p ^ a := by
  let hsum := sumDivisors_coprime_prime_power hp hpu
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      (∑ d ∈ (u * p ^ a).divisors, d) + (∑ d ∈ u.divisors, d) * p ^ (a + 1) := by
    rw [hsum, hsum, sum_range_succ, Nat.mul_add]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)), Nat.add_mul,
    mul_comm (∑ d ∈ u.properDivisors, d)] at h
  omega

theorem cover_raise_coprime_prime_power {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let n := u * p ^ (a + 1)
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m n v T U hcover hscaled hlast
  let ws := ds.map (v * ·)
  have hv : 0 < v := pow_pos hp.pos _
  have hm : 0 < m := Nat.mul_pos hu (pow_pos hp.pos _)
  have hn : n = m * p := by simp only [n, m, pow_succ, mul_assoc]
  have hvnot : ¬ v ∣ m := by
    intro hvm
    apply hpu
    apply (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos a)).mp
    simpa only [v, m, pow_succ, mul_comm p, mul_comm u] using hvm
  have hval {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, d = v * e := by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    exact ⟨e, hds ▸ List.mem_toFinset.mpr he, heq.symm⟩
  have hfresh : Disjoint m.properDivisors ws.toFinset := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨e, _, rfl⟩ := hval hd'
    exact hvnot ((dvd_mul_right v e).trans (Nat.mem_properDivisors.mp hd).1)
  have hws : ws.Nodup := hnd.map (mul_right_injective₀ hv.ne')
  have hsum : ws.sum = v * U := by
    unfold U
    rw [← hds, sum_toFinset_of_nodup hnd]
    simpa only [List.map_id, ws, id_eq] using List.sum_map_mul_left ds id v
  have hc := cover_of_fresh_prefixGapBound hcover hws hfresh (hgap.scale v) hscaled
  rw [hsum] at hc
  have hnot : m ∉ m.properDivisors ∪ ws.toFinset := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact Nat.self_notMem_properDivisors h
    · obtain ⟨e, _, he⟩ := hval h
      exact hvnot ⟨e, he⟩
  have hmore := subsetSumIntervalInsert hnot hc (by omega : C + m ≤ T + v * U - C + 1)
  have hsub : insert m (m.properDivisors ∪ ws.toFinset) ⊆ n.properDivisors := by
    have hmlt : m < n := by
      rw [hn]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt hm
    have hmdvd : m ∣ n := hn ▸ dvd_mul_right m p
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.mem_properDivisors.mpr ⟨hmdvd, hmlt⟩
    rcases Finset.mem_union.mp hd with hd | hd
    · exact Nat.mem_properDivisors.mpr
        ⟨(Nat.mem_properDivisors.mp hd).1.trans hmdvd, (Nat.mem_properDivisors.mp hd).2.trans hmlt⟩
    · obtain ⟨e, he, rfl⟩ := hval hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
      change v * e ∈ (u * v).properDivisors
      rw [mul_comm u v]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left v hdvd, Nat.mul_lt_mul_of_pos_left hlt hv⟩
  have htotal : (∑ d ∈ n.properDivisors, d) = T + v * U + m :=
    sumProperDivisors_raise_coprime_prime_power (a := a) hp hpu
  rw [htotal, show T + v * U + m - C = T + v * U - C + m by omega]
  exact cover_mono hsub hmore

private theorem mul_sumProperDivisors_le_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    p * (∑ d ∈ (u * p ^ a).properDivisors, d) ≤ (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) := by
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      p * (∑ d ∈ (u * p ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [sumDivisors_coprime_prime_power hp hpu (a + 1), sumDivisors_coprime_prime_power hp hpu a,
      geom_sum_succ, Nat.mul_add, Nat.mul_one, mul_left_comm]
  have hm : u * p ^ (a + 1) = p * (u * p ^ a) := by
    rw [pow_succ]
    ac_rfl
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a), Nat.mul_add] at h
  conv at h =>
    lhs
    arg 2
    rw [hm]
  omega

theorem cover_raise_coprime_prime_power_add {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hC : 0 < C) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    ∀ j : ℕ, let n := u * p ^ (a + j)
      Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m v T U hcover hscaled hlast j
  let M (b : ℕ) := u * p ^ b
  let V (b : ℕ) := p ^ (b + 1)
  let S (b : ℕ) := ∑ d ∈ (M b).properDivisors, d
  have hpush {x y : ℕ} (h : x + 2 * C ≤ y + 1) :
      p * x + 2 * C ≤ p * y + 1 := by
    have hm := Nat.mul_le_mul_left p (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Nat.le_mul_of_pos_left (2 * C - 1) hp.pos
    omega
  have hstep (b : ℕ) (hc : Covered (M b).properDivisors C (S b - C))
      (hs : V b * G + 2 * C ≤ S b + 1) (hl : M b + 2 * C ≤ S b + V b * U + 1) :
      Covered (M (b + 1)).properDivisors C (S (b + 1) - C) ∧
      V (b + 1) * G + 2 * C ≤ S (b + 1) + 1 ∧
      M (b + 1) + 2 * C ≤ S (b + 1) + V (b + 1) * U + 1 := by
    have hM : M (b + 1) = p * M b := by
      unfold M
      rw [pow_succ]
      ac_rfl
    have hV : V (b + 1) = p * V b := by simp only [V, pow_succ']
    have hS : p * S b ≤ S (b + 1) := mul_sumProperDivisors_le_raise_coprime_prime_power hp hpu
    refine ⟨cover_raise_coprime_prime_power (a := b) hu hp hpu hnd hds hgap hc hs hl, ?_, ?_⟩
    · rw [hV, mul_assoc]
      exact (hpush hs).trans (Nat.add_le_add_right hS 1)
    · rw [hM, hV, mul_assoc p (V b) U]
      have hh := hpush hl
      rw [Nat.mul_add] at hh
      exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hS _) 1)
  have hall (i : ℕ) : Covered (M (a + i)).properDivisors C (S (a + i) - C) ∧
      V (a + i) * G + 2 * C ≤ S (a + i) + 1 ∧
      M (a + i) + 2 * C ≤ S (a + i) + V (a + i) * U + 1 := by
    induction i with
    | zero => exact ⟨hcover, hscaled, hlast⟩
    | succ i ih => exact hstep (a + i) ih.1 ih.2.1 ih.2.2
  exact (hall j).1

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def GapUpTo (n g : ℕ) : Prop :=
  ∀ d ∈ n.properDivisors, d ≤ g + ∑ x ∈ n.properDivisors.filter (· < d), x

instance (n g : ℕ) : Decidable (GapUpTo n g) := by
  unfold GapUpTo
  infer_instance

private theorem sum_filtered_toFinset_eq_listSum {ds : List ℕ} (hnd : ds.Nodup) (d : ℕ) :
    (∑ x ∈ ds.toFinset.filter (· < d), x) = (ds.filter (fun x => decide (x < d))).sum := by
  rw [← sum_toFinset_of_nodup (hnd.filter (fun x => decide (x < d))), List.toFinset_filter]
  simp

private theorem prefixGapBound_of_sortedLT {ds : List ℕ} {g : ℕ} (hs : ds.SortedLT)
    (hg : ∀ d ∈ ds, d ≤ g + (ds.filter (fun x => decide (x < d))).sum) :
    PrefixGapBound g ds := by
  induction ds generalizing g with
  | nil => trivial
  | cons w ds ih =>
    obtain ⟨hsmall, htail⟩ := List.pairwise_cons.mp hs.pairwise
    refine ⟨?_, ih htail.sortedLT ?_⟩
    · have hnil : ds.filter (fun d => decide (d < w)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro d hd
        simpa only [decide_eq_true_eq] using not_lt_of_gt (hsmall d hd)
      have hw := hg w List.mem_cons_self
      simpa [List.filter_cons, hnil] using hw
    · intro d hd
      have hh := hg d (List.mem_cons_of_mem _ hd)
      simpa [List.filter_cons, hsmall d hd, Nat.add_assoc] using hh

theorem GapUpTo.prefixGapBound_sort {n g : ℕ} (hg : GapUpTo n g) :
    PrefixGapBound g n.properDivisors.sort := by
  let ds := n.properDivisors.sort
  have hd : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  apply prefixGapBound_of_sortedLT (Finset.sortedLT_sort n.properDivisors)
  intro d hmem
  rw [← sum_filtered_toFinset_eq_listSum (Finset.sort_nodup _ _) d, hd]
  exact hg d (hd ▸ List.mem_toFinset.mpr hmem)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def HasSubsetSum (D : Finset ℕ) (x : ℕ) : Prop := ∃ t ⊆ D, ∑ d ∈ t, d = x

def DenseLowSums (D : Finset ℕ) (C G : ℕ) : Prop :=
  ∀ j, j + G ≤ C → ∃ x, j ≤ x ∧ x < j + G ∧ HasSubsetSum D x

theorem DenseLowSums.mono {D E : Finset ℕ} {C G : ℕ} (h : DenseLowSums D C G)
    (hsub : D ⊆ E) : DenseLowSums E C G := by
  intro j hj
  obtain ⟨x, hx, hy, t, ht, hs⟩ := h j hj
  exact ⟨x, hx, hy, t, ht.trans hsub, hs⟩

theorem gapUpTo_of_central_and_low {n C G : ℕ}
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ n.properDivisors, d)
    (hcovered : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hlow : DenseLowSums n.properDivisors C G) : GapUpTo n G := by
  intro d hd
  let D := n.properDivisors
  let T := ∑ v ∈ D, v
  let S := ∑ v ∈ D.filter (· < d), v
  change d ≤ G + S
  by_contra! hgap
  have hdT : d ≤ T := single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
  have hC' : 2 * C ≤ T := hC
  have hgap' : S + G < d := by omega
  obtain ⟨x, hx, hx', t, hsub, hsum⟩ : ∃ x, S < x ∧ x ≤ S + G ∧ HasSubsetSum D x := by
    by_cases hS : S < C
    · by_cases hspace : S + 1 + G ≤ C
      · obtain ⟨x, hx, hx', hp⟩ := hlow (S + 1) hspace
        exact ⟨x, by omega, by omega, hp⟩
      · have hc := hcovered C le_rfl (by omega : C ≤ T - C)
        exact ⟨C, hS, by omega, hc⟩
    · by_cases hS' : S < T - C
      · have hc := hcovered (S + 1) (by omega) (by omega : S + 1 ≤ T - C)
        exact ⟨S + 1, by omega, by omega, hc⟩
      · let j := T - (S + G)
        have hj : j + G ≤ C := by dsimp [j]; omega
        obtain ⟨z, hz, hz', t, ht, hs⟩ := hlow j hj
        have ht' := sum_sdiff (f := fun v : ℕ => v) ht
        change (∑ v ∈ D \ t, v) + (∑ v ∈ t, v) = T at ht'
        refine ⟨T - z, ?_, ?_, D \ t, sdiff_subset, ?_⟩
        · dsimp [j] at hz'
          omega
        · dsimp [j] at hz
          omega
        · omega
  have hsmall : t ⊆ D.filter (· < d) := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨hsub hv, ?_⟩
    have hle : v ≤ ∑ k ∈ t, k := single_le_sum (f := fun k : ℕ => k) (fun _ _ => Nat.zero_le _) hv
    omega
  have hle : (∑ v ∈ t, v) ≤ S := sum_le_sum_of_subset hsmall
  omega

private def spreadLowBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | g + 1, bits => bits ||| (spreadLowBits g bits >>> 1)

private theorem spreadLowBits_sound {g bits j : ℕ}
    (h : (spreadLowBits g bits).testBit j = true) :
    ∃ i < g, bits.testBit (j + i) = true := by
  induction g generalizing j with
  | zero => simp [spreadLowBits] at h
  | succ g ih =>
    simp only [spreadLowBits, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, Nat.zero_lt_succ _, by simpa using h⟩
    · obtain ⟨i, hi, hbit⟩ := ih h
      refine ⟨i + 1, by omega, ?_⟩
      rw [show j + (i + 1) = 1 + j + i by omega]
      exact hbit

def lowDensityOk (ds : List ℕ) (C G : ℕ) : Bool :=
  let mask := 2 ^ (C + 1 - G) - 1
  decide ((spreadLowBits G (subsetBits ds) &&& mask) = mask)

theorem lowDensityOk_sound {ds : List ℕ} {C G : ℕ} (hn : ds.Nodup)
    (h : lowDensityOk ds C G = true) : DenseLowSums ds.toFinset C G := by
  intro j hj
  simp only [lowDensityOk, decide_eq_true_eq] at h
  have hbit := congrArg (fun bits : ℕ => bits.testBit j) h
  have hj' : j < C + 1 - G := by omega
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hj', Bool.and_true] at hbit
  obtain ⟨i, hi, hsum⟩ := spreadLowBits_sound hbit
  exact ⟨j + i, by omega, by omega, testBit_subsetBits hn hsum⟩

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private def primeLayers (p : ℕ) (full : List ℕ) : ℕ → List ℕ
  | 0 => []
  | e + 1 => primeLayers p full e ++ full.map (p ^ e * ·)

def primePowerProperDivisorList (u p e : ℕ) (ds : List ℕ) : List ℕ :=
  primeLayers p (ds ++ [u]) e ++ ds.map (p ^ e * ·)

private theorem mem_primeLayers {p e d : ℕ} {full : List ℕ} :
    d ∈ primeLayers p full e ↔ ∃ j < e, ∃ b ∈ full, d = p ^ j * b := by
  induction e with
  | zero => simp [primeLayers]
  | succ e ih =>
    simp only [primeLayers, List.mem_append, ih, List.mem_map]
    constructor
    · rintro (⟨j, hj, b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact ⟨j, hj.trans (Nat.lt_succ_self _), b, hb, rfl⟩
      · exact ⟨e, Nat.lt_succ_self _, b, hb, rfl⟩
    · rintro ⟨j, hj, b, hb, rfl⟩
      by_cases h : j = e
      · subst j
        exact Or.inr ⟨b, hb, rfl⟩
      · exact Or.inl ⟨j, by omega, b, hb, rfl⟩

private theorem nodup_append_primeLayer {p e : ℕ} {full tail : List ℕ} (hp : 0 < p)
    (hfull : ∀ b ∈ full, ¬ p ∣ b) (hprev : (primeLayers p full e).Nodup) (htail : tail.Nodup) :
    (primeLayers p full e ++ tail.map (p ^ e * ·)).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨hprev, htail.map (mul_right_injective₀ (pow_ne_zero e hp.ne')), ?_⟩
  intro d hd d' hd' heq
  obtain ⟨j, hj, b, hb, rfl⟩ := mem_primeLayers.mp hd
  obtain ⟨b', _, rfl⟩ := List.mem_map.mp hd'
  have hpow : p ^ (j + 1) ∣ p ^ e * b' :=
    (pow_dvd_pow p (Nat.succ_le_of_lt hj)).trans (dvd_mul_right _ _)
  rw [← heq, pow_succ] at hpow
  exact hfull b hb ((Nat.mul_dvd_mul_iff_left (pow_pos hp j)).mp hpow)

theorem primePowerProperDivisorList_spec {u p e : ℕ} {ds : List ℕ} (hu : 0 < u)
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hnd : ds.Nodup) (hds : ds.toFinset = u.properDivisors) :
    (primePowerProperDivisorList u p e ds).Nodup ∧
      (primePowerProperDivisorList u p e ds).toFinset = (u * p ^ e).properDivisors := by
  let full := ds ++ [u]
  have hu' : u ∉ ds := fun h => Nat.self_notMem_properDivisors (hds ▸ List.mem_toFinset.mpr h)
  have hfull : full.toFinset = u.divisors := by
    rw [← Nat.insert_self_properDivisors hu.ne', ← hds]
    ext d
    simp [full]
  have hfullNd : full.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hnd, by simp, ?_⟩
    intro b hb c hc hbc
    rw [List.mem_singleton.mp hc] at hbc
    exact hu' (hbc ▸ hb)
  have hfullDvd (b : ℕ) (hb : b ∈ full) : b ∣ u :=
    Nat.dvd_of_mem_divisors (hfull ▸ List.mem_toFinset.mpr hb)
  have hfresh (b : ℕ) (hb : b ∈ full) : ¬ p ∣ b := fun hd => hpu (hd.trans (hfullDvd b hb))
  have hprev (j : ℕ) : (primeLayers p full j).Nodup := by
    induction j with
    | zero => simp [primeLayers]
    | succ j ih => exact nodup_append_primeLayer hp.pos hfresh ih hfullNd
  refine ⟨nodup_append_primeLayer hp.pos hfresh (hprev e) hnd, ?_⟩
  ext d
  change d ∈ (primeLayers p full e ++ ds.map (p ^ e * ·)).toFinset ↔ _
  rw [List.mem_toFinset, List.mem_append, mem_primeLayers, List.mem_map, Nat.mem_properDivisors]
  constructor
  · rintro (⟨j, hj, b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
    · have hbu := hfullDvd b hb
      refine ⟨?_, ?_⟩
      · simpa only [mul_comm u (p ^ e)] using mul_dvd_mul (pow_dvd_pow p hj.le) hbu
      · calc
          _ ≤ p ^ j * u := Nat.mul_le_mul_left _ (Nat.le_of_dvd hu hbu)
          _ < p ^ e * u := Nat.mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hp.one_lt hj) hu
          _ = _ := mul_comm _ _
    · obtain ⟨hbu, hlt⟩ := Nat.mem_properDivisors.mp (hds ▸ List.mem_toFinset.mpr hb)
      rw [mul_comm u (p ^ e)]
      exact ⟨mul_dvd_mul_left _ hbu, Nat.mul_lt_mul_of_pos_left hlt (pow_pos hp.pos e)⟩
  · rintro ⟨hdiv, hlt⟩
    obtain ⟨b, q, hbu, hq, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hdiv
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hq
    by_cases hje : j = e
    · subst j
      have hbu' : b ∈ u.properDivisors := Nat.mem_properDivisors.mpr
        ⟨hbu, (Nat.mul_lt_mul_right (pow_pos hp.pos e)).mp hlt⟩
      exact Or.inr ⟨b, List.mem_toFinset.mp (hds.symm ▸ hbu'), mul_comm _ _⟩
    · have hbu' : b ∈ u.divisors := Nat.mem_divisors.mpr ⟨hbu, hu.ne'⟩
      exact Or.inl ⟨j, by omega, b, List.mem_toFinset.mp (hfull.symm ▸ hbu'), mul_comm _ _⟩

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem coprime_coordinateProduct {p : ℕ} {xs : Coordinates} (hp : p.Prime)
    (hv : ∀ x ∈ xs, x.1.Prime) (hf : ∀ x ∈ xs, p ≠ x.1) : p.Coprime (number xs) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro w hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  rw [← pow_one p]
  exact Nat.coprime_pow_primes _ _ hp (hv x hx) (hf x hx)

theorem cover_proper_central {n lo hi : ℕ}
    (h : Covered n.properDivisors lo hi) (hlo : lo ≤ hi)
    (hhi : hi ≤ ∑ d ∈ n.properDivisors, d)
    (hmid : (∑ d ∈ n.properDivisors, d) / 2 ≤ hi) :
    Covered n.properDivisors lo ((∑ d ∈ n.properDivisors, d) - lo) := by
  intro x hx hy
  by_cases hx' : x ≤ hi
  · exact h x hx hx'
  · exact subsetSumIntervalReflect h hlo hhi x (by omega) hy

structure CentralCoverData where
  seed : List ℕ
  growth : List ℕ
  low : ℕ
  seedHigh : ℕ

def CentralCoverData.ok (data : CentralCoverData) (n total : ℕ) : Bool :=
  let high := data.seedHigh + data.growth.sum
  divisorListOk n (data.seed ++ data.growth) &&
    bitIntervalOk data.seed data.low data.seedHigh &&
    growIntervalOk data.low data.seedHigh data.growth &&
    decide (data.low ≤ high ∧ high ≤ total ∧ total / 2 ≤ high)

theorem CentralCoverData.sound {data : CentralCoverData} {n total : ℕ}
    (hsum : ∑ d ∈ n.properDivisors, d = total) (h : data.ok n total = true) :
    Covered n.properDivisors data.low (total - data.low) := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← hsum]
  exact cover_proper_central (cover_of_validated_growth h.1.1.1 h.1.1.2 h.1.2)
    h.2.1 (hsum.symm ▸ h.2.2.1) (hsum.symm ▸ h.2.2.2)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def FreshIntervalBudget (base P r C G M : ℕ) : Prop :=
  let R := base * (P - 2 * r)
  let Z := base * P
  let K := (2 * C - 1) * P
  2 * r * G * Z + M * K ≤ M * R ∧ Z + K ≤ (P + 1) * R

instance (base P r C G M : ℕ) : Decidable (FreshIntervalBudget base P r C G M) := by
  unfold FreshIntervalBudget
  infer_instance

theorem properDivisors_subset_of_dvd {u v : ℕ} (hv : 0 < v) (huv : u ∣ v) :
    u.properDivisors ⊆ v.properDivisors := by
  intro d h
  obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp h
  exact Nat.mem_properDivisors.mpr ⟨hd.trans huv, hlt.trans_le (Nat.le_of_dvd hv huv)⟩

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def FreshTwoCaseBudget (base P r C G M : ℕ) : Prop :=
  let R := base * (P - 2 * r)
  let Z := base * P
  let K := (2 * C - 1) * P
  2 * r * Z + M * K ≤ M * R ∧
    Z + K ≤ (P + 1) * R ∧
    2 * r * G * Z + M * K ≤ M * (R + Z) ∧
    2 * r * G * base + (G + 1) * K ≤ R

instance (base P r C G M : ℕ) : Decidable (FreshTwoCaseBudget base P r C G M) := by
  unfold FreshTwoCaseBudget
  infer_instance

open Finset

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem properSum_of_validCoordinates {fs : Coordinates} (hv : PrimeCoordinates fs) :
    ∑ d ∈ (number fs).properDivisors, d = divisorSum fs - number fs := by
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number fs)
  rw [← divisorSum_eq hv] at hs
  omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def knownTailLiftOk (C G : ℕ) (pre : Coordinates) : Coordinates → Bool
  | [] => true
  | (p, e) :: ys =>
    let m := number pre
    let T := divisorSum pre - m
    decide (p * G + 2 * C ≤ T + 1 ∧ m + 2 * C ≤ (p + 1) * T + 1) &&
      knownTailLiftOk C G (pre ++ [(p, e)]) ys

theorem knownTailLiftOk_sound {pre ys : Coordinates} {C G : ℕ}
    (hv : PrimeCoordinates (pre ++ ys)) (hC : 0 < C) (hG : 0 < G)
    (hCT : 2 * C ≤ ∑ d ∈ (number pre).properDivisors, d)
    (hlow : DenseLowSums (number pre).properDivisors C G)
    (hcovered : Covered (number pre).properDivisors C
      ((∑ d ∈ (number pre).properDivisors, d) - C))
    (hok : knownTailLiftOk C G pre ys = true) :
    Covered (number (pre ++ ys)).properDivisors C
      ((∑ d ∈ (number (pre ++ ys)).properDivisors, d) - C) := by
  induction ys generalizing pre with
  | nil => simpa only [List.append_nil] using hcovered
  | cons y ys ih =>
    obtain ⟨p, e⟩ := y
    let m := number pre
    let T := ∑ d ∈ m.properDivisors, d
    let new := pre ++ [(p, e)]
    have hpre := primeCoordinates_left hv
    have hm : 0 < m := number_pos hpre.1
    have hp : p.Prime := hv.1 (p, e) (List.mem_append_right _ (by simp))
    have hnot : ¬ p ∣ m := by
      apply hp.coprime_iff_not_dvd.mp
      exact coprime_coordinateProduct hp hpre.1 fun x hx =>
        ((List.pairwise_append.mp hv.2).2.2 x hx (p, e) (by simp)).ne.symm
    have hT : T = divisorSum pre - m := properSum_of_validCoordinates hpre
    simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hlift := cover_raise_coprime_prime_power_add (a := 0) hm hp hnot hC
      (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _)
      (gapUpTo_of_central_and_low hG hCT hcovered hlow).prefixGapBound_sort
    simp only [pow_zero, mul_one, zero_add, pow_one] at hlift
    have hs : p * G + 2 * C ≤ T + 1 := by rw [hT]; exact hok.1.1
    have hl : m + 2 * C ≤ T + p * T + 1 := by
      rw [hT]
      simpa only [Nat.add_mul, Nat.one_mul, Nat.add_comm (p * _)] using hok.1.2
    have heq : number new = m * p ^ e := by
      rw [number_append, number_cons, show number [] = 1 from rfl, Nat.mul_one]
    have hv' : PrimeCoordinates (new ++ ys) := by
      simpa only [new, List.append_assoc, List.singleton_append] using hv
    have hm' : 0 < number new := number_pos (primeCoordinates_left hv').1
    have hsub := properDivisors_subset_of_dvd hm' (heq.symm ▸ dvd_mul_right m (p ^ e))
    have hnew := ih hv' (hCT.trans (sum_le_sum_of_subset hsub)) (hlow.mono hsub)
      (heq.symm ▸ hlift hcovered hs hl e) hok.2
    simpa only [new, List.append_assoc, List.singleton_append] using hnew

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private theorem rawTail_eq (ys : Coordinates) (next : ℕ) :
    ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next = TailFits next ys := by
  induction ys generalizing next with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    simp only [List.foldr_cons, TailFits, ih]

end OddWeirdSubproblems
namespace OddWeirdSubproblems

def fangFifthBandClosed (slots : List Slot) (lower upper remaining bound : ℕ) : Prop :=
  ∀ xs p e ys, p < upper →
    (⟨slots, lower, remaining + 1⟩ : Box).Matches xs ((p, e) :: ys) →
    PrimeCoordinates (xs ++ ((p, e) :: ys)) →
    number (xs ++ ((p, e) :: ys)) < bound → (number (xs ++ ((p, e) :: ys))).Weird →
    (∀ d ∈ (number (xs ++ ((p, e) :: ys))).properDivisors, d.Deficient) → False

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def rawFangFirstBand (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →
    List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
    (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next) ∧ ys.length = remaining →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

theorem fangBand_iff_raw {slots : List (ℕ × ℕ × Bool)} {lo hi remaining bound : ℕ} (hi0 : hi ≠ 0) :
    fangFifthBandClosed (slots.map fun s => ⟨s.1, s.2.1, s.2.2⟩) lo hi remaining bound ↔
      rawFangFirstBand slots lo hi (remaining + 1) bound := by
  simp only [fangFifthBandClosed, rawFangFirstBand, Box.Matches, Slot.Fits, PrimeCoordinates,
    number, List.forall₂_map_left_iff, rawTail_eq, hi0, false_or]
  constructor
  · intro h xs ys hu hm hp hlt hw hd
    cases ys with
    | nil => have hr := hm.2.2; simp at hr
    | cons y ys =>
      obtain ⟨p, e⟩ := y
      exact h xs p e ys (hu (p, e) (by simp)) hm hp hlt hw hd
  · intro h xs p e ys hu hm hp hlt hw hd
    exact h xs ((p, e) :: ys) (by simpa using hu) hm hp hlt hw hd

end OddWeirdSubproblems

namespace OddWeird

open Finset

def AttainedSum (D : Finset ℕ) (z : ℕ) : Prop :=
  ∃ S ⊆ D, ∑ d ∈ S, d = z

end OddWeird

namespace OddWeirdSubproblems

open Finset
open OddWeird (AttainedSum)

theorem centralCover1155 : Covered (1155 : ℕ).properDivisors 3 1146 :=
  cover_of_validated_growth (ds := [1, 3, 5, 7]) (b := 13)
    (ws := [11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385])
    (by decide) (by decide) (by decide)

end OddWeirdSubproblems
namespace OddWeirdSubproblems

open Finset

def freshSizeLiftOk (B C G : ℕ) : ℕ → ℕ → List ℕ → List ℕ → Bool
  | _, _, [], [] => true
  | base, total, lo :: floors, hi :: ceilings =>
    decide (B ≤ base * (hi + 1) ^ (floors.length + 1) ∧ hi * G + 2 * C ≤ total + 1) &&
      freshSizeLiftOk B C G (base * lo) (total * lo) floors ceilings
  | _, _, _, _ => false

private theorem suffixPower_le_number {ys : Coordinates} {p : ℕ}
    (ht : TailFits p ys) : p ^ ys.length ≤ number ys := by
  induction ys generalizing p with
  | nil => simp [number]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, _, hq, _, he, ht⟩ := ht
    rw [List.length_cons, pow_succ', number_cons]
    exact Nat.mul_le_mul
      (hpq.trans (by simpa using Nat.pow_le_pow_right hq.pos he))
      (ih (tailFits_weaken (by omega) ht))

theorem freshSizeLiftOk_sound {B C G base total P : ℕ}
    {pre ys : Coordinates} {floors ceilings : List ℕ}
    (hP : 2 ≤ P) (ht : TailFits P ys) (hf : RankFloor floors ys)
    (hlen : floors.length = ys.length) (hB : number (pre ++ ys) < B)
    (hb : base ≤ number pre) (hs : total ≤ divisorSum pre - number pre)
    (hCT : 2 * C ≤ divisorSum pre - number pre)
    (hratio : number pre ≤ 2 * (divisorSum pre - number pre))
    (hok : freshSizeLiftOk B C G base total floors ceilings = true) :
    knownTailLiftOk C G pre ys = true := by
  induction ys generalizing pre floors ceilings P base total with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨p, a⟩ := y
    cases floors with
    | nil => simp at hlen
    | cons lo floors =>
      cases ceilings with
      | nil => simp [freshSizeLiftOk] at hok
      | cons hi ceilings =>
        obtain ⟨hPp, hp3, hp, hpodd, ha, ht'⟩ := ht
        obtain ⟨hlo, hf'⟩ := hf
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [freshSizeLiftOk, Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨⟨hBhi, hGhi⟩, hok'⟩ := hok
        have hhi : p ≤ hi := by
          by_contra! h
          have hpow := Nat.pow_le_pow_left (show hi + 1 ≤ p by omega) (ys.length + 1)
          have hh := Nat.mul_le_mul hb (hpow.trans
            (suffixPower_le_number (p := p) (ys := (p, a) :: ys)
              ⟨le_rfl, hp3, hp, hpodd, ha, ht'⟩))
          rw [number_append] at hB
          exact hB.not_ge (hBhi.trans (by simpa only [hlen] using hh))
        let T := divisorSum pre - number pre
        let q := p ^ a
        let next := pre ++ [(p, a)]
        have hq : p ≤ q := by simpa [q] using Nat.pow_le_pow_right hp.pos ha
        have hq1 : 1 ≤ q := hp.one_lt.le.trans hq
        have hn : number next = number pre * q := by simp [next, q, number]
        have htNext : T * q ≤ divisorSum next - number next := by
          have hsum : divisorSum next = divisorSum pre * powerSum p a := by
            simp [next, divisorSum]
          rw [hn, hsum, show T = divisorSum pre - number pre from rfl, Nat.sub_mul]
          have hpower : q ≤ powerSum p a := by
            cases a <;> simp [q, powerSum]
          exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hpower) _
        have hb' : base * lo ≤ number next := by
          rw [hn]
          exact Nat.mul_le_mul hb (hlo.trans hq)
        have hs' : total * lo ≤ divisorSum next - number next :=
          (Nat.mul_le_mul hs (hlo.trans hq)).trans htNext
        have htMono : T ≤ divisorSum next - number next := by
          simpa using (Nat.mul_le_mul_left T hq1).trans htNext
        have hratio' : number next ≤ 2 * (divisorSum next - number next) := by
          calc
            number next = number pre * q := hn
            _ ≤ 2 * T * q := Nat.mul_le_mul_right q hratio
            _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 htNext
        have hstep₁ : p * G + 2 * C ≤ T + 1 :=
          (Nat.add_le_add_right (Nat.mul_le_mul_right G hhi) _).trans
            (hGhi.trans (Nat.add_le_add_right hs 1))
        have hstep₂ : number pre + 2 * C ≤ (p + 1) * T + 1 := by
          have hs₄ : 4 * T ≤ (p + 1) * T := Nat.mul_le_mul_right T (by omega)
          change 2 * C ≤ T at hCT
          change number pre ≤ 2 * T at hratio
          omega
        simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨hstep₁, hstep₂⟩, ?_⟩
        apply ih (P := p + 2) (by omega) ht' hf' hlen
          (by simpa only [next, List.append_assoc, List.singleton_append] using hB)
          hb' hs' (hCT.trans htMono) hratio' hok'

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem shiftedCover {D E U : Finset ℕ} {a : ℕ}
    (hc : Covered D 3 1146) (hD : D ⊆ E) (hU : U ⊆ E)
    (hd : Disjoint D U) (hs : ∑ u ∈ U, u = a) :
    Covered E (a + 3) (a + 1146) := by
  intro x hxlo hxhi
  obtain ⟨S, hS, hsum⟩ := hc (x - a) (by omega) (by omega)
  refine ⟨S ∪ U, Finset.union_subset (hS.trans hD) hU, ?_⟩
  rw [Finset.sum_union (hd.mono_left hS), hsum, hs]
  omega

private theorem extendTripleSeed {D : Finset ℕ} {a b : ℕ}
    (ha : Covered D 1158 (a + 1146)) (hb : Covered D (b + 3) (b + 1146))
    (hoverlap : b ≤ a + 1144) : Covered D 1158 (b + 1146) := by
  intro x hlo hhi
  by_cases h : x ≤ a + 1146
  · exact ha x hlo h
  · exact hb x (by omega) hhi

set_option maxRecDepth 4096 in
private theorem anchorProper1155_lt (d : ℕ) (hd : d ∈ (1155 : ℕ).properDivisors) :
    d < 1151 := by
  exact (show ∀ x ∈ (1155 : ℕ).properDivisors, x < 1151 from by decide) d hd

theorem anchor1155TripleSeed_cover {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hlo : 1151 ≤ p) (hpq : p < q) (hqr : q < r)
    (hhi : r ≤ 2291) (hspan : p + 12 ≤ r) :
    Covered ((1155 : ℕ).properDivisors ∪ {1155, p, q, r})
      1158 (p + q + r + 1146) := by
  let D := (1155 : ℕ).properDivisors
  let F : Finset ℕ := {1155, p, q, r}
  let E := D ∪ F
  change Covered E 1158 (p + q + r + 1146)
  have h1155 : ¬ (1155 : ℕ).Prime := by
    intro hprime
    rcases (Nat.dvd_prime hprime).mp (show (3 : ℕ) ∣ 1155 from ⟨385, rfl⟩) with h | h <;> omega
  have hpA : p ≠ 1155 := fun h => h1155 (h ▸ hp)
  have hqA : q ≠ 1155 := fun h => h1155 (h ▸ hq)
  have hrA : r ≠ 1155 := fun h => h1155 (h ▸ hr)
  have hpq' := ne_of_lt hpq
  have hqr' := ne_of_lt hqr
  have hpr' := ne_of_lt (hpq.trans hqr)
  have hDF : Disjoint D F := by
    refine Finset.disjoint_left.mpr ?_
    intro d hdD hdF
    have hdlo := anchorProper1155_lt d hdD
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hdF
    omega
  have hshift (U : Finset ℕ) (hU : U ⊆ F) {a : ℕ} (hs : ∑ u ∈ U, u = a) :
      Covered E (a + 3) (a + 1146) :=
    shiftedCover centralCover1155 Finset.subset_union_left
      (hU.trans Finset.subset_union_right) (hDF.mono_right hU) hs
  have i₀ : Covered E 1158 (1155 + 1146) :=
    hshift {1155} (by simp [F]) (by simp)
  have i₁ : Covered E 1158 (p + 1146) := extendTripleSeed i₀
    (hshift {p} (by simp [F]) (by simp)) (by omega)
  have i₂ : Covered E 1158 (q + 1146) := extendTripleSeed i₁
    (hshift {q} (by simp [F]) (by simp)) (by omega)
  have i₃ : Covered E 1158 (r + 1146) := extendTripleSeed i₂
    (hshift {r} (by simp [F]) (by simp)) (by omega)
  have i₄ : Covered E 1158 (p + 1155 + 1146) := extendTripleSeed i₃
    (hshift {p, 1155} (by simp [F, Finset.insert_subset_iff]) (by simp [Finset.sum_insert, hpA])) (by omega)
  have i₅ : Covered E 1158 (q + 1155 + 1146) := extendTripleSeed i₄
    (hshift {q, 1155} (by simp [F, Finset.insert_subset_iff]) (by simp [Finset.sum_insert, hqA])) (by omega)
  have i₆ : Covered E 1158 (r + 1155 + 1146) := extendTripleSeed i₅
    (hshift {r, 1155} (by simp [F, Finset.insert_subset_iff]) (by simp [Finset.sum_insert, hrA])) (by omega)
  have i₇ : Covered E 1158 (p + q + 1146) := extendTripleSeed i₆
    (hshift {p, q} (by simp [F, Finset.insert_subset_iff]) (by simp [Finset.sum_insert, hpq'])) (by omega)
  have i₈ : Covered E 1158 (p + r + 1146) := extendTripleSeed i₇
    (hshift {p, r} (by simp [F, Finset.insert_subset_iff]) (by simp [Finset.sum_insert, hpr'])) (by omega)
  have i₉ : Covered E 1158 (q + r + 1146) := extendTripleSeed i₈
    (hshift {q, r} (by simp [F, Finset.insert_subset_iff]) (by simp [Finset.sum_insert, hqr'])) (by omega)
  have i₁₀ : Covered E 1158 (p + q + 1155 + 1146) := extendTripleSeed i₉
    (hshift {p, q, 1155} (by simp [F, Finset.insert_subset_iff])
      (by simp [Finset.sum_insert, hpq', hpA, hqA, Nat.add_assoc])) (by omega)
  have i₁₁ : Covered E 1158 (p + r + 1155 + 1146) := extendTripleSeed i₁₀
    (hshift {p, r, 1155} (by simp [F, Finset.insert_subset_iff])
      (by simp [Finset.sum_insert, hpr', hpA, hrA, Nat.add_assoc])) (by omega)
  have i₁₂ : Covered E 1158 (q + r + 1155 + 1146) := extendTripleSeed i₁₁
    (hshift {q, r, 1155} (by simp [F, Finset.insert_subset_iff])
      (by simp [Finset.sum_insert, hqr', hqA, hrA, Nat.add_assoc])) (by omega)
  exact extendTripleSeed i₁₂
    (hshift {p, q, r} (by simp [F])
      (by simp [Finset.sum_insert, hpq', hpr', hqr', Nat.add_assoc])) (by omega)

end OddWeirdSubproblems
namespace OddWeirdSubproblems

private theorem growIntervalOk_of_each_le {C high : ℕ} {weights : List ℕ}
    (h : ∀ w ∈ weights, C + w ≤ high + 1) :
    growIntervalOk C high weights = true := by
  induction weights generalizing high with
  | nil => rfl
  | cons w rest ih =>
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨h w (by simp), ih ?_⟩
    intro x hx
    exact (h x (List.mem_cons_of_mem _ hx)).trans (by omega)

private theorem growIntervalOk_append {C high : ℕ} {xs ys : List ℕ}
    (hx : growIntervalOk C high xs = true)
    (hy : growIntervalOk C (high + xs.sum) ys = true) :
    growIntervalOk C high (xs ++ ys) = true := by
  induction xs generalizing high with
  | nil => simpa using hy
  | cons x xs ih =>
    simp only [List.cons_append, growIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
    refine ⟨hx.1, ih hx.2 ?_⟩
    simpa only [List.sum_cons, Nat.add_assoc] using hy

def anchorScaledGrowthOk (ratio : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | credit, a :: rest =>
    decide (a ≤ ratio * credit) && anchorScaledGrowthOk ratio (credit + a) rest

theorem anchorScaledGrowthOk_sound {C high ratio credit M : ℕ} {coefficients weights : List ℕ}
    (hcoeff : anchorScaledGrowthOk ratio credit coefficients = true)
    (hweight : ∀ w ∈ weights, w ≤ M) (hsum : ratio * M ≤ weights.sum)
    (hroom : C + ratio * credit * M ≤ high + 1) :
    growIntervalOk C high (coefficients.flatMap fun a => weights.map (a * ·)) = true := by
  induction coefficients generalizing credit high with
  | nil => rfl
  | cons a rest ih =>
    simp only [anchorScaledGrowthOk, Bool.and_eq_true, decide_eq_true_eq] at hcoeff
    let block := weights.map (a * ·)
    change growIntervalOk C high (block ++ rest.flatMap (fun d => weights.map (d * ·))) = true
    apply growIntervalOk_append
    · apply growIntervalOk_of_each_le
      intro w hw
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
      exact (Nat.add_le_add_left (Nat.mul_le_mul hcoeff.1 (hweight x hx)) _).trans hroom
    · apply ih hcoeff.2
      have hsize : ratio * a * M ≤ block.sum := by
        calc
          ratio * a * M = a * (ratio * M) := by ring
          _ ≤ a * weights.sum := Nat.mul_le_mul_left a hsum
          _ = block.sum := by
            simpa only [block, id, List.map_id] using (List.sum_map_mul_left weights id a).symm
      calc
        C + ratio * (credit + a) * M = (C + ratio * credit * M) + ratio * a * M := by ring
        _ ≤ high + 1 + block.sum := Nat.add_le_add hroom hsize
        _ = high + block.sum + 1 := by omega

theorem anchorGrowthAfterThree :
    anchorScaledGrowthOk 2 4 [5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155] = true :=
  by decide

theorem anchorGrowthTripleLayer :
    anchorScaledGrowthOk 1 3 [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385] = true :=
  by decide

private def anchor1155AfterThree : List ℕ :=
  [5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155]

private def anchor1155Proper : List ℕ :=
  [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385]

def anchorTripleSingleWeights (p q r : ℕ) : List ℕ :=
  [3 * p, 3 * q, 3 * r] ++ anchor1155AfterThree.flatMap (fun a => [a * p, a * q, a * r])

def anchorTriplePairWeights (p q r : ℕ) : List ℕ :=
  [p*q, p*r, q*r, 3*(p*q), 3*(p*r), 3*(q*r)] ++
    anchor1155AfterThree.flatMap (fun a => [a*(p*q), a*(p*r), a*(q*r)])

def anchorTripleLastWeights (p q r : ℕ) : List ℕ :=
  anchor1155Proper.flatMap (fun a => [a*(p*q*r)])

theorem anchorTripleSingle_growth {p q r : ℕ} (hlow : 1151 ≤ p)
    (hpq : p ≤ q) (hqr : q ≤ r) (hhigh : r ≤ 2291) (hspan : p + 12 ≤ r) :
    growIntervalOk 1158 (p + q + r + 1146) (anchorTripleSingleWeights p q r) = true := by
  unfold anchorTripleSingleWeights
  apply growIntervalOk_append
  · simp [growIntervalOk] <;> omega
  · apply anchorScaledGrowthOk_sound (M := r) (weights := [p, q, r]) anchorGrowthAfterThree
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> omega
    · simp only [List.sum_cons, List.sum_nil]
      omega
    · simp only [List.sum_cons, List.sum_nil]
      omega

theorem anchorTriplePair_growth {p q r : ℕ} (hlow : 1151 ≤ p)
    (hpq : p ≤ q) (hqr : q ≤ r) (hhigh : r ≤ 2291) :
    growIntervalOk 1158 (1146 + 2304*(p+q+r)) (anchorTriplePairWeights p q r) = true := by
  have hpq_le_pr : p*q ≤ p*r := Nat.mul_le_mul_left p hqr
  have hpr_le_qr : p*r ≤ q*r := Nat.mul_le_mul_right r hpq
  have hqr_small : q*r ≤ 2291*q := by
    simpa only [Nat.mul_comm q 2291] using Nat.mul_le_mul_left q hhigh
  have h2pq : q*r ≤ 2*(p*q) := by
    calc
      q*r ≤ q*(2*p) := Nat.mul_le_mul_left q (by omega)
      _ = 2*(p*q) := by ring
  have h2pr : q*r ≤ 2*(p*r) := by
    calc
      q*r ≤ (2*p)*r := Nat.mul_le_mul_right r (by omega)
      _ = 2*(p*r) := by ring
  have h3pq : p*r ≤ 3*(p*q) := by
    calc
      p*r ≤ p*(3*q) := Nat.mul_le_mul_left p (by omega)
      _ = 3*(p*q) := by ring
  unfold anchorTriplePairWeights
  apply growIntervalOk_append
  · simp [growIntervalOk, Nat.mul_add] <;> omega
  · apply anchorScaledGrowthOk_sound (M := q*r) (weights := [p*q, p*r, q*r]) anchorGrowthAfterThree
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> omega
    · simp only [List.sum_cons, List.sum_nil]
      omega
    · simp only [List.sum_cons, List.sum_nil, Nat.mul_add]
      omega

theorem anchorTripleLast_growth {p q r : ℕ} (hlow : 1151 ≤ p)
    (hpq : p ≤ q) (hqr : q ≤ r) (hhigh : r ≤ 2291) :
    growIntervalOk 1158 (1146 + 2304*(p+q+r+p*q+p*r+q*r))
      (anchorTripleLastWeights p q r) = true := by
  have h₁ : p*q*r ≤ 2304*(p*q) := by
    simpa only [Nat.mul_comm 2304 (p*q)] using Nat.mul_le_mul_left (p*q) (by omega : r ≤ 2304)
  have h₂ : p*q*r ≤ 2304*(p*r) := by
    calc
      p*q*r = (p*r)*q := by ring
      _ ≤ (p*r)*2304 := Nat.mul_le_mul_left (p*r) (by omega)
      _ = 2304*(p*r) := Nat.mul_comm _ _
  have h₃ : p*q*r ≤ 2304*(q*r) := by
    calc
      p*q*r = (q*r)*p := by ring
      _ ≤ (q*r)*2304 := Nat.mul_le_mul_left (q*r) (by omega)
      _ = 2304*(q*r) := Nat.mul_comm _ _
  unfold anchorTripleLastWeights
  apply anchorScaledGrowthOk_sound (M := p*q*r) (weights := [p*q*r]) anchorGrowthTripleLayer
  · intro w hw
    rw [List.mem_singleton.mp hw]
  · simp
  · simp only [Nat.one_mul, Nat.mul_add]
    omega

end OddWeirdSubproblems
namespace OddWeirdSubproblems

private structure TripleDivisorTag where
  anchor : ℕ
  expP : ℕ
  expQ : ℕ
  expR : ℕ
  deriving DecidableEq, BEq

private def TripleDivisorTag.value (p q r : ℕ) (tag : TripleDivisorTag) : ℕ :=
  tag.anchor * p ^ tag.expP * q ^ tag.expQ * r ^ tag.expR

private def incP (x : TripleDivisorTag) : TripleDivisorTag :=
  { x with expP := x.expP + 1 }

private def incQ (x : TripleDivisorTag) : TripleDivisorTag :=
  { x with expQ := x.expQ + 1 }

private def incR (x : TripleDivisorTag) : TripleDivisorTag :=
  { x with expR := x.expR + 1 }

private def proper1155 : List ℕ :=
  [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385]

private def afterThree1155 : List ℕ :=
  [5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155]

private def baseTags : List TripleDivisorTag :=
  proper1155.map (fun a => ⟨a,0,0,0⟩)

private def seedTags : List TripleDivisorTag :=
  (baseTags ++ [⟨1155,0,0,0⟩]) ++ [⟨1,1,0,0⟩,⟨1,0,1,0⟩,⟨1,0,0,1⟩]

private def singleTags : List TripleDivisorTag :=
  [⟨3,1,0,0⟩,⟨3,0,1,0⟩,⟨3,0,0,1⟩] ++
    afterThree1155.flatMap (fun a => [⟨a,1,0,0⟩,⟨a,0,1,0⟩,⟨a,0,0,1⟩])

private def pairTags : List TripleDivisorTag :=
  [⟨1,1,1,0⟩,⟨1,1,0,1⟩,⟨1,0,1,1⟩,⟨3,1,1,0⟩,⟨3,1,0,1⟩,⟨3,0,1,1⟩] ++
    afterThree1155.flatMap (fun a => [⟨a,1,1,0⟩,⟨a,1,0,1⟩,⟨a,0,1,1⟩])

private def tripleTags : List TripleDivisorTag :=
  proper1155.flatMap (fun a => [⟨a,1,1,1⟩])

private def tagLayer (full : TripleDivisorTag) (inc : TripleDivisorTag → TripleDivisorTag)
    (ds : List TripleDivisorTag) : List TripleDivisorTag :=
  ds ++ [full] ++ ds.map inc

private def pTags := tagLayer ⟨1155,0,0,0⟩ incP baseTags
private def qTags := tagLayer ⟨1155,1,0,0⟩ incQ pTags
private def rTags := tagLayer ⟨1155,1,1,0⟩ incR qTags

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem groupedTags_perm : (seedTags ++ singleTags ++ pairTags ++ tripleTags).Perm rTags :=
  by decide

private theorem primePowerProperDivisorList_one (u p : ℕ) (ds : List ℕ) :
    primePowerProperDivisorList u p 1 ds = ds ++ [u] ++ ds.map (p * ·) := by
  change ([] ++ (ds ++ [u]).map (p ^ 0 * ·)) ++ ds.map (p ^ 1 * ·) = _
  simp

private theorem tagLayer_value (value : TripleDivisorTag → ℕ) (full : TripleDivisorTag)
    (inc : TripleDivisorTag → TripleDivisorTag) (ds : List TripleDivisorTag) (p : ℕ)
    (hinc : ∀ d, value (inc d) = p * value d) :
    (tagLayer full inc ds).map value =
      primePowerProperDivisorList (value full) p 1 (ds.map value) := by
  simp [tagLayer, primePowerProperDivisorList_one, List.map_map, Function.comp_def, hinc]

def anchorTripleSeedWeights (p q r : ℕ) : List ℕ :=
  proper1155 ++ [1155, p, q, r]

private def grouped1155 (p q r : ℕ) : List ℕ :=
  anchorTripleSeedWeights p q r ++ anchorTripleSingleWeights p q r ++
    anchorTriplePairWeights p q r ++ anchorTripleLastWeights p q r

private theorem value_grouped (p q r : ℕ) :
    (seedTags ++ singleTags ++ pairTags ++ tripleTags).map (TripleDivisorTag.value p q r) =
      grouped1155 p q r := by
  change _ =
    anchorTripleSeedWeights p q r ++
      ([3*p,3*q,3*r] ++ afterThree1155.flatMap (fun a => [a*p,a*q,a*r])) ++
      ([p*q,p*r,q*r,3*(p*q),3*(p*r),3*(q*r)] ++
        afterThree1155.flatMap (fun a => [a*(p*q),a*(p*r),a*(q*r)])) ++
      proper1155.flatMap (fun a => [a*(p*q*r)])
  simp [seedTags, baseTags, singleTags, pairTags, tripleTags, TripleDivisorTag.value,
    anchorTripleSeedWeights, afterThree1155, proper1155, Nat.mul_assoc]

private theorem value_rTags (p q r : ℕ) :
    rTags.map (TripleDivisorTag.value p q r) =
      primePowerProperDivisorList (1155 * p * q) r 1
        (primePowerProperDivisorList (1155 * p) q 1
          (primePowerProperDivisorList 1155 p 1 proper1155)) := by
  have hP (d : TripleDivisorTag) :
      TripleDivisorTag.value p q r (incP d) = p * TripleDivisorTag.value p q r d := by
    simp [incP, TripleDivisorTag.value, pow_succ]
    ring
  have hQ (d : TripleDivisorTag) :
      TripleDivisorTag.value p q r (incQ d) = q * TripleDivisorTag.value p q r d := by
    simp [incQ, TripleDivisorTag.value, pow_succ]
    ring
  have hR (d : TripleDivisorTag) :
      TripleDivisorTag.value p q r (incR d) = r * TripleDivisorTag.value p q r d := by
    simp [incR, TripleDivisorTag.value, pow_succ]
    ring
  unfold rTags qTags pTags
  rw [tagLayer_value _ _ _ _ _ hR, tagLayer_value _ _ _ _ _ hQ, tagLayer_value _ _ _ _ _ hP]
  simp [baseTags, TripleDivisorTag.value, List.map_map, Function.comp_def]

set_option maxRecDepth 8192 in
theorem grouped1155_spec {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpFresh : ¬ p ∣ (1155 : ℕ)) (hqFresh : ¬ q ∣ 1155 * p) (hrFresh : ¬ r ∣ 1155 * p * q) :
    (grouped1155 p q r).Nodup ∧
      (grouped1155 p q r).toFinset = (1155 * p * q * r).properDivisors := by
  have hs := groupedTags_perm.map (TripleDivisorTag.value p q r)
  rw [value_grouped, value_rTags] at hs
  have hpSpec := primePowerProperDivisorList_spec (by decide : 0 < (1155 : ℕ)) hp hpFresh
    (e := 1) (ds := proper1155) (by decide) (by decide)
  simp only [pow_one] at hpSpec
  have hqSpec := primePowerProperDivisorList_spec (Nat.mul_pos (by decide) hp.pos) hq hqFresh
    (e := 1) hpSpec.1 hpSpec.2
  simp only [pow_one] at hqSpec
  have hrSpec := primePowerProperDivisorList_spec
    (Nat.mul_pos (Nat.mul_pos (by decide) hp.pos) hq.pos) hr hrFresh (e := 1) hqSpec.1 hqSpec.2
  simp only [pow_one] at hrSpec
  exact ⟨hs.nodup_iff.mpr hrSpec.1, (List.toFinset_eq_of_perm _ _ hs).trans hrSpec.2⟩

private theorem flatMapScale_sum (coefficients weights : List ℕ) :
    (coefficients.flatMap fun a => weights.map (a * ·)).sum =
      coefficients.sum * weights.sum := by
  induction coefficients with
  | nil => simp
  | cons a coefficients ih =>
    simp only [List.flatMap_cons, List.sum_append, List.sum_cons, ih, Nat.add_mul]
    congr 1
    simpa only [id, List.map_id] using (List.sum_map_mul_left weights id a)

private theorem anchorTripleSingle_sum (p q r : ℕ) :
    (anchorTripleSingleWeights p q r).sum = 2303 * (p+q+r) := by
  change ([3*p,3*q,3*r] ++ afterThree1155.flatMap (fun a => [p,q,r].map (a * ·))).sum = _
  rw [List.sum_append, flatMapScale_sum, show afterThree1155.sum = 2300 by decide]
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
  ring

private theorem anchorTriplePair_sum (p q r : ℕ) :
    (anchorTriplePairWeights p q r).sum = 2304 * (p*q+p*r+q*r) := by
  change ([p*q,p*r,q*r,3*(p*q),3*(p*r),3*(q*r)] ++
    afterThree1155.flatMap (fun a => [p*q,p*r,q*r].map (a * ·))).sum = _
  rw [List.sum_append, flatMapScale_sum, show afterThree1155.sum = 2300 by decide]
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
  ring

private theorem cover_of_three_growth_layers
    {seed w₁ w₂ w₃ : List ℕ} {D : Finset ℕ} {lo hi next₁ next₂ : ℕ}
    (hnd : (seed ++ w₁ ++ w₂ ++ w₃).Nodup)
    (hset : (seed ++ w₁ ++ w₂ ++ w₃).toFinset = D)
    (hseed : Covered seed.toFinset lo hi) (hs : lo + hi = seed.sum)
    (h₁ : growIntervalOk lo hi w₁ = true) (he₁ : hi + w₁.sum = next₁)
    (h₂ : growIntervalOk lo next₁ w₂ = true) (he₂ : next₁ + w₂.sum = next₂)
    (h₃ : growIntervalOk lo next₂ w₃ = true) :
    Covered D lo ((∑ d ∈ D, d) - lo) := by
  let all := ((seed ++ w₁) ++ w₂) ++ w₃
  have hNd : all.Nodup := by simpa only [all, List.append_assoc] using hnd
  have hSet : all.toFinset = D := by simpa only [all, List.append_assoc] using hset
  have hNd₂ : ((seed ++ w₁) ++ w₂).Nodup := (List.nodup_append.mp hNd).1
  have hNd₁ : (seed ++ w₁).Nodup := (List.nodup_append.mp hNd₂).1
  have hc₁ := cover_of_growIntervalOk hNd₁ hseed h₁
  rw [he₁] at hc₁
  have hc₂ := cover_of_growIntervalOk hNd₂ hc₁ h₂
  rw [he₂] at hc₂
  have hc₃ := cover_of_growIntervalOk hNd hc₂ h₃
  have hsum : all.sum = ∑ d ∈ D, d := by
    rw [← hSet, sum_toFinset_of_nodup hNd]
  have hend : next₂ + w₃.sum = all.sum - lo := by
    simp only [all, List.sum_append]
    omega
  rw [← hsum, ← hend, ← hSet]
  exact hc₃

set_option maxRecDepth 8192 in
private theorem anchorTripleSeed_finset (p q r : ℕ) :
    (anchorTripleSeedWeights p q r).toFinset = (1155 : ℕ).properDivisors ∪ {1155,p,q,r} := by
  have hbase : proper1155.toFinset = (1155 : ℕ).properDivisors := by decide
  simp [anchorTripleSeedWeights, List.toFinset_append, hbase]

private theorem anchorTripleSeed_sum (p q r : ℕ) :
    1158 + (p + q + r + 1146) = (anchorTripleSeedWeights p q r).sum := by
  have hbase : proper1155.sum = 1149 := by decide
  simp only [anchorTripleSeedWeights, List.sum_append, hbase, List.sum_cons, List.sum_nil]
  omega

theorem anchor1155Triple_coreCover {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpFresh : ¬ p ∣ (1155 : ℕ)) (hqFresh : ¬ q ∣ 1155 * p) (hrFresh : ¬ r ∣ 1155 * p * q)
    (hlo : 1151 ≤ p) (hpq : p < q) (hqr : q < r) (hhi : r ≤ 2291) (hspan : p + 12 ≤ r) :
    Covered (1155*p*q*r).properDivisors 1158
      ((∑ d ∈ (1155*p*q*r).properDivisors, d) - 1158) := by
  have hspec := grouped1155_spec hp hq hr hpFresh hqFresh hrFresh
  refine cover_of_three_growth_layers
    (seed := anchorTripleSeedWeights p q r) (w₁ := anchorTripleSingleWeights p q r)
    (w₂ := anchorTriplePairWeights p q r) (w₃ := anchorTripleLastWeights p q r)
    (hi := p + q + r + 1146) (next₁ := 1146 + 2304*(p+q+r))
    (next₂ := 1146 + 2304*(p+q+r+p*q+p*r+q*r))
    hspec.1 hspec.2 ?_ (anchorTripleSeed_sum p q r)
    (anchorTripleSingle_growth hlo hpq.le hqr.le hhi hspan) ?_
    (anchorTriplePair_growth hlo hpq.le hqr.le hhi) ?_
    (anchorTripleLast_growth hlo hpq.le hqr.le hhi)
  · rw [anchorTripleSeed_finset]
    exact anchor1155TripleSeed_cover hp hq hr hlo hpq hqr hhi hspan
  · rw [anchorTripleSingle_sum]
    ring
  · rw [anchorTriplePair_sum]
    ring

end OddWeirdSubproblems
namespace OddWeirdSubproblems

open Finset

private def anchor1155Full : List ℕ :=
  [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155]

private def triplePrefix (p q r : ℕ) : Coordinates :=
  [(3,1), (5,1), (7,1), (11,1), (p,1), (q,1), (r,1)]

set_option maxRecDepth 8192 in
private theorem tripleLowDensity {m : ℕ} (hm : 1155 < m) (hdiv : 1155 ∣ m) :
    DenseLowSums m.properDivisors 1158 6 := by
  have hOK : lowDensityOk anchor1155Full 1158 6 = true := by decide +kernel
  apply (lowDensityOk_sound (by decide : anchor1155Full.Nodup) hOK).mono
  intro d h
  have hlist : anchor1155Full.toFinset = (1155 : ℕ).divisors := by decide
  rw [hlist] at h
  have hd := Nat.dvd_of_mem_divisors h
  exact Nat.mem_properDivisors.mpr
    ⟨hd.trans hdiv, (Nat.le_of_dvd (by decide : 0 < (1155 : ℕ)) hd).trans_lt hm⟩

private theorem pseudoperfect_of_triple_cover {n : ℕ}
    (ha : n.Abundant) (hn : 1158 ≤ n) (h3 : 3 ∣ n) (hodd : Odd n)
    (h1155 : 1155 ∣ n) (h12 : 12 ∣ ∑ d ∈ n.divisors, d)
    (hc : Covered n.properDivisors 1158 ((∑ d ∈ n.properDivisors, d) - 1158)) :
    n.Pseudoperfect := by
  let T := ∑ d ∈ n.properDivisors, d
  let excess := T - n
  have hab : n < T := ha
  have htotal := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  change (∑ d ∈ n.divisors, d) = T + n at htotal
  rw [htotal] at h12
  have hres : excess % 12 = 6 := by
    obtain ⟨k,hk⟩ := h3
    obtain ⟨j,hj⟩ := hodd
    obtain ⟨s,hs⟩ := h12
    dsimp [excess]
    omega
  have hAttained : HasSubsetSum n.properDivisors excess := by
    by_cases h : excess < 1158
    · apply cover_mono (properDivisors_subset_of_dvd ha.pos h1155) centralCover1155
      · omega
      · omega
    · exact hc excess (by omega) (by dsimp [excess]; omega)
  obtain ⟨w,hw,hsum⟩ := hAttained
  refine ⟨ha.pos, n.properDivisors \ w, Finset.sdiff_subset, ?_⟩
  have hwitness := Finset.sum_sdiff (f := fun d : ℕ => d) hw
  change (∑ d ∈ n.properDivisors \ w, d) + (∑ d ∈ w, d) = T at hwitness
  dsimp [excess] at hsum
  omega

theorem anchor1155Triple_notWeird {p q r cutoff : ℕ} {ys : Coordinates}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpFresh : ¬ p ∣ (1155 : ℕ)) (hqFresh : ¬ q ∣ 1155 * p) (hrFresh : ¬ r ∣ 1155 * p * q)
    (hlo : 1151 ≤ p) (hpq : p < q) (hqr : q < r) (hhi : r ≤ 2291) (hspan : p + 12 ≤ r)
    (hcutoff : 2 ≤ cutoff) (ht : TailFits cutoff ys)
    (hfloor : RankFloor [1151,1151] ys) (hlen : ys.length = 2)
    (hv : PrimeCoordinates (triplePrefix p q r ++ ys))
    (hsize : number (triplePrefix p q r ++ ys) < 10^21)
    (hodd : Odd (number (triplePrefix p q r ++ ys))) :
    ¬ (number (triplePrefix p q r ++ ys)).Weird := by
  let pre := triplePrefix p q r
  let n := number (pre ++ ys)
  have hm : number pre = 1155 * (p*q*r) := by
    norm_num [pre, triplePrefix, number, Nat.mul_assoc] <;> ring
  have hs : divisorSum pre = 2304 * ((p+1)*(q+1)*(r+1)) := by
    norm_num [pre, triplePrefix, divisorSum, powerSum, Nat.mul_assoc] <;> ring
  have hPmin : 1151^3 ≤ p*q*r := by
    simpa only [pow_succ, pow_zero, one_mul] using
      Nat.mul_le_mul (Nat.mul_le_mul hlo (hlo.trans hpq.le)) (hlo.trans (hpq.trans hqr).le)
  have hprod : p*q*r ≤ (p+1)*(q+1)*(r+1) := Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.le_succ p) (Nat.le_succ q)) (Nat.le_succ r)
  have hbigSigma : 2304 * (p*q*r) ≤ divisorSum pre := by
    rw [hs]
    exact Nat.mul_le_mul_left _ hprod
  have hTlower : 1149 * (p*q*r) ≤ divisorSum pre - number pre := by omega
  have hmFloor : 1155 * 1151^3 ≤ number pre := by
    rw [hm]
    exact Nat.mul_le_mul_left _ hPmin
  have hTFloor : 1149 * 1151^3 ≤ divisorSum pre - number pre :=
    (Nat.mul_le_mul_left _ hPmin).trans hTlower
  have hCT : 2*1158 ≤ divisorSum pre - number pre := by omega
  have hh : number pre ≤ 2*(divisorSum pre - number pre) := by omega
  have hmPos : 1155 < number pre := by omega
  have hdiv : 1155 ∣ number pre := by
    rw [hm]
    exact dvd_mul_right _ _
  have hvpre := primeCoordinates_left hv
  have hT := properSum_of_validCoordinates hvpre
  have hdense := tripleLowDensity hmPos hdiv
  have hc : Covered (number pre).properDivisors 1158
      ((∑ d ∈ (number pre).properDivisors, d) - 1158) := by
    simpa only [hm, Nat.mul_assoc] using
      anchor1155Triple_coreCover hp hq hr hpFresh hqFresh hrFresh hlo hpq hqr hhi hspan
  have hlift := freshSizeLiftOk_sound (G := 6) hcutoff ht hfloor (by simpa using hlen.symm) hsize
    hmFloor hTFloor hCT hh
    (ceilings := [493306,493306]) (by decide +kernel)
  have hcover := knownTailLiftOk_sound hv (by decide : 0 < 1158) (by decide : 0 < 6)
    (hT.symm ▸ hCT) hdense hc hlift
  have h1155n : 1155 ∣ n := hdiv.trans (by simpa only [n, number_append] using dvd_mul_right (number pre) (number ys))
  have hs12 : 12 ∣ ∑ d ∈ n.divisors, d := by
    rw [show n = number (pre ++ ys) from rfl, ← divisorSum_eq hv, divisorSum_append, hs]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 12 ∣ 2304) _) _
  intro hw
  apply hw.2
  exact pseudoperfect_of_triple_cover hw.1
    ((by norm_num : 1158 ≤ 1155 * 1151^3).trans
      (hmFloor.trans (Nat.le_of_dvd hw.1.pos
        (by simpa only [n, number_append] using dvd_mul_right (number pre) (number ys)))))
    ((by decide : 3 ∣ 1155).trans h1155n) hodd h1155n hs12 hcover

end OddWeirdSubproblems
namespace OddWeirdSubproblems

open Finset

private def anchor1155Coordinates : Coordinates := [(3,1),(5,1),(7,1),(11,1)]

private def anchor1155Slots : List Slot :=
  [⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩]

private theorem anchor1155Slots_fits {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits anchor1155Slots xs) : xs = anchor1155Coordinates := by
  change List.Forall₂ Slot.Fits [⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩] xs at h
  simp only [List.forall₂_cons_left_iff, List.forall₂_nil_left_iff] at h
  obtain ⟨x₁, _, h₁, h, rfl⟩ := h
  obtain ⟨x₂, _, h₂, h, rfl⟩ := h
  obtain ⟨x₃, _, h₃, h, rfl⟩ := h
  obtain ⟨x₄, _, h₄, rfl, rfl⟩ := h
  have fit (p : ℕ) {x : ℕ × ℕ} (hx : Slot.Fits ⟨p,1,true⟩ x) : x = (p,1) :=
    Prod.ext hx.2.1.symm (hx.2.2.2 rfl).symm
  rw [fit 3 h₁, fit 5 h₂, fit 7 h₃, fit 11 h₄]
  rfl

private theorem uniformFloor_pow_sum {lo cutoff : ℕ} {ys : Coordinates}
    (hlo : lo ≤ cutoff) (ht : TailFits cutoff ys) :
    lo ^ (ys.map Prod.snd).sum ≤ number ys := by
  induction ys generalizing cutoff with
  | nil => rfl
  | cons x ys ih =>
    obtain ⟨p,a⟩ := x
    obtain ⟨hp, _, _, _, _, ht'⟩ := ht
    change lo ^ (a + (ys.map Prod.snd).sum) ≤ p ^ a * number ys
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (hlo.trans hp) _)
      (ih (by omega) ht')

private theorem anchor1155Late_sum_exponents {ys : Coordinates} (ht : TailFits 1549 ys)
    (hsize : number (anchor1155Coordinates ++ ys) < 10^21) :
    (ys.map Prod.snd).sum ≤ 5 := by
  by_contra! h
  have hfloor := uniformFloor_pow_sum (by decide : 1151 ≤ 1549) ht
  have hpow : 1151^6 ≤ 1151^(ys.map Prod.snd).sum :=
    Nat.pow_le_pow_right (by decide : 0 < 1151) h
  rw [number_append, show number anchor1155Coordinates = 1155 by decide] at hsize
  exact hsize.not_ge ((by decide : 10^21 ≤ 1155*1151^6).trans
    (Nat.mul_le_mul_left _ (hpow.trans hfloor)))

private theorem tooLargeThird_notWeird {ys : Coordinates}
    (hf : RankFloor [1549,1549,2293,2293,2293] ys) (hlen : ys.length = 5)
    (hv : PrimeCoordinates (anchor1155Coordinates ++ ys)) :
    ¬ (number (anchor1155Coordinates ++ ys)).Weird := by
  have hrat := floorIndex_upper hf (by simp [hlen]) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide)
  have hu : ([(1549 : ℕ),1549,2293,2293,2293].map limitingIndex).prod *
      (anchor1155Coordinates.map fun x => index x.1 x.2).prod ≤ 2 := by decide +kernel
  have hab : (((anchor1155Coordinates ++ ys).map fun x => index x.1 x.2).prod) ≤ 2 := by
    rw [List.map_append, List.prod_append, mul_comm]
    exact (mul_le_mul_of_nonneg_right hrat (coordinate_prod_nonneg _)).trans hu
  rw [coordinate_index_eq, divisorSum_eq hv, ← Nat.abundancyIndex] at hab
  exact fun hw => (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge hab

private theorem fresh_notDvd_anchor {p : ℕ} (hp : p.Prime) (hl : 1151 ≤ p) :
    ¬ p ∣ (1155 : ℕ) := by
  rw [show (1155 : ℕ) = 105*11 by decide, hp.dvd_mul]
  rintro (h|h)
  · have := Nat.le_of_dvd (by decide : 0 < 105) h; omega
  · have := Nat.le_of_dvd (by decide : 0 < 11) h; omega

private theorem number_odd_of_mem {xs : Coordinates}
    (h : ∀ x ∈ xs, Odd x.1) : Odd (number xs) := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [number_cons]
    exact ((h x (by simp)).pow).mul (ih fun w hw => h w (List.mem_cons_of_mem _ hw))

def anchor1155ShortSpanRemainder (lower upper : ℕ) : Prop :=
  ∀ p q r s t : ℕ, lower ≤ p → p < upper → r < p+12 →
    let ys : Coordinates := [(p,1),(q,1),(r,1),(s,1),(t,1)]
    let n := number (anchor1155Coordinates ++ ys)
    TailFits 1549 ys → PrimeCoordinates (anchor1155Coordinates ++ ys) →
    n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

theorem anchor1155LateBand_ofShortSpan {lower upper : ℕ} (hlower : 1549 ≤ lower)
    (hshort : anchor1155ShortSpanRemainder lower upper) :
    fangFifthBandClosed anchor1155Slots lower upper 4 (10^21) := by
  intro xs p a ys hhi ⟨hslots,ht,hy⟩ hv hsize hw hproper
  have hxs := anchor1155Slots_fits hslots
  subst xs
  rcases ys with _ | ⟨⟨q,b⟩,ys⟩
  · simp at hy
  rcases ys with _ | ⟨⟨r,c⟩,ys⟩
  · simp at hy
  rcases ys with _ | ⟨⟨s,d⟩,ys⟩
  · simp at hy
  rcases ys with _ | ⟨⟨t,e⟩,ys⟩
  · simp at hy
  have hyrest : ys = [] := by simpa using hy
  subst ys
  have hbandLower : lower ≤ p := ht.1
  have hf1549 := tailFits_weaken hlower ht
  have hsum := anchor1155Late_sum_exponents hf1549 hsize
  change a + (b + (c + (d + (e + 0)))) ≤ 5 at hsum
  have htail := hf1549
  obtain ⟨hpl, _, hp, hpo, ha, htq⟩ := hf1549
  obtain ⟨hpq, _, hq, hqo, hb, htr⟩ := htq
  obtain ⟨hqr, _, hr, hro, hc, hts⟩ := htr
  have htailTwo := hts
  obtain ⟨hrs, _, hsp, hso, hd, htt⟩ := hts
  obtain ⟨hst, _, htp, hto, he, _⟩ := htt
  have aa : a = 1 := by omega
  have ab : b = 1 := by omega
  have ac : c = 1 := by omega
  have ad : d = 1 := by omega
  have ae : e = 1 := by omega
  subst a; subst b; subst c; subst d; subst e
  by_cases hspan : r < p+12
  · exact hshort p q r s t hbandLower hhi hspan htail hv hsize hw hproper
  have hrBound : r ≤ 2291 := by
    by_contra! h
    have hcap : 2293 ≤ r := by
      obtain ⟨k,hk⟩ := hro
      omega
    have hfloor : RankFloor [1549,1549,2293,2293,2293]
        [(p,1),(q,1),(r,1),(s,1),(t,1)] :=
      ⟨hpl, by omega, hcap, by omega, by omega, trivial⟩
    exact tooLargeThird_notWeird hfloor rfl hv hw
  have hpFresh := fresh_notDvd_anchor hp (by omega)
  have hqFresh : ¬ q ∣ (1155 : ℕ)*p := by
    rw [hq.dvd_mul]
    exact fun h => h.elim (fresh_notDvd_anchor hq (by omega)) (fun hdvd =>
      (not_le_of_gt (by omega : p < q)) (Nat.le_of_dvd hp.pos hdvd))
  have hrFresh : ¬ r ∣ (1155 : ℕ)*p*q := by
    rw [hr.dvd_mul, hr.dvd_mul]
    rintro ((h|h)|h)
    · exact fresh_notDvd_anchor hr (by omega) h
    · exact (not_le_of_gt (by omega : p < r)) (Nat.le_of_dvd hp.pos h)
    · exact (not_le_of_gt (by omega : q < r)) (Nat.le_of_dvd hq.pos h)
  have hodd : Odd (number (anchor1155Coordinates ++ [(p,1),(q,1),(r,1),(s,1),(t,1)])) := by
    apply number_odd_of_mem
    intro x hx
    simp only [anchor1155Coordinates, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | assumption | decide
  exact anchor1155Triple_notWeird hp hq hr hpFresh hqFresh hrFresh (by omega) (by omega)
    (by omega) hrBound (by omega) (cutoff := r+2) (by omega) htailTwo
    ⟨by omega, by omega, trivial⟩ rfl hv hsize hodd hw

end OddWeirdSubproblems
namespace OddWeirdSubproblems

private def anchor1155ShortChunk (block : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range 8).flatMap fun i =>
    let p := 1549 + 8 * block + i
    if p < 1903 ∧ p.Prime then
      (List.range 12).flatMap fun j =>
        (List.range 12).filterMap fun k =>
          if 0 < j ∧ j < k ∧ (p + j).Prime ∧ (p + k).Prime then
            some (p, p + j, p + k)
          else none
    else []

def anchor1155ShortTriples : List (ℕ × ℕ × ℕ) :=
  (List.range 45).flatMap anchor1155ShortChunk

theorem mem_anchor1155ShortTriples {p q r : ℕ}
    (hlo : 1549 ≤ p) (hhi : p < 1903) (hpq : p < q) (hqr : q < r)
    (hspan : r < p + 12) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    (p,q,r) ∈ anchor1155ShortTriples := by
  let d := p - 1549
  have decomp := Nat.div_add_mod d 8
  unfold anchor1155ShortTriples
  refine List.mem_flatMap.mpr ⟨d / 8, List.mem_range.mpr (by dsimp [d]; omega), ?_⟩
  unfold anchor1155ShortChunk
  refine List.mem_flatMap.mpr ⟨d % 8, List.mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
  dsimp only
  rw [show 1549 + 8 * (d / 8) + d % 8 = p by dsimp [d] at *; omega,
    if_pos (And.intro hhi hp)]
  refine List.mem_flatMap.mpr ⟨q - p, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_filterMap.mpr ⟨r - p, List.mem_range.mpr (by omega), ?_⟩
  have hj : 0 < q - p := by omega
  have hjk : q - p < r - p := by omega
  simp [show p + (q - p) = q by omega, show p + (r - p) = r by omega, hj, hjk, hq, hr]

set_option maxRecDepth 4096 in
private theorem shortChunk_00 :
    anchor1155ShortChunk 0 = [(1549,1553,1559)] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_01 :
    anchor1155ShortChunk 1 = [] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_02 :
    anchor1155ShortChunk 2 = [] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_03 :
    anchor1155ShortChunk 3 = [] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_04 :
    anchor1155ShortChunk 4 = [] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_05 :
    anchor1155ShortChunk 5 = [] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_06 :
    anchor1155ShortChunk 6 = [(1597,1601,1607), (1601,1607,1609)] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_07 :
    anchor1155ShortChunk 7 = [(1607,1609,1613), (1609,1613,1619)] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_08 :
    anchor1155ShortChunk 8 = [(1613,1619,1621), (1619,1621,1627)] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_09 :
    anchor1155ShortChunk 9 = [] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_10 :
    anchor1155ShortChunk 10 = [] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_11 :
    anchor1155ShortChunk 11 = [] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_12 :
    anchor1155ShortChunk 12 = [] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_13 :
    anchor1155ShortChunk 13 = [(1657,1663,1667)] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_14 :
    anchor1155ShortChunk 14 = [(1663,1667,1669)] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_15 :
    anchor1155ShortChunk 15 = [] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_16 :
    anchor1155ShortChunk 16 = [] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_17 :
    anchor1155ShortChunk 17 = [] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_18 :
    anchor1155ShortChunk 18 = [(1693,1697,1699)] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_19 :
    anchor1155ShortChunk 19 = [] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_20 :
    anchor1155ShortChunk 20 = [] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_21 :
    anchor1155ShortChunk 21 = [] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_22 :
    anchor1155ShortChunk 22 = [] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_23 :
    anchor1155ShortChunk 23 = [] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_24 :
    anchor1155ShortChunk 24 = [] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_25 :
    anchor1155ShortChunk 25 = [] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_26 :
    anchor1155ShortChunk 26 = [] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_27 :
    anchor1155ShortChunk 27 = [] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_28 :
    anchor1155ShortChunk 28 = [(1777,1783,1787)] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_29 :
    anchor1155ShortChunk 29 = [(1783,1787,1789)] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_30 :
    anchor1155ShortChunk 30 = [] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_31 :
    anchor1155ShortChunk 31 = [] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_32 :
    anchor1155ShortChunk 32 = [] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_33 :
    anchor1155ShortChunk 33 = [] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_34 :
    anchor1155ShortChunk 34 = [] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_35 :
    anchor1155ShortChunk 35 = [] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_36 :
    anchor1155ShortChunk 36 = [] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_37 :
    anchor1155ShortChunk 37 = [] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_38 :
    anchor1155ShortChunk 38 = [] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_39 :
    anchor1155ShortChunk 39 = [(1861,1867,1871), (1867,1871,1873), (1867,1871,1877), (1867,1873,1877)] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_40 :
    anchor1155ShortChunk 40 = [(1871,1873,1877), (1871,1873,1879), (1871,1877,1879), (1873,1877,1879)] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_41 :
    anchor1155ShortChunk 41 = [] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_42 :
    anchor1155ShortChunk 42 = [] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_43 :
    anchor1155ShortChunk 43 = [] := by decide +kernel

set_option maxRecDepth 4096 in
private theorem shortChunk_44 :
    anchor1155ShortChunk 44 = [] := by decide +kernel

theorem anchor1155ShortTriples_eq : anchor1155ShortTriples =
    [(1549,1553,1559), (1597,1601,1607), (1601,1607,1609), (1607,1609,1613), (1609,1613,1619), (1613,1619,1621), (1619,1621,1627), (1657,1663,1667), (1663,1667,1669), (1693,1697,1699), (1777,1783,1787), (1783,1787,1789), (1861,1867,1871), (1867,1871,1873), (1867,1871,1877), (1867,1873,1877), (1871,1873,1877), (1871,1873,1879), (1871,1877,1879), (1873,1877,1879)] := by
  unfold anchor1155ShortTriples
  rw [show List.range 45 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44] by decide +kernel]
  simp only [List.flatMap_cons, List.flatMap_nil, List.nil_append, List.cons_append,
    shortChunk_00, shortChunk_01, shortChunk_02, shortChunk_03, shortChunk_04, shortChunk_05, shortChunk_06,
    shortChunk_07, shortChunk_08, shortChunk_09, shortChunk_10, shortChunk_11, shortChunk_12, shortChunk_13,
    shortChunk_14, shortChunk_15, shortChunk_16, shortChunk_17, shortChunk_18, shortChunk_19, shortChunk_20,
    shortChunk_21, shortChunk_22, shortChunk_23, shortChunk_24, shortChunk_25, shortChunk_26, shortChunk_27,
    shortChunk_28, shortChunk_29, shortChunk_30, shortChunk_31, shortChunk_32, shortChunk_33, shortChunk_34,
    shortChunk_35, shortChunk_36, shortChunk_37, shortChunk_38, shortChunk_39, shortChunk_40, shortChunk_41,
    shortChunk_42, shortChunk_43, shortChunk_44]

end OddWeirdSubproblems
namespace OddWeirdSubproblems

private theorem upperShortTriple {p q r : ℕ}
    (hlo : 1709 ≤ p) (hhi : p < 1811) (hmem : (p,q,r) ∈ anchor1155ShortTriples) :
    (p = 1777 ∧ q = 1783 ∧ r = 1787) ∨ (p = 1783 ∧ q = 1787 ∧ r = 1789) := by
  rw [anchor1155ShortTriples_eq] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals omega

private theorem upperShortTriple_fromTail {p q r s t : ℕ}
    (hlo : 1709 ≤ p) (hhi : p < 1811) (hspan : r < p + 12)
    (ht : TailFits 1549 [(p,1),(q,1),(r,1),(s,1),(t,1)]) :
    ((p = 1777 ∧ q = 1783 ∧ r = 1787) ∨ (p = 1783 ∧ q = 1787 ∧ r = 1789)) ∧
      TailFits (r + 2) [(s,1),(t,1)] := by
  obtain ⟨_, _, hp, _, _, hqtail⟩ := ht
  obtain ⟨hpq, _, hq, _, _, hrtail⟩ := hqtail
  obtain ⟨hqr, _, hr, _, _, htail⟩ := hrtail
  exact ⟨upperShortTriple hlo hhi
    (mem_anchor1155ShortTriples (by omega) (by omega) (by omega) (by omega) hspan hp hq hr), htail⟩

theorem anchor1155Band1709_1759 :
    fangFifthBandClosed [⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩] 1709 1759 4 (10^21) := by
  apply anchor1155LateBand_ofShortSpan (by decide)
  intro p q r s t hlo hhi hspan
  dsimp only
  intro ht
  obtain ⟨hcases, _⟩ := upperShortTriple_fromTail hlo (by omega) hspan ht
  omega

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
  change rawFangFirstBand [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true)] 1709 1759 5 (10 ^ 21)
  exact (fangBand_iff_raw (hi := 1759) (by decide)).mp
    (anchor1155Band1709_1759)
